// Pinned files. A pinned tree is recorded whole: every regular file under it by SHA-256, every
// directory by its path, and nothing else. The toolchain tree may hold symbolic links whose target
// is a relative name in the same directory (the release has thirteen in lib/); they are recorded
// by target. The module tree may hold none. A special file, an unreadable directory or a name that
// is not UTF-8 is refused, and a check refuses any entry added, removed or changed. The toolchain's
// lib/ part is also summarized with the algorithm of crates/v8-kernel/src/trees.rs and compared
// with the product pin, and bin/lean with the product's lean pin.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::fs;
use std::io::Read as _;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

/// The product's pins of Lean v4.35.0: `LEAN_SHA256` and `LIB_TREE_SHA256` in
/// crates/v8-kernel/src/provision.rs.
pub const LEAN_SHA256: &str = "bf8d54e4714cc4b03d3f6bb34c83b7202b87e49c8bfcbff6895c085bb90ceb38";
pub const LIB_TREE_SHA256: &str =
    "0cf201fdce9c10d409d4e96e702b581d79248931f2318730d746a313822a08d1";
pub const SCHEMA: &str = "fang-v4-epr-kernel-wrapper-v4-inventory";
/// The generated module's name; the toolchain's lib/lean may hold nothing named like it.
pub const MODULE: &str = "EprKernelInput";
#[cfg(target_arch = "x86_64")]
const O_NOFOLLOW: i32 = 0o400000;
#[cfg(target_arch = "x86_64")]
const O_NONBLOCK: i32 = 0o4000;
const INVENTORY_BYTES: u64 = 64 << 20;
#[cfg(not(target_arch = "x86_64"))]
compile_error!("O_NOFOLLOW is written down for x86_64 only");
const THREADS: usize = 8;

/// SHA-256 of a regular file, opened without following a final symbolic link.
pub fn digest(path: &Path) -> Result<String, String> {
    let mut file = fs::OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW | O_NONBLOCK)
        .open(path)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    let metadata = file
        .metadata()
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if !metadata.is_file() {
        return Err(format!("{}: not a regular file", path.display()));
    }
    let mut hasher = fang_hash::Hasher::new();
    let mut buffer = vec![0u8; 1 << 20];
    loop {
        let count = file
            .read(&mut buffer)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        if count == 0 {
            break;
        }
        hasher.update(&buffer[..count]);
    }
    Ok(fang_hash::hex(&hasher.finish()))
}

/// Digests of many files, computed by a few threads, in the order given.
pub fn digest_all(paths: &[PathBuf]) -> Result<Vec<String>, String> {
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<Option<Result<String, String>>>> = Mutex::new(vec![None; paths.len()]);
    std::thread::scope(|scope| {
        for _ in 0..THREADS {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(path) = paths.get(index) else {
                        break;
                    };
                    let result = digest(path);
                    results.lock().unwrap_or_else(PoisonError::into_inner)[index] = Some(result);
                }
            });
        }
    });
    results
        .into_inner()
        .unwrap_or_else(PoisonError::into_inner)
        .into_iter()
        .map(|result| result.unwrap_or_else(|| Err("file not hashed".into())))
        .collect()
}

/// A recorded tree: relative path to a file's SHA-256, `link:TARGET` or `directory`.
pub type Tree = BTreeMap<String, String>;

enum Found {
    File(PathBuf),
    Fixed(String),
}

fn walk(
    base: &Path,
    directory: &Path,
    links: bool,
    found: &mut BTreeMap<String, Found>,
) -> Result<(), String> {
    let read =
        fs::read_dir(directory).map_err(|error| format!("{}: {error}", directory.display()))?;
    let mut names = Vec::new();
    for entry in read {
        names.push(
            entry
                .map_err(|error| format!("{}: {error}", directory.display()))?
                .file_name(),
        );
    }
    names.sort();
    for name in names {
        let path = directory.join(&name);
        let relative = path
            .strip_prefix(base)
            .map_err(|_| format!("{}: outside its tree", path.display()))?
            .to_str()
            .ok_or_else(|| format!("{}: name is not UTF-8", path.display()))?
            .to_owned();
        let info =
            fs::symlink_metadata(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        let kind = info.file_type();
        if kind.is_symlink() {
            let target =
                fs::read_link(&path).map_err(|error| format!("{}: {error}", path.display()))?;
            let plain = target.components().count() == 1
                && matches!(target.components().next(), Some(Component::Normal(_)));
            let Some(text) = target.to_str().filter(|_| links && plain) else {
                return Err(format!(
                    "symbolic link in a pinned tree: {}",
                    path.display()
                ));
            };
            found.insert(relative, Found::Fixed(format!("link:{text}")));
        } else if kind.is_dir() {
            found.insert(relative, Found::Fixed("directory".into()));
            walk(base, &path, links, found)?;
        } else if kind.is_file() {
            found.insert(relative, Found::File(path));
        } else {
            return Err(format!("special file in a pinned tree: {}", path.display()));
        }
    }
    Ok(())
}

/// Records a whole tree; `links` admits symbolic links to a plain name in the same directory.
pub fn tree(directory: &Path, links: bool) -> Result<Tree, String> {
    let info = fs::symlink_metadata(directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?;
    if !info.is_dir() {
        return Err(format!("not a directory: {}", directory.display()));
    }
    let mut found = BTreeMap::new();
    walk(directory, directory, links, &mut found)?;
    let paths: Vec<PathBuf> = found
        .values()
        .filter_map(|entry| match entry {
            Found::File(path) => Some(path.clone()),
            Found::Fixed(_) => None,
        })
        .collect();
    let mut digests = digest_all(&paths)?.into_iter();
    let mut recorded = Tree::new();
    for (key, entry) in found {
        let value = match entry {
            Found::File(_) => digests.next().ok_or("tree digest missing")?,
            Found::Fixed(value) => value,
        };
        recorded.insert(key, value);
    }
    Ok(recorded)
}

/// The first difference between a recorded tree and the tree found now.
pub fn compare(name: &str, recorded: &Tree, found: &Tree) -> Result<(), String> {
    for (path, value) in found {
        match recorded.get(path) {
            None => return Err(format!("{name}: entry not in the inventory: {path}")),
            Some(expected) if expected != value => {
                return Err(format!("{name}: pinned entry changed: {path}"));
            }
            Some(_) => {}
        }
    }
    if let Some(path) = recorded.keys().find(|path| !found.contains_key(*path)) {
        return Err(format!("{name}: pinned entry missing: {path}"));
    }
    Ok(())
}

/// A JSON string as Python's `json.dumps` writes it with `ensure_ascii`.
fn json_string(text: &str, out: &mut String) {
    out.push('"');
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            character if (character as u32) < 0x20 || (character as u32) > 0x7e => {
                let mut units = [0u16; 2];
                for unit in character.encode_utf16(&mut units) {
                    out.push_str(&format!("\\u{unit:04x}"));
                }
            }
            character => out.push(character),
        }
    }
    out.push('"');
}

/// `trees::summary` of the lib/ part of a toolchain tree: SHA-256 of
/// `json.dumps(files, sort_keys=True)` over the files and links below lib/, keyed relative to it.
pub fn lib_summary(toolchain: &Tree) -> String {
    let mut text = String::from("{");
    let mut first = true;
    for (key, value) in toolchain {
        let Some(relative) = key.strip_prefix("lib/") else {
            continue;
        };
        if value == "directory" {
            continue;
        }
        if !first {
            text.push_str(", ");
        }
        first = false;
        json_string(relative, &mut text);
        text.push_str(": ");
        json_string(value, &mut text);
    }
    text.push('}');
    fang_hash::sha256_hex(text.as_bytes())
}

/// Where a module is read from: the toolchain's lib/lean or the pinned module tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Origin {
    Toolchain,
    Modules,
}

pub struct Module {
    pub name: String,
    pub origin: Origin,
    /// The module's path below its directory, without extension.
    pub relative: String,
}

pub struct Inventory {
    /// SHA-256 of the wrapper binary that wrote the inventory; a run must be that binary.
    pub wrapper: String,
    pub toolchain: PathBuf,
    pub toolchain_tree: Tree,
    /// The pinned module tree, the only search directory.
    pub modules_dir: PathBuf,
    pub modules_tree: Tree,
    pub verifier: PathBuf,
    pub verifier_sha256: String,
    pub modules: Vec<Module>,
    pub constants: BTreeMap<String, String>,
}

fn field<'a>(fields: &[&'a str], index: usize) -> Result<&'a str, String> {
    fields
        .get(index)
        .copied()
        .ok_or_else(|| "malformed inventory line".to_owned())
}

impl Inventory {
    pub fn lean(&self) -> PathBuf {
        self.toolchain.join("bin/lean")
    }

    pub fn leanchecker(&self) -> PathBuf {
        self.toolchain.join("bin/leanchecker")
    }

    pub fn library(&self) -> PathBuf {
        self.toolchain.join("lib/lean")
    }

    /// The `.olean` path of a module, as `findOLean` returns it.
    pub fn olean(&self, module: &Module) -> PathBuf {
        let directory = match module.origin {
            Origin::Toolchain => self.library(),
            Origin::Modules => self.modules_dir.clone(),
        };
        directory.join(format!("{}.olean", module.relative))
    }

    pub fn load(path: &Path) -> Result<Inventory, String> {
        Self::parse(&Self::read_inventory(path)?)
    }

    pub fn load_pinned(path: &Path, expected: &str) -> Result<Inventory, String> {
        let text = Self::read_inventory(path)?;
        if fang_hash::sha256_hex(text.as_bytes()) != expected {
            return Err("the inventory is not the pinned one".into());
        }
        Self::parse(&text)
    }

    fn read_inventory(path: &Path) -> Result<String, String> {
        let file = fs::OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW | O_NONBLOCK)
            .open(path)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        let info = file.metadata().map_err(|error| error.to_string())?;
        if !info.is_file() {
            return Err("inventory: not a regular file".into());
        }
        if info.len() > INVENTORY_BYTES {
            return Err("inventory: exceeds 64 MiB".into());
        }
        let mut bytes = Vec::new();
        file.take(INVENTORY_BYTES + 1)
            .read_to_end(&mut bytes)
            .map_err(|error| error.to_string())?;
        if bytes.len() as u64 > INVENTORY_BYTES {
            return Err("inventory: exceeds 64 MiB".into());
        }
        String::from_utf8(bytes).map_err(|_| "inventory: not UTF-8".into())
    }

    fn parse(text: &str) -> Result<Inventory, String> {
        let mut lines = text.lines();
        if lines.next() != Some(&format!("schema\t{SCHEMA}")) {
            return Err("inventory schema".into());
        }
        let mut inventory = Inventory {
            wrapper: String::new(),
            toolchain: PathBuf::new(),
            toolchain_tree: Tree::new(),
            modules_dir: PathBuf::new(),
            modules_tree: Tree::new(),
            verifier: PathBuf::new(),
            verifier_sha256: String::new(),
            modules: Vec::new(),
            constants: BTreeMap::new(),
        };
        for line in lines {
            let fields: Vec<&str> = line.split('\t').collect();
            match field(&fields, 0)? {
                "wrapper" => inventory.wrapper = field(&fields, 1)?.to_owned(),
                "toolchain" => inventory.toolchain = PathBuf::from(field(&fields, 1)?),
                "modules" => inventory.modules_dir = PathBuf::from(field(&fields, 1)?),
                "verifier" => {
                    inventory.verifier = PathBuf::from(field(&fields, 1)?);
                    inventory.verifier_sha256 = field(&fields, 2)?.to_owned();
                }
                "entry" => {
                    let tree = match field(&fields, 1)? {
                        "toolchain" => &mut inventory.toolchain_tree,
                        "modules" => &mut inventory.modules_tree,
                        _ => return Err("malformed inventory line".into()),
                    };
                    tree.insert(field(&fields, 2)?.to_owned(), field(&fields, 3)?.to_owned());
                }
                "module" => {
                    let origin = match field(&fields, 2)? {
                        "toolchain" => Origin::Toolchain,
                        "modules" => Origin::Modules,
                        _ => return Err("malformed inventory line".into()),
                    };
                    inventory.modules.push(Module {
                        name: field(&fields, 1)?.to_owned(),
                        origin,
                        relative: field(&fields, 3)?.to_owned(),
                    });
                }
                "constant" => {
                    inventory
                        .constants
                        .insert(field(&fields, 1)?.to_owned(), field(&fields, 2)?.to_owned());
                }
                _ => return Err("malformed inventory line".into()),
            }
        }
        if inventory.wrapper.is_empty()
            || inventory.toolchain.as_os_str().is_empty()
            || inventory.modules_dir.as_os_str().is_empty()
            || inventory.verifier.as_os_str().is_empty()
            || inventory.toolchain_tree.is_empty()
            || inventory.modules_tree.is_empty()
            || inventory.modules.is_empty()
            || inventory.constants.is_empty()
        {
            return Err("incomplete inventory".into());
        }
        Ok(inventory)
    }

    pub fn write(&self) -> String {
        let mut text = format!("schema\t{SCHEMA}\n");
        text.push_str(&format!("wrapper\t{}\n", self.wrapper));
        text.push_str(&format!("toolchain\t{}\n", self.toolchain.display()));
        text.push_str(&format!("modules\t{}\n", self.modules_dir.display()));
        text.push_str(&format!(
            "verifier\t{}\t{}\n",
            self.verifier.display(),
            self.verifier_sha256
        ));
        for (name, tree) in [
            ("toolchain", &self.toolchain_tree),
            ("modules", &self.modules_tree),
        ] {
            for (path, value) in tree {
                text.push_str(&format!("entry\t{name}\t{path}\t{value}\n"));
            }
        }
        for module in &self.modules {
            let origin = match module.origin {
                Origin::Toolchain => "toolchain",
                Origin::Modules => "modules",
            };
            text.push_str(&format!(
                "module\t{}\t{origin}\t{}\n",
                module.name, module.relative
            ));
        }
        for (name, sha256) in &self.constants {
            text.push_str(&format!("constant\t{name}\t{sha256}\n"));
        }
        text
    }
}

/// The path is absolute and has no `.`, `..` or symbolic link in it.
pub fn canonical(path: &Path) -> Result<(), String> {
    match fs::canonicalize(path) {
        Ok(resolved) if resolved == path => Ok(()),
        Ok(_) => Err(format!("not a canonical path: {}", path.display())),
        Err(error) => Err(format!("{}: {error}", path.display())),
    }
}

/// One of the two paths contains the other, compared by components.
pub fn overlaps(left: &Path, right: &Path) -> bool {
    left.starts_with(right) || right.starts_with(left)
}

/// The toolchain's lib is a real directory, and the pinned paths are canonical and disjoint.
pub fn check_layout(toolchain: &Path, others: &[&Path]) -> Result<(), String> {
    canonical(toolchain)?;
    let lib = toolchain.join("lib");
    if !fs::symlink_metadata(&lib).is_ok_and(|info| info.is_dir()) {
        return Err(format!("{} is not a directory", lib.display()));
    }
    for (index, path) in others.iter().enumerate() {
        canonical(path)?;
        if overlaps(path, toolchain) {
            return Err(format!("{} overlaps the toolchain", path.display()));
        }
        for other in &others[index + 1..] {
            if overlaps(path, other) {
                return Err(format!(
                    "{} and {} overlap",
                    path.display(),
                    other.display()
                ));
            }
        }
    }
    Ok(())
}

pub struct Report {
    pub seconds: f64,
    pub entries: usize,
}

/// The toolchain tree, checked against the product's pins.
pub fn toolchain_tree(toolchain: &Path) -> Result<Tree, String> {
    let recorded = tree(toolchain, true)?;
    let summary = lib_summary(&recorded);
    if summary != LIB_TREE_SHA256 {
        return Err(format!(
            "the toolchain lib/ tree differs from the product pin: {summary}"
        ));
    }
    if recorded.get("bin/lean").map(String::as_str) != Some(LEAN_SHA256) {
        return Err("the toolchain's lean is not the product pin".into());
    }
    Ok(recorded)
}

/// One full pass over every pinned file.
pub fn check(inventory: &Inventory) -> Result<Report, String> {
    let start = Instant::now();
    check_layout(
        &inventory.toolchain,
        &[&inventory.modules_dir, &inventory.verifier],
    )?;
    let toolchain = toolchain_tree(&inventory.toolchain)?;
    compare("toolchain", &inventory.toolchain_tree, &toolchain)?;
    let modules = tree(&inventory.modules_dir, false)?;
    compare("module tree", &inventory.modules_tree, &modules)?;
    if digest(&inventory.verifier)? != inventory.verifier_sha256 {
        return Err("pinned file changed: the verifier".into());
    }
    if toolchain
        .keys()
        .any(|path| path.starts_with(&format!("lib/lean/{MODULE}")))
    {
        return Err("the toolchain holds a file named like the generated module".into());
    }
    Ok(Report {
        seconds: start.elapsed().as_secs_f64(),
        entries: toolchain.len() + modules.len() + 1,
    })
}

/// The files of one module in its build directory: every file named `<base>.<anything>`.
pub fn module_files(directory: &Path, relative: &str) -> Result<Vec<PathBuf>, String> {
    let path = directory.join(relative);
    let parent = path.parent().ok_or("module without a directory")?;
    let base = path
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or("module name is not UTF-8")?;
    let prefix = format!("{base}.");
    let mut files = Vec::new();
    let entries = fs::read_dir(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
    let mut names: Vec<OsString> = Vec::new();
    for entry in entries {
        names.push(
            entry
                .map_err(|error| format!("{}: {error}", parent.display()))?
                .file_name(),
        );
    }
    names.sort();
    for name in names {
        let text = name
            .to_str()
            .ok_or_else(|| format!("{}: name is not UTF-8", parent.display()))?;
        if text.starts_with(&prefix) {
            let file = parent.join(&name);
            if !fs::symlink_metadata(&file).is_ok_and(|info| info.is_file()) {
                return Err(format!("not a regular file: {}", file.display()));
            }
            files.push(file);
        }
    }
    Ok(files)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn summary_is_python_sorted_json() {
        let mut files = Tree::new();
        files.insert("lib/b".to_owned(), "2".to_owned());
        files.insert("lib/a".to_owned(), "1".to_owned());
        files.insert("lib/d".to_owned(), "directory".to_owned());
        files.insert("bin/x".to_owned(), "3".to_owned());
        assert_eq!(
            lib_summary(&files),
            fang_hash::sha256_hex(br#"{"a": "1", "b": "2"}"#)
        );
    }

    #[test]
    fn json_escapes_as_python() {
        let mut out = String::new();
        json_string("a\"\\\n\u{1}é\u{1f600}", &mut out);
        let escaped: String = ["0001", "00e9", "d83d", "de00"]
            .iter()
            .map(|unit| format!("\\u{unit}"))
            .collect();
        assert_eq!(out, format!("\"a\\\"\\\\\\n{escaped}\""));
    }

    #[test]
    fn overlap_is_by_component() {
        assert!(overlaps(Path::new("/a/b"), Path::new("/a/b/c")));
        assert!(!overlaps(Path::new("/a/b"), Path::new("/a/bc")));
    }

    #[test]
    fn differences_are_named() {
        let mut recorded = Tree::new();
        recorded.insert("a".into(), "1".into());
        let mut found = recorded.clone();
        assert_eq!(compare("t", &recorded, &found), Ok(()));
        found.insert("b".into(), "2".into());
        assert!(
            compare("t", &recorded, &found)
                .unwrap_err()
                .contains("not in the inventory")
        );
        found.remove("b");
        found.insert("a".into(), "3".into());
        assert!(
            compare("t", &recorded, &found)
                .unwrap_err()
                .contains("changed")
        );
        found.remove("a");
        assert!(
            compare("t", &recorded, &found)
                .unwrap_err()
                .contains("missing")
        );
    }
}
