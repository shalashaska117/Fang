// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Provide the EPR kernel route's Lean helpers at provisioning, beside its verifier.
//!
//! Inputs: the repository snapshot, a lean-v8 Lake project built by the lean-v8 build, the
//! equality kernel's helper build on that project (the output of `fang-v8-kernel-helpers`) and
//! the Lean toolchain, whose `lean` must be the product pin. The EPR-only helpers come from
//! tools/epr_kernel/lean, which may hold nothing else, and each must match its pin in
//! tools/epr_kernel/helper-pins.json. None of them may share a name with a kernel helper. The
//! helpers the route shares with the equality
//! kernel are not compiled again: their sources must match both pin files, the kernel helper
//! build must have passed with the same pins, project and toolchain, and each shared object must
//! match that build's manifest. Only those objects are copied, into `shared/`, so no other kernel
//! helper can be imported. The import closure of the modules a generated module may import must
//! reach exactly the pinned EPR-only and shared helpers. Every EPR-only helper is compiled with the
//! direct compiler call under a 300-second/4-GiB guard, in the pinned order, and its axiom report
//! must equal its pin. A module name may occur only once on the resulting search path and in the
//! toolchain library, and neither may hold a symbolic link. The output directory receives the
//! sources, the objects, the logs, `search.txt` (the search path for the EPR wrapper's
//! `inventory` command) and a manifest with every object hash.
//! On SIGTERM the manifest records the build as failed with the reason Forced.

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex};

use fang_json::{Number, Object, ParseLimits, Value};
use fang_supervisor::guard::Worker;
use fang_supervisor::{Environment, Limits, Stage, Supervisor};

type Fallible<T> = Result<T, String>;

pub const PINS: &str = "tools/epr_kernel/helper-pins.json";
pub const PINS_SCHEMA: &str = "fang-epr-kernel-helper-pins-v1";
pub const SCHEMA: &str = "fang-epr-kernel-helpers-build-v1";
pub const KERNEL_PINS: &str = "tools/v8_kernel/pins/helper-sources.json";
pub const KERNEL_SOURCES: &str = "tools/v8_kernel/lean";
pub const KERNEL_SCHEMA: &str = "fang-v8-kernel-helpers-build-v3";
const COMPILE_SECONDS: f64 = 300.0;
const COMPILE_MIB: u64 = 4096;

/// tools/epr_kernel/helper-pins.json.
#[derive(Debug)]
pub struct Pins {
    pub directory: String,
    pub order: Vec<String>,
    pub sources: BTreeMap<String, String>,
    pub audits: BTreeMap<String, Object>,
    pub shared: BTreeMap<String, String>,
    pub roots: Vec<String>,
}

/// The equality kernel's helper pins, as far as they concern the EPR route.
#[derive(Debug)]
pub struct KernelPins {
    pub order: Vec<String>,
    pub sources: BTreeMap<String, String>,
    pub provided: Vec<String>,
}

fn json(path: &Path) -> Fallible<Value> {
    let data = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    fang_json::parse(
        &data,
        &ParseLimits {
            max_bytes: 64 << 20,
            max_depth: 64,
        },
    )
    .map_err(|error| format!("{}: {}", path.display(), error.python_message(&data)))
}

fn file_sha256(path: &Path) -> Fallible<String> {
    let data = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    Ok(fang_hash::sha256_hex(&data))
}

fn strings(value: Option<&Value>, what: &str) -> Fallible<Vec<String>> {
    value
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{what} is not a list"))?
        .iter()
        .map(|item| {
            item.as_str()
                .map(str::to_owned)
                .ok_or_else(|| format!("{what} holds a value that is not a string"))
        })
        .collect()
}

fn hashes(value: Option<&Value>, what: &str) -> Fallible<BTreeMap<String, String>> {
    let table = value
        .and_then(Value::as_object)
        .ok_or_else(|| format!("{what} is not an object"))?;
    let mut result = BTreeMap::new();
    for (name, digest) in table.iter() {
        let digest = digest
            .as_str()
            .filter(|digest| fang_hash::parse_hex32(digest).is_some())
            .ok_or_else(|| format!("{what}: invalid digest for {name}"))?;
        result.insert(name.to_owned(), digest.to_owned());
    }
    Ok(result)
}

/// A module name of ASCII identifier parts joined by dots, so that it maps to a path below its
/// directory and nowhere else.
pub fn module_name(name: &str) -> bool {
    !name.is_empty()
        && name.split('.').all(|part| {
            part.chars()
                .next()
                .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
                && part
                    .chars()
                    .all(|character| character.is_ascii_alphanumeric() || character == '_')
        })
}

fn relative(name: &str) -> String {
    name.replace('.', "/")
}

impl Pins {
    pub fn parse(value: &Value) -> Fallible<Pins> {
        let what = "EPR helper pins";
        if value.get("schema").and_then(Value::as_str) != Some(PINS_SCHEMA) {
            return Err(format!("{what}: unknown schema"));
        }
        let directory = value
            .get("sources_directory")
            .and_then(Value::as_str)
            .filter(|directory| {
                !directory.is_empty()
                    && Path::new(directory)
                        .components()
                        .all(|component| matches!(component, Component::Normal(_)))
            })
            .ok_or_else(|| format!("{what}: the sources directory is not a plain relative path"))?
            .to_owned();
        let order = strings(value.get("module_order"), "module_order")?;
        let sources = hashes(value.get("sources_sha256"), "sources_sha256")?;
        let shared = hashes(value.get("shared_kernel_helpers"), "shared_kernel_helpers")?;
        let roots = strings(value.get("generated_imports"), "generated_imports")?;
        let mut audits = BTreeMap::new();
        for (name, table) in value
            .get("axiom_audits")
            .and_then(Value::as_object)
            .ok_or_else(|| format!("{what}: no axiom audits"))?
            .iter()
        {
            let table = table
                .as_object()
                .ok_or_else(|| format!("{what}: the audits of {name} are not an object"))?;
            for (declaration, axioms) in table.iter() {
                strings(Some(axioms), declaration)?;
            }
            audits.insert(name.to_owned(), table.clone());
        }
        let unique: BTreeSet<&String> = order.iter().collect();
        if order.is_empty() || unique.len() != order.len() {
            return Err(format!(
                "{what}: the module order is empty or repeats a module"
            ));
        }
        if unique != sources.keys().collect() || unique != audits.keys().collect() {
            return Err(format!(
                "{what}: the order, the sources and the audits name different modules"
            ));
        }
        // The EPR-only helpers live in one flat directory.
        if let Some(name) = order
            .iter()
            .find(|name| !module_name(name) || name.contains('.'))
        {
            return Err(format!("{what}: invalid EPR-only helper name: {name}"));
        }
        if let Some(name) = shared.keys().find(|name| !module_name(name)) {
            return Err(format!("{what}: invalid shared helper name: {name}"));
        }
        if let Some(name) = order.iter().find(|name| shared.contains_key(*name)) {
            return Err(format!("{what}: {name} is both EPR-only and shared"));
        }
        if roots.is_empty()
            || roots
                .iter()
                .any(|root| !sources.contains_key(root) && !shared.contains_key(root))
        {
            return Err(format!(
                "{what}: the generated imports must be pinned helpers"
            ));
        }
        Ok(Pins {
            directory,
            order,
            sources,
            audits,
            shared,
            roots,
        })
    }
}

impl KernelPins {
    pub fn parse(value: &Value) -> Fallible<KernelPins> {
        let order = strings(value.get("module_order"), "kernel helper module_order")?;
        let sources = hashes(value.get("sources_sha256"), "kernel helper sources_sha256")?;
        let provided = strings(
            value.get("provided_by_lean_v8"),
            "kernel helper provided_by_lean_v8",
        )?;
        Ok(KernelPins {
            order,
            sources,
            provided,
        })
    }

    fn knows(&self, name: &str) -> bool {
        self.sources.contains_key(name)
            || self.order.iter().any(|known| known == name)
            || self.provided.iter().any(|known| known == name)
    }
}

/// No EPR-only helper is named like a kernel helper, and every shared helper is a kernel helper
/// that the kernel helper build compiles, with the same source pin.
pub fn check_names(pins: &Pins, kernel: &KernelPins) -> Fallible<()> {
    if let Some(name) = pins.order.iter().find(|name| kernel.knows(name)) {
        return Err(format!(
            "EPR-only helper duplicates a kernel helper: {name}"
        ));
    }
    for (name, digest) in &pins.shared {
        if kernel.provided.contains(name) {
            return Err(format!(
                "Shared helper is provided by lean-v8, not by the kernel helper build: {name}"
            ));
        }
        if !kernel.order.contains(name) || kernel.sources.get(name) != Some(digest) {
            return Err(format!(
                "Shared helper differs from the kernel helper pins: {name}"
            ));
        }
    }
    Ok(())
}

/// The pinned EPR-only sources. The directory may hold nothing but them: a copy of any other
/// helper, a link or a subdirectory is refused.
pub fn read_sources(repository: &Path, pins: &Pins) -> Fallible<BTreeMap<String, Vec<u8>>> {
    let directory = repository.join(&pins.directory);
    let entries =
        fs::read_dir(&directory).map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| format!("{}: {error}", directory.display()))?;
        let kind = entry.file_type().map_err(|error| error.to_string())?;
        let name = entry
            .file_name()
            .into_string()
            .map_err(|_| format!("{}: a name is not UTF-8", directory.display()))?;
        let pinned = name
            .strip_suffix(".lean")
            .is_some_and(|module| pins.sources.contains_key(module));
        if !pinned || !kind.is_file() {
            return Err(format!("Unpinned entry in {}: {name}", pins.directory));
        }
    }
    let mut sources = BTreeMap::new();
    for name in &pins.order {
        let path = directory.join(format!("{name}.lean"));
        let data = fs::read(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        if Some(&fang_hash::sha256_hex(&data)) != pins.sources.get(name) {
            return Err(format!("EPR helper source differs from its pin: {name}"));
        }
        sources.insert(name.clone(), data);
    }
    Ok(sources)
}

/// The length of the block comment at the start of `text`, nested as Lean nests `/-` and `-/`.
fn block_comment(text: &str) -> Fallible<usize> {
    let bytes = text.as_bytes();
    let mut depth = 0usize;
    let mut at = 0;
    while at + 1 < bytes.len() {
        match (bytes[at], bytes[at + 1]) {
            (b'/', b'-') => {
                depth += 1;
                at += 2;
            }
            (b'-', b'/') if depth > 0 => {
                depth -= 1;
                at += 2;
                if depth == 0 {
                    return Ok(at);
                }
            }
            _ => at += 1,
        }
    }
    Err("Unterminated comment in a helper header".to_owned())
}

/// The modules a Lean source imports: the `import` lines of its header, after leading comments,
/// with block comments nested as Lean nests them. A header in another form (`module`, `prelude`,
/// `public import`) and an `import` line after the header are refused, so that no import escapes
/// the closure check.
pub fn imports(text: &str) -> Fallible<Vec<String>> {
    let mut rest = text;
    let mut found = Vec::new();
    loop {
        rest = rest.trim_start();
        if rest.starts_with("/-") {
            rest = &rest[block_comment(rest)?..];
        } else if rest.starts_with("--") {
            rest = rest.find('\n').map_or("", |at| &rest[at..]);
        } else if let Some(after) = rest.strip_prefix("import ") {
            let end = after.find('\n').unwrap_or(after.len());
            let mut words = after[..end].split_whitespace();
            match (words.next(), words.next()) {
                (Some(module), None) if module_name(module) => found.push(module.to_owned()),
                _ => return Err(format!("Unexpected import line: import {}", &after[..end])),
            }
            rest = &after[end..];
        } else {
            break;
        }
    }
    let first = rest.split_whitespace().next().unwrap_or("");
    if matches!(first, "module" | "prelude" | "public" | "meta" | "private")
        || first.starts_with("import")
    {
        return Err(format!("Helper header not understood at: {first}"));
    }
    let late = rest.lines().any(|line| {
        line.split_whitespace()
            .find(|word| !matches!(*word, "public" | "meta" | "private"))
            .is_some_and(|word| word.starts_with("import"))
    });
    if late {
        return Err("Import after the helper header".to_owned());
    }
    Ok(found)
}

fn text(data: &[u8], name: &str) -> Fallible<String> {
    String::from_utf8(data.to_vec()).map_err(|_| format!("Helper source is not UTF-8: {name}"))
}

/// The pinned order compiles every EPR-only import first, no EPR-only helper imports a kernel
/// helper that is not shared, and the import closure of the generated imports, through the
/// EPR-only and the kernel helper sources, reaches exactly the pinned EPR-only and shared helpers.
pub fn check_closure(
    pins: &Pins,
    sources: &BTreeMap<String, Vec<u8>>,
    repository: &Path,
    kernel: &KernelPins,
) -> Fallible<()> {
    for (index, name) in pins.order.iter().enumerate() {
        let data = sources.get(name).ok_or("Missing EPR helper source")?;
        for import in imports(&text(data, name)?)? {
            if pins.sources.contains_key(&import) && !pins.order[..index].contains(&import) {
                return Err(format!(
                    "The pinned order puts {name} before its import {import}"
                ));
            }
            if kernel.knows(&import) && !pins.shared.contains_key(&import) {
                return Err(format!(
                    "{name} imports a kernel helper that is not shared: {import}"
                ));
            }
        }
    }
    let mut queue = pins.roots.clone();
    let mut epr = BTreeSet::new();
    let mut shared = BTreeSet::new();
    while let Some(name) = queue.pop() {
        let source = if let Some(data) = sources.get(&name) {
            if !epr.insert(name.clone()) {
                continue;
            }
            text(data, &name)?
        } else if kernel.order.contains(&name) {
            if !shared.insert(name.clone()) {
                continue;
            }
            let path = repository
                .join(KERNEL_SOURCES)
                .join(format!("{}.lean", relative(&name)));
            let data = fs::read(&path).map_err(|error| format!("{}: {error}", path.display()))?;
            if kernel.sources.get(&name) != Some(&fang_hash::sha256_hex(&data)) {
                return Err(format!("Kernel helper source differs from its pin: {name}"));
            }
            text(&data, &name)?
        } else {
            continue;
        };
        queue.extend(imports(&source)?);
    }
    if epr.iter().ne(pins.sources.keys()) {
        return Err(
            "The generated imports do not reach exactly the pinned EPR-only helpers".to_owned(),
        );
    }
    if shared.iter().ne(pins.shared.keys()) {
        let reached: BTreeSet<&String> = shared.iter().collect();
        let pinned: BTreeSet<&String> = pins.shared.keys().collect();
        let differing: Vec<&str> = reached
            .symmetric_difference(&pinned)
            .map(|name| name.as_str())
            .collect();
        return Err(format!(
            "The shared helpers differ from the import closure of the generated imports: {}",
            differing.join(", ")
        ));
    }
    Ok(())
}

/// What the EPR build takes from a passed kernel helper build.
#[derive(Debug)]
pub struct KernelBuild {
    pub manifest_sha256: String,
    /// The `.olean` of each shared helper and its recorded SHA-256.
    pub objects: BTreeMap<String, (PathBuf, String)>,
    /// The search path `lake env` gave that build, each entry inside the project or toolchain.
    pub lean_path: Vec<PathBuf>,
}

/// The kernel helper build passed with these pins, project and toolchain, it compiled every
/// shared helper from its pinned source, and each shared object still matches its manifest.
pub fn check_kernel_build(
    helpers: &Path,
    project: &Path,
    toolchain: &Path,
    kernel_pins_sha256: &str,
    kernel: &KernelPins,
    pins: &Pins,
) -> Fallible<KernelBuild> {
    let manifest_path = helpers.join("manifest.json");
    let manifest = json(&manifest_path)?;
    let field = |key: &str| manifest.get(key).and_then(Value::as_str);
    if field("schema") != Some(KERNEL_SCHEMA) || field("status") != Some("built-and-audited") {
        return Err("The kernel helper build did not pass".to_owned());
    }
    if field("pins_sha256") != Some(kernel_pins_sha256) {
        return Err("The kernel helper build used other helper pins".to_owned());
    }
    if field("project").map(PathBuf::from).as_deref() != Some(project) {
        return Err("The kernel helper build used another lean-v8 project".to_owned());
    }
    if field("toolchain").map(PathBuf::from).as_deref() != Some(toolchain) {
        return Err("The kernel helper build used another toolchain".to_owned());
    }
    let mut provided = strings(manifest.get("provided_by_project"), "provided_by_project")?;
    provided.sort();
    let mut pinned = kernel.provided.clone();
    pinned.sort();
    if provided != pinned {
        return Err("The kernel helper build took other helpers from lean-v8".to_owned());
    }
    let recorded = manifest
        .get("objects_sha256")
        .and_then(Value::as_object)
        .ok_or("The kernel helper build has no object hashes")?;
    let mut objects = BTreeMap::new();
    for (name, digest) in &pins.shared {
        let path = relative(name);
        if recorded
            .get(&format!("{path}.lean"))
            .and_then(Value::as_str)
            != Some(digest)
        {
            return Err(format!(
                "The kernel helper build compiled another source of {name}"
            ));
        }
        let object_digest = recorded
            .get(&format!("{path}.olean"))
            .and_then(Value::as_str)
            .ok_or_else(|| format!("The kernel helper build has no object of {name}"))?;
        let object = helpers.join("source").join(format!("{path}.olean"));
        if file_sha256(&object)? != object_digest {
            return Err(format!(
                "Kernel helper object differs from its build manifest: {name}"
            ));
        }
        objects.insert(name.clone(), (object, object_digest.to_owned()));
    }
    let lean_path_text = manifest
        .get("lean_environment")
        .and_then(|environment| environment.get("LEAN_PATH"))
        .and_then(Value::as_str)
        .ok_or("The kernel helper build recorded no LEAN_PATH")?;
    let mut lean_path = Vec::new();
    for item in lean_path_text.split(':').filter(|item| !item.is_empty()) {
        let resolved = crate::common::resolve(Path::new(item)).map_err(|error| error.message())?;
        if !(resolved.starts_with(project) || resolved.starts_with(toolchain)) {
            return Err(format!(
                "Search path outside the project and toolchain: {item}"
            ));
        }
        lean_path.push(resolved);
    }
    Ok(KernelBuild {
        manifest_sha256: file_sha256(&manifest_path)?,
        objects,
        lean_path,
    })
}

/// The `.olean` module names below one search directory, without following links.
pub fn olean_modules(base: &Path, directory: &Path, found: &mut Vec<String>) -> Fallible<()> {
    let entries =
        fs::read_dir(directory).map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| format!("{}: {error}", directory.display()))?;
        let path = entry.path();
        let kind = entry.file_type().map_err(|error| error.to_string())?;
        // Lean follows links; refusing them keeps this index equal to what Lean can load.
        if kind.is_symlink() {
            return Err(format!(
                "Symbolic link on the search path: {}",
                path.display()
            ));
        }
        if kind.is_dir() {
            olean_modules(base, &path, found)?;
            continue;
        }
        let name = entry.file_name();
        let Some(stem) = name.to_str().and_then(|name| name.strip_suffix(".olean")) else {
            continue;
        };
        let parent = path
            .strip_prefix(base)
            .map_err(|error| error.to_string())?
            .parent()
            .map(|parent| parent.to_string_lossy().replace('/', "."))
            .unwrap_or_default();
        found.push(if parent.is_empty() {
            stem.to_owned()
        } else {
            format!("{parent}.{stem}")
        });
    }
    Ok(())
}

/// Every module name below the given directories, each with the one directory that holds it.
/// A name found in two directories is refused.
pub fn unique_modules(directories: &[PathBuf]) -> Fallible<BTreeMap<String, PathBuf>> {
    let mut seen: BTreeMap<String, PathBuf> = BTreeMap::new();
    for directory in directories {
        let mut names = Vec::new();
        olean_modules(directory, directory, &mut names)?;
        for name in names {
            if let Some(first) = seen.get(&name) {
                return Err(format!(
                    "Module {name} is on the search path twice: {} and {}",
                    first.display(),
                    directory.display()
                ));
            }
            seen.insert(name, directory.clone());
        }
    }
    Ok(seen)
}

/// The search directories are canonical and pairwise disjoint, and none lies in the toolchain:
/// the conditions of the EPR wrapper's `inventory` command.
pub fn check_layout(search: &[PathBuf], toolchain: &Path) -> Fallible<()> {
    for (index, directory) in search.iter().enumerate() {
        match fs::canonicalize(directory) {
            Ok(resolved) if resolved == *directory => {}
            _ => {
                return Err(format!(
                    "Search directory is not canonical: {}",
                    directory.display()
                ));
            }
        }
        if directory.starts_with(toolchain) || toolchain.starts_with(directory) {
            return Err(format!(
                "Search directory overlaps the toolchain: {}",
                directory.display()
            ));
        }
        for other in &search[index + 1..] {
            if directory.starts_with(other) || other.starts_with(directory) {
                return Err(format!(
                    "Search directories overlap: {} and {}",
                    directory.display(),
                    other.display()
                ));
            }
        }
    }
    Ok(())
}

/// Every regular file below `directory`, as sorted relative paths.
fn files_below(base: &Path, directory: &Path, found: &mut Vec<(String, PathBuf)>) -> Fallible<()> {
    let entries =
        fs::read_dir(directory).map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let entry = entry.map_err(|error| error.to_string())?;
        let path = entry.path();
        let kind = entry.file_type().map_err(|error| error.to_string())?;
        if kind.is_dir() {
            files_below(base, &path, found)?;
        } else if kind.is_file() {
            let relative = path.strip_prefix(base).map_err(|error| error.to_string())?;
            found.push((relative.to_string_lossy().into_owned(), path.clone()));
        }
    }
    found.sort();
    Ok(())
}

struct Arguments {
    repository: PathBuf,
    project: PathBuf,
    helpers: PathBuf,
    toolchain: PathBuf,
    out: PathBuf,
}

fn arguments(raw: &[String]) -> Fallible<Arguments> {
    let parsed = crate::common::Arguments::parse(
        raw,
        &[
            "repository",
            "project",
            "kernel-helpers",
            "lean-toolchain",
            "out",
        ],
        &[],
    )?;
    if let Some(extra) = parsed.positional.first() {
        return Err(format!("unrecognized arguments: {extra}"));
    }
    if let Some((name, _)) = parsed.values.iter().find(|(_, values)| values.len() > 1) {
        return Err(format!("argument --{name}: given more than once"));
    }
    crate::missing(
        &parsed,
        &[
            "repository",
            "project",
            "kernel-helpers",
            "lean-toolchain",
            "out",
        ],
    )?;
    let path = |name: &str| parsed.path(name).expect("required");
    Ok(Arguments {
        repository: path("repository"),
        project: path("project"),
        helpers: path("kernel-helpers"),
        toolchain: path("lean-toolchain"),
        out: path("out"),
    })
}

fn float(value: f64) -> Value {
    Value::Number(Number::Float(value))
}

fn set(report: &Arc<Mutex<Object>>, key: &str, value: impl Into<Value>) {
    if let Ok(mut report) = report.lock() {
        report.set(key, value);
    }
}

fn save(out: &Path, report: &Arc<Mutex<Object>>) {
    if let Ok(report) = report.lock()
        && let Ok(text) = fang_json::dumps_manifest(&Value::Object(report.clone()))
    {
        let _ = fs::write(out.join("manifest.json"), text + "\n");
    }
}

fn paths(items: &[PathBuf]) -> Value {
    Value::Array(
        items
            .iter()
            .map(|item| Value::from(item.to_string_lossy().as_ref()))
            .collect(),
    )
}

fn resolved(path: &Path) -> Fallible<PathBuf> {
    crate::common::resolve(path).map_err(|error| error.message())
}

#[allow(clippy::too_many_lines)]
fn build(
    arguments: &Arguments,
    out: &Path,
    report: &Arc<Mutex<Object>>,
    worker: &Worker,
) -> Fallible<()> {
    let repository = resolved(&arguments.repository)?;
    let project = resolved(&arguments.project)?;
    let toolchain = resolved(&arguments.toolchain)?;
    if file_sha256(&toolchain.join("bin/lean"))? != fang_epr_runtime::pins::LEAN_SHA256 {
        return Err("The toolchain's lean is not the product pin".to_owned());
    }
    let helpers = resolved(&arguments.helpers)?;
    let pins = Pins::parse(&json(&repository.join(PINS))?)?;
    let kernel_pins_path = repository.join(KERNEL_PINS);
    let kernel = KernelPins::parse(&json(&kernel_pins_path)?)?;
    let kernel_pins_sha256 = file_sha256(&kernel_pins_path)?;
    check_names(&pins, &kernel)?;
    let sources = read_sources(&repository, &pins)?;
    check_closure(&pins, &sources, &repository, &kernel)?;
    let kernel_build = check_kernel_build(
        &helpers,
        &project,
        &toolchain,
        &kernel_pins_sha256,
        &kernel,
        &pins,
    )?;
    set(
        report,
        "kernel_helpers_manifest_sha256",
        kernel_build.manifest_sha256.as_str(),
    );
    let source_dir = out.join("source");
    let objects_dir = out.join("objects");
    let shared_dir = out.join("shared");
    for (name, data) in &sources {
        fs::write(source_dir.join(format!("{name}.lean")), data)
            .map_err(|error| error.to_string())?;
    }
    for (name, (object, digest)) in &kernel_build.objects {
        let target = shared_dir.join(format!("{}.olean", relative(name)));
        if let Some(parent) = target.parent() {
            fs::create_dir_all(parent).map_err(|error| error.to_string())?;
        }
        fs::copy(object, &target).map_err(|error| format!("{}: {error}", target.display()))?;
        if file_sha256(&target)? != *digest {
            return Err(format!("Shared helper object changed while copied: {name}"));
        }
    }
    let objects_dir = resolved(&objects_dir)?;
    let shared_dir = resolved(&shared_dir)?;
    let mut search = vec![objects_dir.clone(), shared_dir.clone()];
    search.extend(
        kernel_build
            .lean_path
            .iter()
            .filter(|directory| !directory.starts_with(&toolchain) && directory.is_dir())
            .cloned(),
    );
    check_layout(&search, &toolchain)?;
    let mut indexed = vec![toolchain.join("lib/lean")];
    indexed.extend(search.iter().cloned());
    let before = unique_modules(&indexed)?;
    if let Some(name) = pins.order.iter().find(|name| before.contains_key(*name)) {
        return Err(format!(
            "EPR-only helper is already on the search path: {name}"
        ));
    }
    set(report, "search", paths(&search));
    let lean_path: Vec<PathBuf> = [objects_dir.clone(), shared_dir.clone()]
        .into_iter()
        .chain(kernel_build.lean_path.iter().cloned())
        .collect();
    let lean_path_text = lean_path
        .iter()
        .map(|item| item.to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(":");
    let mut compile = Environment::new();
    compile.set("HOME", out.join("home").to_string_lossy().as_ref());
    compile.set(
        "PATH",
        format!("{}:/usr/bin:/bin", toolchain.join("bin").display()),
    );
    compile.set("LEAN_PATH", lean_path_text.as_str());
    compile.set("LEAN_NUM_THREADS", "1");
    compile.set("LANG", "C.UTF-8");
    compile.set("LC_ALL", "C.UTF-8");
    set(
        report,
        "compile_environment",
        Value::Object(
            compile
                .iter()
                .map(|(key, value)| (key.to_owned(), Value::from(value)))
                .collect(),
        ),
    );
    let lean = toolchain.join("bin/lean");
    let mut total = 0u64;
    for name in &pins.order {
        let mut supervisor = Supervisor::new(
            Limits {
                wall_seconds: COMPILE_SECONDS,
                memory_mib: COMPILE_MIB,
                log_bytes: 8 << 20,
                artifact_bytes: 1 << 30,
                ..Limits::default()
            },
            None,
        )
        .map_err(|failure| failure.reason)?;
        supervisor.set_cancel_token(worker.cancel_token());
        let command: Vec<OsString> = vec![
            lean.clone().into(),
            "-j1".into(),
            format!("-M{COMPILE_MIB}").into(),
            "--root".into(),
            source_dir.clone().into(),
            "-o".into(),
            objects_dir.join(format!("{name}.olean")).into(),
            source_dir.join(format!("{name}.lean")).into(),
        ];
        let directory = out.join("stages").join(name);
        let stage = Stage {
            name,
            command: &command,
            directory: &directory,
            run_root: out,
            environment: Some(&compile),
            stdin: None,
            stdout_limit: None,
            cwd: None,
        };
        let result = supervisor.run(&stage);
        let stage_record = supervisor.records.last().cloned().unwrap_or_default();
        let mut record = Object::new();
        record.set("exit_code", stage_record.exit_code);
        record.set("classification", stage_record.classification.as_str());
        record.set(
            "seconds",
            float((stage_record.elapsed_seconds * 100.0).round() / 100.0),
        );
        record.set("peak_kib", stage_record.peak_adapter_tree_rss_kib);
        let failed = |record: &mut Object, output: String| {
            record.set("output", output);
            if let Ok(mut report) = report.lock()
                && let Some(Value::Object(modules)) = report.get_mut("modules")
            {
                modules.set(name.as_str(), Value::Object(record.clone()));
            }
            format!("Helper compile failed or printed diagnostics: {name}")
        };
        let output = match result {
            Ok(output) => output,
            Err(fault) => return Err(failed(&mut record, fault.reason())),
        };
        let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
        let leftover = fang_axiom_audit::strip_reports(&stdout);
        if stage_record.classification != "completed"
            || stage_record.exit_code != Some(0)
            || !output.stderr.is_empty()
            || !fang_axiom_audit::python_strip(&leftover).is_empty()
        {
            let combined = format!("{stdout}{}", String::from_utf8_lossy(&output.stderr));
            let tail: String = combined
                .chars()
                .rev()
                .take(2000)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
                .collect();
            return Err(failed(&mut record, tail));
        }
        let mut audits = Object::new();
        for item in fang_axiom_audit::reports(&stdout) {
            let mut used: Vec<String> = item
                .axioms
                .as_deref()
                .map(|axioms| {
                    axioms
                        .split(',')
                        .map(fang_axiom_audit::python_strip)
                        .filter(|axiom| !axiom.is_empty())
                        .map(str::to_owned)
                        .collect()
                })
                .unwrap_or_default();
            used.sort();
            if !used
                .iter()
                .all(|axiom| fang_axiom_audit::ALLOWED_AXIOMS.contains(&axiom.as_str()))
            {
                return Err(format!("Unapproved axiom in {}", item.name));
            }
            audits.set(
                item.name.as_str(),
                Value::Array(used.into_iter().map(Value::from).collect()),
            );
        }
        if Some(&audits) != pins.audits.get(name) {
            return Err(format!("Axiom report differs from its pin: {name}"));
        }
        record.set("audits", audits.len() as u64);
        total += audits.len() as u64;
        if let Ok(mut report) = report.lock()
            && let Some(Value::Object(modules)) = report.get_mut("modules")
        {
            modules.set(name.as_str(), Value::Object(record));
        }
        save(out, report);
    }
    let after = unique_modules(&indexed)?;
    let built: Vec<&String> = after
        .iter()
        .filter(|(_, directory)| **directory == objects_dir)
        .map(|(name, _)| name)
        .collect();
    if built.into_iter().ne(pins.sources.keys()) {
        return Err("The objects directory holds other modules than the pinned ones".to_owned());
    }
    let search_text = search
        .iter()
        .map(|item| item.to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(":");
    fs::write(out.join("search.txt"), &search_text).map_err(|error| error.to_string())?;
    let mut files = Vec::new();
    for directory in [&source_dir, &objects_dir, &shared_dir] {
        files_below(out, directory, &mut files)?;
    }
    let mut digests = Object::new();
    for (relative, path) in files {
        digests.set(relative.as_str(), file_sha256(&path)?);
    }
    if let Ok(mut report) = report.lock() {
        report.set("files_sha256", Value::Object(digests));
        report.set(
            "search_sha256",
            fang_hash::sha256_hex(search_text.as_bytes()),
        );
        report.set("status", "built-and-audited");
        report.set("audits", total);
        report.set("modules_built", pins.order.len() as u64);
        report.set("shared_modules", pins.shared.len() as u64);
        report.set("finished_utc", crate::common::utc_now());
    }
    Ok(())
}

/// `fang-epr-kernel-helpers` in the guarded worker; the exit status.
pub fn main(raw: &[String], worker: &Worker) -> i32 {
    let arguments = match arguments(raw) {
        Ok(arguments) => arguments,
        Err(message) => {
            eprintln!("{message}");
            return 2;
        }
    };
    let out = match resolved(&arguments.out) {
        Ok(out) => out,
        Err(message) => {
            eprintln!("{message}");
            return 2;
        }
    };
    if let Err(error) = fs::create_dir(&out) {
        eprintln!("{}: {error}", out.display());
        return 2;
    }
    for directory in ["source", "objects", "shared", "stages", "home"] {
        if let Err(error) = fs::create_dir(out.join(directory)) {
            eprintln!("{error}");
            return 2;
        }
    }
    let digest = |path: &Path| file_sha256(path).unwrap_or_default();
    let repository = resolved(&arguments.repository).unwrap_or_default();
    let mut report = Object::new();
    report.set("schema", SCHEMA);
    report.set(
        "inherited_descriptors",
        Value::Array(
            fang_supervisor::inherited_descriptors()
                .iter()
                .map(|item| item.to_json())
                .collect(),
        ),
    );
    report.set("status", "running");
    report.set("started_utc", crate::common::utc_now());
    report.set(
        "runner_sha256",
        std::env::current_exe()
            .map(|path| digest(&path))
            .unwrap_or_default(),
    );
    report.set("repository", repository.to_string_lossy().as_ref());
    report.set("pins_sha256", digest(&repository.join(PINS)));
    report.set("kernel_pins_sha256", digest(&repository.join(KERNEL_PINS)));
    for (key, path) in [
        ("project", &arguments.project),
        ("kernel_helpers", &arguments.helpers),
        ("toolchain", &arguments.toolchain),
    ] {
        report.set(
            key,
            resolved(path)
                .unwrap_or_default()
                .to_string_lossy()
                .as_ref(),
        );
    }
    let toolchain = resolved(&arguments.toolchain).unwrap_or_default();
    let mut binaries = Object::new();
    for binary in ["lean", "lake"] {
        binaries.set(binary, digest(&toolchain.join("bin").join(binary)));
    }
    report.set("toolchain_sha256", Value::Object(binaries));
    report.set(
        "scope",
        "The EPR kernel route's own helper modules compiled against a built lean-v8 project and the shared objects of its kernel helper build; audits rerun and compared.",
    );
    report.set("modules", Value::Object(Object::new()));
    let report = Arc::new(Mutex::new(report));
    let hook_report = Arc::clone(&report);
    let hook_out = out.clone();
    worker.on_parent_death(move || {
        if let Ok(mut report) = hook_report.lock() {
            report.set("status", "failed");
            report.set("error", "External cancellation");
            report.set("failure_type", "Forced");
            report.set("finished_utc", crate::common::utc_now());
        }
        save(&hook_out, &hook_report);
    });
    let result = build(&arguments, &out, &report, worker);
    let finished = worker.finalize(|| {
        if let Err(message) = &result
            && let Ok(mut report) = report.lock()
        {
            report.set("status", "failed");
            report.set("error", message.as_str());
            report.set("failure_type", "ValueError");
            report.set("finished_utc", crate::common::utc_now());
        }
        save(&out, &report);
    });
    if finished.is_none() {
        return 9;
    }
    let report = report
        .lock()
        .map(|report| report.clone())
        .unwrap_or_default();
    let mut printed = Object::new();
    for key in ["status", "modules_built", "audits", "error"] {
        printed.set(key, report.get(key).cloned().unwrap_or(Value::Null));
    }
    println!(
        "{}",
        fang_json::dumps(&Value::Object(printed), &fang_json::DumpOptions::default())
            .unwrap_or_default()
    );
    i32::from(report.get("status").and_then(Value::as_str) != Some("built-and-audited"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static COUNTER: AtomicUsize = AtomicUsize::new(0);

    fn scratch(label: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!(
            "fang-epr-helpers-{label}-{}-{}",
            std::process::id(),
            COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        path
    }

    fn sha(text: &str) -> String {
        fang_hash::sha256_hex(text.as_bytes())
    }

    /// Two EPR-only helpers (B imports A and the shared S) and one shared helper S, which imports
    /// the lean-v8 module Base; the generated module may import B and S.
    struct Fixture {
        root: PathBuf,
        pins: Value,
        kernel: Value,
    }

    const SOURCE_A: &str = "/- A. -/\nimport Base\n\ndef a := 1\n";
    const SOURCE_B: &str =
        "-- B\nimport A\nimport S\n\ntheorem b : True := trivial\n#print axioms b\n";
    const SOURCE_S: &str = "/- S.\n   Shared. -/\nimport Base\n";
    const SOURCE_T: &str = "import S\n";

    fn fixture() -> Fixture {
        let root = scratch("fixture");
        fs::create_dir_all(root.join("tools/epr_kernel/lean")).unwrap();
        fs::create_dir_all(root.join(KERNEL_SOURCES)).unwrap();
        fs::write(root.join("tools/epr_kernel/lean/A.lean"), SOURCE_A).unwrap();
        fs::write(root.join("tools/epr_kernel/lean/B.lean"), SOURCE_B).unwrap();
        fs::write(root.join(KERNEL_SOURCES).join("S.lean"), SOURCE_S).unwrap();
        fs::write(root.join(KERNEL_SOURCES).join("T.lean"), SOURCE_T).unwrap();
        let pins = fang_json::parse(
            format!(
                r#"{{"schema": "{PINS_SCHEMA}", "sources_directory": "tools/epr_kernel/lean",
                "module_order": ["A", "B"],
                "sources_sha256": {{"A": "{}", "B": "{}"}},
                "axiom_audits": {{"A": {{}}, "B": {{"b": []}}}},
                "shared_kernel_helpers": {{"S": "{}"}},
                "generated_imports": ["B", "S"]}}"#,
                sha(SOURCE_A),
                sha(SOURCE_B),
                sha(SOURCE_S)
            )
            .as_bytes(),
            &ParseLimits::default(),
        )
        .unwrap();
        let kernel = fang_json::parse(
            format!(
                r#"{{"module_order": ["S", "T"],
                "sources_sha256": {{"S": "{}", "T": "{}", "P": "{}"}},
                "provided_by_lean_v8": ["P"]}}"#,
                sha(SOURCE_S),
                sha(SOURCE_T),
                sha("P")
            )
            .as_bytes(),
            &ParseLimits::default(),
        )
        .unwrap();
        Fixture { root, pins, kernel }
    }

    fn edited(value: &Value, key: &str, replacement: Value) -> Value {
        let mut object = value.as_object().unwrap().clone();
        object.set(key, replacement);
        Value::Object(object)
    }

    fn parse(text: &str) -> Value {
        fang_json::parse(text.as_bytes(), &ParseLimits::default()).unwrap()
    }

    #[test]
    fn the_fixture_passes_every_static_check() {
        let fixture = fixture();
        let pins = Pins::parse(&fixture.pins).unwrap();
        let kernel = KernelPins::parse(&fixture.kernel).unwrap();
        check_names(&pins, &kernel).unwrap();
        let sources = read_sources(&fixture.root, &pins).unwrap();
        check_closure(&pins, &sources, &fixture.root, &kernel).unwrap();
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    #[test]
    fn imports_are_read_after_header_comments() {
        assert_eq!(imports(SOURCE_B).unwrap(), ["A", "S"]);
        assert_eq!(imports(SOURCE_S).unwrap(), ["Base"]);
        assert!(imports("/- open").is_err());
        assert!(imports("import A B\n").is_err());
        assert!(imports("import ../A\n").is_err());
    }

    #[test]
    fn nested_comments_and_other_header_forms_hide_no_import() {
        // The reviewer's C12: an import after a nested comment.
        assert_eq!(
            imports("/- /- -/ -/\nimport Hidden\n/- a -/\nimport A\n").unwrap(),
            ["Hidden", "A"]
        );
        assert_eq!(
            imports("/- outer /- inner -/ still outer -/ import B\n").unwrap(),
            ["B"]
        );
        assert!(imports("/- /- -/\nimport A\n").is_err());
        for refused in [
            "module\nimport A\n",
            "prelude\nimport A\n",
            "public import A\n",
            "import A\npublic import B\n",
            "import A\ndef x := 1\nimport Late\n",
            "import A\n  meta import B\n",
            "import\tA\n",
        ] {
            assert!(imports(refused).is_err(), "{refused:?}");
        }
    }

    /// `generated_imports` are the helpers among the wrapper's allowed imports and the verifier's.
    #[test]
    fn the_generated_imports_match_the_wrapper_and_the_verifier() {
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let pins = Pins::parse(&json(&repository.join(PINS)).unwrap()).unwrap();
        let helpers = |names: Vec<String>| -> BTreeSet<String> {
            names
                .into_iter()
                .filter(|name| name != "ModelEntries")
                .collect()
        };
        let forms =
            fs::read_to_string(repository.join("crates/fang-epr-runtime/src/forms.rs")).unwrap();
        let start = forms.find("pub const IMPORTS").unwrap();
        let end = start + forms[start..].find("];").unwrap();
        let wrapper: Vec<String> = forms[start..end]
            .split('"')
            .skip(1)
            .step_by(2)
            .map(str::to_owned)
            .collect();
        let verifier_text =
            fs::read_to_string(repository.join("tools/epr_kernel/EprKernelVerify.lean")).unwrap();
        let start = verifier_text.find("def allowedImports").unwrap();
        let end = start + verifier_text[start..].find(']').unwrap();
        let verifier: Vec<String> = verifier_text[start..end]
            .split('`')
            .skip(1)
            .map(|item| {
                item.trim_end_matches([',', ' ', '\n', ']'])
                    .trim()
                    .to_owned()
            })
            .collect();
        let pinned: BTreeSet<String> = pins.roots.iter().cloned().collect();
        assert_eq!(wrapper.len(), 8);
        assert_eq!(helpers(wrapper), pinned);
        assert_eq!(
            helpers(verifier)
                .into_iter()
                .filter(|name| name != "Init")
                .collect::<BTreeSet<_>>(),
            pinned
        );
    }

    #[test]
    fn an_epr_only_helper_named_like_a_kernel_helper_is_refused() {
        let fixture = fixture();
        let kernel = KernelPins::parse(&fixture.kernel).unwrap();
        for duplicate in ["S", "T", "P"] {
            let pins_text = fang_json::dumps(&fixture.pins, &Default::default())
                .unwrap()
                .replace("\"A\"", &format!("\"{duplicate}\""));
            let pins = Pins::parse(&parse(&pins_text));
            let message = match pins {
                Ok(pins) => check_names(&pins, &kernel).unwrap_err(),
                Err(message) => message,
            };
            assert!(
                message.contains("duplicates a kernel helper")
                    || message.contains("both EPR-only and shared"),
                "{duplicate}: {message}"
            );
        }
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    #[test]
    fn a_shared_helper_must_carry_the_kernel_pin() {
        let fixture = fixture();
        let kernel = KernelPins::parse(&fixture.kernel).unwrap();
        let altered = edited(
            &fixture.pins,
            "shared_kernel_helpers",
            parse(&format!(r#"{{"S": "{}"}}"#, sha("other"))),
        );
        let message = check_names(&Pins::parse(&altered).unwrap(), &kernel).unwrap_err();
        assert!(
            message.contains("differs from the kernel helper pins"),
            "{message}"
        );
        let provided = edited(
            &fixture.pins,
            "shared_kernel_helpers",
            parse(&format!(r#"{{"P": "{}"}}"#, sha("P"))),
        );
        let provided = edited(&provided, "generated_imports", parse(r#"["B"]"#));
        let message = check_names(&Pins::parse(&provided).unwrap(), &kernel).unwrap_err();
        assert!(message.contains("provided by lean-v8"), "{message}");
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    #[test]
    fn an_altered_or_extra_source_is_refused() {
        let fixture = fixture();
        let pins = Pins::parse(&fixture.pins).unwrap();
        let directory = fixture.root.join("tools/epr_kernel/lean");
        fs::write(directory.join("A.lean"), format!("{SOURCE_A}-- changed\n")).unwrap();
        let message = read_sources(&fixture.root, &pins).unwrap_err();
        assert!(message.contains("differs from its pin: A"), "{message}");
        fs::write(directory.join("A.lean"), SOURCE_A).unwrap();
        fs::write(directory.join("S.lean"), SOURCE_S).unwrap();
        let message = read_sources(&fixture.root, &pins).unwrap_err();
        assert!(
            message.contains("Unpinned entry") && message.contains("S.lean"),
            "{message}"
        );
        fs::remove_file(directory.join("S.lean")).unwrap();
        fs::create_dir(directory.join("A.lean.d")).unwrap();
        assert!(read_sources(&fixture.root, &pins).is_err());
        fs::remove_dir(directory.join("A.lean.d")).unwrap();
        fs::remove_file(directory.join("B.lean")).unwrap();
        assert!(read_sources(&fixture.root, &pins).is_err());
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    #[test]
    fn the_closure_must_match_the_shared_list_and_order() {
        let fixture = fixture();
        let kernel = KernelPins::parse(&fixture.kernel).unwrap();
        // A kernel helper that is not shared, imported by an EPR-only helper.
        let importing = "import A\nimport S\nimport T\n";
        let mut pins = Pins::parse(&fixture.pins).unwrap();
        pins.sources.insert("B".into(), sha(importing));
        let mut sources = BTreeMap::new();
        sources.insert("A".to_owned(), SOURCE_A.as_bytes().to_vec());
        sources.insert("B".to_owned(), importing.as_bytes().to_vec());
        let message = check_closure(&pins, &sources, &fixture.root, &kernel).unwrap_err();
        assert!(message.contains("not shared: T"), "{message}");
        // A pinned shared helper the generated imports never reach.
        let mut pins = Pins::parse(&fixture.pins).unwrap();
        pins.shared.insert("T".into(), sha(SOURCE_T));
        let sources = read_sources(&fixture.root, &pins).unwrap();
        let message = check_closure(&pins, &sources, &fixture.root, &kernel).unwrap_err();
        assert!(
            message.contains("import closure") && message.contains('T'),
            "{message}"
        );
        // B before its import A.
        let mut pins = Pins::parse(&fixture.pins).unwrap();
        pins.order.reverse();
        let message = check_closure(&pins, &sources, &fixture.root, &kernel).unwrap_err();
        assert!(message.contains("puts B before its import A"), "{message}");
        // An altered kernel helper source.
        fs::write(
            fixture.root.join(KERNEL_SOURCES).join("S.lean"),
            "import Other\n",
        )
        .unwrap();
        let pins = Pins::parse(&fixture.pins).unwrap();
        let message = check_closure(&pins, &sources, &fixture.root, &kernel).unwrap_err();
        assert!(
            message.contains("Kernel helper source differs"),
            "{message}"
        );
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    #[test]
    fn pins_with_inconsistent_tables_are_refused() {
        let fixture = fixture();
        for (key, replacement) in [
            ("schema", r#""other""#),
            ("module_order", r#"["A", "B", "A"]"#),
            ("module_order", r#"["A"]"#),
            ("sources_directory", r#""../lean""#),
            ("generated_imports", r#"["Elsewhere"]"#),
            ("axiom_audits", r#"{"A": {}}"#),
        ] {
            let altered = edited(&fixture.pins, key, parse(replacement));
            assert!(Pins::parse(&altered).is_err(), "{key}: {replacement}");
        }
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    fn kernel_manifest(project: &Path, toolchain: &Path, extra_path: &str) -> String {
        format!(
            r#"{{"schema": "{KERNEL_SCHEMA}", "status": "built-and-audited",
            "pins_sha256": "{}", "project": "{}", "toolchain": "{}",
            "provided_by_project": ["P"],
            "objects_sha256": {{"S.lean": "{}", "S.olean": "{}"}},
            "lean_environment": {{"LEAN_PATH": "{}/.lake/build/lib/lean:{extra_path}{}/lib/lean"}}}}"#,
            sha("kernel pins"),
            project.display(),
            toolchain.display(),
            sha(SOURCE_S),
            fang_hash::sha256_hex(b"object"),
            project.display(),
            toolchain.display()
        )
    }

    fn kernel_build_fixture(root: &Path, object: &[u8]) -> (PathBuf, PathBuf, PathBuf) {
        let project = root.join("project");
        let toolchain = root.join("toolchain");
        let helpers = root.join("helpers");
        for directory in [
            project.join(".lake/build/lib/lean"),
            toolchain.join("lib/lean"),
            helpers.join("source"),
        ] {
            fs::create_dir_all(directory).unwrap();
        }
        fs::write(helpers.join("source/S.olean"), object).unwrap();
        fs::write(helpers.join("source/S.lean"), SOURCE_S).unwrap();
        let project = crate::common::resolve(&project).unwrap();
        let toolchain = crate::common::resolve(&toolchain).unwrap();
        fs::write(
            helpers.join("manifest.json"),
            kernel_manifest(&project, &toolchain, ""),
        )
        .unwrap();
        (project, toolchain, helpers)
    }

    #[test]
    fn the_kernel_build_must_match_pins_project_and_objects() {
        let fixture = fixture();
        let pins = Pins::parse(&fixture.pins).unwrap();
        let kernel = KernelPins::parse(&fixture.kernel).unwrap();
        let (project, toolchain, helpers) = kernel_build_fixture(&fixture.root, b"object");
        let checked = check_kernel_build(
            &helpers,
            &project,
            &toolchain,
            &sha("kernel pins"),
            &kernel,
            &pins,
        )
        .unwrap();
        assert_eq!(checked.objects.len(), 1);
        assert_eq!(checked.lean_path.len(), 2);
        let message = check_kernel_build(
            &helpers,
            &project,
            &toolchain,
            &sha("other pins"),
            &kernel,
            &pins,
        )
        .unwrap_err();
        assert!(message.contains("other helper pins"), "{message}");
        let message = check_kernel_build(
            &helpers,
            &toolchain,
            &toolchain,
            &sha("kernel pins"),
            &kernel,
            &pins,
        )
        .unwrap_err();
        assert!(message.contains("another lean-v8 project"), "{message}");
        // An object altered after the kernel helper build.
        fs::write(helpers.join("source/S.olean"), b"objecT").unwrap();
        let message = check_kernel_build(
            &helpers,
            &project,
            &toolchain,
            &sha("kernel pins"),
            &kernel,
            &pins,
        )
        .unwrap_err();
        assert!(
            message.contains("differs from its build manifest: S"),
            "{message}"
        );
        // A search path entry outside the project and toolchain.
        fs::write(helpers.join("source/S.olean"), b"object").unwrap();
        fs::write(
            helpers.join("manifest.json"),
            kernel_manifest(&project, &toolchain, "/elsewhere:"),
        )
        .unwrap();
        let message = check_kernel_build(
            &helpers,
            &project,
            &toolchain,
            &sha("kernel pins"),
            &kernel,
            &pins,
        )
        .unwrap_err();
        assert!(
            message.contains("outside the project and toolchain"),
            "{message}"
        );
        fs::remove_dir_all(&fixture.root).unwrap();
    }

    #[test]
    fn a_module_name_on_two_search_directories_is_refused() {
        let root = scratch("unique");
        let first = root.join("first");
        let second = root.join("second");
        fs::create_dir_all(first.join("Nested")).unwrap();
        fs::create_dir_all(&second).unwrap();
        fs::write(first.join("A.olean"), b"a").unwrap();
        fs::write(first.join("Nested/B.olean"), b"b").unwrap();
        fs::write(first.join("A.ilean"), b"a").unwrap();
        fs::write(second.join("C.olean"), b"c").unwrap();
        let found = unique_modules(&[first.clone(), second.clone()]).unwrap();
        assert_eq!(
            found.keys().map(String::as_str).collect::<Vec<_>>(),
            ["A", "C", "Nested.B"]
        );
        fs::create_dir_all(second.join("Nested")).unwrap();
        fs::write(second.join("Nested/B.olean"), b"b").unwrap();
        let message = unique_modules(&[first.clone(), second.clone()]).unwrap_err();
        assert!(
            message.contains("Nested.B is on the search path twice"),
            "{message}"
        );
        // The reviewer's C26: a module behind a linked directory.
        let third = root.join("third");
        fs::create_dir_all(third.join("Real")).unwrap();
        fs::write(third.join("Real/D.olean"), b"d").unwrap();
        std::os::unix::fs::symlink(third.join("Real"), third.join("Linked")).unwrap();
        let message = unique_modules(std::slice::from_ref(&third)).unwrap_err();
        assert!(
            message.contains("Symbolic link on the search path"),
            "{message}"
        );
        let first = crate::common::resolve(&first).unwrap();
        let second = crate::common::resolve(&second).unwrap();
        assert!(check_layout(&[first.clone(), second.clone()], &root.join("toolchain")).is_ok());
        assert!(
            check_layout(
                &[first.clone(), first.join("Nested")],
                &root.join("toolchain")
            )
            .is_err()
        );
        assert!(check_layout(std::slice::from_ref(&first), &first).is_err());
        fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn the_repository_pins_are_consistent() {
        let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let pins = Pins::parse(&json(&repository.join(PINS)).unwrap()).unwrap();
        let kernel = KernelPins::parse(&json(&repository.join(KERNEL_PINS)).unwrap()).unwrap();
        check_names(&pins, &kernel).unwrap();
        let sources = read_sources(&repository, &pins).unwrap();
        check_closure(&pins, &sources, &repository, &kernel).unwrap();
        assert_eq!((pins.order.len(), pins.shared.len()), (9, 23));
    }
}
