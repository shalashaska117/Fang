// Author-operated provisioning. This is not a setuid helper or a service for untrusted clients.
// Root copies pinned input bytes into fresh inodes beneath a protected parent, checks the copy,
// and atomically publishes the complete directory. Writable descriptors held on the author's
// staging files continue to refer to their old inodes and cannot affect this copy.
use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{Read as _, Write as _};
use std::os::unix::fs::{
    DirBuilderExt as _, MetadataExt as _, OpenOptionsExt as _, PermissionsExt as _,
};
use std::path::{Component, Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

type Fallible<T> = Result<T, String>;
const O_NOFOLLOW: i32 = 0o400000;
const O_NONBLOCK: i32 = 0o4000;

pub enum Entry {
    Directory,
    File {
        source: PathBuf,
        sha256: String,
        executable: bool,
    },
    Bytes(Vec<u8>),
    Link(String),
}

pub struct Plan {
    pub destination: PathBuf,
    pub entries: BTreeMap<PathBuf, Entry>,
    pub max_bytes: u64,
}

pub fn root_parent(path: &Path) -> Fallible<()> {
    let status = fs::read_to_string("/proc/self/status").map_err(|e| e.to_string())?;
    let uid = status
        .lines()
        .find_map(|l| l.strip_prefix("Uid:"))
        .and_then(|s| s.split_whitespace().nth(1));
    if uid != Some("0") {
        return Err("provisioning requires an authorized root invocation".into());
    }
    if !path.is_absolute()
        || path
            .components()
            .any(|c| !matches!(c, Component::RootDir | Component::Normal(_)))
    {
        return Err("destination parent is not absolute and canonical".into());
    }
    let mut current = PathBuf::new();
    for part in path.components() {
        current.push(part);
        let info = fs::symlink_metadata(&current).map_err(|e| e.to_string())?;
        if !info.is_dir() || info.uid() != 0 || info.mode() & 0o022 != 0 {
            return Err(format!(
                "unprotected destination ancestor: {}",
                current.display()
            ));
        }
    }
    Ok(())
}

/// Entries that copy a recorded tree (relative path to SHA-256, `link:TARGET` or `directory`)
/// from `source` to `prefix`; the bytes its files hold now, for the copy budget. A link is
/// refused unless `links` admits it.
pub fn tree_entries(
    entries: &mut BTreeMap<PathBuf, Entry>,
    prefix: &str,
    source: &Path,
    tree: &BTreeMap<String, String>,
    links: bool,
) -> Fallible<u64> {
    if entries
        .insert(PathBuf::from(prefix), Entry::Directory)
        .is_some()
    {
        return Err("duplicate installed entry".into());
    }
    let mut bytes = 0u64;
    for (relative, pin) in tree {
        if !plain_relative(Path::new(relative)) {
            return Err("non-canonical tree entry".into());
        }
        let entry = if pin == "directory" {
            Entry::Directory
        } else if let Some(target) = pin.strip_prefix("link:") {
            if !links {
                return Err("link in a tree that admits none".into());
            }
            Entry::Link(target.into())
        } else {
            let size = fs::symlink_metadata(source.join(relative))
                .map_err(|e| format!("{relative}: {e}"))?
                .len();
            bytes = bytes.checked_add(size).ok_or("tree size overflow")?;
            Entry::File {
                source: source.join(relative),
                sha256: pin.clone(),
                executable: false,
            }
        };
        if entries
            .insert(Path::new(prefix).join(relative), entry)
            .is_some()
        {
            return Err("duplicate installed entry".into());
        }
    }
    Ok(bytes)
}

/// A destination whose name marks an author or a test fixture (`*-author-*`, `*-test-*`).
pub fn fixture_destination(destination: &Path) -> bool {
    destination
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name.contains("-author-") || name.contains("-test-"))
}

/// A fixture destination takes only a review marked test-only, so that a fixture's synthetic
/// review always carries the marker the installer refuses.
pub fn fixture_review(destination: &Path, marked: bool) -> Fallible<()> {
    if fixture_destination(destination) && !marked {
        return Err("a fixture destination needs a review with the test_only field".into());
    }
    Ok(())
}

fn plain_relative(path: &Path) -> bool {
    !path.as_os_str().is_empty() && path.components().all(|c| matches!(c, Component::Normal(_)))
}

fn validate(plan: &Plan) -> Fallible<()> {
    let parent = plan
        .destination
        .parent()
        .ok_or("destination has no parent")?;
    root_parent(parent)?;
    if plan.destination.file_name().is_none_or(|n| n.is_empty())
        || fs::symlink_metadata(&plan.destination).is_ok()
    {
        return Err("destination exists or has no basename".into());
    }
    if plan.max_bytes == 0 {
        return Err("copy budget must be positive".into());
    }
    for (path, entry) in &plan.entries {
        if !plain_relative(path) {
            return Err("non-canonical relative entry".into());
        }
        for ancestor in path
            .ancestors()
            .skip(1)
            .filter(|p| !p.as_os_str().is_empty())
        {
            if !matches!(plan.entries.get(ancestor), Some(Entry::Directory)) {
                return Err("entry parent is not a declared directory".into());
            }
        }
        match entry {
            Entry::File { sha256, .. } if fang_hash::parse_hex32(sha256).is_none() => {
                return Err("invalid file pin".into());
            }
            Entry::Link(target) => {
                let p = Path::new(target);
                if p.components().count() != 1 || !plain_relative(p) {
                    return Err("only sibling link targets are permitted".into());
                }
                let destination = path.parent().unwrap_or(Path::new("")).join(p);
                if !plan.entries.contains_key(&destination) {
                    return Err("unpinned link target".into());
                }
                let mut visited = std::collections::BTreeSet::new();
                let mut at = path.clone();
                loop {
                    if !visited.insert(at.clone()) {
                        return Err("cyclic link".into());
                    }
                    match plan.entries.get(&at) {
                        Some(Entry::Link(next)) => {
                            at = at.parent().unwrap_or(Path::new("")).join(next)
                        }
                        Some(Entry::File { .. } | Entry::Bytes(_)) => break,
                        _ => return Err("link does not terminate in a pinned file".into()),
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

struct Pending {
    path: PathBuf,
    parent: PathBuf,
    published: bool,
}
impl Drop for Pending {
    fn drop(&mut self) {
        if !self.published
            && self.path.parent() == Some(self.parent.as_path())
            && self
                .path
                .file_name()
                .is_some_and(|s| s.to_string_lossy().starts_with(".fang-pending-"))
        {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

fn write_bytes(path: &Path, bytes: &[u8]) -> Fallible<()> {
    let mut file = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o400)
        .open(path)
        .map_err(|e| e.to_string())?;
    file.write_all(bytes)
        .and_then(|()| file.sync_all())
        .map_err(|e| e.to_string())?;
    fs::set_permissions(path, fs::Permissions::from_mode(0o444)).map_err(|e| e.to_string())
}

pub fn publish(plan: &Plan, verify: impl FnOnce(&Path) -> Fallible<()>) -> Fallible<u64> {
    validate(plan)?;
    let parent = plan.destination.parent().ok_or("no destination parent")?;
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let pending = parent.join(format!(".fang-pending-{}-{stamp}", std::process::id()));
    fs::DirBuilder::new()
        .mode(0o700)
        .create(&pending)
        .map_err(|e| e.to_string())?;
    let mut guard = Pending {
        path: pending.clone(),
        parent: parent.to_path_buf(),
        published: false,
    };
    fs::set_permissions(&pending, fs::Permissions::from_mode(0o700)).map_err(|e| e.to_string())?;
    for (relative, entry) in &plan.entries {
        if matches!(entry, Entry::Directory) {
            fs::create_dir(pending.join(relative)).map_err(|e| e.to_string())?;
            fs::set_permissions(pending.join(relative), fs::Permissions::from_mode(0o755))
                .map_err(|e| e.to_string())?;
        }
    }
    let mut copied = 0u64;
    for (relative, entry) in &plan.entries {
        let to = pending.join(relative);
        match entry {
            Entry::File {
                source,
                sha256,
                executable,
            } => {
                let mut input = OpenOptions::new()
                    .read(true)
                    .custom_flags(O_NOFOLLOW | O_NONBLOCK)
                    .open(source)
                    .map_err(|e| format!("{}: {e}", source.display()))?;
                let before = input.metadata().map_err(|e| e.to_string())?;
                if !before.is_file() {
                    return Err("copy source is not a regular file".into());
                }
                let mut output = OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .mode(0o400)
                    .open(&to)
                    .map_err(|e| e.to_string())?;
                let made = output.metadata().map_err(|e| e.to_string())?;
                if made.uid() != 0
                    || made.nlink() != 1
                    || (made.dev() == before.dev() && made.ino() == before.ino())
                {
                    return Err("copy did not create a fresh root-owned inode".into());
                }
                let mut hash = fang_hash::Hasher::new();
                let mut buf = vec![0u8; 1 << 20];
                loop {
                    let n = input.read(&mut buf).map_err(|e| e.to_string())?;
                    if n == 0 {
                        break;
                    }
                    copied = copied
                        .checked_add(n as u64)
                        .ok_or("copy byte counter overflow")?;
                    if copied > plan.max_bytes {
                        return Err("copy exceeds the provisioning byte budget".into());
                    }
                    hash.update(&buf[..n]);
                    output.write_all(&buf[..n]).map_err(|e| e.to_string())?;
                }
                if fang_hash::hex(&hash.finish()) != *sha256 {
                    return Err(format!("copy differs from its pin: {}", relative.display()));
                }
                output.sync_all().map_err(|e| e.to_string())?;
                drop(output);
                fs::set_permissions(
                    &to,
                    fs::Permissions::from_mode(if *executable { 0o555 } else { 0o444 }),
                )
                .map_err(|e| e.to_string())?;
            }
            Entry::Bytes(bytes) => {
                copied = copied
                    .checked_add(bytes.len() as u64)
                    .ok_or("copy byte counter overflow")?;
                if copied > plan.max_bytes {
                    return Err("copy exceeds the provisioning byte budget".into());
                }
                write_bytes(&to, bytes)?;
            }
            _ => {}
        }
    }
    for (relative, entry) in &plan.entries {
        if let Entry::Link(target) = entry {
            std::os::unix::fs::symlink(target, pending.join(relative))
                .map_err(|e| e.to_string())?;
        }
    }
    verify(&pending)?;
    File::open(&pending)
        .and_then(|f| f.sync_all())
        .map_err(|e| e.to_string())?;
    // The pending directory and every inode have always been root-owned and non-writable to
    // the runtime UID. Changing only its read/search bits cannot expose an old writable fd.
    fs::set_permissions(&pending, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    if fs::symlink_metadata(&plan.destination).is_ok() {
        return Err("destination appeared before activation".into());
    }
    fs::rename(&pending, &plan.destination).map_err(|e| e.to_string())?;
    guard.published = true;
    File::open(parent)
        .and_then(|f| f.sync_all())
        .map_err(|e| e.to_string())?;
    Ok(copied)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_recorded_tree_becomes_pinned_entries_below_its_prefix() {
        let source = std::env::temp_dir().join(format!("fang-epr-tree-{}", std::process::id()));
        fs::create_dir_all(source.join("A")).unwrap();
        fs::write(source.join("A/B.olean"), b"12345").unwrap();
        let mut tree = BTreeMap::new();
        tree.insert("A".to_owned(), "directory".to_owned());
        tree.insert("A/B.olean".to_owned(), "ab".repeat(32));
        let mut entries = BTreeMap::new();
        assert_eq!(
            tree_entries(&mut entries, "modules", &source, &tree, false),
            Ok(5)
        );
        assert!(matches!(
            entries.get(Path::new("modules")),
            Some(Entry::Directory)
        ));
        assert!(matches!(
            entries.get(Path::new("modules/A")),
            Some(Entry::Directory)
        ));
        assert!(matches!(
            entries.get(Path::new("modules/A/B.olean")),
            Some(Entry::File {
                executable: false,
                ..
            })
        ));
        // The same prefix twice, a link where none is admitted, an escaping entry.
        assert!(tree_entries(&mut entries, "modules", &source, &tree, false).is_err());
        let mut linked = tree.clone();
        linked.insert("C".to_owned(), "link:A".to_owned());
        assert!(tree_entries(&mut BTreeMap::new(), "modules", &source, &linked, false).is_err());
        let mut escaping = tree.clone();
        escaping.insert("../D".to_owned(), "ab".repeat(32));
        assert!(tree_entries(&mut BTreeMap::new(), "modules", &source, &escaping, false).is_err());
        fs::remove_dir_all(&source).unwrap();
    }

    #[test]
    fn a_fixture_destination_needs_a_marked_review() {
        for fixture in [
            "/opt/fang-epr-kernel-v11-author-1795971870502154438",
            "/opt/fang-epr-install-policy-v2-test-1795717253002785477",
        ] {
            assert!(fixture_destination(Path::new(fixture)));
            assert!(fixture_review(Path::new(fixture), false).is_err());
            assert!(fixture_review(Path::new(fixture), true).is_ok());
        }
        for product in [
            "/opt/fang-epr-kernel-v12-candidate-1",
            "/opt/fang-epr-kernel-author",
            "/opt/test-fang/fang-epr-kernel-1",
        ] {
            assert!(!fixture_destination(Path::new(product)));
            assert!(fixture_review(Path::new(product), false).is_ok());
        }
    }
}
