// Installation backing files must be protected on the host, not only mounted read-only in a
// stage. Root is trusted; the runtime user must have neither root IDs nor capabilities. Every
// ancestor and tree entry is checked. Only toolchain links recorded by the inventory are allowed.
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, Metadata};
use std::os::unix::fs::MetadataExt as _;
use std::path::{Component, Path, PathBuf};

type Fallible<T> = Result<T, String>;

pub fn runtime() -> Fallible<()> {
    let status = fs::read_to_string("/proc/self/status").map_err(|e| e.to_string())?;
    let ids: Vec<u32> = status
        .lines()
        .find_map(|l| l.strip_prefix("Uid:"))
        .ok_or("protected-install: missing process UIDs")?
        .split_whitespace()
        .map(str::parse)
        .collect::<Result<_, _>>()
        .map_err(|_| "protected-install: invalid process UIDs")?;
    if ids.len() != 4 || ids.contains(&0) {
        return Err("protected-install: root runtime is refused".into());
    }
    for name in ["CapEff:", "CapPrm:", "CapInh:", "CapAmb:"] {
        let value = status
            .lines()
            .find_map(|l| l.strip_prefix(name))
            .map(str::trim);
        if value != Some("0000000000000000") {
            return Err(capability_refusal(name, value.unwrap_or("missing")));
        }
    }
    Ok(())
}

/// The refusal for a non-empty capability set, with its cause and the remedy. A systemd user
/// service can inherit an inheritable set from the user manager; a login shell has none.
fn capability_refusal(name: &str, value: &str) -> String {
    let (set, remedy) = match name {
        "CapInh:" => (
            "inheritable",
            "run it without them, for example under setpriv --inh-caps=-all",
        ),
        "CapAmb:" => (
            "ambient",
            "run it without them, for example under setpriv --ambient-caps=-all",
        ),
        _ => ("effective or permitted", "run it as an unprivileged user"),
    };
    format!(
        "protected-install: the runtime has {set} capabilities ({name} {value}); the EPR kernel wrapper refuses any capability, so {remedy}"
    )
}

fn owned(path: &Path) -> Fallible<Metadata> {
    let info = fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    // Linux symlink mode is always 0777. Its owner, protected parent and pinned target matter.
    if info.uid() != 0 || (!info.file_type().is_symlink() && info.mode() & 0o022 != 0) {
        return Err(format!(
            "protected-install: {} needs root ownership and no group/other write access",
            path.display()
        ));
    }
    Ok(info)
}

fn ancestors(path: &Path) -> Fallible<()> {
    if !path.is_absolute()
        || path
            .components()
            .any(|c| !matches!(c, Component::RootDir | Component::Normal(_)))
    {
        return Err("protected-install: path is not absolute and canonical".into());
    }
    let mut prefix = PathBuf::new();
    let parent = path
        .parent()
        .ok_or("protected-install: root itself is not an artifact")?;
    for component in parent.components() {
        prefix.push(component.as_os_str());
        if !owned(&prefix)?.is_dir() {
            return Err(format!(
                "protected-install: {} is not a real directory",
                prefix.display()
            ));
        }
    }
    Ok(())
}

pub fn file(path: &Path) -> Fallible<()> {
    ancestors(path)?;
    if !owned(path)?.is_file() {
        return Err(format!(
            "protected-install: {} is not a regular file",
            path.display()
        ));
    }
    Ok(())
}

pub fn executable() -> Fallible<PathBuf> {
    let path = fs::read_link("/proc/self/exe").map_err(|e| e.to_string())?;
    file(&path)?;
    let actual = fs::metadata("/proc/self/exe").map_err(|e| e.to_string())?;
    let named = fs::metadata(&path).map_err(|e| e.to_string())?;
    if actual.dev() != named.dev() || actual.ino() != named.ino() {
        return Err("protected-install: executable path changed".into());
    }
    Ok(path)
}

fn relative(root: &Path, path: &Path) -> Fallible<String> {
    path.strip_prefix(root)
        .ok()
        .and_then(|p| p.to_str())
        .map(str::to_owned)
        .ok_or_else(|| "protected-install: non-UTF-8 or outside-tree path".into())
}

fn pinned_link(root: &Path, path: &Path, pins: &BTreeMap<String, String>) -> Fallible<()> {
    let directory = path.parent().ok_or("link without parent")?;
    let mut current = path.to_path_buf();
    let mut seen = BTreeSet::new();
    loop {
        if !seen.insert(current.clone()) {
            return Err("protected-install: cyclic toolchain link".into());
        }
        let info = owned(&current)?;
        let key = relative(root, &current)?;
        let pin = pins
            .get(&key)
            .ok_or_else(|| format!("protected-install: unpinned link target {key}"))?;
        if info.is_file() {
            if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
                return Err("protected-install: link target lacks a file pin".into());
            }
            return Ok(());
        }
        if !info.file_type().is_symlink() {
            return Err("protected-install: link target is not a regular file".into());
        }
        let target = fs::read_link(&current).map_err(|e| e.to_string())?;
        if target.components().count() != 1
            || !matches!(target.components().next(), Some(Component::Normal(_)))
        {
            return Err("protected-install: toolchain link is not a sibling name".into());
        }
        let text = target.to_str().ok_or("protected-install: non-UTF-8 link")?;
        if *pin != format!("link:{text}") {
            return Err("protected-install: toolchain link differs from its pin".into());
        }
        current = directory.join(target);
    }
}

pub fn tree(root: &Path, pins: &BTreeMap<String, String>, links: bool) -> Fallible<usize> {
    ancestors(root)?;
    if !owned(root)?.is_dir() {
        return Err("protected-install: tree root is not a real directory".into());
    }
    let mut pending = vec![root.to_path_buf()];
    let mut seen = BTreeSet::new();
    while let Some(directory) = pending.pop() {
        for entry in fs::read_dir(&directory).map_err(|e| e.to_string())? {
            let path = entry.map_err(|e| e.to_string())?.path();
            let info = owned(&path)?;
            let key = relative(root, &path)?;
            let pin = pins
                .get(&key)
                .ok_or_else(|| format!("protected-install: unpinned entry {key}"))?;
            seen.insert(key);
            if info.file_type().is_symlink() {
                if !links {
                    return Err("protected-install: module-tree symlink".into());
                }
                pinned_link(root, &path, pins)?;
            } else if info.is_dir() {
                if pin != "directory" {
                    return Err("protected-install: directory differs from its pin".into());
                }
                pending.push(path);
            } else if !info.is_file()
                || pin.len() != 64
                || !pin.bytes().all(|b| b.is_ascii_hexdigit())
            {
                return Err("protected-install: entry is not a pinned regular file".into());
            }
        }
    }
    if seen.len() != pins.len() {
        return Err("protected-install: missing pinned entries".into());
    }
    Ok(seen.len() + 1)
}

#[cfg(test)]
mod capability_tests {
    use super::capability_refusal;

    #[test]
    fn a_capability_refusal_names_the_set_and_the_remedy() {
        let message = capability_refusal("CapInh:", "0000000800000000");
        assert!(message.contains("inheritable capabilities (CapInh: 0000000800000000)"));
        assert!(message.contains("setpriv --inh-caps=-all"));
        assert!(capability_refusal("CapAmb:", "1").contains("setpriv --ambient-caps=-all"));
        assert!(capability_refusal("CapEff:", "1").contains("unprivileged user"));
    }
}
