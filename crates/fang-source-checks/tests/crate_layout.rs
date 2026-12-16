// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The crate names the dependency check expects under crates/: a crate the Rust map records
//! outside crates/ is not expected there, and a missing or extra directory under crates/ is
//! still refused.
use std::path::{Path, PathBuf};

use fang_source_checks::Error;
use fang_source_checks::{fof, v8};

fn ok() -> Result<(), fang_supervisor::Failure> {
    Ok(())
}

/// A fresh directory, removed when the test ends.
struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Scratch {
        let directory =
            std::env::temp_dir().join(format!("fang-crate-layout-{}-{name}", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        Scratch(directory)
    }
}

impl std::ops::Deref for Scratch {
    type Target = Path;
    fn deref(&self) -> &Path {
        &self.0
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// A tree with a workspace manifest and a Rust map whose crates table lists `alpha` under
/// crates/ and `learning` under tools/.
fn tree(name: &str) -> Scratch {
    let root = Scratch::new(name);
    std::fs::write(root.join("Cargo.toml"), "[workspace]\nmembers = []\n").unwrap();
    std::fs::create_dir_all(root.join("tools/v8_szs")).unwrap();
    // A directory where the FOF source policy file belongs, so a tree whose crate directories
    // match stops right after the leaf graph, with a known message.
    std::fs::create_dir_all(root.join("tools/fof_szs/sources.json")).unwrap();
    std::fs::write(
        root.join(v8::RUST_MAP),
        format!(
            "{{\"schema\": \"{}\", \"crates\": {{\"crates/alpha\": {{}}, \"tools/learning\": {{}}}}}}\n",
            v8::RUST_SCHEMA
        ),
    )
    .unwrap();
    for directory in [
        "fang-predicate-index",
        "ground-fof-core",
        "ground-fof-frontend",
        "ground-fof-search",
        "ground-fof-versioned",
        "alpha",
    ] {
        std::fs::create_dir_all(root.join("crates").join(directory)).unwrap();
    }
    root
}

fn leaf_graph_error(root: &Path) -> String {
    match fof::leaf_files(root, &mut ok) {
        Ok(_) => "accepted".to_owned(),
        Err(Error::Value(text)) => text,
        Err(other) => panic!("expected a ValueError, got {other:?}"),
    }
}

#[test]
fn crates_recorded_outside_crates_are_not_expected_there() {
    let root = tree("names");
    let names = v8::crate_names(&root, &mut ok).unwrap();
    assert_eq!(names.into_iter().collect::<Vec<_>>(), ["alpha"]);
}

#[test]
fn missing_or_extra_crate_directories_are_still_refused() {
    let root = tree("graph");
    // The directories match: the leaf graph passes and the check stops at the next step.
    assert_eq!(leaf_graph_error(&root), "FOF source policy must be regular");
    std::fs::create_dir(root.join("crates/extra")).unwrap();
    assert_eq!(
        leaf_graph_error(&root),
        "Incomplete or unknown FOF leaf graph"
    );
    std::fs::remove_dir(root.join("crates/extra")).unwrap();
    std::fs::remove_dir(root.join("crates/alpha")).unwrap();
    assert_eq!(
        leaf_graph_error(&root),
        "Incomplete or unknown FOF leaf graph"
    );
    // A directory named after the crate recorded under tools/ is extra under crates/.
    std::fs::create_dir(root.join("crates/alpha")).unwrap();
    std::fs::create_dir(root.join("crates/learning")).unwrap();
    assert_eq!(
        leaf_graph_error(&root),
        "Incomplete or unknown FOF leaf graph"
    );
}

#[test]
fn the_repository_passes_the_installer_dependency_check() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|path| path.join(v8::RUST_MAP).is_file())
        .expect("repository root")
        .to_path_buf();
    let files = fang_source_checks::deps::dependency_files(&root, &mut ok).unwrap();
    assert!(!files.is_empty());
}
