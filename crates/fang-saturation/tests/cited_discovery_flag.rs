// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The cited producer's `--discovery-whole-limit`: accepted before the task selection with `--search v3`, which
//! still answers with the replayed kept-task certificate, and refused by the second release's search.

use std::path::PathBuf;
use std::process::Command;

fn problem(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!(
        "fang-cited-discovery-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("p.p");
    std::fs::write(
        &path,
        "fof(a,axiom,p).\nfof(b,axiom,p => q).\nfof(g,conjecture,q).\n",
    )
    .unwrap();
    path
}

fn produce(arguments: &[&str], path: &PathBuf) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_fang-v3-cited-bundle-final"))
        .args(arguments)
        .args(["--goal", "0", "base", "p.p"])
        .arg(path)
        .output()
        .unwrap()
}

#[test]
fn whole_limit_discovery_still_answers_with_the_replayed_certificate() {
    let path = problem("v3");
    let search = [
        "--search",
        "v3",
        "--time-limit",
        "10",
        "--memory-mib",
        "512",
    ];
    let plain = produce(&search, &path);
    let mut flagged = search.to_vec();
    flagged.push("--discovery-whole-limit");
    let whole = produce(&flagged, &path);
    for output in [&plain, &whole] {
        assert_eq!(
            output.status.code(),
            Some(0),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            output.stderr,
            b"candidate-certificate: unchecked signed bundle task\n"
        );
        assert!(output.stdout.starts_with(b"(premises "));
    }
    assert_eq!(plain.stdout, whole.stdout);
}

#[test]
fn whole_limit_discovery_needs_search_v3() {
    let path = problem("v2");
    let output = produce(&["--discovery-whole-limit"], &path);
    assert_eq!(output.status.code(), Some(64));
    assert_eq!(
        output.stderr,
        b"usage: --discovery-whole-limit needs --search v3\n"
    );
}
