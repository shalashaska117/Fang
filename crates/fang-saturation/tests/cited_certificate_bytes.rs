// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The cited producer's certificate bound covers the premise line and the proof, as the checker reads them, and
//! a certificate over it is a resource stop.

use std::path::PathBuf;
use std::process::{Command, Output};

fn problem() -> PathBuf {
    let directory = std::env::temp_dir().join(format!(
        "fang-cited-certificate-bytes-{}",
        std::process::id()
    ));
    std::fs::create_dir(&directory).unwrap();
    let path = directory.join("p.p");
    std::fs::write(
        &path,
        "fof(a,axiom,p).\nfof(b,axiom,p => q).\nfof(g,conjecture,q).\n",
    )
    .unwrap();
    path
}

fn produce(bound: Option<usize>, path: &PathBuf, stats: &PathBuf) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_fang-v3-cited-bundle-final"));
    command.args(["--search", "v3", "--time-limit", "20", "--stats"]);
    command.arg(stats);
    if let Some(bound) = bound {
        command.args(["--set", &format!("max_certificate_bytes={bound}")]);
    }
    command
        .args(["--goal", "0", "base", "p.p"])
        .arg(path)
        .output()
        .unwrap()
}

#[test]
fn the_bound_counts_the_premise_line_and_refuses_as_a_resource_stop() {
    let path = problem();
    let stats = path.with_file_name("stats.json");
    let full = produce(None, &path, &stats);
    assert_eq!(full.status.code(), Some(0));
    let text = String::from_utf8(full.stdout.clone()).unwrap();
    let (line, proof) = text.split_once('\n').unwrap();
    assert!(line.starts_with("(premises"));
    let exact = produce(Some(text.len()), &path, &stats);
    assert_eq!(exact.status.code(), Some(0));
    assert_eq!(exact.stdout, full.stdout);
    // One byte less: the proof alone still fits, the certificate does not. The replay refuses it as a resource stop.
    assert!(proof.len() < text.len() - 1);
    let short = produce(Some(text.len() - 1), &path, &stats);
    assert_eq!(short.status.code(), Some(1));
    assert!(short.stdout.is_empty());
    assert_eq!(
        short.stderr,
        b"error: resource Signed(Serialization(Resource(\"expanded certificate byte limit\")))\n"
    );
    let record = std::fs::read_to_string(&stats).unwrap();
    assert!(record.contains("\"outcome\":\"resource\""), "{record}");
    let first = Command::new(env!("CARGO_BIN_EXE_fang-v3-cited-bundle-final"))
        .args([
            "--search",
            "v3",
            "--time-limit",
            "20",
            "--set",
            &format!("max_certificate_bytes={}", text.len() - 1),
            "--discovery-whole-limit",
            "--first",
            "base",
            "p.p",
        ])
        .arg(&path)
        .output()
        .unwrap();
    assert_eq!(first.status.code(), Some(1));
    assert_eq!(first.stdout, b"first 1\ngoals 1\ngoal 0 item 0 2\nend\n");
    assert_eq!(first.stderr, short.stderr);
    let _ = std::fs::remove_dir_all(path.parent().unwrap());
}
