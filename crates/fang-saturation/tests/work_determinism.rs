// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! With a work budget (`work_limit`) a search whose slices end within their time caps and the memory guard does not
//! depend on machine load: the same input and options give the same answer, the same winning slice and the same
//! engine counters when the producer runs at a low priority on one processor that busy sibling processes also use.
//! The time limit here leaves every slice far more time than its work needs, so no outer limit intervenes.

use std::path::PathBuf;
use std::process::{Child, Command, Stdio};

/// Boolean rings are commutative; the plain slice proves it, the LPO slice needs far more work than it gets here.
const RING: &str = "cnf(a1,axiom,add(X,Y) = add(Y,X)).
cnf(a2,axiom,add(add(X,Y),Z) = add(X,add(Y,Z))).
cnf(a3,axiom,add(zero,X) = X).
cnf(a4,axiom,add(neg(X),X) = zero).
cnf(m1,axiom,mult(mult(X,Y),Z) = mult(X,mult(Y,Z))).
cnf(d1,axiom,mult(X,add(Y,Z)) = add(mult(X,Y),mult(X,Z))).
cnf(d2,axiom,mult(add(X,Y),Z) = add(mult(X,Z),mult(Y,Z))).
cnf(b1,axiom,mult(X,X) = X).
cnf(goal,axiom,mult(a,b) != mult(b,a)).
";

/// In a group of exponent three the commutator [[a,b],b] is the identity; more work than any slice gets here.
const GROUP: &str = "cnf(left_identity,axiom,mult(e,X) = X).
cnf(left_inverse,axiom,mult(inv(X),X) = e).
cnf(associativity,axiom,mult(mult(X,Y),Z) = mult(X,mult(Y,Z))).
cnf(cube,axiom,mult(X,mult(X,X)) = e).
cnf(goal,axiom,mult(mult(mult(inv(mult(mult(mult(inv(a),inv(b)),a),b)),inv(b)),mult(mult(mult(inv(a),inv(b)),a),b)),b) != e).
";

const PLAIN: &str = "step5,index:on,prune_passive:on";
const LPO: &str = "step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,ordering:lpo";
const SPLIT: &str = "step5,index:on,prune_passive:on,horn_layer:on,avatar:on";

struct Run {
    code: Option<i32>,
    stdout: Vec<u8>,
    stats: String,
}

fn directory(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fang-work-determinism-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).unwrap();
    path
}

/// Busy processes pinned to processor 0, when `taskset` is available; the producer then shares that processor.
fn spinners(count: usize) -> Option<Vec<Child>> {
    let available = Command::new("taskset")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success());
    available.then(|| {
        (0..count)
            .map(|_| {
                Command::new("taskset")
                    .args(["-c", "0", "sh", "-c", "while :; do :; done"])
                    .spawn()
                    .unwrap()
            })
            .collect()
    })
}

/// Run the producer on `input` with a portfolio of two lanes; `starved` runs it at a lower priority (nice 5) on
/// processor 0 beside two busy processes (or beside busy threads of this process without `taskset`).
fn produce(name: &str, input: &str, portfolio: &str, work: u64, starved: bool) -> Run {
    let dir = directory(name);
    let problem = dir.join("p.p");
    std::fs::write(&problem, input).unwrap();
    let stats = dir.join("stats.json");
    let producer = env!("CARGO_BIN_EXE_fang-v3-single-named");
    let arguments: Vec<String> = [
        "--search",
        "v3",
        "--time-limit",
        "120",
        "--memory-mib",
        "1024",
        "--stats",
        stats.to_str().unwrap(),
        "--set",
        &format!("portfolio={portfolio}"),
        "--set",
        "parallel_workers=2",
        "--set",
        "parallel_cpu_ms=240000",
        "--set",
        &format!("work_limit={work}"),
    ]
    .iter()
    .map(|part| part.to_string())
    .collect();
    let mut busy = Vec::new();
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut threads = Vec::new();
    let mut command = if starved {
        match spinners(2) {
            Some(children) => {
                busy = children;
                let mut command = Command::new("taskset");
                command.args(["-c", "0", "nice", "-n", "5", producer]);
                command
            }
            None => {
                let parallel = std::thread::available_parallelism().map_or(4, usize::from);
                for _ in 0..parallel * 2 {
                    let stop = std::sync::Arc::clone(&stop);
                    threads.push(std::thread::spawn(move || {
                        let mut spin = 0u64;
                        while !stop.load(std::sync::atomic::Ordering::Relaxed) {
                            spin = spin.wrapping_add(1);
                        }
                        spin
                    }));
                }
                let mut command = Command::new("nice");
                command.args(["-n", "5", producer]);
                command
            }
        }
    } else {
        Command::new(producer)
    };
    let output = command
        .args(&arguments)
        .stdin(std::fs::File::open(&problem).unwrap())
        .output()
        .unwrap();
    for mut child in busy {
        let _ = child.kill();
        let _ = child.wait();
    }
    stop.store(true, std::sync::atomic::Ordering::Relaxed);
    for thread in threads {
        let _ = thread.join();
    }
    Run {
        code: output.status.code(),
        stdout: output.stdout,
        stats: std::fs::read_to_string(&stats).unwrap_or_default(),
    }
}

/// The text of the JSON value after `"key":` from `at` on: a number, a string or a balanced object or array.
fn value_after(text: &str, key: &str, at: usize) -> Option<(String, usize)> {
    let needle = format!("\"{key}\":");
    let start = text[at..].find(&needle)? + at + needle.len();
    let bytes = text.as_bytes();
    let mut end = start;
    let mut depth = 0i32;
    let mut quoted = false;
    while end < bytes.len() {
        let byte = bytes[end];
        end += 1;
        if quoted {
            match byte {
                b'\\' => end += 1,
                b'"' => quoted = false,
                _ => {}
            }
        } else {
            match byte {
                b'"' => quoted = true,
                b'{' | b'[' => depth += 1,
                b'}' | b']' | b',' if depth == 0 => {
                    end -= 1;
                    break;
                }
                b'}' | b']' => depth -= 1,
                _ => {}
            }
        }
        if depth == 0 && !quoted && end > start && matches!(bytes[end - 1], b'}' | b']' | b'"') {
            break;
        }
    }
    Some((text[start..end].to_string(), end))
}

/// A slice's record: index, outcome, stop reason, the work it used and its counters without the timing fields.
type Record = (u64, String, String, u64, String);

fn slices(stats: &str) -> Vec<Record> {
    let (records, _) = value_after(stats, "slices", stats.find("\"parallel\"").unwrap()).unwrap();
    let mut result = Vec::new();
    let mut at = 0;
    while let Some((index, next)) = value_after(&records, "slice", at) {
        let (outcome, _) = value_after(&records, "outcome", next).unwrap();
        let (work, _) = value_after(&records, "work", next).unwrap();
        let (reason, _) = value_after(&records, "stop_reason", next).unwrap_or_default();
        let (counts, end) = value_after(&records, "counts", next).unwrap_or_default();
        let counts: Vec<&str> = counts
            .trim_matches(|c| c == '{' || c == '}')
            .split(',')
            .filter(|field| {
                !field.starts_with("\"search_ms\"") && !field.starts_with("\"extract_ms\"")
            })
            .collect();
        result.push((
            index.parse().unwrap(),
            outcome,
            reason,
            work.parse().unwrap(),
            counts.join(","),
        ));
        at = end.max(next);
    }
    result
}

fn winner(stats: &str) -> String {
    value_after(stats, "winner", stats.find("\"parallel\"").unwrap())
        .unwrap()
        .0
}

#[test]
fn a_search_that_uses_its_work_is_the_same_on_a_starved_processor() {
    // Four slices on two lanes, none of which reaches the proof: every slice stops on its work.
    let portfolio = format!("1/{PLAIN};1/{SPLIT};3/{LPO};3/{PLAIN}");
    let free = produce("exhausted-free", GROUP, &portfolio, 6_000_000, false);
    let starved = produce("exhausted-starved", GROUP, &portfolio, 6_000_000, true);
    assert_eq!(free.code, Some(3), "{}", free.stats);
    assert_eq!(starved.code, free.code);
    let records = slices(&free.stats);
    assert_eq!(records.len(), 4, "{}", free.stats);
    for (_, outcome, reason, work, counts) in &records {
        assert_eq!(outcome, "\"no-candidate\"");
        assert_eq!(reason, "\"work\"");
        assert!(*work > 0 && counts.contains("\"given\":"), "{counts}");
    }
    assert_eq!(slices(&starved.stats), records);
}

#[test]
fn the_same_slice_finds_the_same_proof_on_a_starved_processor() {
    // Lane 0 runs the LPO slice, which cannot finish, then the plain slice, which proves the goal; lane 1 runs two
    // LPO slices that cannot finish.
    let portfolio = format!("1/{LPO};1/{LPO};3/{PLAIN};3/{LPO}");
    let free = produce("proof-free", RING, &portfolio, 100_000_000, false);
    let starved = produce("proof-starved", RING, &portfolio, 100_000_000, true);
    assert_eq!(free.code, Some(0), "{}", free.stats);
    assert_eq!(starved.code, free.code);
    assert_eq!(free.stdout, starved.stdout);
    assert_eq!(winner(&free.stats), "2");
    assert_eq!(winner(&starved.stats), "2");
    let (free_records, starved_records) = (slices(&free.stats), slices(&starved.stats));
    let find =
        |records: &[Record], index: u64| records.iter().find(|record| record.0 == index).cloned();
    // The winner and the slice before it on its lane are the same; a slice of the other lane is compared when both
    // runs let it use all its work rather than stopping it for the winner.
    for index in [0, 2] {
        assert_eq!(
            find(&free_records, index),
            find(&starved_records, index),
            "slice {index}"
        );
    }
    assert_eq!(find(&free_records, 2).unwrap().1, "\"candidate\"");
    for index in [1, 3] {
        if let (Some(a), Some(b)) = (find(&free_records, index), find(&starved_records, index))
            && a.2 == "\"work\""
            && b.2 == "\"work\""
        {
            assert_eq!(a, b, "slice {index}");
        }
    }
}
