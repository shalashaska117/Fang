// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The limited resource strategy estimates in work units, so a single search that stays within its time cap and the
//! memory guard makes the same discards and refusals whatever the machine load: the same input, options and work
//! budget give the same answer and the same counters when the producer runs at a low priority on one processor that
//! busy sibling processes also use. The time limit here is far above what the work needs, so no outer limit
//! intervenes. The same holds whatever the time limit is (`the_same_budget_gives_the_same_trace_under_either_time_limit`),
//! which is why the launcher plans the same work in the checked and the unchecked mode.

use std::path::PathBuf;
use std::process::{Child, Command, Stdio};

/// In a group of exponent three the commutator [[a,b],b] is the identity; the work given here is not enough.
const GROUP: &str = "cnf(left_identity,axiom,mult(e,X) = X).
cnf(left_inverse,axiom,mult(inv(X),X) = e).
cnf(associativity,axiom,mult(mult(X,Y),Z) = mult(X,mult(Y,Z))).
cnf(cube,axiom,mult(X,mult(X,X)) = e).
cnf(goal,axiom,mult(mult(mult(inv(mult(mult(mult(inv(a),inv(b)),a),b)),inv(b)),mult(mult(mult(inv(a),inv(b)),a),b)),b) != e).
";

struct Run {
    code: Option<i32>,
    stdout: Vec<u8>,
    stats: String,
}

fn directory(name: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "fang-lrs-determinism-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).unwrap();
    path
}

/// Busy processes pinned to processor 0, when `taskset` is available.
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

/// One search of `slice` on `input` with `work` units and a time limit of 300 s; `starved` runs it at nice 5 on
/// processor 0 beside two busy processes (or beside busy threads of this process without `taskset`).
fn produce(name: &str, slice: &str, work: u64, starved: bool) -> Run {
    produce_within(name, slice, work, starved, 300)
}

/// `produce` with a time limit of `seconds`.
fn produce_within(name: &str, slice: &str, work: u64, starved: bool, seconds: u32) -> Run {
    let dir = directory(name);
    let problem = dir.join("p.p");
    std::fs::write(&problem, GROUP).unwrap();
    let stats = dir.join("stats.json");
    let producer = env!("CARGO_BIN_EXE_fang-v3-single-named");
    let arguments = [
        "--search".to_string(),
        "v3".into(),
        "--time-limit".into(),
        seconds.to_string(),
        "--memory-mib".into(),
        "1024".into(),
        "--stats".into(),
        stats.to_str().unwrap().into(),
        "--set".into(),
        format!("portfolio=1/{slice}"),
        "--set".into(),
        format!("work_limit={work}"),
    ];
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
        .args(arguments)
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

/// The counters of the deciding slice (`"counts":{...}` at the top level), without the timing fields.
fn counts(stats: &str) -> Vec<String> {
    let start = stats.rfind("\"counts\":{").expect("counts") + "\"counts\":".len();
    let mut depth = 0;
    let mut end = start;
    for (offset, byte) in stats[start..].bytes().enumerate() {
        match byte {
            b'{' => depth += 1,
            b'}' => {
                depth -= 1;
                if depth == 0 {
                    end = start + offset + 1;
                    break;
                }
            }
            _ => {}
        }
    }
    stats[start + 1..end - 1]
        .split(',')
        .filter(|field| !field.starts_with("\"search_ms\"") && !field.starts_with("\"extract_ms\""))
        .map(str::to_string)
        .collect()
}

fn number(counts: &[String], key: &str) -> u64 {
    let prefix = format!("\"{key}\":");
    counts
        .iter()
        .find_map(|field| field.strip_prefix(&prefix))
        .unwrap_or_else(|| panic!("{key} in {counts:?}"))
        .parse()
        .unwrap()
}

#[test]
fn the_same_clauses_are_discarded_on_a_starved_processor() {
    // Plain selection and layered selection with splitting, each with limits that discard and refuse clauses.
    for (name, slice) in [
        ("plain", "step5,index:on,prune_passive:on,lrs:on"),
        (
            "layered",
            "step5,index:on,prune_passive:on,horn_layer:on,avatar:on,lrs:on",
        ),
    ] {
        let free = produce(&format!("{name}-free"), slice, 40_000_000, false);
        let starved = produce(&format!("{name}-starved"), slice, 40_000_000, true);
        assert_eq!(free.code, Some(3), "{}", free.stats);
        assert_eq!(starved.code, free.code);
        assert_eq!(starved.stdout, free.stdout);
        let (free_counts, starved_counts) = (counts(&free.stats), counts(&starved.stats));
        assert!(number(&free_counts, "lrs_limited") > 0, "{free_counts:?}");
        assert!(
            number(&free_counts, "lrs_discarded") + number(&free_counts, "lrs_refused") > 0,
            "{free_counts:?}"
        );
        assert_eq!(starved_counts, free_counts, "{name}");
    }
}

#[test]
fn the_same_budget_gives_the_same_trace_under_either_time_limit() {
    // A checked run's producer gets the time limit of an unchecked run less the checker's longer reserve (4 s), and
    // the launcher plans the same work in both modes. With the same work the slice makes the same estimates, discards
    // and refusals and ends with the same answer, whatever the time limit, while the time limit does not stop it.
    for (name, slice) in [
        ("plain", "step5,index:on,prune_passive:on,lrs:on"),
        (
            "layered",
            "step5,index:on,prune_passive:on,horn_layer:on,avatar:on,lrs:on",
        ),
    ] {
        let unchecked = produce_within(&format!("{name}-unchecked"), slice, 40_000_000, false, 300);
        let checked = produce_within(&format!("{name}-checked"), slice, 40_000_000, false, 296);
        assert_eq!(unchecked.code, Some(3), "{}", unchecked.stats);
        assert_eq!(checked.code, unchecked.code);
        assert_eq!(checked.stdout, unchecked.stdout);
        let (unchecked_counts, checked_counts) = (counts(&unchecked.stats), counts(&checked.stats));
        assert!(
            number(&unchecked_counts, "lrs_limited") > 0,
            "{unchecked_counts:?}"
        );
        assert_eq!(checked_counts, unchecked_counts, "{name}");
    }
}
