// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Controls of the lane: children that run one at a time beside the main stages. Every child is /bin/sh.
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use fang_supervisor::{
    Fault, LANE_STOP, Lane, LaneStage, Limits, Stage, StageOutput, Status, Supervisor,
};

fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!(
        "fang-supervisor-lane-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir(&directory).unwrap();
    directory
}

fn shell(script: &str) -> Vec<OsString> {
    vec!["/bin/sh".into(), "-c".into(), script.into()]
}

fn stage<'a>(
    name: &'a str,
    command: &'a [OsString],
    directory: &'a Path,
    root: &'a Path,
) -> Stage<'a> {
    Stage {
        name,
        command,
        directory,
        run_root: root,
        environment: None,
        stdin: None,
        stdout_limit: None,
        cwd: None,
    }
}

/// What a test lane saw: each ended stage's exit code, or its failure status.
type Seen = Arc<Mutex<Vec<Result<(Option<i32>, Vec<u8>), Status>>>>;

/// A lane of shell stages, each with its own deadline in seconds; a stage that exits 0 asks for a stop.
struct Script {
    root: PathBuf,
    stages: Vec<(&'static str, f64)>,
    position: usize,
    seen: Seen,
}

impl Lane for Script {
    fn next(&mut self) -> Option<LaneStage> {
        let (script, seconds) = *self.stages.get(self.position)?;
        self.position += 1;
        Some(LaneStage {
            name: format!("lane-{}", self.position),
            command: shell(script),
            directory: self.root.join(format!("lane-{}", self.position)),
            environment: None,
            stdout_limit: None,
            deadline: Instant::now() + Duration::from_secs_f64(seconds),
        })
    }

    fn ended(&mut self, output: Result<StageOutput, Fault>) -> bool {
        let result = output
            .map(|output| (output.record.exit_code, output.stdout))
            .map_err(|fault| fault.status());
        let stop = matches!(result, Ok((Some(0), _)));
        self.seen.lock().unwrap().push(result);
        stop
    }
}

fn lane(root: &Path, stages: Vec<(&'static str, f64)>) -> (Box<Script>, Seen) {
    let seen: Seen = Arc::new(Mutex::new(Vec::new()));
    let script = Box::new(Script {
        root: root.to_path_buf(),
        stages,
        position: 0,
        seen: Arc::clone(&seen),
    });
    (script, seen)
}

fn alive(pid: u32) -> bool {
    std::fs::read_to_string(format!("/proc/{pid}/stat"))
        .ok()
        .and_then(|text| {
            let close = text.rfind(')')?;
            text.get(close + 2..)?.chars().next()
        })
        .is_some_and(|state| !matches!(state, 'Z' | 'X' | 'x'))
}

fn failure(fault: Fault) -> (Status, String) {
    match fault {
        Fault::Failure(failure) => (failure.status, failure.reason),
        other => panic!("expected a Failure, got {other:?}"),
    }
}

#[test]
fn a_lane_result_stops_a_stoppable_main_stage() {
    let root = scratch("stop");
    let mut supervisor = Supervisor::new(Limits::default(), None).unwrap();
    let (script, seen) = lane(&root, vec![("sleep 0.2; printf found", 10.0)]);
    supervisor.start_lane(script, &root).unwrap();
    assert!(supervisor.lane_active());
    supervisor.set_stoppable(true);
    let started = Instant::now();
    let command = shell("sleep 20");
    let fault = supervisor
        .run(&stage("search", &command, &root.join("search"), &root))
        .err()
        .unwrap();
    assert!(started.elapsed() < Duration::from_secs(5));
    assert_eq!(failure(fault), (Status::Timeout, LANE_STOP.to_string()));
    assert!(supervisor.lane_stopped_main());
    assert!(!supervisor.lane_active());
    assert_eq!(
        *seen.lock().unwrap(),
        vec![Ok((Some(0), b"found".to_vec()))]
    );
    let lane_record = supervisor
        .records
        .iter()
        .find(|record| record.stage == "lane-1")
        .unwrap();
    assert_eq!(lane_record.classification, "completed");
    assert_eq!(lane_record.stdout, "lane-1/stdout");
    assert_eq!(
        lane_record.stdout_sha256.as_deref(),
        Some(fang_hash::sha256_hex(b"found").as_str())
    );
    let search = supervisor.records.last().unwrap();
    assert_eq!(
        (search.stage.as_str(), search.classification.as_str()),
        ("search", "Timeout")
    );
    // Nothing of either stage is left, so a positive status could follow.
    supervisor.confirm_clean("output", &[]).unwrap();
}

#[test]
fn an_unstoppable_stage_runs_to_its_end_and_the_next_stoppable_one_stops_at_once() {
    let root = scratch("unstoppable");
    let mut supervisor = Supervisor::new(Limits::default(), None).unwrap();
    let (script, _) = lane(&root, vec![("printf found", 10.0)]);
    supervisor.start_lane(script, &root).unwrap();
    supervisor.set_stoppable(false);
    let command = shell("sleep 0.5; printf checked");
    let output = supervisor
        .run(&stage("check", &command, &root.join("check"), &root))
        .unwrap();
    assert_eq!(output.stdout, b"checked");
    assert!(supervisor.lane_stopped_main());
    supervisor.set_stoppable(true);
    let command = shell("sleep 20");
    let started = Instant::now();
    let fault = supervisor
        .run(&stage("search", &command, &root.join("search"), &root))
        .err()
        .unwrap();
    assert!(started.elapsed() < Duration::from_secs(2));
    assert_eq!(failure(fault).1, LANE_STOP);
}

#[test]
fn main_cleanup_leaves_the_lane_alone_and_stop_lane_kills_its_tree() {
    let root = scratch("cleanup");
    let mut supervisor = Supervisor::new(Limits::default(), None).unwrap();
    let (script, seen) = lane(&root, vec![("sleep 30 & echo $! > child; wait", 60.0)]);
    supervisor.start_lane(script, &root).unwrap();
    assert!(
        supervisor.records.is_empty(),
        "a running lane child is recorded when it ends"
    );
    let command = shell("printf done");
    let output = supervisor
        .run(&stage("quick", &command, &root.join("quick"), &root))
        .unwrap();
    assert_eq!(output.stdout, b"done");
    assert_eq!(
        output.record.terminated_owned_pids.as_deref(),
        Some(&[][..])
    );
    let mut grandchild = None;
    for _ in 0..200 {
        grandchild = std::fs::read_to_string(root.join("lane-1/child"))
            .ok()
            .and_then(|text| text.trim().parse::<u32>().ok());
        if grandchild.is_some() {
            break;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let grandchild = grandchild.expect("the lane child wrote its child's PID");
    assert!(alive(grandchild));
    // A live lane child blocks a positive status.
    let refused = supervisor.confirm_clean("output", &[]).unwrap_err();
    assert_eq!(
        failure(refused).1,
        "An owned process is alive before a positive status"
    );
    assert!(supervisor.stop_lane());
    assert!(!alive(grandchild));
    assert!(
        seen.lock().unwrap().is_empty(),
        "a stopped stage is not judged"
    );
    let record = supervisor.records.last().unwrap();
    assert_eq!(
        (record.stage.as_str(), record.classification.as_str()),
        ("lane-1", "stopped")
    );
    assert!(record.terminated_owned_pids.as_ref().unwrap().len() >= 2);
    supervisor.confirm_clean("output", &[]).unwrap();
    assert!(!supervisor.stop_lane());
}

#[test]
fn lane_stages_run_in_turn_until_done_and_each_has_its_deadline() {
    let root = scratch("sequence");
    let mut supervisor = Supervisor::new(Limits::default(), None).unwrap();
    let (script, seen) = lane(
        &root,
        vec![
            ("printf none >&2; exit 2", 10.0),
            ("sleep 30", 0.3),
            ("exit 3", 10.0),
        ],
    );
    supervisor.start_lane(script, &root).unwrap();
    let started = Instant::now();
    supervisor.wait_lane(&root).unwrap();
    assert!(started.elapsed() < Duration::from_secs(5));
    assert!(!supervisor.lane_active());
    assert!(!supervisor.lane_stopped_main());
    assert_eq!(
        *seen.lock().unwrap(),
        vec![
            Ok((Some(2), Vec::new())),
            Err(Status::Timeout),
            Ok((Some(3), Vec::new()))
        ]
    );
    let classes: Vec<&str> = supervisor
        .records
        .iter()
        .map(|record| record.classification.as_str())
        .collect();
    assert_eq!(classes, ["nonzero-exit", "Timeout", "nonzero-exit"]);
    // A finished lane leaves nothing to stop.
    assert!(!supervisor.stop_lane());
}

#[test]
fn wait_lane_returns_on_a_stop_request_and_observes_the_deadline() {
    let root = scratch("wait");
    let limits = Limits {
        wall_seconds: 0.6,
        ..Limits::default()
    };
    let mut supervisor = Supervisor::new(limits, None).unwrap();
    let (script, _) = lane(&root, vec![("sleep 0.1; exit 0", 10.0)]);
    supervisor.start_lane(script, &root).unwrap();
    supervisor.wait_lane(&root).unwrap();
    assert!(supervisor.lane_stopped_main());
    let second = root.join("second");
    std::fs::create_dir(&second).unwrap();
    let (script, _) = lane(&second, vec![("sleep 30", 60.0)]);
    supervisor.start_lane(script, &root).unwrap();
    let fault = supervisor.wait_lane(&root).unwrap_err();
    assert_eq!(failure(fault).0, Status::Timeout);
    assert!(supervisor.stop_lane());
}

/// A lane that runs one stage and then asks to stop the main stage from a given instant.
struct Timed {
    inner: Script,
    at: Instant,
}

impl Lane for Timed {
    fn next(&mut self) -> Option<LaneStage> {
        self.inner.next()
    }

    fn ended(&mut self, output: Result<StageOutput, Fault>) -> bool {
        self.inner.ended(output)
    }

    fn stop_at(&self) -> Option<Instant> {
        Some(self.at)
    }
}

#[test]
fn a_finished_lane_stops_the_main_stage_at_its_instant() {
    let root = scratch("stop-at");
    let mut supervisor = Supervisor::new(Limits::default(), None).unwrap();
    let (script, seen) = lane(&root, vec![("exit 2", 10.0)]);
    let started = Instant::now();
    let timed = Box::new(Timed {
        inner: *script,
        at: started + Duration::from_millis(400),
    });
    supervisor.start_lane(timed, &root).unwrap();
    supervisor.set_stoppable(true);
    let command = shell("sleep 20");
    let fault = supervisor
        .run(&stage("search", &command, &root.join("search"), &root))
        .err()
        .unwrap();
    let elapsed = started.elapsed();
    assert!(elapsed >= Duration::from_millis(400) && elapsed < Duration::from_secs(5));
    assert_eq!(failure(fault).1, LANE_STOP);
    assert_eq!(*seen.lock().unwrap(), vec![Ok((Some(2), Vec::new()))]);
}

fn alive_with(pattern: &str) -> bool {
    std::fs::read_dir("/proc").unwrap().flatten().any(|entry| {
        std::fs::read(entry.path().join("cmdline")).is_ok_and(|bytes| {
            String::from_utf8_lossy(&bytes)
                .replace('\0', " ")
                .contains(pattern)
        })
    })
}

#[test]
fn a_lane_orphan_stays_in_the_lane_group_and_dies_with_the_lane_child() {
    let root = scratch("orphan");
    let marker = "sleep 47.3101";
    let mut supervisor = Supervisor::new(Limits::default(), None).unwrap();
    let script = "(sleep 47.3101 >/dev/null 2>&1 </dev/null &)\nsleep 0.3\nexit 2";
    let (script, seen) = lane(&root, vec![(script, 10.0)]);
    supervisor.start_lane(script, &root).unwrap();
    // The orphan is outside the main stage's view: the stage ends normally.
    let command = shell("sleep 0.8; printf done");
    let output = supervisor
        .run(&stage("main", &command, &root.join("main"), &root))
        .unwrap();
    assert_eq!(output.stdout, b"done");
    assert_eq!(*seen.lock().unwrap(), vec![Ok((Some(2), Vec::new()))]);
    // The lane child's cleanup killed its group, the orphan included.
    std::thread::sleep(Duration::from_millis(100));
    assert!(!alive_with(marker));
    assert!(!supervisor.stop_lane());
    supervisor.confirm_clean("output", &[]).unwrap();
}
