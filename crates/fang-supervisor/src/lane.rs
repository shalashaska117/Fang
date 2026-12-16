// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! A lane: children that run one at a time beside the main stages, such as a model finder on its own core while
//! the refutation search runs.
//!
//! The caller hands the supervisor a [`Lane`], which yields each next stage and judges each ended one. The
//! supervisor starts each lane child in a process group of its own, which the guard's watcher kills with the
//! worker's group, tends them on every poll of a main stage and in [`Supervisor::wait_lane`], and records each one
//! like a stage, logs hashed. The main stage's cleanup and its live-descendant check leave the lane's group and
//! the lane child's process tree alone; memory sampling, the artifact scan and [`Supervisor::confirm_clean`] see
//! them. A lane child's cleanup kills its group, orphans included, and [`Supervisor::stop_lane`] then kills every
//! owned process left, since no main stage runs when the caller stops the lane. When [`Lane::ended`] asks for a
//! stop, no further lane stage starts, and a main stage the caller marked stoppable ends with a Timeout failure;
//! [`Supervisor::lane_stopped_main`] tells the caller why, and [`Supervisor::lane_stops`] counts the main stages
//! it ended. A lane descendant that leaves the lane's group (setsid) is outside both views.

use std::ffi::OsString;
use std::fs::OpenOptions;
use std::os::unix::fs::{DirBuilderExt, MetadataExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use crate::io::{Fault, read_regular};
use crate::procfs::{kill_verified, owned_unreaped, process_table, tree};
use crate::run::{Environment, StageOutput, StageRecord, Supervisor, child_environment};
use crate::status::{Failure, Status};

/// The reason of the main stage's failure when a lane result stops it.
pub const LANE_STOP: &str = "Stopped for a result of the concurrent lane";

/// One lane child.
#[derive(Clone, Debug)]
pub struct LaneStage {
    pub name: String,
    pub command: Vec<OsString>,
    /// Created by the supervisor; it must not exist. The child's stdout and stderr go there, and it is the
    /// working directory.
    pub directory: PathBuf,
    pub environment: Option<Environment>,
    /// Default: the supervisor's log byte limit.
    pub stdout_limit: Option<u64>,
    /// The child is killed at this instant and its stage ends as a Timeout.
    pub deadline: Instant,
}

/// What runs on the lane.
pub trait Lane: Send {
    /// The next stage to start, or None when the lane has nothing left to run.
    fn next(&mut self) -> Option<LaneStage>;
    /// A lane stage ended: its output, or its failure (a time-out at its own deadline, a log over its limit, a
    /// launch error). True stops the main stage, if stoppable, and starts no further lane stage.
    fn ended(&mut self, output: Result<StageOutput, Fault>) -> bool;
    /// Once the lane has nothing left to run, the instant from which it asks to stop the main stage, if any.
    fn stop_at(&self) -> Option<Instant> {
        None
    }
}

pub(crate) struct Running {
    stage: LaneStage,
    child: Child,
    record: StageRecord,
    identities: [(u64, u64); 2],
    started: Instant,
    /// The child's own process group, outside the guard's worker.
    group: Option<i32>,
}

pub(crate) struct State {
    lane: Box<dyn Lane>,
    running: Option<Running>,
    stop: bool,
    done: bool,
    run_root: PathBuf,
}

impl State {
    pub(crate) fn child(&self) -> Option<(i32, Option<i32>)> {
        self.running
            .as_ref()
            .map(|running| (running.child.id() as i32, running.group))
    }
}

impl Supervisor {
    /// Start a lane whose stage directories lie under `run_root`; an earlier lane is stopped first.
    pub fn start_lane(&mut self, lane: Box<dyn Lane>, run_root: &Path) -> Result<(), Fault> {
        self.stop_lane();
        self.lane = Some(State {
            lane,
            running: None,
            stop: false,
            done: false,
            run_root: run_root.to_path_buf(),
        });
        self.tend_lane()
    }

    /// Whether a lane result asked to stop the main stage.
    pub fn lane_stopped_main(&self) -> bool {
        self.lane.as_ref().is_some_and(|state| state.stop)
    }

    /// Whether a lane exists that may still produce a result: a child runs, or a stage may still start.
    pub fn lane_active(&self) -> bool {
        self.lane
            .as_ref()
            .is_some_and(|state| !state.stop && (state.running.is_some() || !state.done))
    }

    /// Let the lane go on after the caller has handled the result that stopped the main stage.
    pub fn resume_lane(&mut self) {
        if let Some(state) = self.lane.as_mut() {
            state.stop = false;
        }
    }

    /// Whether `stop` may end the main stage that runs next.
    pub fn set_stoppable(&mut self, stoppable: bool) {
        self.stoppable = stoppable;
    }

    pub(crate) fn main_stop_requested(&self) -> bool {
        self.stoppable && self.lane_stopped_main()
    }

    /// Reap a lane child that ended, judge it, and start the next stage, until a child runs, the lane is done,
    /// or a stop was asked.
    pub fn tend_lane(&mut self) -> Result<(), Fault> {
        let Some(mut state) = self.lane.take() else {
            return Ok(());
        };
        let result = self.tend(&mut state);
        self.lane = Some(state);
        result
    }

    fn tend(&mut self, state: &mut State) -> Result<(), Fault> {
        loop {
            if state.stop {
                return Ok(());
            }
            let Some(running) = state.running.as_mut() else {
                if state.done {
                    if state.lane.stop_at().is_some_and(|at| Instant::now() >= at) {
                        state.stop = true;
                    }
                    return Ok(());
                }
                let Some(stage) = state.lane.next() else {
                    state.done = true;
                    return Ok(());
                };
                match self.launch(stage, &state.run_root) {
                    Ok(running) => state.running = Some(running),
                    Err(fault) => state.stop = state.lane.ended(Err(fault)),
                }
                continue;
            };
            // Seen exited without reaping it, so that its processes are listed while its PID is still its own.
            let exited =
                crate::procfs::entry(running.child.id() as i32).is_none_or(|entry| !entry.alive());
            let late = Instant::now() >= running.stage.deadline;
            let limit = running.stage.stdout_limit.unwrap_or(self.limits.log_bytes);
            let size = |name: &str| {
                std::fs::metadata(running.stage.directory.join(name)).map_or(0, |data| data.size())
            };
            let oversized = size("stdout") > limit || size("stderr") > self.limits.log_bytes;
            if !(exited || late || oversized) {
                return Ok(());
            }
            let running = state.running.take().expect("checked above");
            let cause = if exited {
                None
            } else if oversized {
                Some(Failure::new(
                    Status::ResourceOut,
                    "Child stdout/stderr byte limit reached",
                    running.stage.name.as_str(),
                ))
            } else {
                Some(Failure::new(
                    Status::Timeout,
                    "Lane stage deadline reached",
                    running.stage.name.as_str(),
                ))
            };
            let output = self.finish_lane_child(running, cause, None);
            state.stop = state.lane.ended(output);
        }
    }

    /// Tend the lane without a main stage until it asks for a stop, has nothing left to run, or the deadline or a
    /// cancellation ends the wait.
    pub fn wait_lane(&mut self, run_root: &Path) -> Result<(), Fault> {
        let maximum = Duration::try_from_secs_f64(self.limits.poll_seconds.max(0.001))
            .unwrap_or(Duration::from_millis(20));
        let mut poll = maximum.min(Duration::from_millis(1));
        loop {
            self.check("lane-wait", 0.15)?;
            self.tend_lane()?;
            if !self.lane_active() {
                return Ok(());
            }
            self.memory()?;
            self.tree_bytes(run_root)?;
            std::thread::sleep(poll);
            poll = poll.saturating_mul(2).min(maximum);
        }
    }

    /// Kill and record a running lane child, drop the lane, and kill every owned process still left: no main
    /// stage runs when the caller stops the lane, so anything owned is a leftover. Returns whether a child was
    /// running.
    pub fn stop_lane(&mut self) -> bool {
        let Some(mut state) = self.lane.take() else {
            return false;
        };
        let running = state.running.take();
        let stopped = running.is_some();
        if let Some(running) = running {
            let _ = self.finish_lane_child(running, None, Some("stopped"));
        }
        self.kill_leftovers();
        stopped
    }

    fn launch(&mut self, stage: LaneStage, run_root: &Path) -> Result<Running, Fault> {
        self.check(&stage.name, 0.15)?;
        std::fs::DirBuilder::new()
            .mode(0o700)
            .create(&stage.directory)
            .map_err(Fault::at(&stage.directory))?;
        let relative = |name: &str| {
            stage
                .directory
                .join(name)
                .strip_prefix(run_root)
                .map(|path| path.to_string_lossy().into_owned())
                .map_err(|_| {
                    Fault::Value(format!("{:?} is not under {:?}", stage.directory, run_root))
                })
        };
        let stdout_limit = stage.stdout_limit.unwrap_or(self.limits.log_bytes);
        let environment = stage.environment.clone().unwrap_or_else(child_environment);
        let mut record = StageRecord {
            stage: stage.name.clone(),
            command: stage
                .command
                .iter()
                .map(|part| part.to_string_lossy().into_owned())
                .collect(),
            started_seconds: Instant::now().duration_since(self.started).as_secs_f64(),
            stdout: relative("stdout")?,
            stderr: relative("stderr")?,
            classification: "starting".to_owned(),
            stream_byte_limits: (stdout_limit, self.limits.log_bytes),
            environment: Some(environment.clone()),
            ..StageRecord::default()
        };
        if !environment.approved() {
            record.classification = "Error".to_owned();
            self.records.push(record);
            return Err(Failure::new(
                Status::Error,
                "Child environment contains unapproved variables",
                stage.name.as_str(),
            )
            .into());
        }
        let open = |name: &str| {
            let path = stage.directory.join(name);
            OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&path)
                .map_err(Fault::at(&path))
        };
        let (stdout, stderr) = (open("stdout")?, open("stderr")?);
        let identity = |file: &std::fs::File| -> Result<(u64, u64), Fault> {
            let metadata = file.metadata()?;
            Ok((metadata.dev(), metadata.ino()))
        };
        let identities = [identity(&stdout)?, identity(&stderr)?];
        let Some((program, arguments)) = stage.command.split_first() else {
            return Err(Fault::Value("empty command".to_owned()));
        };
        // Held until the child's group is adopted: the guard's watcher, which sets the cancellation before it
        // takes this lock, either sees the group or finds the cancellation here.
        let mut adopted = crate::guard::adopted();
        if self.cancelled() {
            record.classification = "Forced".to_owned();
            self.records.push(record);
            return Err(
                Failure::new(Status::Forced, "External cancellation", stage.name.as_str()).into(),
            );
        }
        let spawned = Command::new(program)
            .args(arguments)
            .current_dir(&stage.directory)
            .env_clear()
            .envs(environment.iter())
            .stdin(Stdio::null())
            .stdout(stdout)
            .stderr(stderr)
            // Its own group, so that an orphan it leaves stays attributable to the lane; the guard's watcher kills the
            // group with the worker's (`guard::adopted`).
            .process_group(0)
            .spawn();
        let child = match spawned {
            Ok(child) => child,
            Err(error) => {
                record.classification = "Error".to_owned();
                self.records.push(record);
                return Err(Fault::OsAt(error, PathBuf::from(program)));
            }
        };
        record.pid = Some(child.id());
        let group = Some(child.id() as i32);
        adopted.push(child.id() as i32);
        drop(adopted);
        Ok(Running {
            stage,
            child,
            record,
            identities,
            started: Instant::now(),
            group,
        })
    }

    /// The lane child's processes: its parent-PID tree and its own process group.
    fn lane_processes(&self, child: i32, group: Option<i32>) -> Vec<(i32, u64)> {
        let table = process_table();
        let mut members = tree(&table, child);
        if let Some(group) = group {
            members.extend(owned_unreaped(&table, self.pid, &[group]));
        }
        let mut pids: Vec<(i32, u64)> = members
            .into_iter()
            .filter_map(|pid| table.get(&pid).map(|entry| (pid, entry.start)))
            .collect();
        pids.sort();
        pids
    }

    /// Kill what is left of a lane child's processes, reap it, record the stage and read its logs.
    fn finish_lane_child(
        &mut self,
        mut running: Running,
        cause: Option<Failure>,
        classification: Option<&str>,
    ) -> Result<StageOutput, Fault> {
        let pid = running.child.id() as i32;
        let group = running.group.unwrap_or(pid);
        // Listed before the child is reaped, while its PID is still its own.
        let first = self.lane_processes(pid, Some(group));
        kill_verified(&first);
        let status = running.child.wait();
        let limit = Instant::now() + Duration::from_secs(1);
        let mut failure: Option<Fault> = cause.map(Fault::from);
        loop {
            // After the reap only the lane's group is listed: the PID may already name another process.
            let table = process_table();
            let left: Vec<(i32, u64)> = owned_unreaped(&table, self.pid, &[group])
                .into_iter()
                .filter_map(|other| table.get(&other).map(|entry| (other, *entry)))
                .filter(|(other, entry)| *other != pid && entry.alive())
                .map(|(other, entry)| (other, entry.start))
                .collect();
            if left.is_empty() {
                break;
            }
            kill_verified(&left);
            if Instant::now() >= limit {
                failure = Some(
                    Failure::adapter(
                        Status::Error,
                        "Owned descendants did not terminate during cleanup",
                    )
                    .into(),
                );
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        crate::guard::release_group(group);
        let record = &mut running.record;
        record.terminated_owned_pids = Some(first.iter().map(|(pid, _)| *pid).collect());
        if let Ok(status) = status {
            use std::os::unix::process::ExitStatusExt;
            record.exit_code = status
                .code()
                .or_else(|| status.signal().map(|signal| -signal));
        }
        record.elapsed_seconds = running.started.elapsed().as_secs_f64();
        record.classification = match (&failure, classification) {
            (_, Some(text)) => text.to_owned(),
            (Some(fault), None) => fault.status().name().to_owned(),
            (None, None) => match record.exit_code {
                Some(0) => "completed",
                Some(code) if code < 0 => "signal",
                _ => "nonzero-exit",
            }
            .to_owned(),
        };
        let limits = [
            running.stage.stdout_limit.unwrap_or(self.limits.log_bytes),
            self.limits.log_bytes,
        ];
        let mut logs: [Vec<u8>; 2] = [Vec::new(), Vec::new()];
        for (index, name) in ["stdout", "stderr"].into_iter().enumerate() {
            let stdout = index == 0;
            let path = running.stage.directory.join(name);
            let metadata = match std::fs::symlink_metadata(&path) {
                Ok(metadata) => metadata,
                Err(_) => {
                    record.set_hash(stdout, "missing");
                    failure.get_or_insert_with(|| {
                        Failure::new(
                            Status::Error,
                            "Child removed its log pathname",
                            running.stage.name.as_str(),
                        )
                        .into()
                    });
                    continue;
                }
            };
            if !metadata.file_type().is_file()
                || (metadata.dev(), metadata.ino()) != running.identities[index]
            {
                record.set_hash(stdout, "nonregular-or-replaced-path");
                failure.get_or_insert_with(|| {
                    Failure::new(
                        Status::Error,
                        "Child replaced its log pathname",
                        running.stage.name.as_str(),
                    )
                    .into()
                });
                continue;
            }
            if stdout {
                record.stdout_bytes = Some(metadata.size());
            } else {
                record.stderr_bytes = Some(metadata.size());
            }
            if metadata.size() > limits[index] {
                record.set_hash(stdout, "skipped-over-log-limit");
                failure.get_or_insert_with(|| {
                    Failure::new(
                        Status::ResourceOut,
                        "Child stdout/stderr byte limit reached",
                        running.stage.name.as_str(),
                    )
                    .into()
                });
                continue;
            }
            match read_regular(&path, limits[index], &mut || self.check("adapter", 0.15)) {
                Ok(bytes) => {
                    let digest = fang_hash::sha256_hex(&bytes);
                    if stdout {
                        record.stdout_sha256 = Some(digest);
                    } else {
                        record.stderr_sha256 = Some(digest);
                    }
                    record.set_hash(stdout, "complete");
                    logs[index] = bytes;
                }
                Err(fault) => {
                    record.set_hash(stdout, "incomplete-at-deadline-or-cancellation");
                    failure.get_or_insert(fault);
                }
            }
        }
        if failure.is_some() && classification.is_none() && record.classification == "completed" {
            record.classification = "Error".to_owned();
        }
        self.records.push(running.record.clone());
        if let Some(failure) = failure {
            return Err(failure);
        }
        let [stdout, stderr] = logs;
        Ok(StageOutput {
            record: running.record,
            stdout,
            stderr,
        })
    }
}

impl Drop for Supervisor {
    /// A lane child never outlives its supervisor, also when the caller unwinds.
    fn drop(&mut self) {
        if self.lane.is_some() {
            self.stop_lane();
        }
    }
}
