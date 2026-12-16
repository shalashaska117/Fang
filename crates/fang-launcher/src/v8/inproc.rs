// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The single-process --casc (start-up step 3). When the capability has `casc_in_process` and the run has
//! --check none, every producer stage runs in this process: the stage's command names a pinned producer, and the
//! launcher calls that producer's command line (`fang_models::cli_io::Io`) on a thread of its own instead of
//! executing the binary. The step order, the producers' arguments, their output contracts and the run record stay
//! those of the process path; the producers are the launcher's own code, so no producer binary is hashed or run.
//!
//! - Files: the sealed inputs and certificates live in memory (`seal`, which refuses a path sealed twice as
//!   `Snapshot::create` refuses an existing file); a producer reads them by their usual path through `Io::read`.
//!   Only the run record and the producers' statistics records are written.
//! - Threads: each producer runs on a thread with an explicit stack (`STACK_BYTES`); the search's own lanes are
//!   threads as before. A panic in a producer thread is caught and gives that stage the exit status 101 and the
//!   panic text on its stderr, as a crashed child did; a panic in one search slice fails its pass, as before. The
//!   panic hook keeps producer and search-lane panic texts off stderr and the run record lists them
//!   (`in_process_panics`). A stack overflow aborts the whole process, where a child's ended only that child.
//! - Output: stdout and stderr keep at most their limit plus one byte; a stage that wrote more ends as ResourceOut.
//! - Time: the producers stop at their own time limits, and every in-process producer also stops at its next
//!   deadline test when the launcher sets its stop (`fang_models::cli_io::with_stop`; the search reads it through
//!   `fang_saturation::portfolio::External` as well). The stage loop checks deadline and cancellation with the
//!   supervisor's 0.15 s reserve, the process guard and the run directory's size; when a check fails, or a lane
//!   result stops the stage, the launcher sets the stop, records the stage and returns the supervisor's failure.
//!   The thread's result is never read; after a memory stop the next stage waits up to `MEMORY_WAIT` for it to end,
//!   within the deadline less the reserve and not after a cancellation.
//! - Memory: no per-thread resident size exists in std without unsafe code, so the search keeps the process path's limits (85 percent of its --memory-mib, in its passes and in each slice) and applies them to the process's resident size less an offset (`External`): the resident size when its stage started, which holds the launcher and what the allocator kept from ended producers, less the bytes the lane's model finder counted (`fang_models::cli_io::count`) then, plus those it counts now (`track`). A lane producer's count falls to zero when its thread ends, as the allocator returns most of what an ended model finder held. The resident size itself is bounded by the run's budget less the margin, so that the search stops before the process guard, which ends a stage whose process passes the command's limit as MemoryOut. Stops and pruning points can still differ from the process path by what the offset misses (the lane's memory beyond its count, what the allocator keeps); per-slice storage accounting (the determinism package's work budgets) replaces the resident-size check inside the search when a schedule sets it.
//! - Environment: the producers share the launcher's environment (the stage's cleared environment cannot be set for a
//!   thread); none reads a variable, but std reads `RUST_MIN_STACK` for the search lanes.
//! - The model lane runs the same way, one producer thread at a time beside the main stage, with the supervisor's
//!   checks before each lane stage (`Lane`).

use std::collections::HashMap;
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, TryRecvError};
use std::sync::{Arc, Once, RwLock};
use std::time::{Duration, Instant};

use fang_models::cli_io::Io;
use fang_saturation::portfolio::External;
use fang_supervisor::{
    Failure, Fault, LANE_STOP, Lane, Snapshot, StageOutput, StageRecord, Status, Supervisor,
};

use crate::capability::Capability;

/// The `casc_in_process` value of an installation whose launcher carries the producers it pins.
pub const CASC_IN_PROCESS: &str = "producers-in-launcher-v1";
/// The stack of a producer thread; the binaries ran on the main thread's 8 MiB.
pub const STACK_BYTES: usize = 64 << 20;
/// How often a waiting stage checks its deadline, the cancellation, the lane and the process's memory.
const POLL: Duration = Duration::from_millis(2);
/// The name prefix of producer threads, whose panics are reported through their stage, not on stderr.
const THREAD_PREFIX: &str = "fang-inproc-";
/// How long the next stage waits for a producer stopped on memory to end.
const MEMORY_WAIT: Duration = Duration::from_secs(1);
/// How often a waiting stage samples the run directory's size.
const TREE_POLL: Duration = Duration::from_millis(50);

/// A producer's command line.
pub type Entry = fn(Vec<String>, &mut Io) -> u8;

type Files = Arc<RwLock<HashMap<PathBuf, Arc<Vec<u8>>>>>;

/// What a producer thread returns: its exit status, stdout and stderr, and whether either passed its limit.
struct Done {
    code: u8,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    over: bool,
}

/// A stream that keeps at most `limit` bytes and notes whether more were written, as a child's log stopped at its
/// bound; the stage then ends as ResourceOut.
struct Capped {
    bytes: Vec<u8>,
    limit: usize,
    over: bool,
}

impl Capped {
    fn new(limit: u64) -> Capped {
        Capped {
            bytes: Vec::new(),
            limit: usize::try_from(limit.saturating_add(1)).unwrap_or(usize::MAX),
            over: false,
        }
    }
}

impl std::io::Write for Capped {
    fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
        let room = self.limit.saturating_sub(self.bytes.len());
        if data.len() > room {
            self.over = true;
        }
        self.bytes.extend_from_slice(&data[..data.len().min(room)]);
        Ok(data.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// The panic texts of producer and search-lane threads, which the hook keeps off stderr; the run record lists them.
static PANICS: std::sync::Mutex<Vec<String>> = std::sync::Mutex::new(Vec::new());

/// The producer and search-lane panics since the last call.
pub fn take_panics() -> Vec<String> {
    std::mem::take(
        &mut *PANICS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner),
    )
}

/// A producer thread the launcher waits for.
struct Running {
    name: String,
    command: Vec<String>,
    receiver: Receiver<Done>,
    /// The producer's stop (`fang_models::cli_io::with_stop`, shared with the search's `External`), the search's
    /// memory offset and the process bound.
    external: Arc<External>,
    /// The process's resident size in KiB when the thread started.
    base_kib: u64,
    /// The bytes the running lane producer counted when the thread started.
    lane_base: u64,
    started: Instant,
    started_seconds: f64,
    stdout_limit: u64,
    deadline: Option<Instant>,
}

struct LaneState {
    lane: Box<dyn Lane>,
    running: Option<Running>,
    stop: bool,
    done: bool,
    /// A timed-out thread can still be leaving the producer.
    abandoned: bool,
}

/// The in-process producers of a run and its in-memory files.
pub struct InProc {
    entries: Vec<(PathBuf, Entry)>,
    files: Files,
    /// The run directory, whose size the stage loop samples as the supervisor does.
    root: PathBuf,
    /// When a waiting stage next samples the run directory's size.
    next_tree: Instant,
    /// The bound in KiB on the process's resident size an in-process search stops at: the run's budget less the
    /// margin (`External::memory_kib`).
    shared_kib: u64,
    /// The bytes the running lane producer counts (`fang_models::cli_io::with_meter`); each lane stage has its own meter, which falls to zero when its thread ends.
    lane_meter: Arc<AtomicU64>,
    lane: Option<LaneState>,
    stoppable: bool,
    lane_stops: u64,
}

/// Whether the run takes the single-process path.
pub fn applies(capability: &Capability, check: &str) -> bool {
    check == "none"
        && capability
            .value()
            .get("casc_in_process")
            .and_then(fang_json::Value::as_str)
            == Some(CASC_IN_PROCESS)
}

/// Producer threads report their panics through their stage; other threads keep the default report.
fn quiet_producer_panics() {
    static HOOK: Once = Once::new();
    HOOK.call_once(|| {
        let previous = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let name = std::thread::current().name().map(str::to_string);
            let producer = name.as_deref().is_some_and(|name| {
                name.starts_with(THREAD_PREFIX) || name.starts_with("fang-search-")
            });
            if producer {
                let place = info
                    .location()
                    .map(|location| format!(" at {}:{}", location.file(), location.line()))
                    .unwrap_or_default();
                let text = format!(
                    "thread '{}' panicked{place}: {}",
                    name.unwrap_or_default(),
                    panic_text(info.payload())
                );
                PANICS
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .push(text);
            } else {
                previous(info);
            }
        }));
    });
}

fn panic_text(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|text| text.to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "panic".to_string())
}

/// Whether `snapshot` is an in-memory seal (`InProc::seal`): device and inode 0, which no file has.
pub fn in_memory(snapshot: &Snapshot) -> bool {
    snapshot.identity.dev == 0 && snapshot.identity.ino == 0
}

/// The process's resident size in KiB.
fn resident_kib() -> Option<u64> {
    let text = std::fs::read_to_string("/proc/self/statm").ok()?;
    let pages: u64 = text.split_whitespace().nth(1)?.parse().ok()?;
    Some(pages * 4)
}

impl InProc {
    /// The producers the capability pins, each by its pinned path, as the installer built them.
    pub fn new(capability: &Capability, shared_kib: u64, root: &Path) -> InProc {
        quiet_producer_panics();
        let mut entries: Vec<(PathBuf, Entry)> = Vec::new();
        let table: [(&str, &str, Entry); 8] = [
            (
                "signed",
                "producer",
                fang_saturation::producers::cited_bundle_final,
            ),
            (
                "signed",
                "single_producer",
                fang_saturation::producers::signed_named::run,
            ),
            ("", "engine", fang_saturation::producers::single_named::run),
            (
                "bundle",
                "producer",
                fang_saturation::producers::bundle::run,
            ),
            ("epr", "producer", fang_epr_producer::cli::run),
            ("model", "producer", fang_models::find_cli::run),
            ("infinite_model", "producer", fang_infinite_models::cli::run),
            ("ueq_completion", "producer", fang_ueq_completion::cli::run),
        ];
        for (section, name, entry) in table {
            let record = if section.is_empty() {
                Some(capability.record(name))
            } else {
                capability.section_record(section, name)
            };
            if let Some(record) = record {
                entries.push((record.path, entry));
            }
        }
        InProc {
            entries,
            files: Arc::new(RwLock::new(HashMap::new())),
            shared_kib,
            lane_meter: Arc::new(AtomicU64::new(0)),
            root: root.to_path_buf(),
            next_tree: Instant::now(),
            lane: None,
            stoppable: false,
            lane_stops: 0,
        }
    }

    /// The in-process producer a stage's executable names.
    pub fn entry(&self, executable: &Path) -> Option<Entry> {
        self.entries
            .iter()
            .find(|(path, _)| path == executable)
            .map(|(_, entry)| *entry)
    }

    /// A sealed file held in memory under `path`: the same snapshot record, without the file. A path already sealed is
    /// refused, as `Snapshot::create` refuses an existing file.
    pub fn seal(&self, path: &Path, data: &[u8]) -> Result<Snapshot, Fault> {
        let mut files = self
            .files
            .write()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if files.contains_key(path) {
            return Err(Fault::at(path)(std::io::Error::from(
                std::io::ErrorKind::AlreadyExists,
            )));
        }
        files.insert(path.to_path_buf(), Arc::new(data.to_vec()));
        Ok(Snapshot {
            path: path.to_path_buf(),
            sha256: fang_hash::sha256_hex(data),
            identity: fang_hash::Identity {
                dev: 0,
                ino: 0,
                size: data.len() as u64,
                mtime_ns: 0,
                ctime_ns: 0,
            },
            data: data.to_vec(),
        })
    }

    /// Whether `snapshot` is one of this run's in-memory files, with its bytes; it then has no file to verify.
    pub fn holds(&self, snapshot: &Snapshot) -> bool {
        self.files
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(&snapshot.path)
            .is_some_and(|data| **data == snapshot.data)
    }

    fn read(files: &Files, path: &Path, limit: Option<u64>) -> std::io::Result<Vec<u8>> {
        let held = files
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(path)
            .cloned();
        match held {
            Some(data) => {
                let end = limit.map_or(data.len(), |limit| {
                    data.len().min(usize::try_from(limit).unwrap_or(usize::MAX))
                });
                Ok(data[..end].to_vec())
            }
            None => fang_models::cli_io::read_file(&path.to_string_lossy(), limit),
        }
    }

    /// Start `entry` on its own thread with the stage's arguments and stdin; the producer publishes its counted bytes
    /// on `meter`.
    #[allow(clippy::too_many_arguments)]
    fn spawn(
        &self,
        supervisor: &Supervisor,
        name: &str,
        command: &[OsString],
        stdin: Vec<u8>,
        stdout_limit: u64,
        deadline: Option<Instant>,
        entry: Entry,
        meter: Arc<AtomicU64>,
    ) -> Result<Running, Fault> {
        let command: Vec<String> = command
            .iter()
            .map(|part| part.to_string_lossy().into_owned())
            .collect();
        let arguments = command[1..].to_vec();
        let files = Arc::clone(&self.files);
        let (sender, receiver) = mpsc::channel();
        let label = name.to_string();
        // The search applies its own limits to the resident size less the offset, which `track` keeps current.
        let base_kib = resident_kib().unwrap_or(0);
        let lane_base = self.lane_meter.load(Ordering::Acquire);
        let external = Arc::new(External::default());
        external.offset_kib.store(base_kib, Ordering::Release);
        external
            .memory_kib
            .store(self.shared_kib, Ordering::Release);
        let controls = Arc::clone(&external);
        let stop = Arc::clone(&external.stop);
        let counted = Arc::clone(&meter);
        let log_bytes = supervisor.limits.log_bytes;
        std::thread::Builder::new()
            .name(format!("{THREAD_PREFIX}{name}"))
            .stack_size(STACK_BYTES)
            .spawn(move || {
                let mut stdout = Capped::new(stdout_limit);
                let mut stderr = Capped::new(log_bytes);
                let mut input = std::io::Cursor::new(stdin);
                let read =
                    |path: &str, limit: Option<u64>| Self::read(&files, Path::new(path), limit);
                let write = |path: &Path, bytes: &[u8]| std::fs::write(path, bytes);
                let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let mut io = Io {
                        stdin: &mut input,
                        stdout: &mut stdout,
                        stderr: &mut stderr,
                        read: &read,
                        write: &write,
                    };
                    fang_models::cli_io::with_stop(stop, || {
                        fang_models::cli_io::with_meter(meter, || {
                            fang_saturation::portfolio::with_external(controls, || {
                                entry(arguments, &mut io)
                            })
                        })
                    })
                }));
                // The producer's memory is released once it returned or unwound: it holds nothing by its count.
                counted.store(0, Ordering::Release);
                let done = match result {
                    Ok(code) => Done {
                        code,
                        over: stdout.over || stderr.over,
                        stdout: stdout.bytes,
                        stderr: stderr.bytes,
                    },
                    Err(payload) => Done {
                        code: 101,
                        stdout: Vec::new(),
                        stderr: format!(
                            "thread '{label}' panicked: {}\n",
                            panic_text(payload.as_ref())
                        )
                        .into_bytes(),
                        over: false,
                    },
                };
                let _ = sender.send(done);
            })
            .map_err(Fault::from)?;
        Ok(Running {
            name: name.to_string(),
            command,
            receiver,
            external,
            base_kib,
            lane_base,
            started: Instant::now(),
            started_seconds: supervisor.started.elapsed().as_secs_f64(),
            stdout_limit,
            deadline,
        })
    }

    /// The stage record of a producer thread that ended (`done`) or that the launcher stopped waiting for.
    fn record(
        supervisor: &Supervisor,
        running: &Running,
        done: Option<&Done>,
        classification: &str,
    ) -> StageRecord {
        let digest = |bytes: &[u8]| Some(fang_hash::sha256_hex(bytes));
        StageRecord {
            stage: running.name.clone(),
            command: running.command.clone(),
            started_seconds: running.started_seconds,
            stdout: "in process".to_string(),
            stderr: "in process".to_string(),
            classification: classification.to_string(),
            exit_code: done.map(|done| i32::from(done.code)),
            stream_byte_limits: (running.stdout_limit, supervisor.limits.log_bytes),
            environment: None,
            pid: Some(std::process::id()),
            terminated_owned_pids: Some(Vec::new()),
            elapsed_seconds: running.started.elapsed().as_secs_f64(),
            peak_adapter_tree_rss_kib: supervisor.peak_kib,
            children_user_seconds: 0.0,
            children_system_seconds: 0.0,
            stdout_bytes: done.map(|done| done.stdout.len() as u64),
            stdout_sha256: done.and_then(|done| digest(&done.stdout)),
            stdout_hash_status: done.map(|_| "complete".to_string()),
            stderr_bytes: done.map(|done| done.stderr.len() as u64),
            stderr_sha256: done.and_then(|done| digest(&done.stderr)),
            stderr_hash_status: done.map(|_| "complete".to_string()),
        }
    }

    /// Record a thread that ended and give its output, or the failure its output limits give.
    fn finish(
        supervisor: &mut Supervisor,
        running: &Running,
        done: Done,
    ) -> Result<StageOutput, Fault> {
        let oversized = done.over
            || done.stdout.len() as u64 > running.stdout_limit
            || done.stderr.len() as u64 > supervisor.limits.log_bytes;
        let classification = if oversized {
            "ResourceOut"
        } else if done.code == 0 {
            "completed"
        } else {
            "nonzero-exit"
        };
        let record = Self::record(supervisor, running, Some(&done), classification);
        supervisor.records.push(record.clone());
        if oversized {
            return Err(Failure::new(
                Status::ResourceOut,
                "Child stdout/stderr byte limit reached",
                running.name.as_str(),
            )
            .into());
        }
        Ok(StageOutput {
            record,
            stdout: done.stdout,
            stderr: done.stderr,
        })
    }

    /// Keep the search's offset current (`External::offset_kib`): the resident size when the thread started, less the bytes the lane producer counted then, plus the bytes it counts now. An ended lane producer counts nothing, since the allocator returns most of what it held; keeping the lane's peak instead let an in-process search grow by up to that peak beyond the process path's search before it pruned.
    fn track(&self, running: &Running) {
        let counted_kib = self.lane_meter.load(Ordering::Acquire) / 1024;
        running.external.offset_kib.store(
            running
                .base_kib
                .saturating_sub(running.lane_base / 1024)
                .saturating_add(counted_kib),
            Ordering::Release,
        );
        if self.lane_released() {
            running
                .external
                .lane_released
                .store(true, Ordering::Release);
        }
    }

    fn lane_released(&self) -> bool {
        self.lane
            .as_ref()
            .is_some_and(|s| s.done && !s.stop && !s.abandoned && s.running.is_none())
    }

    /// Record a thread the launcher stops waiting for; it ends at its own limit and its result is never read.
    fn abandon(supervisor: &mut Supervisor, running: &Running, fault: Fault) -> Fault {
        // Every producer stops at its next deadline test (`fang_models::cli_io::past`, the search's poll); its result
        // is never read. After a memory stop the next stage waits a bounded time for the thread to end, so that it
        // does not start beside the memory it held: at most `MEMORY_WAIT`, within the deadline less the supervisor's
        // reserve, and not after a cancellation.
        running.external.stop.store(true, Ordering::Release);
        let status = fault.status();
        if status == Status::MemoryOut {
            let reserve = Duration::from_millis(150);
            let end = supervisor
                .deadline()
                .checked_sub(reserve)
                .unwrap_or_else(Instant::now)
                .min(Instant::now() + MEMORY_WAIT);
            while !supervisor.cancelled() {
                let Some(left) = end.checked_duration_since(Instant::now()) else {
                    break;
                };
                if !matches!(
                    running.receiver.recv_timeout(left.min(POLL)),
                    Err(RecvTimeoutError::Timeout)
                ) {
                    break;
                }
            }
        }
        let record = Self::record(supervisor, running, None, status.name());
        supervisor.records.push(record);
        fault
    }

    /// The process guard: the resident size against the command's memory limit.
    fn memory(supervisor: &mut Supervisor, stage: &str) -> Result<(), Failure> {
        let Some(used) = resident_kib() else {
            return Ok(());
        };
        supervisor.peak_kib = supervisor.peak_kib.max(used);
        if used > supervisor.limits.memory_mib * 1024 {
            return Err(Failure::new(
                Status::MemoryOut,
                "Sampled process RSS limit reached",
                stage,
            ));
        }
        Ok(())
    }

    /// Run one stage in process: as `Supervisor::run` for a child, with the same deadline, cancellation, memory,
    /// output-limit and lane-stop rules, and a stage record in `supervisor.records`.
    pub fn run_stage(
        &mut self,
        supervisor: &mut Supervisor,
        name: &str,
        command: &[OsString],
        stdin: Option<&Path>,
        stdout_limit: Option<u64>,
        entry: Entry,
    ) -> Result<StageOutput, Fault> {
        supervisor.check(name, 0.15)?;
        let stdin = match stdin {
            Some(path) => Self::read(&self.files, path, None).map_err(Fault::at(path))?,
            None => Vec::new(),
        };
        let limit = stdout_limit.unwrap_or(supervisor.limits.log_bytes);
        let meter = Arc::new(AtomicU64::new(0));
        let running = self.spawn(supervisor, name, command, stdin, limit, None, entry, meter)?;
        self.next_tree = Instant::now();
        loop {
            match running.receiver.recv_timeout(POLL) {
                Ok(done) => return Self::finish(supervisor, &running, done),
                Err(RecvTimeoutError::Disconnected) => {
                    let failure = Failure::new(
                        Status::Error,
                        "Producer thread ended without a result",
                        name,
                    );
                    return Err(Self::abandon(supervisor, &running, failure.into()));
                }
                Err(RecvTimeoutError::Timeout) => {}
            }
            // The supervisor's rounds: deadline and cancellation with its 0.15 s reserve, memory, and the run
            // directory's size.
            if let Err(failure) = supervisor.check(name, 0.15) {
                return Err(Self::abandon(supervisor, &running, failure.into()));
            }
            if let Err(failure) = Self::memory(supervisor, name) {
                return Err(Self::abandon(supervisor, &running, failure.into()));
            }
            if let Err(fault) = self.sample_tree(supervisor) {
                return Err(Self::abandon(supervisor, &running, fault));
            }
            self.tend(supervisor)?;
            self.track(&running);
            if self.stoppable && self.lane_stopped_main() {
                self.lane_stops += 1;
                let failure = Failure::new(Status::Timeout, LANE_STOP, name);
                return Err(Self::abandon(supervisor, &running, failure.into()));
            }
        }
    }

    /// The run directory's size against its limit, every `TREE_POLL` while a stage or the lane is waited for.
    fn sample_tree(&mut self, supervisor: &Supervisor) -> Result<(), Fault> {
        let now = Instant::now();
        if now < self.next_tree {
            return Ok(());
        }
        self.next_tree = now + TREE_POLL;
        supervisor.tree_bytes(&self.root).map(|_| ())
    }

    /// `Supervisor::start_lane`, in process.
    pub fn start_lane(
        &mut self,
        supervisor: &mut Supervisor,
        lane: Box<dyn Lane>,
    ) -> Result<(), Fault> {
        self.stop_lane(supervisor);
        self.lane = Some(LaneState {
            lane,
            running: None,
            stop: false,
            done: false,
            abandoned: false,
        });
        self.tend(supervisor)
    }

    /// `Supervisor::lane_stopped_main`.
    pub fn lane_stopped_main(&self) -> bool {
        self.lane.as_ref().is_some_and(|state| state.stop)
    }

    pub fn lane_active(&self) -> bool {
        self.lane
            .as_ref()
            .is_some_and(|state| !state.stop && (state.running.is_some() || !state.done))
    }

    /// `Supervisor::resume_lane`.
    pub fn resume_lane(&mut self) {
        if let Some(state) = self.lane.as_mut() {
            state.stop = false;
        }
    }

    /// `Supervisor::set_stoppable`.
    pub fn set_stoppable(&mut self, stoppable: bool) {
        self.stoppable = stoppable;
    }

    /// `Supervisor::lane_stops`.
    pub fn lane_stops(&self) -> u64 {
        self.lane_stops
    }

    /// `Supervisor::record_lane_stop`.
    pub fn record_lane_stop(&mut self) {
        self.lane_stops += 1;
    }

    /// Judge a lane thread that ended or passed its deadline and start the next lane stage, until one runs, the
    /// lane is done, or it asked for a stop (`Supervisor::tend_lane`).
    pub fn tend(&mut self, supervisor: &mut Supervisor) -> Result<(), Fault> {
        let Some(mut state) = self.lane.take() else {
            return Ok(());
        };
        loop {
            if state.stop {
                break;
            }
            let Some(running) = state.running.as_ref() else {
                if state.done {
                    if state.lane.stop_at().is_some_and(|at| Instant::now() >= at) {
                        state.stop = true;
                    }
                    break;
                }
                let Some(stage) = state.lane.next() else {
                    state.done = true;
                    break;
                };
                let executable = PathBuf::from(&stage.command[0]);
                // As `Supervisor::launch`: no lane stage starts within the reserve or after a cancellation.
                let started = match (self.entry(&executable), supervisor.check(&stage.name, 0.15)) {
                    (_, Err(failure)) => Err(failure.into()),
                    (Some(entry), Ok(())) => {
                        let limit = stage.stdout_limit.unwrap_or(supervisor.limits.log_bytes);
                        // A new lane stage counts from zero on a meter of its own, which a thread abandoned before it cannot reset.
                        self.lane_meter = Arc::new(AtomicU64::new(0));
                        self.spawn(
                            supervisor,
                            &stage.name,
                            &stage.command,
                            Vec::new(),
                            limit,
                            Some(stage.deadline),
                            entry,
                            Arc::clone(&self.lane_meter),
                        )
                    }
                    (None, Ok(())) => Err(Fault::Value(format!(
                        "Lane stage is not an in-process producer: {}",
                        executable.display()
                    ))),
                };
                match started {
                    Ok(running) => state.running = Some(running),
                    Err(fault) => state.stop = state.lane.ended(Err(fault)),
                }
                continue;
            };
            let output = match running.receiver.try_recv() {
                Ok(done) => Self::finish(supervisor, running, done),
                Err(TryRecvError::Disconnected) => {
                    state.abandoned = true;
                    let failure = Failure::new(
                        Status::Error,
                        "Producer thread ended without a result",
                        running.name.as_str(),
                    );
                    Err(Self::abandon(supervisor, running, failure.into()))
                }
                Err(TryRecvError::Empty) => {
                    if running
                        .deadline
                        .is_none_or(|deadline| Instant::now() < deadline)
                    {
                        break;
                    }
                    let failure = Failure::new(
                        Status::Timeout,
                        "Lane stage deadline reached",
                        running.name.as_str(),
                    );
                    state.abandoned = true;
                    Err(Self::abandon(supervisor, running, failure.into()))
                }
            };
            state.running = None;
            state.stop = state.lane.ended(output);
        }
        self.lane = Some(state);
        Ok(())
    }

    /// `Supervisor::wait_lane`: tend the lane until it asks for a stop, has nothing left, or the deadline, a
    /// cancellation or the process guard ends the wait.
    pub fn wait_lane(&mut self, supervisor: &mut Supervisor) -> Result<(), Fault> {
        self.next_tree = Instant::now();
        loop {
            supervisor.check("lane-wait", 0.15)?;
            self.tend(supervisor)?;
            if !self.lane_active() {
                return Ok(());
            }
            Self::memory(supervisor, "lane-wait")?;
            self.sample_tree(supervisor)?;
            if let Some(running) = self.lane.as_ref().and_then(|state| state.running.as_ref()) {
                // Wake as soon as the lane thread ends, at most one poll later.
                if let Ok(done) = running.receiver.recv_timeout(POLL) {
                    let state = self.lane.as_mut().expect("lane checked above");
                    let running = state.running.take().expect("running checked above");
                    let output = Self::finish(supervisor, &running, done);
                    state.stop = state.lane.ended(output);
                }
            } else {
                std::thread::sleep(POLL);
            }
        }
    }

    /// `Supervisor::stop_lane`: record a running lane thread as stopped and drop the lane. Returns whether one ran.
    pub fn stop_lane(&mut self, supervisor: &mut Supervisor) -> bool {
        let Some(mut state) = self.lane.take() else {
            return false;
        };
        let Some(running) = state.running.take() else {
            return false;
        };
        running.external.stop.store(true, Ordering::Release);
        let record = Self::record(supervisor, &running, None, "stopped");
        supervisor.records.push(record);
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn producer(path: &str, entry: Entry) -> InProc {
        quiet_producer_panics();
        InProc {
            entries: vec![(PathBuf::from(path), entry)],
            files: Arc::new(RwLock::new(HashMap::new())),
            shared_kib: 0,
            lane_meter: Arc::new(AtomicU64::new(0)),
            root: {
                static ROOTS: std::sync::atomic::AtomicUsize =
                    std::sync::atomic::AtomicUsize::new(0);
                let root = std::env::temp_dir().join(format!(
                    "fang-inproc-root-{}-{}",
                    std::process::id(),
                    ROOTS.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
                ));
                let _ = std::fs::remove_dir_all(&root);
                std::fs::create_dir_all(&root).unwrap();
                root
            },
            next_tree: Instant::now(),
            lane: None,
            stoppable: false,
            lane_stops: 0,
        }
    }

    fn supervisor() -> Supervisor {
        Supervisor::new(fang_supervisor::Limits::default(), None).unwrap()
    }

    fn command(parts: &[&str]) -> Vec<OsString> {
        parts.iter().map(OsString::from).collect()
    }

    fn echo(arguments: Vec<String>, io: &mut Io) -> u8 {
        let bytes = (io.read)(&arguments[0], None).unwrap_or_default();
        let _ = io.stdout.write_all(&bytes);
        let _ = writeln!(io.stderr, "candidate");
        0
    }

    fn boom(_: Vec<String>, _: &mut Io) -> u8 {
        panic!("boom")
    }

    fn slow(_: Vec<String>, _: &mut Io) -> u8 {
        std::thread::sleep(Duration::from_secs(2));
        0
    }

    #[test]
    fn a_producer_reads_sealed_files_from_memory_and_its_stage_is_recorded() {
        let mut inproc = producer("/pinned/producer", echo);
        let mut supervisor = supervisor();
        let path = std::env::temp_dir().join(format!("fang-inproc-test-{}", std::process::id()));
        let snapshot = inproc.seal(&path, b"cnf(a,axiom,p).").unwrap();
        assert!(inproc.seal(&path, b"other").is_err());
        assert!(!path.exists());
        assert!(inproc.holds(&snapshot));
        let entry = inproc.entry(Path::new("/pinned/producer")).unwrap();
        let argument = path.display().to_string();
        let output = inproc
            .run_stage(
                &mut supervisor,
                "produce",
                &command(&["/pinned/producer", &argument]),
                None,
                None,
                entry,
            )
            .unwrap();
        assert_eq!(output.stdout, b"cnf(a,axiom,p).");
        assert_eq!(output.stderr, b"candidate\n");
        assert_eq!(output.record.exit_code, Some(0));
        assert_eq!(output.record.classification, "completed");
        assert_eq!(supervisor.records.len(), 1);
        assert_eq!(supervisor.records[0].stdout, "in process");
    }

    #[test]
    fn a_panic_is_that_stage_failing_and_a_deadline_stops_the_wait() {
        let mut inproc = producer("/pinned/producer", boom);
        let mut supervisor = supervisor();
        let output = inproc
            .run_stage(
                &mut supervisor,
                "produce",
                &command(&["/pinned/producer"]),
                None,
                None,
                boom,
            )
            .unwrap();
        assert_eq!(output.record.exit_code, Some(101));
        assert_eq!(output.record.classification, "nonzero-exit");
        assert!(String::from_utf8_lossy(&output.stderr).contains("panicked: boom"));
        supervisor.set_deadline(Instant::now() + Duration::from_millis(400));
        let started = Instant::now();
        let fault = inproc
            .run_stage(
                &mut supervisor,
                "slow",
                &command(&["/pinned/producer"]),
                None,
                None,
                slow,
            )
            .err()
            .expect("the stage fails");
        assert_eq!(fault.status(), Status::Timeout);
        assert!(started.elapsed() < Duration::from_secs(1));
        assert_eq!(supervisor.records.last().unwrap().classification, "Timeout");
    }

    #[test]
    fn output_over_its_limit_is_resource_out() {
        let mut inproc = producer("/pinned/producer", echo);
        let mut supervisor = supervisor();
        let path = std::env::temp_dir().join(format!("fang-inproc-limit-{}", std::process::id()));
        inproc.seal(&path, &[b'x'; 64]).unwrap();
        let argument = path.display().to_string();
        let fault = inproc
            .run_stage(
                &mut supervisor,
                "produce",
                &command(&["/pinned/producer", &argument]),
                None,
                Some(10),
                echo,
            )
            .err()
            .expect("the stage fails");
        assert_eq!(fault.status(), Status::ResourceOut);
    }

    use fang_supervisor::LaneStage;
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Stub producers for the lane tests: one returns at once, one runs until stopped (at most 5 s) and counts its
    /// stops.
    static STOPPED: AtomicUsize = AtomicUsize::new(0);

    fn quick(_: Vec<String>, _: &mut Io) -> u8 {
        0
    }

    fn spin(_: Vec<String>, _: &mut Io) -> u8 {
        let end = Instant::now() + Duration::from_secs(5);
        while !fang_models::cli_io::past(end) {
            std::thread::sleep(Duration::from_millis(1));
        }
        if fang_models::cli_io::stopped() {
            STOPPED.fetch_add(1, Ordering::SeqCst);
        }
        2
    }

    fn producers() -> InProc {
        let mut inproc = producer("/pinned/quick", quick);
        inproc.entries.push((PathBuf::from("/pinned/spin"), spin));
        inproc
    }

    /// A lane of the given stages; `ended` records each stage's outcome, and `stop` is what it answers.
    struct StubLane {
        stages: Vec<LaneStage>,
        ended: Arc<Mutex<Vec<Result<i32, Status>>>>,
        stop: bool,
    }

    impl Lane for StubLane {
        fn next(&mut self) -> Option<LaneStage> {
            self.stages.pop()
        }

        fn ended(&mut self, output: Result<StageOutput, Fault>) -> bool {
            let row = output
                .map(|output| output.record.exit_code.unwrap_or(-1))
                .map_err(|fault| fault.status());
            self.ended.lock().unwrap().push(row);
            self.stop
        }
    }

    fn stage(executable: &str, deadline: Duration) -> LaneStage {
        LaneStage {
            name: format!("lane-{}", executable.trim_start_matches("/pinned/")),
            command: vec![OsString::from(executable)],
            directory: std::env::temp_dir().join("unused"),
            environment: None,
            stdout_limit: None,
            deadline: Instant::now() + deadline,
        }
    }

    fn wait_for(count: usize) -> bool {
        let end = Instant::now() + Duration::from_secs(2);
        while Instant::now() < end {
            if STOPPED.load(Ordering::SeqCst) >= count {
                return true;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        false
    }

    #[test]
    fn the_lane_runs_its_stages_judges_them_and_stops_a_late_one() {
        let mut inproc = producers();
        let mut supervisor = supervisor();
        let ended = Arc::new(Mutex::new(Vec::new()));
        let before = STOPPED.load(Ordering::SeqCst);
        let lane = StubLane {
            // Popped from the end: the quick stage first, then the spinning one with a 100 ms deadline.
            stages: vec![
                stage("/pinned/spin", Duration::from_millis(100)),
                stage("/pinned/quick", Duration::from_secs(5)),
            ],
            ended: Arc::clone(&ended),
            stop: false,
        };
        inproc.start_lane(&mut supervisor, Box::new(lane)).unwrap();
        inproc.wait_lane(&mut supervisor).unwrap();
        assert_eq!(*ended.lock().unwrap(), vec![Ok(0), Err(Status::Timeout)]);
        assert!(!inproc.lane_active());
        assert!(!inproc.lane_released());
        // The late stage's thread saw its stop and ended.
        assert!(wait_for(before + 1));
        let names: Vec<&str> = supervisor
            .records
            .iter()
            .map(|record| record.stage.as_str())
            .collect();
        assert_eq!(names, ["lane-quick", "lane-spin"]);
        assert_eq!(supervisor.records[1].classification, "Timeout");
    }

    #[test]
    fn a_lane_result_stops_the_main_stage_and_its_thread() {
        let mut inproc = producers();
        let mut supervisor = supervisor();
        let ended = Arc::new(Mutex::new(Vec::new()));
        let before = STOPPED.load(Ordering::SeqCst);
        let lane = StubLane {
            stages: vec![stage("/pinned/quick", Duration::from_secs(5))],
            ended: Arc::clone(&ended),
            stop: true,
        };
        inproc.start_lane(&mut supervisor, Box::new(lane)).unwrap();
        inproc.set_stoppable(true);
        let started = Instant::now();
        let fault = inproc
            .run_stage(
                &mut supervisor,
                "produce",
                &command(&["/pinned/spin"]),
                None,
                None,
                spin,
            )
            .err()
            .expect("the lane stops the main stage");
        assert_eq!(fault.status(), Status::Timeout);
        assert_eq!(fault.reason(), LANE_STOP);
        assert_eq!(inproc.lane_stops(), 1);
        assert!(started.elapsed() < Duration::from_secs(2));
        assert!(wait_for(before + 1));
        // A lane stopped while its stage runs stops that thread too.
        let lane = StubLane {
            stages: vec![stage("/pinned/spin", Duration::from_secs(5))],
            ended,
            stop: false,
        };
        let before = STOPPED.load(Ordering::SeqCst);
        inproc.start_lane(&mut supervisor, Box::new(lane)).unwrap();
        assert!(inproc.stop_lane(&mut supervisor));
        assert!(wait_for(before + 1));
        assert_eq!(supervisor.records.last().unwrap().classification, "stopped");
    }

    #[test]
    fn the_process_guard_ends_a_stage_as_memory_out_and_stops_its_thread() {
        let mut inproc = producers();
        let mut supervisor = supervisor();
        supervisor.limits.memory_mib = 1;
        let before = STOPPED.load(Ordering::SeqCst);
        let fault = inproc
            .run_stage(
                &mut supervisor,
                "produce",
                &command(&["/pinned/spin"]),
                None,
                None,
                spin,
            )
            .err()
            .expect("the guard stops the stage");
        assert_eq!(fault.status(), Status::MemoryOut);
        // The guard waited for the thread to end before returning.
        assert!(STOPPED.load(Ordering::SeqCst) > before);
    }

    #[test]
    fn the_wait_after_a_memory_stop_ends_before_the_deadline_and_on_cancellation() {
        // `slow` ignores its stop, so only the bound ends the wait.
        let mut inproc = producer("/pinned/slow", slow);
        let mut supervisor = supervisor();
        supervisor.limits.memory_mib = 1;
        supervisor.set_deadline(Instant::now() + Duration::from_millis(400));
        let started = Instant::now();
        let fault = inproc
            .run_stage(
                &mut supervisor,
                "produce",
                &command(&["/pinned/slow"]),
                None,
                None,
                slow,
            )
            .err()
            .expect("the guard stops the stage");
        assert_eq!(fault.status(), Status::MemoryOut);
        assert!(started.elapsed() < Duration::from_millis(350));
        let mut supervisor = self::supervisor();
        supervisor.limits.memory_mib = 1;
        let running = inproc
            .spawn(
                &supervisor,
                "produce",
                &command(&["/pinned/slow"]),
                Vec::new(),
                1 << 20,
                None,
                slow,
                Arc::new(AtomicU64::new(0)),
            )
            .unwrap();
        supervisor.cancel_token().cancel();
        let started = Instant::now();
        let failure = Failure::new(Status::MemoryOut, "test", "produce");
        let fault = InProc::abandon(&mut supervisor, &running, failure.into());
        assert_eq!(fault.status(), Status::MemoryOut);
        assert!(started.elapsed() < Duration::from_millis(100));
    }

    fn counter(_: Vec<String>, _: &mut Io) -> u8 {
        fang_models::cli_io::count(7 << 20);
        0
    }

    #[test]
    fn the_search_offset_follows_the_lane_s_current_count() {
        let mut inproc = producers();
        inproc
            .entries
            .push((PathBuf::from("/pinned/counter"), counter));
        let mut supervisor = supervisor();
        // A lane producer publishes its count on the lane's meter.
        let lane = StubLane {
            stages: vec![stage("/pinned/counter", Duration::from_secs(5))],
            ended: Arc::new(Mutex::new(Vec::new())),
            stop: false,
        };
        inproc.start_lane(&mut supervisor, Box::new(lane)).unwrap();
        inproc.wait_lane(&mut supervisor).unwrap();
        // The ended producer counts nothing.
        assert_eq!(inproc.lane_meter.load(Ordering::Acquire), 0);
        assert!(inproc.lane_released());
        // A stage started beside a lane producer that counts 7 MiB follows the lane's count from then on; once that producer ends, the offset is 7 MiB below the resident size at the start.
        inproc.lane_meter.store(7 << 20, Ordering::Release);
        let running = inproc
            .spawn(
                &supervisor,
                "produce",
                &command(&["/pinned/quick"]),
                Vec::new(),
                1 << 20,
                None,
                quick,
                Arc::new(AtomicU64::new(0)),
            )
            .unwrap();
        let offset = |running: &Running| running.external.offset_kib.load(Ordering::Acquire);
        let base = running.base_kib;
        assert!(base > 7168);
        assert_eq!(offset(&running), base);
        inproc.lane_meter.store(9 << 20, Ordering::Release);
        inproc.track(&running);
        assert_eq!(offset(&running), base + 2048);
        assert!(running.external.lane_released.load(Ordering::Acquire));
        inproc.lane_meter.store(1 << 20, Ordering::Release);
        inproc.track(&running);
        assert_eq!(offset(&running), base - 6144);
        inproc.lane_meter.store(0, Ordering::Release);
        inproc.track(&running);
        assert_eq!(offset(&running), base - 7168);
        inproc.lane_meter.store(12 << 20, Ordering::Release);
        inproc.track(&running);
        assert_eq!(offset(&running), base + 5120);
        assert_eq!(running.external.memory_kib.load(Ordering::Acquire), 0);
    }

    static NAMED_DONE: AtomicUsize = AtomicUsize::new(0);

    fn named(arguments: Vec<String>, io: &mut Io) -> u8 {
        let code = fang_saturation::producers::signed_named::run(arguments, io);
        NAMED_DONE.fetch_add(1, Ordering::SeqCst);
        code
    }

    #[test]
    fn a_real_search_stops_when_the_launcher_stops_waiting() {
        // Unprovable and endless for the saturation search: the conjecture's atom occurs nowhere else, and the axioms
        // build ever more terms.
        let input = b"fof(a,axiom,p(a)). fof(f,axiom,![X]:(p(X)=>p(f(X)))). \
                      fof(h,axiom,![X]:(p(X)=>p(h(X)))). fof(c,conjecture,q).";
        for workers in ["1", "2"] {
            let mut inproc = producer("/pinned/named", named);
            let mut supervisor = supervisor();
            let directory = std::env::temp_dir().join(format!(
                "fang-inproc-search-{}-{workers}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&directory);
            std::fs::create_dir_all(&directory).unwrap();
            let source = directory.join("input.p");
            inproc.seal(&source, input).unwrap();
            let stats = directory.join("stats.json").display().to_string();
            let mut parts = vec![
                "/pinned/named",
                "--search",
                "v3",
                "--time-limit",
                "30",
                "--memory-mib",
                "1024",
            ];
            if workers == "2" {
                parts.extend([
                    "--set",
                    "parallel_workers=2",
                    "--set",
                    "parallel_cpu_ms=100000",
                    "--stats",
                    &stats,
                ]);
            }
            parts.extend(["--goal", "0"]);
            let before = NAMED_DONE.load(Ordering::SeqCst);
            supervisor.set_deadline(Instant::now() + Duration::from_millis(800));
            let fault = inproc
                .run_stage(
                    &mut supervisor,
                    "produce",
                    &command(&parts),
                    Some(&source),
                    None,
                    named,
                )
                .err()
                .expect("the deadline ends the wait");
            assert_eq!(fault.status(), Status::Timeout);
            let end = Instant::now() + Duration::from_secs(3);
            while NAMED_DONE.load(Ordering::SeqCst) == before && Instant::now() < end {
                std::thread::sleep(Duration::from_millis(5));
            }
            assert!(
                NAMED_DONE.load(Ordering::SeqCst) > before,
                "workers {workers}"
            );
            let _ = std::fs::remove_dir_all(&directory);
        }
    }
}
