// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Bounded parallel refutation search. Workers share one deadline, process RSS
//! limit and sampled CPU budget. The command supervisor remains the hard limit.

use crate::options::Options;
use crate::search::Limits;
use crate::stats::Json;
use std::cell::RefCell;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Stop {
    Running,
    Candidate,
    Failure,
    Time,
    Memory,
    Cpu,
    Accounting,
}

impl Stop {
    fn from_byte(value: u8) -> Self {
        match value {
            0 => Self::Running,
            1 => Self::Candidate,
            2 => Self::Failure,
            3 => Self::Time,
            4 => Self::Memory,
            5 => Self::Cpu,
            _ => Self::Accounting,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Running => "exhausted",
            Self::Candidate => "candidate",
            Self::Failure => "worker failure",
            Self::Time => "time limit",
            Self::Memory => "memory limit",
            Self::Cpu => "parallel CPU limit",
            Self::Accounting => "parallel resource accounting unavailable",
        }
    }
}

struct Budget {
    stop: AtomicU8,
    winner: AtomicUsize,
    cpu_ns: AtomicU64,
    cpu_limit_ns: u64,
    deadline: Instant,
    /// Resident memory above which the pass stops: the search budget, 85 percent of the producer's memory.
    memory_kib: u64,
    /// Raised each time memory pressure (`Budget::pressure`) passes `PRUNE_PRESSURE`, and again after each further
    /// `PRUNE_STEP`; each lane relieves its storage once per raise (`prune_requested`).
    prune_epoch: AtomicU64,
    /// The pressure at the last raise, 0 once pressure has fallen two `PRUNE_STEP`s below `PRUNE_PRESSURE`.
    pruned_at: AtomicU64,
    /// The caller's controls when this search runs as a thread of a larger process (`External`).
    external: Option<Arc<External>>,
    /// The largest resident size in KiB the polls read, and the one that stopped the pass on memory (0 if none).
    rss_peak_kib: AtomicU64,
    memory_stop_kib: AtomicU64,
}

/// Controls a caller that runs this search inside its own process sets for it (the launcher's single-process --casc):
/// a stop, the resident memory in KiB that is not the search's own (`offset_kib`), and a bound in KiB on the
/// process's resident size (`memory_kib`, none while 0). The search's memory limits, the process path's, then apply to
/// the resident size less the offset, and the bound to the resident size itself. In a process of its own the search
/// has none and behaves as before.
#[derive(Debug, Default)]
pub struct External {
    pub stop: Arc<AtomicBool>,
    /// The caller finished every model task and no longer needs its worker.
    pub lane_released: AtomicBool,
    pub offset_kib: AtomicU64,
    pub memory_kib: AtomicU64,
}

impl External {
    /// The resident size `used` less the offset, and whether `used` passes the bound.
    fn own(&self, used: u64) -> (u64, bool) {
        let bound = self.memory_kib.load(Ordering::Acquire);
        (
            used.saturating_sub(self.offset_kib.load(Ordering::Acquire)),
            bound > 0 && used > bound,
        )
    }
}

thread_local! {
    /// The controls of the producer call on this thread, which every parallel pass it starts takes.
    static EXTERNAL: RefCell<Option<Arc<External>>> = const { RefCell::new(None) };
}

/// The search's own share of the process's resident size `used` in KiB on this thread, and whether `used` passes the
/// caller's bound: `used` itself and false unless a caller set controls (`External`, from the parallel pass's budget
/// or the producer thread).
pub(crate) fn own_memory_kib(used: u64) -> (u64, bool) {
    CONTEXT
        .with(|slot| {
            if let Some(external) = slot
                .borrow()
                .as_ref()
                .and_then(|context| context.budget.external.as_ref())
            {
                return Some(external.own(used));
            }
            EXTERNAL.with(|slot| slot.borrow().as_ref().map(|external| external.own(used)))
        })
        .unwrap_or((used, false))
}

/// Run `call` with `external` as the controls of every parallel pass it starts on this thread.
pub fn with_external<T>(external: Arc<External>, call: impl FnOnce() -> T) -> T {
    let old = EXTERNAL.with(|slot| slot.replace(Some(external)));
    let result = call();
    EXTERNAL.with(|slot| *slot.borrow_mut() = old);
    result
}

impl Budget {
    /// Whether the process's resident size `used` in KiB passes the search budget, or the caller's bound.
    fn over_memory(&self, used: u64) -> bool {
        let (own, bound) = self.own(used);
        bound || own > self.memory_kib
    }

    /// How close the resident size `used` in KiB is to the nearer of the search budget and the caller's bound, in
    /// thousandths of that limit.
    fn pressure(&self, used: u64) -> u64 {
        let (own, _) = self.own(used);
        let bound = self
            .external
            .as_ref()
            .map_or(0, |external| external.memory_kib.load(Ordering::Acquire));
        pressure(own, self.memory_kib, used, bound)
    }

    fn own(&self, used: u64) -> (u64, bool) {
        self.external
            .as_ref()
            .map_or((used, false), |external| external.own(used))
    }

    /// The process memory guard: above the search budget or the caller's bound the pass stops; above nine tenths of
    /// either every lane is asked to relieve its storage. Both depend on timing, and act only under real memory
    /// pressure: each slice already relieves its storage on its own estimate.
    fn guard_memory(&self, used: u64) {
        if !self.stop_on_memory(used) {
            self.request_prune(self.pressure(used));
        }
    }

    /// Stop the pass on memory when the resident size `used` passes the budget or the caller's bound; record the
    /// largest size read and the one that stopped the pass.
    fn stop_on_memory(&self, used: u64) -> bool {
        self.rss_peak_kib.fetch_max(used, Ordering::AcqRel);
        if !self.over_memory(used) {
            return false;
        }
        let _ = self
            .memory_stop_kib
            .compare_exchange(0, used, Ordering::AcqRel, Ordering::Acquire);
        self.stop(Stop::Memory);
        true
    }

    fn externally_stopped(&self) -> bool {
        self.external
            .as_ref()
            .is_some_and(|external| external.stop.load(Ordering::Acquire))
    }
}

impl Budget {
    fn state(&self) -> Stop {
        Stop::from_byte(self.stop.load(Ordering::Acquire))
    }

    fn stop(&self, reason: Stop) {
        // Cleanup is inside the budget too. A candidate does not disable the time and CPU limits, but a memory stop
        // keeps it: its memory is already spent, and the stop only ends the other lanes.
        let _ =
            self.stop.fetch_update(
                Ordering::AcqRel,
                Ordering::Acquire,
                |old| match Stop::from_byte(old) {
                    Stop::Running => Some(reason as u8),
                    Stop::Candidate => (reason != Stop::Memory).then_some(reason as u8),
                    _ => None,
                },
            );
    }

    /// Ask every lane to relieve its storage when `pressure` passes `PRUNE_PRESSURE`, again after each further
    /// `PRUNE_STEP`, and again after pressure fell two steps below `PRUNE_PRESSURE`: a relief gives memory back, so
    /// the next rise is a new one, and the gap keeps small swings from asking again and again.
    fn request_prune(&self, pressure: u64) {
        if pressure <= PRUNE_PRESSURE - 2 * PRUNE_STEP {
            self.pruned_at.store(0, Ordering::Release);
        }
        if pressure <= PRUNE_PRESSURE {
            return;
        }
        if self
            .pruned_at
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |at| {
                (at == 0 || pressure > at + PRUNE_STEP).then_some(pressure)
            })
            .is_ok()
        {
            self.prune_epoch.fetch_add(1, Ordering::AcqRel);
        }
    }

    fn fail(&self) {
        // A producer failure cannot be hidden by another worker's candidate.
        self.stop.store(Stop::Failure as u8, Ordering::Release);
    }
}

struct Context {
    budget: Arc<Budget>,
    last_cpu_ns: u64,
    polls: u32,
    /// The last prune request this lane has acted on.
    seen_epoch: u64,
}

thread_local! {
    static CONTEXT: RefCell<Option<Context>> = const { RefCell::new(None) };
    static REPORTS: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
    static COMMAND_CPU: RefCell<Option<u64>> = const { RefCell::new(None) };
}

pub(crate) struct CpuScope(Option<u64>);
impl Drop for CpuScope {
    fn drop(&mut self) {
        COMMAND_CPU.with(|used| {
            *used.borrow_mut() = self.0;
        });
    }
}
pub(crate) fn cpu_scope() -> CpuScope {
    CpuScope(COMMAND_CPU.with(|used| used.replace(Some(0))))
}

fn thread_cpu_ns() -> Option<u64> {
    std::fs::read_to_string("/proc/thread-self/schedstat")
        .ok()?
        .split_whitespace()
        .next()?
        .parse()
        .ok()
}

fn process_memory_kib() -> Option<u64> {
    let text = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = text.lines().find(|line| line.starts_with("VmRSS:"))?;
    let mut words = line.split_whitespace();
    (words.next()? == "VmRSS:").then_some(())?;
    let value = words.next()?.parse().ok()?;
    (words.next()? == "kB").then_some(value)
}

/// Memory pressure, in thousandths of the nearer limit, above which the guard asks the lanes to relieve their storage
/// (`Budget::request_prune`), and the further rise after which it asks again. A search outside a parallel pass
/// relieves on the same measure (`memory_pressure`).
pub(crate) const PRUNE_PRESSURE: u64 = 900;
pub(crate) const PRUNE_STEP: u64 = 25;

/// The share `own` KiB of the search budget `limit`, or the resident size `used` KiB of the caller's bound `bound`
/// (none while 0), whichever is larger, in thousandths.
fn pressure(own: u64, limit: u64, used: u64, bound: u64) -> u64 {
    let budget = own.saturating_mul(1000) / limit.max(1);
    if bound == 0 {
        budget
    } else {
        budget.max(used.saturating_mul(1000) / bound)
    }
}

/// Memory pressure on this thread as the process memory guard measures it (`Budget::pressure`), for a search with the
/// memory limit `limit` KiB: its own share of the resident size `used` KiB against `limit`, or `used` against the
/// caller's bound (`External`) when that is nearer.
pub(crate) fn memory_pressure(used: u64, limit: u64) -> u64 {
    let bound = |external: &External| external.memory_kib.load(Ordering::Acquire);
    let bound = CONTEXT
        .with(|slot| {
            slot.borrow()
                .as_ref()
                .and_then(|context| context.budget.external.as_deref().map(bound))
        })
        .or_else(|| EXTERNAL.with(|slot| slot.borrow().as_deref().map(bound)))
        .unwrap_or(0);
    pressure(own_memory_kib(used).0, limit, used, bound)
}

/// Poll only inside a parallel worker. A missing accounting file stops the run.
/// The global CPU sum counts each worker's deltas once, including preparation
/// and certificate reconstruction. It does not count the coordinator/checker.
pub(crate) fn cancelled() -> bool {
    poll(false)
}

/// Whether the process memory guard asked the lanes to prune since this lane last pruned for it.
pub(crate) fn prune_requested() -> bool {
    CONTEXT.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(context) = slot.as_mut() else {
            return false;
        };
        let epoch = context.budget.prune_epoch.load(Ordering::Acquire);
        let requested = epoch > context.seen_epoch;
        context.seen_epoch = epoch;
        requested
    })
}

/// Whether this thread runs a lane of a parallel portfolio, whose poll watches the process memory.
pub(crate) fn in_portfolio() -> bool {
    CONTEXT.with(|slot| slot.borrow().is_some())
}

fn poll(force: bool) -> bool {
    CONTEXT.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(context) = slot.as_mut() else {
            // A search outside a parallel pass stops when its caller asks (`fang_models::cli_io::with_stop`).
            return fang_models::cli_io::stopped();
        };
        if !force && context.budget.state() != Stop::Running {
            return true;
        }
        if Instant::now() >= context.budget.deadline || context.budget.externally_stopped() {
            context.budget.stop(Stop::Time);
        }
        context.polls = context.polls.wrapping_add(1);
        if !force && !context.polls.is_multiple_of(64) {
            return context.budget.state() != Stop::Running;
        }
        if force {
            // Linux updates schedstat at scheduling boundaries. A positive
            // sleep forces a deschedule even without another runnable thread;
            // short strategies must be charged when their worker exits.
            std::thread::sleep(std::time::Duration::from_nanos(1));
        }
        match thread_cpu_ns().and_then(|now| {
            let delta = now.checked_sub(context.last_cpu_ns)?;
            context.last_cpu_ns = now;
            Some(delta)
        }) {
            Some(delta) => {
                let previous = context
                    .budget
                    .cpu_ns
                    .fetch_update(Ordering::AcqRel, Ordering::Acquire, |value| {
                        Some(value.saturating_add(delta))
                    })
                    .expect("update always succeeds");
                if previous.saturating_add(delta) >= context.budget.cpu_limit_ns {
                    context.budget.stop(Stop::Cpu);
                }
            }
            None => context.budget.stop(Stop::Accounting),
        }
        if Instant::now() >= context.budget.deadline {
            context.budget.stop(Stop::Time);
        }
        match process_memory_kib() {
            Some(used) => context.budget.guard_memory(used),
            None => context.budget.stop(Stop::Accounting),
        }
        context.budget.state() != Stop::Running
    })
}

struct Restore(Option<Context>);
impl Drop for Restore {
    fn drop(&mut self) {
        CONTEXT.with(|slot| {
            *slot.borrow_mut() = self.0.take();
        });
    }
}

fn with_context<T>(budget: Arc<Budget>, call: impl FnOnce() -> T) -> Result<T, ()> {
    let Some(cpu) = thread_cpu_ns() else {
        budget.stop(Stop::Accounting);
        return Err(());
    };
    let old = CONTEXT.with(|slot| {
        slot.replace(Some(Context {
            budget,
            last_cpu_ns: cpu,
            polls: 0,
            seen_epoch: 0,
        }))
    });
    let _restore = Restore(old);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(call));
    // Include the last work interval even when the worker panicked.
    poll(true);
    result.map_err(|_| ())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Continue,
    Candidate,
    Fatal,
}

pub struct Task<T> {
    pub value: T,
    pub verdict: Verdict,
    pub details: String,
}

pub struct Attempt<T> {
    pub index: usize,
    pub lane: usize,
    pub share: u32,
    pub options: String,
    pub started_ms: u64,
    pub ended_ms: u64,
    pub cpu_ns: u64,
    /// Work units the slice used (`crate::work::used`), and its budget when the search has a work budget.
    pub work: u64,
    pub work_limit: Option<u64>,
    pub task: Option<Task<T>>,
}

pub struct Report<T> {
    pub stop: Stop,
    pub winner: Option<usize>,
    pub attempts: Vec<Attempt<T>>,
    pub workers: usize,
    pub started_workers: usize,
    pub cpu_ns: u64,
    pub cpu_limit_ns: u64,
    pub prior_cpu_ns: u64,
    pub memory_kib: u64,
    pub planned: usize,
    pub schedule: String,
    /// Planned delay of the last lane. The first attempt records its actual start.
    pub late_ms: Option<u64>,
    /// The lanes' work budgets (`Options::work_limit`, `Options::late_work_limit`), when set.
    pub work_limit: Option<u64>,
    pub late_work_limit: Option<u64>,
    /// How many times the process memory guard asked the lanes to prune (`Budget::request_prune`).
    pub memory_prune_requests: u64,
    /// The largest resident size in KiB the guard read, and the size that stopped the pass on memory (0 if none).
    /// Both depend on timing.
    pub rss_peak_kib: u64,
    pub memory_stop_kib: u64,
}

impl<T> Report<T> {
    /// How each lane ended: its slices run of those planned, its work, and why it stopped. A lane whose last slice
    /// found nothing ended with its schedule when it ran every planned slice, otherwise the pass stopped it.
    fn lanes_json(&self) -> String {
        let lanes = (0..self.workers)
            .map(|lane| {
                let planned = (0..self.planned)
                    .filter(|index| index % self.workers == lane)
                    .count();
                let ran: Vec<&Attempt<T>> = self
                    .attempts
                    .iter()
                    .filter(|attempt| attempt.lane == lane)
                    .collect();
                let end = match ran.last().map(|attempt| attempt.task.as_ref()) {
                    None => "not started",
                    Some(None) => "panic",
                    Some(Some(task)) => match task.verdict {
                        Verdict::Candidate => "candidate",
                        Verdict::Fatal => "error",
                        Verdict::Continue if ran.len() == planned => "schedule done",
                        Verdict::Continue => "pass stopped",
                    },
                };
                let mut row = Json::new();
                row.number("lane", lane as u64)
                    .number("slices_run", ran.len() as u64)
                    .number("slices_planned", planned as u64)
                    .number("work", ran.iter().map(|attempt| attempt.work).sum())
                    .string("end", end);
                row.finish()
            })
            .collect::<Vec<_>>();
        format!("[{}]", lanes.join(","))
    }

    pub fn json(&self) -> String {
        let mut json = Json::new();
        json.string("mode", "parallel")
            .string("stop", self.stop.name())
            .number("workers", self.workers as u64)
            .number("started_workers", self.started_workers as u64)
            .number("worker_cpu_ns", self.cpu_ns)
            .number("worker_cpu_limit_ns", self.cpu_limit_ns)
            .number("previous_pass_cpu_ns", self.prior_cpu_ns)
            .number("process_memory_limit_kib", self.memory_kib)
            .number("planned_slices", self.planned as u64)
            .raw(
                "late_ms",
                &self
                    .late_ms
                    .map_or("null".into(), |value| value.to_string()),
            )
            .raw(
                "work_limit",
                &self
                    .work_limit
                    .map_or("null".into(), |value| value.to_string()),
            )
            .raw(
                "late_work_limit",
                &self
                    .late_work_limit
                    .map_or("null".into(), |value| value.to_string()),
            )
            .number("memory_prune_requests", self.memory_prune_requests)
            .number("rss_peak_kib", self.rss_peak_kib);
        if self.stop == Stop::Memory {
            json.number("memory_stop_kib", self.memory_stop_kib);
        }
        json.number(
            "unstarted_slices",
            self.planned.saturating_sub(self.attempts.len()) as u64,
        )
        .raw("lanes", &self.lanes_json())
        .raw("schedule", &self.schedule)
        .raw(
            "winner",
            &self.winner.map_or("null".into(), |value| value.to_string()),
        );
        let records = self
            .attempts
            .iter()
            .map(|attempt| {
                let mut row = Json::new();
                row.number("slice", attempt.index as u64)
                    .number("lane", attempt.lane as u64)
                    .number("share", u64::from(attempt.share))
                    .string("options", &attempt.options)
                    .number("started_ms", attempt.started_ms)
                    .number("ended_ms", attempt.ended_ms)
                    .number("worker_cpu_ns", attempt.cpu_ns)
                    .number("work", attempt.work)
                    .raw(
                        "work_limit",
                        &attempt
                            .work_limit
                            .map_or("null".into(), |value| value.to_string()),
                    )
                    .string(
                        "outcome",
                        match &attempt.task {
                            Some(task) => match task.verdict {
                                Verdict::Continue => "no-candidate",
                                Verdict::Candidate => "candidate",
                                Verdict::Fatal => "error",
                            },
                            None => "panic",
                        },
                    )
                    .raw(
                        "details",
                        attempt
                            .task
                            .as_ref()
                            .map_or("{}", |task| task.details.as_str()),
                    );
                row.finish()
            })
            .collect::<Vec<_>>();
        json.raw("slices", &format!("[{}]", records.join(",")));
        json.finish()
    }

    pub fn take_result(&mut self) -> Option<T> {
        let chosen = match self.stop {
            Stop::Candidate => self.winner?,
            Stop::Running => self.attempts.last()?.index,
            _ => return None,
        };
        self.attempts
            .iter_mut()
            .find(|attempt| attempt.index == chosen)?
            .task
            .take()
            .map(|task| task.value)
    }
}

pub(crate) fn remember(json: String) {
    REPORTS.with(|reports| reports.borrow_mut().push(json));
}

/// The signed producer can run discovery and replay; retain both records.
pub fn take_reports() -> String {
    REPORTS.with(|reports| format!("[{}]", std::mem::take(&mut *reports.borrow_mut()).join(",")))
}

/// Deterministic lane assignment: strategy i runs on lane i % workers. Each
/// lane divides its remaining wall time by its remaining strategy shares.
pub fn run<T: Send>(
    options: &Options,
    deadline: Instant,
    memory_kib: u64,
    execute: impl Fn(&Options, Limits) -> Task<T> + Sync,
) -> Report<T> {
    let started = Instant::now();
    let single = [(1, options.clone())];
    let slices = if options.portfolio.is_empty() {
        &single[..]
    } else {
        &options.portfolio
    };
    let workers = options.parallel_workers.min(slices.len()).max(1);
    // The last lane may start late, its thread asleep until then (`parallel_late_ms`).
    let late = options
        .parallel_late_ms
        .filter(|_| workers > 1)
        .map(|milliseconds| (workers - 1, started + Duration::from_millis(milliseconds)));
    let schedule = slices
        .iter()
        .enumerate()
        .map(|(index, (share, slice))| {
            let mut row = Json::new();
            row.number("slice", index as u64)
                .number("lane", (index % workers) as u64)
                .number("share", u64::from(*share))
                .string("options", &slice.describe());
            row.finish()
        })
        .collect::<Vec<_>>();
    let schedule = format!("[{}]", schedule.join(","));
    let cpu_limit_ns = options
        .parallel_cpu_ms
        .unwrap_or(0)
        .saturating_mul(1_000_000);
    let prior_cpu_ns = COMMAND_CPU.with(|used| used.borrow().unwrap_or(0));
    let budget = Arc::new(Budget {
        stop: AtomicU8::new(Stop::Running as u8),
        winner: AtomicUsize::new(usize::MAX),
        cpu_ns: AtomicU64::new(0),
        cpu_limit_ns: cpu_limit_ns.saturating_sub(prior_cpu_ns),
        deadline,
        memory_kib,
        prune_epoch: AtomicU64::new(0),
        pruned_at: AtomicU64::new(0),
        rss_peak_kib: AtomicU64::new(0),
        memory_stop_kib: AtomicU64::new(0),
        external: EXTERNAL.with(|slot| slot.borrow().clone()),
    });
    let attempts = Mutex::new(Vec::new());
    if cpu_limit_ns == 0
        || memory_kib == 0
        || !(1..=8).contains(&options.parallel_workers)
        || slices
            .iter()
            .any(|(share, slice)| *share == 0 || !slice.portfolio.is_empty())
        || options.portfolio.iter().any(|(_, slice)| {
            slice.parallel_workers != 1
                || slice.parallel_cpu_ms.is_some()
                || slice.parallel_late_ms.is_some()
        })
    {
        budget.fail();
    }
    let mut started_workers = 0;
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for lane in 0..workers {
            if budget.state() != Stop::Running {
                break;
            }
            let budget = Arc::clone(&budget);
            let attempts = &attempts;
            let execute = &execute;
            let launch_budget = Arc::clone(&budget);
            let handle = std::thread::Builder::new()
                .name(format!("fang-search-{lane}"))
                .spawn_scoped(scope, move || {
                    let worker_budget = Arc::clone(&budget);
                    let result = with_context(Arc::clone(&budget), || {
                        let mut pace_start = Instant::now();
                        if let Some((late_lane, wake)) = late
                            && lane == late_lane
                        {
                            let wake = wake.min(deadline);
                            // An early return of the worker advances the start, but
                            // each slice keeps its original work and time allowance.
                            pace_start = wake;
                            while budget.state() == Stop::Running {
                                let now = Instant::now();
                                if now >= wake
                                    || (options.late_work_limit.is_some()
                                        && budget.external.as_ref().is_some_and(|e| {
                                            e.lane_released.load(Ordering::Acquire)
                                        }))
                                {
                                    break;
                                }
                                std::thread::sleep((wake - now).min(Duration::from_millis(10)));
                            }
                        }
                        let mut remaining: u64 = slices
                            .iter()
                            .enumerate()
                            .filter(|(index, _)| index % workers == lane)
                            .map(|(_, (share, _))| u64::from(*share))
                            .sum();
                        // With a work budget the lane has a fixed amount of work (the last lane its own) and the
                        // deadline only caps the pass. Each slice prunes on its own storage against the whole memory
                        // budget; the process memory check in `poll` is the only limit the lanes share.
                        let mut work_left = if lane + 1 == workers && workers > 1 {
                            options.late_work_limit.or(options.work_limit)
                        } else {
                            options.work_limit
                        };
                        let storage_share = memory_kib.saturating_mul(1024);
                        // The lane's pace is fixed now, so a slow slice does not shorten a later slice's time cap.
                        let pace = work_left.map(|units| {
                            crate::work::Pace::new(Instant::now().max(pace_start), deadline, units)
                                .extended(options.pace_extra())
                        });
                        for (index, (share, slice)) in slices
                            .iter()
                            .enumerate()
                            .filter(|(index, _)| index % workers == lane)
                        {
                            if poll(true) {
                                break;
                            }
                            let begin = Instant::now();
                            let limits = match work_left {
                                Some(left) => {
                                    let units = crate::work::slice_units(
                                        left,
                                        u64::from(*share),
                                        remaining,
                                    );
                                    Limits {
                                        deadline: Some(
                                            pace.map_or(deadline, |pace| pace.cap(begin, units)),
                                        ),
                                        memory_kib: Some(memory_kib),
                                        work: Some(units),
                                        storage_bytes: Some(storage_share),
                                    }
                                }
                                None => Limits {
                                    deadline: Some(
                                        begin
                                            + deadline
                                                .saturating_duration_since(begin)
                                                .mul_f64(f64::from(*share) / remaining as f64),
                                    ),
                                    memory_kib: Some(memory_kib),
                                    ..Limits::default()
                                },
                            };
                            let slice_work = limits.work;
                            remaining -= u64::from(*share);
                            let cpu_before = thread_cpu_ns();
                            let work_before = crate::work::used();
                            let task =
                                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                                    execute(slice, limits)
                                }));
                            let work = crate::work::used() - work_before;
                            if let Some(left) = work_left.as_mut() {
                                *left = left.saturating_sub(work);
                            }
                            poll(true);
                            let cpu_after = thread_cpu_ns();
                            let cpu = cpu_before
                                .zip(cpu_after)
                                .and_then(|(a, b)| b.checked_sub(a));
                            if cpu.is_none() {
                                budget.stop(Stop::Accounting);
                            }
                            let task = task.ok();
                            match task.as_ref().map(|task| task.verdict) {
                                None | Some(Verdict::Fatal) => budget.fail(),
                                Some(Verdict::Candidate) => {
                                    if budget
                                        .stop
                                        .compare_exchange(
                                            Stop::Running as u8,
                                            Stop::Candidate as u8,
                                            Ordering::AcqRel,
                                            Ordering::Acquire,
                                        )
                                        .is_ok()
                                    {
                                        budget.winner.store(index, Ordering::Release);
                                    }
                                }
                                _ => {}
                            }
                            attempts
                                .lock()
                                .unwrap_or_else(|error| error.into_inner())
                                .push(Attempt {
                                    index,
                                    lane,
                                    share: *share,
                                    options: slice.describe(),
                                    started_ms: begin.duration_since(started).as_millis() as u64,
                                    ended_ms: started.elapsed().as_millis() as u64,
                                    cpu_ns: cpu.unwrap_or(0),
                                    work,
                                    work_limit: slice_work,
                                    task,
                                });
                            if budget.state() != Stop::Running {
                                break;
                            }
                        }
                    });
                    if result.is_err() && worker_budget.state() != Stop::Accounting {
                        worker_budget.fail();
                    }
                });
            match handle {
                Ok(handle) => {
                    started_workers += 1;
                    handles.push(handle);
                }
                Err(_) => launch_budget.fail(),
            }
        }
        for handle in handles {
            if handle.join().is_err() {
                budget.fail();
            }
        }
    });
    let mut attempts = attempts
        .into_inner()
        .unwrap_or_else(|error| error.into_inner());
    attempts.sort_by_key(|attempt| attempt.index);
    let winner = budget.winner.load(Ordering::Acquire);
    let cpu_ns = budget.cpu_ns.load(Ordering::Acquire);
    COMMAND_CPU.with(|used| {
        if let Some(total) = used.borrow_mut().as_mut() {
            *total = total.saturating_add(cpu_ns);
        }
    });
    if Instant::now() >= deadline {
        budget.stop(Stop::Time);
    }
    match process_memory_kib() {
        Some(used) => {
            budget.stop_on_memory(used);
        }
        None => budget.stop(Stop::Accounting),
    }
    Report {
        stop: budget.state(),
        winner: (winner != usize::MAX && budget.state() == Stop::Candidate).then_some(winner),
        attempts,
        workers,
        started_workers,
        cpu_ns,
        cpu_limit_ns,
        prior_cpu_ns,
        memory_kib,
        planned: slices.len(),
        schedule,
        late_ms: late.and(options.parallel_late_ms),
        work_limit: options.work_limit,
        late_work_limit: options.late_work_limit,
        memory_prune_requests: budget.prune_epoch.load(Ordering::Acquire),
        rss_peak_kib: budget.rss_peak_kib.load(Ordering::Acquire),
        memory_stop_kib: budget.memory_stop_kib.load(Ordering::Acquire),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    fn options() -> Options {
        Options::from_settings(&[
            ("parallel_workers".into(), "2".into()),
            ("parallel_cpu_ms".into(), "1000".into()),
            ("portfolio".into(), "1/step1;1/step2;1/step3;1/step4".into()),
        ])
        .unwrap()
    }
    fn task(value: usize, verdict: Verdict) -> Task<usize> {
        Task {
            value,
            verdict,
            details: "{}".into(),
        }
    }
    #[test]
    fn a_released_worker_keeps_its_late_quota_and_slice_caps() {
        let mut options = options();
        options.parallel_late_ms = Some(2000);
        options.work_limit = Some(4000);
        options.late_work_limit = Some(2000);
        let controls = Arc::new(External::default());
        controls.lane_released.store(true, Ordering::Release);
        let report = with_external(controls, || {
            run(
                &options,
                Instant::now() + Duration::from_secs(3),
                u64::MAX,
                |slice, limits| {
                    if slice.preset == "step2" {
                        assert_eq!(limits.work, Some(1000));
                        assert!(
                            limits
                                .deadline
                                .unwrap()
                                .saturating_duration_since(Instant::now())
                                <= Duration::from_millis(500)
                        );
                    }
                    task(0, Verdict::Continue)
                },
            )
        });
        assert_eq!(report.stop, Stop::Running);
        let first = report.attempts.iter().find(|a| a.index == 1).unwrap();
        assert!(first.started_ms < 1000);
        assert_eq!(report.late_ms, Some(2000));
        assert_eq!(first.work_limit, Some(1000));
    }
    #[test]
    fn the_last_lane_starts_late_and_the_others_at_once() {
        let mut options = options();
        options.parallel_late_ms = Some(300);
        let report = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |_, _| task(0, Verdict::Continue),
        );
        assert_eq!(report.stop, Stop::Running);
        assert_eq!(report.late_ms, Some(300));
        assert!(report.json().contains("\"late_ms\":300"));
        for attempt in &report.attempts {
            if attempt.lane == 1 {
                assert!(attempt.started_ms >= 300, "{}", attempt.started_ms);
            } else {
                assert!(attempt.started_ms < 300, "{}", attempt.started_ms);
            }
        }
        // A stop ends the wait: a candidate on lane 0 leaves lane 1 nothing to run.
        options.parallel_late_ms = Some(2_000);
        let started = Instant::now();
        let mut report = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |slice, _| {
                if slice.preset == "step1" {
                    task(7, Verdict::Candidate)
                } else {
                    task(0, Verdict::Continue)
                }
            },
        );
        assert!(started.elapsed() < Duration::from_secs(1));
        assert_eq!(report.take_result(), Some(7));
        assert!(report.attempts.iter().all(|attempt| attempt.lane == 0));
        let refused = Options::from_settings(&[("parallel_late_ms".into(), "10".into())]);
        assert!(refused.is_err());
    }
    #[test]
    fn the_memory_guard_keeps_a_candidate_and_asks_for_pruning_after_growth() {
        let budget = |stop: Stop| Budget {
            stop: AtomicU8::new(stop as u8),
            winner: AtomicUsize::new(0),
            cpu_ns: AtomicU64::new(0),
            cpu_limit_ns: u64::MAX,
            deadline: Instant::now() + Duration::from_secs(3),
            memory_kib: 1000,
            prune_epoch: AtomicU64::new(0),
            pruned_at: AtomicU64::new(0),
            rss_peak_kib: AtomicU64::new(0),
            memory_stop_kib: AtomicU64::new(0),
            external: None,
        };
        let found = budget(Stop::Candidate);
        found.stop(Stop::Memory);
        assert_eq!(found.state(), Stop::Candidate);
        found.stop(Stop::Time);
        assert_eq!(found.state(), Stop::Time);
        let pressed = Arc::new(budget(Stop::Running));
        let epoch = || pressed.prune_epoch.load(Ordering::Acquire);
        pressed.request_prune(900);
        assert_eq!(epoch(), 0);
        pressed.request_prune(901);
        pressed.request_prune(926);
        assert_eq!(epoch(), 1);
        pressed.request_prune(927);
        assert_eq!(epoch(), 2);
        // A small swing below the threshold asks nothing new; a relief that brings pressure two steps below it makes
        // the next rise a new request.
        pressed.request_prune(940);
        assert_eq!(epoch(), 2);
        pressed.request_prune(880);
        pressed.request_prune(905);
        assert_eq!(epoch(), 2);
        pressed.request_prune(850);
        pressed.request_prune(905);
        assert_eq!(epoch(), 3);
        assert!(!prune_requested());
        with_context(Arc::clone(&pressed), || {
            assert!(prune_requested());
            assert!(!prune_requested());
            assert!(in_portfolio());
        })
        .unwrap();
        assert!(!in_portfolio());
    }
    #[test]
    fn the_guard_asks_for_relief_below_the_budget_and_stops_at_it() {
        let budget = |memory_kib: u64| {
            Arc::new(Budget {
                stop: AtomicU8::new(Stop::Running as u8),
                winner: AtomicUsize::new(usize::MAX),
                cpu_ns: AtomicU64::new(0),
                cpu_limit_ns: u64::MAX,
                deadline: Instant::now() + Duration::from_secs(3),
                memory_kib,
                prune_epoch: AtomicU64::new(0),
                pruned_at: AtomicU64::new(0),
                rss_peak_kib: AtomicU64::new(0),
                memory_stop_kib: AtomicU64::new(0),
                external: None,
            })
        };
        // Other tests of this process allocate and free meanwhile, so each check reads the resident size again and
        // may try a few times.
        // Resident memory a little below the budget: the lanes are asked to relieve their storage once and the pass
        // goes on.
        let relieved = (0..50).any(|_| {
            let pressed = budget(process_memory_kib().unwrap() * 100 / 95);
            with_context(Arc::clone(&pressed), || poll(true)).unwrap();
            pressed.state() == Stop::Running && pressed.prune_epoch.load(Ordering::Acquire) == 1
        });
        assert!(relieved);
        // Well below the budget nothing happens.
        let calm = budget(process_memory_kib().unwrap() * 4);
        with_context(Arc::clone(&calm), || poll(true)).unwrap();
        assert_eq!(calm.state(), Stop::Running);
        assert_eq!(calm.prune_epoch.load(Ordering::Acquire), 0);
        // Above the budget the pass stops.
        let stopped = (0..50).any(|_| {
            let over = budget(process_memory_kib().unwrap() * 100 / 103);
            with_context(Arc::clone(&over), || poll(true)).unwrap();
            over.state() == Stop::Memory
        });
        assert!(stopped);
    }
    #[test]
    fn all_lanes_are_joined_and_assignments_are_stable() {
        let options = options();
        let active = AtomicUsize::new(0);
        let report = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |_, _| {
                active.fetch_add(1, Ordering::SeqCst);
                std::thread::sleep(Duration::from_millis(5));
                active.fetch_sub(1, Ordering::SeqCst);
                task(0, Verdict::Continue)
            },
        );
        assert_eq!(report.stop, Stop::Running);
        assert_eq!(report.attempts.len(), 4);
        assert_eq!(active.load(Ordering::SeqCst), 0);
        for attempt in report.attempts {
            assert_eq!(attempt.lane, attempt.index % 2);
        }
    }
    #[test]
    fn candidate_cancels_and_joins_siblings() {
        let options = options();
        let entered = std::sync::Barrier::new(2);
        let ended = AtomicUsize::new(0);
        let mut report = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |slice, _| {
                entered.wait();
                if slice.preset == "step1" {
                    task(42, Verdict::Candidate)
                } else {
                    while !cancelled() {
                        std::thread::yield_now();
                    }
                    ended.fetch_add(1, Ordering::SeqCst);
                    task(0, Verdict::Continue)
                }
            },
        );
        assert_eq!(report.stop, Stop::Candidate);
        assert_eq!(report.take_result(), Some(42));
        assert_eq!(ended.load(Ordering::SeqCst), 1);
        assert!(!cancelled());
    }
    #[test]
    fn the_callers_offset_and_bound_apply_to_the_resident_size() {
        let external = Arc::new(External::default());
        external.offset_kib.store(1000, Ordering::Release);
        assert_eq!(external.own(1500), (500, false));
        assert_eq!(external.own(500), (0, false));
        let budget = Budget {
            stop: AtomicU8::new(0),
            winner: AtomicUsize::new(usize::MAX),
            cpu_ns: AtomicU64::new(0),
            cpu_limit_ns: u64::MAX,
            deadline: Instant::now() + Duration::from_secs(3),
            memory_kib: 400,
            prune_epoch: AtomicU64::new(0),
            pruned_at: AtomicU64::new(0),
            rss_peak_kib: AtomicU64::new(0),
            memory_stop_kib: AtomicU64::new(0),
            external: Some(Arc::clone(&external)),
        };
        // The pass stops above the budget (400 KiB of its own); above nine tenths of it the guard asks for relief.
        assert!(!budget.over_memory(1400));
        assert!(budget.over_memory(1401));
        let epoch = || budget.prune_epoch.load(Ordering::Acquire);
        budget.guard_memory(1361);
        assert_eq!(epoch(), 1);
        assert_eq!(budget.state(), Stop::Running);
        budget.guard_memory(1300);
        assert_eq!(epoch(), 1);
        // Near the caller's bound the guard asks too, though the search's own share is small.
        external.memory_kib.store(1200, Ordering::Release);
        budget.guard_memory(1100);
        assert_eq!(epoch(), 2);
        assert_eq!(budget.state(), Stop::Running);
        assert_eq!(external.own(1300), (300, true));
        assert!(budget.over_memory(1300));
        assert_eq!(own_memory_kib(1300), (1300, false));
        with_external(Arc::clone(&external), || {
            assert_eq!(own_memory_kib(1300), (300, true))
        });
        // A search outside a pass measures pressure as the guard does: its own share against its limit, or the
        // resident size against the caller's bound when that is nearer.
        assert_eq!(memory_pressure(1100, 400), 2750);
        with_external(Arc::clone(&external), || {
            assert_eq!(memory_pressure(1100, 400), 916);
            assert_eq!(budget.pressure(1100), 916);
            assert_eq!(memory_pressure(1360, 400), 1133);
        });
        external.memory_kib.store(0, Ordering::Release);
        with_external(external, || {
            assert_eq!(memory_pressure(1100, 400), 250);
            assert_eq!(budget.pressure(1100), 250);
        });
    }
    #[test]
    fn the_callers_stop_and_memory_limit_reach_a_parallel_pass() {
        let options = options();
        let external = Arc::new(External::default());
        let setter = Arc::clone(&external);
        let started = Instant::now();
        let stopper = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(50));
            setter.stop.store(true, Ordering::Release);
        });
        let report = with_external(Arc::clone(&external), || {
            run::<usize>(
                &options,
                Instant::now() + Duration::from_secs(20),
                u64::MAX,
                |_, _| {
                    while !cancelled() {
                        std::hint::spin_loop();
                    }
                    task(0, Verdict::Continue)
                },
            )
        });
        stopper.join().unwrap();
        assert_eq!(report.stop, Stop::Time);
        assert!(started.elapsed() < Duration::from_secs(5));
        let external = Arc::new(External::default());
        external.memory_kib.store(1, Ordering::Release);
        let report = with_external(external, || {
            run::<usize>(
                &options,
                Instant::now() + Duration::from_secs(20),
                u64::MAX,
                |_, _| {
                    while !cancelled() {
                        std::hint::spin_loop();
                    }
                    task(0, Verdict::Continue)
                },
            )
        });
        assert_eq!(report.stop, Stop::Memory);
    }
    #[test]
    fn panic_cancels_and_restores_context() {
        let options = options();
        let report = run::<usize>(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |_, _| panic!("injected worker panic"),
        );
        assert_eq!(report.stop, Stop::Failure);
        assert!(!cancelled());
    }
    #[test]
    fn shared_cpu_budget_refuses_a_late_candidate() {
        let mut options = options();
        options.parallel_cpu_ms = Some(1);
        let report = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |_, _| {
                while !cancelled() {
                    std::hint::spin_loop();
                }
                task(42, Verdict::Candidate)
            },
        );
        assert_eq!(report.stop, Stop::Cpu);
        assert!(report.cpu_ns >= 1_000_000);
        assert_eq!(report.winner, None);
    }
    #[test]
    fn expired_deadline_and_process_memory_prevent_start() {
        for (deadline, memory, expected) in [
            (Instant::now(), u64::MAX, Stop::Time),
            (Instant::now() + Duration::from_secs(3), 1, Stop::Memory),
        ] {
            let report = run::<usize>(&options(), deadline, memory, |_, _| {
                panic!("must not start")
            });
            assert_eq!(report.stop, expected);
            assert!(report.attempts.is_empty());
        }
    }

    #[test]
    fn fatal_sibling_overrides_a_candidate() {
        let entered = std::sync::Barrier::new(2);
        let mut report = run(
            &options(),
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |slice, _| {
                entered.wait();
                if slice.preset == "step1" {
                    task(42, Verdict::Candidate)
                } else {
                    while !cancelled() {
                        std::thread::yield_now();
                    }
                    task(0, Verdict::Fatal)
                }
            },
        );
        assert_eq!(report.stop, Stop::Failure);
        assert!(report.take_result().is_none());
    }

    #[test]
    fn discovery_and_replay_share_the_worker_cpu_budget() {
        let _scope = cpu_scope();
        let mut options = options();
        options.portfolio.truncate(1);
        options.parallel_cpu_ms = Some(100);
        let first = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |_, _| {
                let start = thread_cpu_ns().unwrap();
                while thread_cpu_ns().unwrap() - start < 60_000_000 {
                    std::hint::spin_loop();
                }
                task(42, Verdict::Candidate)
            },
        );
        assert_eq!(first.stop, Stop::Candidate);
        assert!(first.cpu_ns >= 60_000_000);
        let second = run(
            &options,
            Instant::now() + Duration::from_secs(3),
            u64::MAX,
            |_, _| {
                while !cancelled() {
                    std::hint::spin_loop();
                }
                task(43, Verdict::Candidate)
            },
        );
        assert_eq!(second.prior_cpu_ns, first.cpu_ns);
        assert_eq!(second.stop, Stop::Cpu);
        assert!(first.cpu_ns + second.cpu_ns >= 100_000_000);
        assert!(second.winner.is_none());
    }

    #[test]
    fn context_is_restored_on_the_same_thread_after_panic() {
        let budget = Arc::new(Budget {
            stop: AtomicU8::new(0),
            winner: AtomicUsize::new(usize::MAX),
            cpu_ns: AtomicU64::new(0),
            cpu_limit_ns: u64::MAX,
            deadline: Instant::now() + Duration::from_secs(3),
            memory_kib: u64::MAX,
            prune_epoch: AtomicU64::new(0),
            pruned_at: AtomicU64::new(0),
            rss_peak_kib: AtomicU64::new(0),
            memory_stop_kib: AtomicU64::new(0),
            external: None,
        });
        assert!(with_context(budget, || panic!("injected context panic")).is_err());
        assert!(CONTEXT.with(|context| context.borrow().is_none()));
        assert!(!cancelled());
    }

    #[test]
    fn parallel_budgets_are_required_and_cannot_be_nested() {
        for settings in [
            vec![("parallel_workers".into(), "2".into())],
            vec![("parallel_workers".into(), "9".into())],
            vec![("parallel_cpu_ms".into(), "0".into())],
            vec![(
                "portfolio".into(),
                "1/step1,parallel_workers:2,parallel_cpu_ms:100".into(),
            )],
        ] {
            assert!(Options::from_settings(&settings).is_err());
        }
    }

    #[test]
    fn the_pace_extends_only_a_work_budget() {
        let set = |pairs: &[(&str, &str)]| {
            Options::from_settings(
                &pairs
                    .iter()
                    .map(|(key, value)| (key.to_string(), value.to_string()))
                    .collect::<Vec<_>>(),
            )
        };
        assert!(set(&[("pace_extra_ms", "4000")]).is_err());
        assert!(set(&[("work_limit", "10"), ("pace_extra_ms", "86400001")]).is_err());
        assert!(set(&[("portfolio", "1/step1,pace_extra_ms:1")]).is_err());
        let options = set(&[("work_limit", "10"), ("pace_extra_ms", "4000")]).unwrap();
        assert_eq!(options.pace_extra(), Duration::from_secs(4));
        let options = options.with_pace_extra(Duration::from_millis(1500));
        assert_eq!(options.pace_extra_ms, Some(5500));
        let timed = set(&[]).unwrap().with_pace_extra(Duration::from_secs(1));
        assert_eq!(timed.pace_extra_ms, None);
        assert_eq!(timed.pace_extra(), Duration::ZERO);
    }

    #[test]
    fn short_workers_are_charged_before_return() {
        let _scope = cpu_scope();
        let mut options = options();
        options.portfolio.truncate(1);
        let mut previous = 0;
        for _ in 0..8 {
            let report = run(
                &options,
                Instant::now() + Duration::from_secs(3),
                u64::MAX,
                |_, _| {
                    for value in 0..1000 {
                        std::hint::black_box(value * 3);
                    }
                    task(1, Verdict::Candidate)
                },
            );
            assert_eq!(report.stop, Stop::Candidate);
            assert_eq!(report.prior_cpu_ns, previous);
            assert!(report.cpu_ns > 0);
            assert!(report.attempts[0].cpu_ns > 0);
            previous += report.cpu_ns;
        }
    }

    #[test]
    fn direct_options_cannot_bypass_worker_and_nested_budget_bounds() {
        let mut zero = options();
        zero.parallel_workers = 0;
        let mut nested = options();
        nested.portfolio[0].1.parallel_cpu_ms = Some(1);
        for options in [zero, nested] {
            let report = run(
                &options,
                Instant::now() + Duration::from_secs(3),
                u64::MAX,
                |_, _| {
                    panic!("invalid settings must not launch a worker");
                    #[allow(unreachable_code)]
                    task(1, Verdict::Candidate)
                },
            );
            assert_eq!(report.stop, Stop::Failure);
            assert_eq!(report.started_workers, 0);
        }
    }

    #[test]
    fn invalid_cpu_accounting_stops_instead_of_charging_zero() {
        let budget = Arc::new(Budget {
            stop: AtomicU8::new(0),
            winner: AtomicUsize::new(usize::MAX),
            cpu_ns: AtomicU64::new(0),
            cpu_limit_ns: u64::MAX,
            deadline: Instant::now() + Duration::from_secs(3),
            memory_kib: u64::MAX,
            prune_epoch: AtomicU64::new(0),
            pruned_at: AtomicU64::new(0),
            rss_peak_kib: AtomicU64::new(0),
            memory_stop_kib: AtomicU64::new(0),
            external: None,
        });
        with_context(Arc::clone(&budget), || {
            CONTEXT.with(|context| context.borrow_mut().as_mut().unwrap().last_cpu_ns = u64::MAX);
            assert!(poll(true));
            assert_eq!(budget.state(), Stop::Accounting);
        })
        .unwrap();
        assert_eq!(budget.state(), Stop::Accounting);
    }

    #[test]
    fn cancellation_reaches_preparation_and_certificate_reconstruction() {
        let prepared = fang_tptp_signed_roles::prepare_task(
            b"cnf(a,axiom,p(a)). cnf(b,axiom,~p(a)).",
            fang_tptp_signed_roles::Selection::Inputs,
            &fang_tptp_signed_roles::Limits::default(),
        )
        .unwrap();
        let options = options().portfolio[0].1.clone();
        let mut search = crate::search::Search::new(
            &prepared.clauses,
            &prepared.function_arities,
            &prepared.predicate_arities,
            &options,
            Limits::default(),
        )
        .unwrap();
        let crate::search::Stop::Proof(empty) = search.run() else {
            panic!("expected proof")
        };
        let budget = Arc::new(Budget {
            stop: AtomicU8::new(Stop::Candidate as u8),
            winner: AtomicUsize::new(0),
            cpu_ns: AtomicU64::new(0),
            cpu_limit_ns: u64::MAX,
            deadline: Instant::now() + Duration::from_secs(3),
            memory_kib: u64::MAX,
            prune_epoch: AtomicU64::new(0),
            pruned_at: AtomicU64::new(0),
            rss_peak_kib: AtomicU64::new(0),
            memory_stop_kib: AtomicU64::new(0),
            external: None,
        });
        with_context(budget, || {
            assert!(matches!(
                search.certificate(empty, usize::MAX),
                Err(crate::proof::ProofError::Cancelled)
            ));
            assert!(matches!(
                crate::producer::refute_prepared(&prepared, &options, None, None),
                crate::producer::Refutation::Stopped("parallel cancelled")
            ));
        })
        .unwrap();
    }

    #[test]
    fn prepared_parallel_proof_keeps_original_input_indices() {
        let prepared = fang_tptp_signed_roles::prepare_task(
            b"fof(unused,axiom,r(b)). fof(fact,axiom,p(a)). fof(rule,axiom,![X]:(p(X)=>q(X))). fof(goal,conjecture,q(a)).",
            fang_tptp_signed_roles::Selection::Goal(0), &fang_tptp_signed_roles::Limits::default(),
        ).unwrap();
        let result = crate::producer::refute_prepared_portfolio(
            &prepared,
            &options(),
            Some(Instant::now() + Duration::from_secs(3)),
            Some(2048),
        );
        let crate::producer::Refutation::Candidate { text, inputs } = result else {
            panic!("{result:?}")
        };
        assert!(text.starts_with(crate::proof::HEADER));
        assert!(inputs.iter().all(|index| *index < prepared.clauses.len()));
        assert!(!inputs.is_empty());
        assert!(take_reports().contains("\"worker_cpu_ns\""));
    }
}
