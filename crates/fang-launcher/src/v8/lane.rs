// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The model lane: with N >= 2 search workers, the model producers run on one worker beside refutation pass 2
//! instead of between the passes.
//!
//! The order after the EPR step: refutation pass 1 with the pass-one producer limit on all N workers, as in the
//! sequential order. Then the model window (`MODEL_WINDOW_SHARE` of the wall budget, within one worker's share of
//! `--search-cpu-ms`) opens: the lane runs the infinite-model producer for each task (sharing the infinite slice,
//! `INFINITE_STEP`), then the finite model finder once per task, each with an equal share of what is left of the
//! window. Beside it, the completion step (`ueq.rs`) runs first in the foreground, as in the sequential order, then
//! refutation pass 2 runs from scratch on all N workers until the command deadline less the
//! checker reserve, its last lane asleep until the window ends (`parallel_late_ms`); nothing stops for a model
//! slice. For pass 2 the memory less the margin is split, the lane taking 1/N of it and the search producer the
//! rest, and the search's parallel CPU budget is `--search-cpu-ms` less the window.
//!
//! The first answer wins. A lane producer's candidate stops a running search producer (never a checker or an
//! exporter); the launcher then seals the candidate and checks it with its compiled Lean checker, with the
//! reserve the lane left for it (with --check none it reports the candidate unchecked). A candidate that is not
//! accepted is recorded in `model_lane.rejected` and never claimed: the lane goes on with its next task, and the
//! search starts again as the next pass with the time left. A search answer stops the lane before the status.
//! A model task that stops on the instance size its memory share allows, at a domain the whole memory can ground
//! (`--resume-memory-mib`), makes the lane stop the search at the search's share of the wall budget
//! (`retry_after`, or at once when the search has ended), and model slice B then resumes the task at its domain
//! with the whole memory, as in the sequential order.
//! `MODEL_LANE` set to false gives the development control (`models::around`): the sequential order without model
//! slice A on all N workers.

use std::collections::VecDeque;
use std::ffi::OsString;
use std::path::PathBuf;
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::{Duration, Instant};

use fang_json::{Object, Value};
use fang_supervisor::{Environment, Fault, Lane, LaneStage, StageOutput, Status};

use super::infinite;
use super::models::{
    ModelStages, Refute, TASK_MINIMUM_SECONDS, Task, UNSOLVED, discard_export, passed,
    producer_outcome, remaining, searched,
};
use super::run::{
    NONE_REASON, POSITIVE, Run, SearchSplit, SearchWork, code_value, model_limit, route_answered,
    route_ran,
};
use super::signed::{BundleFile, Item};
use super::stages::{
    LANE_GRACE_SECONDS, MODEL_LANE, MODEL_WINDOW_SHARE, STAGE_ORDER, SearchPass, model_reserve,
    pass_seconds, pass_units, search_check_reserve, search_units,
};

/// One task of the lane.
#[derive(Clone, Debug)]
enum LaneTask {
    Infinite {
        label: String,
        kind: &'static str,
        goal: Option<(usize, Item)>,
        selection: Vec<OsString>,
    },
    Model(Task),
}

/// A candidate the lane found and the stage that produced it.
struct Pending {
    task: LaneTask,
    output: StageOutput,
    seconds: f64,
}

/// What the lane records while it runs inside the supervisor; the launcher moves it into the run record.
#[derive(Default)]
struct Log {
    model_rows: Vec<Object>,
    /// Model tasks that stopped on the instance size their memory share allows, with the domain reached.
    memory_bound: Vec<(String, u64)>,
    infinite: Option<Object>,
    pending: Option<Pending>,
}

fn lock(log: &Mutex<Log>) -> MutexGuard<'_, Log> {
    log.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn push_row(record: &mut Object, row: Object) {
    if let Some(Value::Array(rows)) = record.get_mut("tasks") {
        rows.push(Value::Object(row));
    }
}

/// The lane's tasks and budgets; the supervisor asks it for each next stage.
struct ModelLane {
    tasks: VecDeque<LaneTask>,
    infinite_left: usize,
    model_left: usize,
    infinite_end: Instant,
    lane_end: Instant,
    hard_end: Instant,
    infinite_producer: PathBuf,
    model_producer: PathBuf,
    triples: Vec<OsString>,
    memory_mib: u64,
    /// The memory model slice B gives a task, which the producer compares with the domain it stops at.
    resume_mib: u64,
    model_bytes: u64,
    infinite_bytes: u64,
    environment: Environment,
    root: PathBuf,
    current: Option<(LaneTask, f64)>,
    log: Arc<Mutex<Log>>,
    /// When a model task stopped on its memory share, the search stops here for model slice B.
    fallback_at: Instant,
}

impl Lane for ModelLane {
    fn stop_at(&self) -> Option<Instant> {
        (!lock(&self.log).memory_bound.is_empty()).then_some(self.fallback_at)
    }

    fn next(&mut self) -> Option<LaneStage> {
        while let Some(task) = self.tasks.pop_front() {
            let now = Instant::now();
            let (stage, seconds) = match &task {
                LaneTask::Infinite {
                    label, selection, ..
                } => {
                    let left = self
                        .infinite_end
                        .saturating_duration_since(now)
                        .as_secs_f64();
                    let count = self.infinite_left;
                    self.infinite_left -= 1;
                    if left <= 0.15 {
                        continue;
                    }
                    let share = left / count as f64;
                    let mut command = vec![
                        self.infinite_producer.clone().into_os_string(),
                        "--seconds".into(),
                        share.to_string().into(),
                    ];
                    command.extend(selection.iter().cloned());
                    command.extend(self.triples.iter().cloned());
                    let name = format!("infinite-produce-{label}");
                    let stage = LaneStage {
                        directory: self.root.join(&name),
                        name,
                        command,
                        environment: Some(self.environment.clone()),
                        stdout_limit: Some(self.infinite_bytes),
                        deadline: self.infinite_end.min(self.hard_end),
                    };
                    (stage, share)
                }
                LaneTask::Model((label, selection, _, _)) => {
                    let left = self.lane_end.saturating_duration_since(now).as_secs_f64();
                    let share = left / self.model_left.max(1) as f64;
                    self.model_left = self.model_left.saturating_sub(1);
                    if share < TASK_MINIMUM_SECONDS {
                        self.tasks.clear();
                        return None;
                    }
                    let whole = share.floor();
                    let mut command = vec![self.model_producer.clone().into_os_string()];
                    command.extend(selection.iter().cloned());
                    command.extend([
                        "--seconds".into(),
                        format!("{whole}").into(),
                        "--memory-mib".into(),
                        self.memory_mib.to_string().into(),
                        "--resume-memory-mib".into(),
                        self.resume_mib.to_string().into(),
                    ]);
                    command.extend(self.triples.iter().cloned());
                    let name = format!("model-find-{label}-lane");
                    let stage = LaneStage {
                        directory: self.root.join(&name),
                        name,
                        command,
                        environment: Some(self.environment.clone()),
                        stdout_limit: Some(self.model_bytes),
                        deadline: (now + Duration::from_secs_f64(whole + LANE_GRACE_SECONDS))
                            .min(self.hard_end),
                    };
                    (stage, whole)
                }
            };
            self.current = Some((task, seconds));
            return Some(stage);
        }
        None
    }

    fn ended(&mut self, output: Result<StageOutput, Fault>) -> bool {
        let Some((task, seconds)) = self.current.take() else {
            return false;
        };
        let mut log = lock(&self.log);
        match task {
            LaneTask::Infinite { ref label, .. } => {
                let mut row = Object::new();
                row.set("task", label.as_str());
                row.set("producer_seconds", seconds);
                let produced = match &output {
                    Ok(output) => {
                        row.set("producer_exit", code_value(output.record.exit_code));
                        infinite::producer_outcome(
                            output.record.exit_code,
                            &output.stdout,
                            &output.stderr,
                        )
                    }
                    Err(fault) => Err(fault.reason()),
                };
                match produced {
                    Ok(infinite::Produced::Candidate) => {
                        let output = output.expect("a candidate has an output");
                        log.pending = Some(Pending {
                            task,
                            output,
                            seconds,
                        });
                        return true;
                    }
                    Ok(infinite::Produced::Refused(reason)) => {
                        row.set("outcome", "refused");
                        row.set("reason", reason);
                    }
                    Err(reason) => {
                        row.set("outcome", "error");
                        row.set("reason", reason);
                    }
                }
                if let Some(record) = log.infinite.as_mut() {
                    push_row(record, row);
                }
                false
            }
            LaneTask::Model((ref label, ..)) => {
                let mut row = Object::new();
                row.set("task", label.as_str());
                row.set("slice", "lane");
                row.set("seconds", Value::from(seconds as i64));
                let outcome = match &output {
                    Ok(output) => producer_outcome(
                        output.record.exit_code.map(i64::from).unwrap_or(-1),
                        &output.stdout,
                        &output.stderr,
                    ),
                    Err(fault) => Err(fault.reason()),
                };
                match outcome {
                    Ok(("candidate", _)) => {
                        let output = output.expect("a candidate has an output");
                        log.pending = Some(Pending {
                            task,
                            output,
                            seconds,
                        });
                        return true;
                    }
                    Ok((outcome, domain)) => {
                        if let (Ok(output), Some(domain)) = (&output, domain)
                            && output.stderr.ends_with(
                                b"(instance size)
",
                            )
                        {
                            log.memory_bound.push((label.clone(), domain));
                        }
                        row.set("producer", outcome);
                        row.set("domain", domain.map(Value::from).unwrap_or(Value::Null));
                    }
                    Err(reason) => {
                        row.set("producer", "error");
                        row.set("reason", reason);
                    }
                }
                log.model_rows.push(row);
                false
            }
        }
    }
}

/// Whether runs take the model lane: two or more search workers, the lane in force, and model stages (compiled
/// mode with the model binaries, or --check none with the model producer).
pub fn applies(run: &Run) -> bool {
    MODEL_LANE
        && run.args.search_workers >= 2
        && match run.args.check.as_str() {
            "compiled" => run.capability.section("model").is_some(),
            "none" => run.capability.section_record("model", "producer").is_some(),
            _ => false,
        }
}

/// Move what the lane recorded into the run record.
fn merge(run: &mut Run, log: &Mutex<Log>) {
    let (rows, infinite) = {
        let mut log = lock(log);
        (std::mem::take(&mut log.model_rows), log.infinite.clone())
    };
    if let Some(Value::Array(records)) = run.manifest.get_mut("model") {
        records.extend(rows.into_iter().map(Value::Object));
    }
    if let Some(record) = infinite {
        run.manifest.set("infinite_model", Value::Object(record));
    }
}

fn lane_record(run: &mut Run) -> &mut Object {
    if !matches!(run.manifest.get("model_lane"), Some(Value::Object(_))) {
        run.manifest.set("model_lane", Value::Object(Object::new()));
    }
    match run.manifest.get_mut("model_lane") {
        Some(Value::Object(record)) => record,
        _ => unreachable!("set above"),
    }
}

/// The concurrent order of a run with model stages and two or more search workers.
pub fn concurrent(
    run: &mut Run,
    stages: &mut ModelStages,
    files: &[BundleFile],
    route: &str,
    listed: Option<&[Item]>,
    refute: &mut Refute,
) -> Result<(String, String), Fault> {
    // Refutation pass 1, the probe, on every worker before the lane starts.
    route_ran(run, "search-1");
    let last = match pass(run, refute, 1)? {
        Searched::Status(result) if POSITIVE.contains(&result.0.as_str()) => {
            return Ok(searched(run, result));
        }
        Searched::Status(result) if !UNSOLVED.contains(&result.0.as_str()) || !room(run) => {
            return Ok(result);
        }
        Searched::Status(result) => result,
        Searched::Stopped => unreachable!("no lane runs beside pass 1"),
    };
    // The model lane and the later steps follow: the deferred checkers start hashing in the background now.
    run.verifier.start_deferred();
    let log = Arc::new(Mutex::new(Log::default()));
    let workers = run.args.search_workers;
    let started = Instant::now();
    let window = window_seconds(run);
    let window_end = started + Duration::from_secs_f64(window.max(0.0));
    let lane = build(
        run,
        stages,
        files,
        (route, listed),
        &log,
        started,
        window_end,
    )?;
    let budget = run
        .args
        .memory_mib
        .saturating_sub(STAGE_ORDER.memory_margin_mib)
        .max(16);
    let mut record = Object::new();
    {
        let split = SearchSplit {
            lanes: workers,
            memory_mib: (budget * (workers - 1) / workers).max(16),
            cpu_ms: run
                .args
                .search_cpu_ms
                .map(|cpu| cpu.saturating_sub((window * 1000.0) as u64).max(1)),
            late_until: Some(window_end),
        };
        run.search_split = Some(split);
        record.set("search_lanes", Value::from(workers));
        record.set("search_memory_mib", Value::from(split.memory_mib));
        record.set(
            "search_cpu_ms",
            split.cpu_ms.map(Value::from).unwrap_or(Value::Null),
        );
        record.set("window_seconds", window);
        record.set("lane_memory_mib", Value::from(lane.memory_mib));
        record.set(
            "lane_seconds",
            lane.lane_end
                .saturating_duration_since(started)
                .as_secs_f64(),
        );
        record.set("tasks", Value::from(lane.tasks.len() as u64));
        record.set("rejected", Value::Array(Vec::new()));
        run.manifest.set("model_lane", Value::Object(record));
        let mut binaries = vec![lane.model_producer.clone()];
        if lane.infinite_left > 0 {
            binaries.insert(0, lane.infinite_producer.clone());
            route_ran(run, "infinite");
        }
        route_ran(run, "model-lane");
        let paths: Vec<&std::path::Path> = binaries.iter().map(PathBuf::as_path).collect();
        run.verify(&paths)?;
        run.start_lane(Box::new(lane))?;
    }
    // The completion step keeps its place before refutation pass 2, now beside the lane.
    let result = match super::ueq::step(run, files, listed, route) {
        Ok(Some(found)) => Ok(found),
        Ok(None) => passes(run, stages, (route, listed), refute, &log, last),
        Err(fault) => Err(fault),
    };
    run.stop_lane();
    run.search_split = None;
    merge(run, &log);
    if let Some(Value::Object(record)) = run.manifest.get_mut("infinite_model")
        && record.get("outcome").and_then(Value::as_str) == Some("running")
    {
        record.set("outcome", "existing-order");
        record.set("reason", "Infinite-model search found no checked candidate");
        record.set("elapsed_seconds", started.elapsed().as_secs_f64());
    }
    result
}

/// The model window: its share of the wall budget, within the CPU share of one worker.
fn window_seconds(run: &Run) -> f64 {
    let mut window = MODEL_WINDOW_SHARE * run.args.wall_seconds;
    if let Some(cpu) = run.args.search_cpu_ms {
        window = window.min(cpu as f64 / run.args.search_workers as f64 / 1000.0);
    }
    window
}

/// A model that needs the full memory budget can also be expensive to check. Leave extra time
/// for replay beyond the ordinary model window, taking at most half a window from the search.
/// Both modes stop the search at the same point. Only a retryable memory stop uses this deadline.
fn retry_after(wall: f64) -> f64 {
    let extra = STAGE_ORDER
        .model_reserve_seconds
        .min(wall * MODEL_WINDOW_SHARE / 2.0);
    STAGE_ORDER.refutation_share * wall - extra
}

/// The lane of this run: infinite tasks within the input caps, then the model tasks.
fn build(
    run: &mut Run,
    stages: &ModelStages,
    files: &[BundleFile],
    (route, listed): (&str, Option<&[Item]>),
    log: &Arc<Mutex<Log>>,
    started: Instant,
    window_end: Instant,
) -> Result<ModelLane, Fault> {
    let workers = run.args.search_workers;
    let command_end = run.command_deadline().min(run.supervisor.deadline());
    let lane_end = command_end
        .checked_sub(Duration::from_secs_f64(model_reserve(&run.args.check)))
        .unwrap_or(started)
        .min(window_end);
    let mut tasks = VecDeque::new();
    let mut infinite_left = 0;
    let mut infinite_end = started;
    if infinite::applies(run) && !run.has_assumptions() {
        let (seconds, explicit) = infinite::slice(run);
        if !seconds.is_finite() || seconds <= 0.0 {
            return Err(super::run::failure(
                Status::Inappropriate,
                "Infinite models require a finite positive slice",
                "infinite-model",
            ));
        }
        let allowance = seconds.min(
            command_end
                .min(window_end)
                .saturating_duration_since(started)
                .as_secs_f64(),
        );
        infinite_end = started + Duration::from_secs_f64(allowance);
        let mut record = Object::new();
        record.set("source", if explicit { "explicit" } else { "default" });
        record.set("requested_seconds", seconds);
        record.set("effective_seconds", allowance);
        record.set("placement", "lane");
        record.set("tasks", Value::Array(vec![]));
        if infinite::within_caps(files) {
            record.set("outcome", "running");
            for (kind, goal) in infinite::tasks(listed, route) {
                let label =
                    goal.map_or_else(|| kind.to_string(), |(index, _)| format!("goal-{index}"));
                let mut selection: Vec<OsString> = vec![format!("--{kind}").into()];
                if let Some((index, _)) = goal {
                    selection.push(index.to_string().into());
                }
                tasks.push_back(LaneTask::Infinite {
                    label,
                    kind,
                    goal,
                    selection,
                });
                infinite_left += 1;
            }
        } else {
            record.set("outcome", "existing-order");
            record.set("reason", infinite::CAPS);
            record.set("elapsed_seconds", 0.0);
        }
        lock(log).infinite = Some(record);
    }
    let fallback_at =
        run.supervisor.started + Duration::from_secs_f64(retry_after(run.args.wall_seconds));
    let model_tasks = ModelStages::tasks(route, listed);
    let model_left = model_tasks.len();
    tasks.extend(model_tasks.into_iter().map(LaneTask::Model));
    let budget = run
        .args
        .memory_mib
        .saturating_sub(STAGE_ORDER.memory_margin_mib)
        .max(16);
    Ok(ModelLane {
        tasks,
        infinite_left,
        model_left,
        infinite_end,
        lane_end,
        hard_end: command_end
            .checked_sub(Duration::from_millis(150))
            .unwrap_or(started),
        infinite_producer: run.binary("infinite_model", "producer"),
        model_producer: run.binary("model", "producer"),
        triples: stages.triples.clone(),
        memory_mib: (budget / workers).max(16),
        resume_mib: budget,
        model_bytes: model_limit(run),
        infinite_bytes: infinite::CERTIFICATE_BYTES.min(run.args.max_certificate_bytes),
        environment: run.environment.clone(),
        root: run.root.clone(),
        current: None,
        fallback_at,
        log: Arc::clone(log),
    })
}

/// How a refutation pass ended: with a status of its own, or stopped for a lane result.
enum Searched {
    Status((String, String)),
    Stopped,
}

/// Refutation pass `number`: pass 1 with the pass-one producer limit, later passes until the command deadline
/// (their producer leaves the checker reserve). A time or resource stop with the model reserve left is
/// ResourceOut, as in the sequential order.
fn pass(run: &mut Run, refute: &mut Refute, number: u32) -> Result<Searched, Fault> {
    let saved = run.supervisor.deadline();
    // A first producer call (`run::first_call`) started pass 1 already.
    let started = match &run.first {
        Some((_, at)) if number == 1 => *at,
        _ => Instant::now(),
    };
    if number == 1 {
        let window = Duration::from_secs_f64(
            STAGE_ORDER.pass_one_seconds + search_check_reserve(&run.args.check),
        );
        run.supervisor.set_deadline(saved.min(started + window));
    }
    // The pass's work comes from the plan: pass 1 its probe seconds, pass 2 the time to the deadline with the last
    // lane's share less the window it sleeps through, later passes the same on every lane.
    let (wall, check) = (run.args.wall_seconds, run.args.check.clone());
    run.search_work = Some(if number == 1 {
        SearchWork {
            pass: SearchPass::First,
            lane_units: pass_units(SearchPass::First, wall, &check),
            late_units: None,
        }
    } else {
        let lane_seconds = pass_seconds(SearchPass::BesideLane, wall, &check);
        SearchWork {
            pass: SearchPass::BesideLane,
            lane_units: search_units(lane_seconds),
            late_units: (number == 2)
                .then(|| search_units((lane_seconds - window_seconds(run)).max(0.0))),
        }
    });
    let stops = run.lane_stops();
    let result = refute(run, number);
    run.search_work = None;
    run.supervisor.set_deadline(saved);
    // Only the stop the lane asked for ends a pass as Stopped; every other outcome, a checker's rejection of the
    // search's certificate above all, keeps the handling it has in the sequential order.
    if run.lane_stops() > stops && result.is_err() {
        passed(run, number, started, "Stopped");
        discard_export(run);
        return Ok(Searched::Stopped);
    }
    let time_left =
        Instant::now() + Duration::from_secs_f64(model_reserve(&run.args.check)) < saved;
    match result {
        Ok((status, reason)) => {
            passed(run, number, started, &status);
            Ok(Searched::Status((status, reason)))
        }
        Err(Fault::Failure(error))
            if matches!(error.status, Status::Timeout | Status::ResourceOut) && time_left =>
        {
            passed(run, number, started, "ResourceOut");
            discard_export(run);
            let reason = match (number, error.status) {
                (1, Status::Timeout) => "Refutation pass 1 reached its time limit".to_string(),
                (_, Status::Timeout) => {
                    "The refutation stages used their share of the time budget".to_string()
                }
                _ => error.reason,
            };
            Ok(Searched::Status(("ResourceOut".to_string(), reason)))
        }
        Err(fault) => {
            passed(run, number, started, fault.status().name());
            Err(fault)
        }
    }
}

/// The search passes beside the lane, and every lane result in between.
fn passes(
    run: &mut Run,
    stages: &mut ModelStages,
    (route, listed): (&str, Option<&[Item]>),
    refute: &mut Refute,
    log: &Mutex<Log>,
    mut last: (String, String),
) -> Result<(String, String), Fault> {
    let mut number = 2;
    let mut search_done = false;
    loop {
        if !search_done {
            route_ran(run, &format!("search-{number}"));
            match pass(run, refute, number)? {
                Searched::Status(result) if POSITIVE.contains(&result.0.as_str()) => {
                    run.stop_lane();
                    return Ok(searched(run, result));
                }
                Searched::Status(result) => {
                    let unsolved = UNSOLVED.contains(&result.0.as_str());
                    last = result;
                    if !unsolved {
                        return Ok(last);
                    }
                    search_done = true;
                }
                Searched::Stopped => {}
            }
        }
        if !run.lane_stopped_main() {
            match run.wait_lane() {
                // The deadline ends the wait; the search's own status stands.
                Err(fault) if fault.status() == Status::Timeout => return Ok(last),
                other => other?,
            }
        }
        if lock(log).pending.is_none() {
            // The lane is done without a candidate, or it stopped the search at the fallback instant.
            return fallback(run, stages, route, listed, log, last);
        }
        if let Some(found) = settle(run, stages, log)? {
            run.stop_lane();
            return Ok(found);
        }
        run.resume_lane();
        if !search_done {
            if room(run) {
                number += 1;
            } else {
                search_done = true;
            }
        }
    }
}

/// After the search: model slice B with the whole memory for the model tasks that stopped on their memory share,
/// resuming at the domain they reached; otherwise the search's status.
fn fallback(
    run: &mut Run,
    stages: &mut ModelStages,
    route: &str,
    listed: Option<&[Item]>,
    log: &Mutex<Log>,
    last: (String, String),
) -> Result<(String, String), Fault> {
    run.stop_lane();
    merge(run, log);
    let bound = std::mem::take(&mut lock(log).memory_bound);
    if bound.is_empty() {
        return Ok(last);
    }
    for (label, ..) in ModelStages::tasks(route, listed) {
        let domain = bound
            .iter()
            .find(|(bound, _)| *bound == label)
            .map(|(_, domain)| *domain);
        stages.resume_at(&label, domain);
    }
    Ok(stages.slice_b(run, route, listed)?.unwrap_or(last))
}

/// Whether a new refutation pass still gets its minimum producer second.
fn room(run: &Run) -> bool {
    remaining(run) - search_check_reserve(&run.args.check) >= 1.0
}

/// Seal and check the lane's candidate. A candidate the checker does not accept, or that cannot be checked in
/// the time left, is recorded and not claimed; an external cancellation still ends the run.
fn settle(
    run: &mut Run,
    stages: &mut ModelStages,
    log: &Mutex<Log>,
) -> Result<Option<(String, String)>, Fault> {
    merge(run, log);
    let Some(pending) = lock(log).pending.take() else {
        return Ok(None);
    };
    let (label, route) = match &pending.task {
        LaneTask::Infinite { label, .. } => (label.clone(), "infinite"),
        LaneTask::Model((label, ..)) => (label.clone(), "model"),
    };
    let result = match &pending.task {
        LaneTask::Model(task) => {
            let domain = producer_outcome(0, &pending.output.stdout, &pending.output.stderr)
                .ok()
                .and_then(|(_, domain)| domain);
            let mut row = Object::new();
            row.set("task", label.as_str());
            row.set("slice", "lane");
            row.set("producer", "candidate");
            row.set("domain", domain.map(Value::from).unwrap_or(Value::Null));
            row.set("seconds", Value::from(pending.seconds as i64));
            if let Some(Value::Array(records)) = run.manifest.get_mut("model") {
                records.push(Value::Object(row));
            }
            // The check gets the time the sequential order leaves a candidate (the model reserve, plus a second for the
            // confirmation after it), so a check that does not end costs the search no more than that.
            let saved = run.supervisor.deadline();
            let cap =
                Instant::now() + Duration::from_secs_f64(STAGE_ORDER.model_reserve_seconds + 1.0);
            run.supervisor.set_deadline(saved.min(cap));
            let accepted =
                stages.accept(run, task, &format!("{label}-lane"), &pending.output.stdout);
            run.supervisor.set_deadline(saved);
            accepted
        }
        LaneTask::Infinite {
            kind,
            goal,
            selection,
            ..
        } => {
            let mut record = lock(log).infinite.clone().unwrap_or_default();
            let mut row = Object::new();
            row.set("task", label.as_str());
            row.set("producer_seconds", pending.seconds);
            row.set("producer_exit", code_value(pending.output.record.exit_code));
            let candidate = infinite::Candidate {
                label: &label,
                kind,
                goal: *goal,
                selection,
                snapshots: &stages.snapshots,
                triples: &stages.triples,
            };
            // The checker gets at most the infinite slice, as in the step order.
            let saved = run.supervisor.deadline();
            let slice = infinite::slice(run).0;
            run.supervisor
                .set_deadline(saved.min(Instant::now() + Duration::from_secs_f64(slice)));
            let outcome =
                infinite::candidate(run, &candidate, &pending.output.stdout, row, &mut record);
            run.supervisor.set_deadline(saved);
            let found = match outcome {
                Ok(infinite::Outcome::Accepted(status, reason)) => {
                    record.set("outcome", "accepted");
                    record.set("reason", reason.as_str());
                    if run.args.output == "tstp" {
                        run.manifest.set("export_note", infinite::TSTP_NOTE);
                    }
                    Ok((status, reason))
                }
                Ok(infinite::Outcome::Unchecked(status)) => {
                    record.set("outcome", "unchecked");
                    record.set("reason", NONE_REASON);
                    Ok((status, NONE_REASON.to_string()))
                }
                Ok(infinite::Outcome::Fallback(reason)) => {
                    Err(super::run::failure(Status::Error, reason, "infinite-model"))
                }
                Err(fault) => Err(fault),
            };
            if found.is_ok() {
                route_answered(run, "infinite");
            }
            lock(log).infinite = Some(record.clone());
            run.manifest.set("infinite_model", Value::Object(record));
            found
        }
    };
    match result {
        Ok(found) => Ok(Some(found)),
        Err(fault) if fault.status() != Status::Forced && remaining(run) > 0.15 => {
            let mut row = Object::new();
            row.set("task", label.as_str());
            row.set("route", route);
            row.set("status", fault.status().name());
            row.set("reason", fault.reason());
            if let Some(Value::Array(rows)) = lane_record(run).get_mut("rejected") {
                rows.push(Value::Object(row));
            }
            run.manifest.remove("model_check");
            run.manifest.remove("unchecked");
            discard_export(run);
            Ok(None)
        }
        Err(fault) => Err(fault),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_memory_retry_leaves_time_for_replay() {
        assert!((retry_after(60.0) - 39.0).abs() < 1e-9);
        assert!((retry_after(12.0) - 7.8).abs() < 1e-9);
        assert!((retry_after(120.0) - 82.0).abs() < 1e-9);
    }
}
