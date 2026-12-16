// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The version-8 profile: expanded TPTP input, the producers, the compiled Lean checkers, the model steps and
//! the exporters, with SZS output and a run record of schema "fang-v8-run-v1".

pub mod bundle;
pub mod classify;
pub mod cli;
pub mod epr;
pub mod epr_kernel;
pub mod identity;
pub mod infinite;
pub mod inproc;
pub mod kernel;
pub mod lane;
pub mod models;
pub mod protocol;
pub mod run;
pub mod signed;
pub mod stages;
pub mod ueq;
pub mod verify;

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

use fang_json::{Object, Value};
use fang_supervisor::guard::Worker;
use fang_supervisor::{Fault, Status, Supervisor, trace};

use crate::capability::{self, Capability, DEFAULT_CHECK, LANGUAGE};
use crate::manifest;
use crate::older::forced::{Published, Shared, processes};
use crate::output::{Delivery, Stream, emit};
use run::{Args, POSITIVE, Run, exit_code, output_bytes};

/// The saturation search of the third version: the producers take its options before their own arguments. This
/// schedule is the frozen V4 schedule, benchmarks/v4-schedule/schedule-v4-frozen.txt (SHA-256
/// c056a849c87480ca50296e2d44e911059bea42eee1b3d75fb19a13e3090f3c6d), without its final newline: 16 slices,
/// 200 shares. It has no splitting slice, so it produces only version-8 certificates. Input with assumption roles,
/// kernel replay and installations without the split checkers search with it.
pub const ASSUMPTION_SEARCH_SCHEDULE: &str = concat!(
    "1/step5,index:on,prune_passive:on;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "2/step5,index:on,prune_passive:on,horn_layer:on;",
    "2/step5,index:on,prune_passive:on,selection:none;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "goal_constants:on,nongoal_weight:5;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "ordering:lpo;",
    "3/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "2/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on;",
    "2/step5,index:on,prune_passive:on,selection:lightest-negative;",
    "15/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "28/step5,index:on,prune_passive:on,horn_layer:on;",
    "6/step5,index:on,prune_passive:on,selection:none;",
    "12/step5,index:on,prune_passive:on,selection:lightest-negative;",
    "10/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "precedence:invfreq;",
    "35/step5,index:on,prune_passive:on,selection:lookahead;",
    "79/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on"
);
/// The default schedule, benchmarks/v4-schedule/schedule-v4-candidate.txt (SHA-256
/// 6bb1ea0259a3cca5b5c110ec2d00b9758511476f37fe286295ff268cc29f2974), without its final newline: 16 slices, 200
/// shares, selected on the training list and compared on the validation list. Its `avatar:on` slices may produce
/// version-9 splitting certificates, so a checked run uses it only when the split checkers are installed.
pub const SEARCH_SCHEDULE: &str = concat!(
    "2/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
    "2/step5,index:on,prune_passive:on;",
    "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "3/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
    "2/step5,index:on,prune_passive:on,selection:none;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "goal_constants:on,nongoal_weight:5;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "ordering:lpo;",
    "12/step5,index:on,prune_passive:on,avatar:on;",
    "6/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0,avatar:on;",
    "3/step5,index:on,prune_passive:on;",
    "17/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "18/step5,index:on,prune_passive:on,selection:lightest-negative;",
    "7/step5,index:on,prune_passive:on,selection:none;",
    "55/step5,index:on,prune_passive:on,horn_layer:on;",
    "14/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "precedence:invfreq;",
    "55/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on"
);
/// The slice a schedule reserves for the complete lane: a refutation slice in the checked modes.
pub const COMPLETE_BASE_SLICE: &str = "step5,index:on,prune_passive:on,equality_factoring:on";
/// Options of a slice whose empty passive set is a satisfiability claim (`fang_saturation::search::saturation_claim`):
/// `COMPLETE_BASE_SLICE` with the demodulation redundancy check.
pub const COMPLETE_SLICE: &str =
    "step5,index:on,prune_passive:on,equality_factoring:on,demod_check:on";

/// A --casc schedule from `schedule`: every slice whose options are exactly `COMPLETE_BASE_SLICE` becomes
/// `COMPLETE_SLICE`; shares, order and every other slice stay, so the lanes do not move.
pub fn casc_schedule(schedule: &str) -> String {
    schedule
        .split(';')
        .map(|slice| match slice.split_once('/') {
            Some((share, options)) if options == COMPLETE_BASE_SLICE => {
                format!("{share}/{COMPLETE_SLICE}")
            }
            _ => slice.to_string(),
        })
        .collect::<Vec<_>>()
        .join(";")
}

/// Enable early LRS refusal on slices that simplify new clauses, as in the measured LRS schedule.
/// Shares and the complete slice stay unchanged. Explicit LRS settings are preserved.
pub fn lrs_schedule(schedule: &str) -> String {
    schedule
        .split(';')
        .map(|slice| match slice.split_once('/') {
            Some((_, options))
                if options.split(',').any(|option| option == "simplify_new:on")
                    && !options.split(',').any(|option| option.starts_with("lrs:")) =>
            {
                format!("{slice},lrs:on,lrs_early:on")
            }
            _ => slice.to_string(),
        })
        .collect::<Vec<_>>()
        .join(";")
}

/// Keep the early complete lookahead slices and use one longer slice for selection of either polarity.
/// The class schedules keep their measured slices; only the original 17-share slice is replaced.
pub fn strategy_schedule(schedule: &str) -> String {
    let original = "17/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0";
    let replacement =
        "17/step5,index:on,prune_passive:on,simplify_new:on,selection:lookahead-any,age_weight:1:1";
    let selected = schedule
        .split(';')
        .map(|slice| {
            if slice == original {
                replacement
            } else {
                slice
            }
        })
        .collect::<Vec<_>>()
        .join(";");
    lrs_schedule(&selected)
}

/// The --casc schedule, benchmarks/v4-schedule/schedule-v4-casc-saturation-v2.txt without its final newline: the
/// default schedule with slice 1, the first slice of lane 1, given the options `COMPLETE_SLICE` at its own 2 shares,
/// so that a saturation claim can come early; every share stays as in the default schedule. Only --casc and
/// --check none use it: a checked run cannot report a saturation claim, so the default schedule stays as selected.
pub const CASC_SEARCH_SCHEDULE: &str = concat!(
    "2/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
    "2/step5,index:on,prune_passive:on,equality_factoring:on,demod_check:on;",
    "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "3/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
    "2/step5,index:on,prune_passive:on,selection:none;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "goal_constants:on,nongoal_weight:5;",
    "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "ordering:lpo;",
    "12/step5,index:on,prune_passive:on,avatar:on;",
    "6/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0,avatar:on;",
    "3/step5,index:on,prune_passive:on;",
    "17/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "sine:2.0;",
    "18/step5,index:on,prune_passive:on,selection:lightest-negative;",
    "7/step5,index:on,prune_passive:on,selection:none;",
    "55/step5,index:on,prune_passive:on,horn_layer:on;",
    "14/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,",
    "precedence:invfreq;",
    "55/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on"
);
const SCHEMA: &str = "fang-v8-run-v1";
const SCOPE: &str =
    "Expanded TPTP CNF/FOF axioms with equality; no SAT, conjecture or search-completeness claim";
const ERROR_EXIT: u8 = 6;
const FORCED_EXIT: u8 = 9;

/// `fang --self-check`: the capability's fields, the running launcher and every pinned file, hashed against
/// the installation.
fn self_check(capability_path: &Path) -> ExitCode {
    // Every pinned file is hashed in full; the identity record is rewritten from the result (`identity::refresh`).
    let result = Capability::load(capability_path).and_then(|capability| {
        capability::check_launcher(&capability).map_err(Fault::Value)?;
        identity::refresh(&capability)
    });
    match result {
        Ok(count) => {
            println!(
                "% Fang self-check: {count} pinned files, the running launcher among them, match the installation"
            );
            ExitCode::SUCCESS
        }
        Err(fault) => {
            println!("% Fang self-check failed: {}", fault.python_str());
            ExitCode::from(ERROR_EXIT)
        }
    }
}

/// The record fields every finished run sets, on the main path or the Forced path.
fn finish(record: &mut Object, status: &str, reason: &str, stage: &str, started: Instant) {
    record.set("state", "finished");
    manifest::update(record, status, exit_code(status), reason, stage);
    record.set(
        "elapsed_before_status_seconds",
        Value::from(started.elapsed().as_secs_f64()),
    );
}

fn pending() -> Value {
    let mut delivery = Object::new();
    delivery.set("state", "pending");
    Value::Object(delivery)
}

fn written(output: &[u8], document: bool) -> Value {
    let mut delivery = Object::new();
    delivery.set("state", "written");
    delivery.set("bytes", Value::from(output.len() as u64));
    delivery.set("sha256", fang_hash::sha256_hex(output));
    delivery.set("document", document);
    Value::Object(delivery)
}

fn incomplete(record: &mut Object) {
    if let Some(Value::Object(delivery)) = record.get_mut("output_delivery") {
        delivery.set("state", "incomplete");
    }
}

/// The Forced record and status block, from what the main path last published.
fn forced(state: &Shared, started: Instant) -> (Object, Vec<u8>) {
    let mut record = state.manifest.clone();
    finish(
        &mut record,
        "Forced",
        "External cancellation",
        "adapter",
        started,
    );
    record.set("processes", state.processes.clone());
    record.set(
        "peak_adapter_tree_rss_kib",
        state.peak_kib.map_or(Value::Null, Value::from),
    );
    record.set("output_delivery", pending());
    let output = output_bytes(&record, "Forced", &[]);
    (record, output)
}

fn forced_delivery(record: &mut Object, output: &[u8], delivered: bool) {
    if delivered {
        record.set("output_delivery", written(output, false));
    } else {
        incomplete(record);
    }
}

enum Attempt {
    Help(String),
    Finished(String, String),
}

/// Run the version-8 profile on `arguments` (the command line without `--profile`) with the capability at
/// `capability`, and return its exit code.
pub fn run(worker: Worker, arguments: Vec<String>, capability: &Path) -> ExitCode {
    if arguments.iter().any(|argument| argument == "--self-check") {
        return self_check(capability);
    }
    let started = Instant::now();
    trace::mark("v8-run");
    let mut record = Object::new();
    record.set("schema", SCHEMA);
    record.set("state", "starting");
    record.set("check", DEFAULT_CHECK);
    record.set("check_source", "default");
    record.set("output", "status");
    record.set("problem_id", "fang_unavailable");
    record.set("language", LANGUAGE);
    record.set("scope", SCOPE);
    let published = Published::new(&record);
    published.on_parent_death(
        &worker,
        move |state| forced(state, started),
        forced_delivery,
    );
    let mut held: Option<Run> = None;
    let mut root: Option<PathBuf> = None;
    let outcome = attempt(
        &worker,
        &arguments,
        capability,
        &mut record,
        &published,
        &mut held,
        &mut root,
        started,
    );
    let refused = outcome.is_err();
    let (status, reason, stage) = match outcome {
        Ok(Attempt::Help(text)) => {
            let printed = worker.finalize(|| {
                use std::io::Write;
                let mut stdout = std::io::stdout().lock();
                stdout
                    .write_all(text.as_bytes())
                    .and_then(|()| stdout.flush())
            });
            return match printed {
                Some(Ok(())) => ExitCode::SUCCESS,
                Some(Err(_)) => ExitCode::from(ERROR_EXIT),
                None => ExitCode::from(FORCED_EXIT),
            };
        }
        Ok(Attempt::Finished(status, reason)) => (status, reason, "complete".to_string()),
        Err(Fault::Failure(failure)) => (
            failure.status.name().to_string(),
            failure.reason,
            failure.stage,
        ),
        Err(other) => ("Error".to_string(), other.reason(), "adapter".to_string()),
    };
    // A refusal before the run directory exists leaves no record to read.
    if refused && root.is_none() {
        state_refusal(&reason);
    }
    if let Some(run) = held.as_mut() {
        record = std::mem::take(&mut run.manifest);
    }
    finish(&mut record, &status, &reason, &stage, started);
    let supervisor = held.as_ref().map(|run| &run.supervisor);
    record.set(
        "processes",
        supervisor.map_or(Value::Array(Vec::new()), processes),
    );
    record.set(
        "peak_adapter_tree_rss_kib",
        supervisor.map_or(Value::Null, |supervisor| Value::from(supervisor.peak_kib)),
    );
    record.set("output_delivery", pending());
    published.publish(&record, supervisor);
    trace::mark("finalize");
    let ended = worker.finalize(|| conclude(&mut held, &mut record, status, root.as_deref()));
    ExitCode::from(ended.unwrap_or(FORCED_EXIT))
}

/// The reason of a refusal that left no run record, on stderr as `fang: <reason>`, its first word in lower case
/// unless it is an acronym. A closed or full stderr must not cost the status line, so a failed write is ignored.
fn state_refusal(reason: &str) {
    use std::io::Write;
    let mut chars = reason.chars();
    let text = match (chars.next(), chars.next()) {
        (Some(first), Some(second)) if first.is_uppercase() && second.is_lowercase() => {
            first.to_lowercase().chain(reason.chars().skip(1)).collect()
        }
        _ => reason.to_string(),
    };
    let _ = writeln!(std::io::stderr(), "fang: {text}");
}

/// The `try` body of the Python adapter's `main`: arguments, limits, the run directory, the first record, the
/// artifact notice and the pipeline.
#[allow(clippy::too_many_arguments)]
fn attempt(
    worker: &Worker,
    arguments: &[String],
    capability_path: &Path,
    record: &mut Object,
    published: &Published,
    held: &mut Option<Run>,
    owned: &mut Option<PathBuf>,
    started: Instant,
) -> Result<Attempt, Fault> {
    let values = match cli::arguments(arguments, true) {
        cli::Parsed::Help(text) => return Ok(Attempt::Help(text)),
        cli::Parsed::Refused(message) => {
            // The status names the problem when the command line got as far as its input; `run` states the reason.
            if let Some(input) = cli::input_of(arguments) {
                record.set("problem_id", run::problem_name(&input));
            }
            return Err(run::failure(
                Status::Error,
                format!("Invalid command arguments: {message}"),
                "adapter",
            ));
        }
        cli::Parsed::Values(values) => values,
    };
    let args = Args::from_values(&values)?;
    trace::mark("arguments");
    record.set("check", args.check.as_str());
    record.set("check_source", args.check_source.as_str());
    record.set("output", args.output.as_str());
    record.set("problem_id", run::problem_name(&args.input));
    published.publish(record, None);
    if args.check == "kernel" && !run::kernel_limits_met(&args) {
        return Err(run::failure(
            Status::Inappropriate,
            run::kernel_below(),
            "capability",
        ));
    }
    // The bounded, regular-file capability reader runs before activation. No input or runtime
    // inventory is read until the optional EPR command budget exists. The original started time
    // includes capability parsing in that deadline. Packages without EPR retain their old contract.
    run::requested_features(&args, capability_path)?;
    // Only a kernel run reads the capability before its run directory exists, to decide whether the EPR
    // kernel needs the command cgroup. Every other run keeps the earlier order, in which a missing or
    // invalid capability still gets a run directory and an Error record.
    let early = if args.check == "kernel" {
        Some(Capability::load(capability_path)?)
    } else {
        None
    };
    // Kernel services have their own process groups. The command slice includes both guard
    // processes and the wrapper's child slices, so their memory and lifetime stay bounded together.
    let command_lifetime = if early
        .as_ref()
        .is_some_and(|capability| capability.section("epr_kernel").is_some())
    {
        let limits = fang_epr_runtime::lifetime::Limits {
            wall_seconds: args.wall_seconds.floor() as u64,
            memory_mib: args.memory_mib,
            tasks: 512,
        };
        Some(
            fang_epr_runtime::lifetime::Lifetime::start_command(limits, started, worker.outer())
                .map_err(|e| run::failure(Status::Error, e, "command-budget"))?,
        )
    } else {
        None
    };
    trace::mark("features");
    let mut supervisor = Supervisor::new(run::limits(&args), Some(started))?;
    trace::mark("supervisor");
    supervisor.set_cancel_token(worker.cancel_token());
    let root: PathBuf = std::path::absolute(&args.artifacts)
        .map_err(Fault::at(&args.artifacts))?
        .components()
        .collect();
    manifest::create_run_root(&root).map_err(Fault::at(&root))?;
    if let Some(lifetime) = &command_lifetime {
        lifetime
            .write_record(&root.join("command-lifetime.properties"))
            .map_err(|e| run::failure(Status::Error, e, "command-budget"))?;
    }
    trace::mark("run-root");
    *owned = Some(root.clone());
    published.own(&root);
    record.set("state", "running");
    record.set("limits", supervisor.limits.to_json());
    // Descriptors this process inherited without close-on-exec, which every child inherits too (a stated
    // difference from Python's close_fds).
    record.set(
        "inherited_descriptors",
        supervisor.inherited_descriptors_json(),
    );
    record.set(
        "resource_method",
        if command_lifetime.is_some() { "Command-wide systemd cgroup v2: guard, worker, producers and kernel services; one deadline, aggregate memory, swap zero and task limit" }
        else { "One monotonic deadline; sampled adapter and owned-descendant RSS, not an address-space cap" },
    );
    record.set(
        "engine_limits",
        "Producer defaults of the accepted v8 producer; no search-limit flag",
    );
    fang_supervisor::write_json(&root.join("manifest.json"), &Value::Object(record.clone()))?;
    trace::mark("record-written");
    published.publish(record, Some(&supervisor));
    if args.auto_artifacts {
        let mut message = b"Fang artifacts: ".to_vec();
        message.extend_from_slice(&crate::older::python_path_bytes(&root));
        message.push(b'\n');
        let cancelled = || supervisor.cancelled();
        match emit(
            Stream::Stderr,
            message,
            supervisor.deadline(),
            Some(&cancelled),
        )? {
            Delivery::Written => {}
            Delivery::DeadlinePassed => {
                return Err(run::failure(
                    Status::Timeout,
                    "Caller did not accept artifact location before the deadline",
                    "artifact-output",
                ));
            }
            Delivery::Failed(error) => return Err(Fault::Os(error)),
        }
    }
    let capability = match early {
        Some(capability) => capability,
        None => Capability::load(capability_path)?,
    };
    trace::mark("capability");
    let run = held.insert(Run::new(
        args,
        supervisor,
        std::mem::take(record),
        root,
        capability,
    ));
    run.published = Some(published.clone());
    run.command_lifetime = command_lifetime;
    if inproc::applies(&run.capability, &run.args.check) {
        let shared_kib = run
            .args
            .memory_mib
            .saturating_sub(stages::STAGE_ORDER.memory_margin_mib)
            .saturating_mul(1024);
        run.inproc = Some(inproc::InProc::new(&run.capability, shared_kib, &run.root));
        run.manifest
            .set("producers", "in process (single-process --casc)");
    }
    let result = run::pipeline(run);
    trace::mark("pipeline-end");
    published.publish(&run.manifest, Some(&run.supervisor));
    let (status, reason) = result?;
    run.record_command_usage()?;
    run.supervisor.check_default()?;
    Ok(Attempt::Finished(status, reason))
}

/// The end of a run: documents, output preparation, the terminal checkpoint, the status delivery and the
/// final checkpoint. Returns the exit code.
fn conclude(
    held: &mut Option<Run>,
    record: &mut Object,
    mut status: String,
    root: Option<&Path>,
) -> u8 {
    trace::mark("conclude");
    let positive = |status: &str| POSITIVE.contains(&status);
    let documents = match held.as_mut() {
        Some(run) if positive(&status) => {
            run.manifest = std::mem::take(record);
            let documents = run::read_documents(run);
            *record = std::mem::take(&mut run.manifest);
            documents
        }
        _ => Vec::new(),
    };
    trace::mark("documents");
    let mut output = output_bytes(record, &status, &documents);
    if positive(&status)
        && let Some(run) = held.as_mut()
    {
        let checked = match run.supervisor.memory() {
            Ok(_) => run.supervisor.check("output-preparation", 0.15),
            Err(failure) => Err(failure),
        };
        if let Err(failure) = checked {
            status = failure.status.name().to_string();
            manifest::update(
                record,
                &status,
                exit_code(&status),
                &failure.reason,
                &failure.stage,
            );
            output = output_bytes(record, &status, &[]);
        }
    }
    let path = root.map(|root| root.join("manifest.json"));
    let supervisor = held.as_ref().map(|run| &run.supervisor);
    if let Some(path) = &path {
        let saved = manifest::terminal_checkpoint(path, record, supervisor, &positive, &exit_code);
        if saved != status {
            status = saved;
            output = output_bytes(record, &status, &[]);
        }
    }
    trace::mark("checkpoint-terminal");
    let live = supervisor.filter(|_| positive(&status));
    let deadline = live.map_or_else(
        || Instant::now() + Duration::from_millis(150),
        Supervisor::deadline,
    );
    let cancelled = || live.is_some_and(Supervisor::cancelled);
    let watched: Option<&dyn Fn() -> bool> = if live.is_some() {
        Some(&cancelled)
    } else {
        None
    };
    match emit(Stream::Stdout, output.clone(), deadline, watched) {
        Ok(Delivery::Written) => {
            record.set("output_delivery", written(&output, !documents.is_empty()));
            let note = record
                .get("export_note")
                .and_then(Value::as_str)
                .map(str::to_string);
            if positive(&status)
                && let Some(note) = note
            {
                let notice = format!("fang: {note}\n").into_bytes();
                let _ = emit(
                    Stream::Stderr,
                    notice,
                    Instant::now() + Duration::from_millis(150),
                    None,
                );
            }
        }
        Ok(Delivery::DeadlinePassed) => {
            status = "Timeout".to_string();
            let reason = "Caller did not accept status before the deadline";
            manifest::update(record, &status, exit_code(&status), reason, "status-output");
            incomplete(record);
        }
        Ok(Delivery::Failed(error)) => {
            status = "Error".to_string();
            let reason = Fault::Os(error).python_str();
            manifest::update(
                record,
                &status,
                exit_code(&status),
                &reason,
                "status-output",
            );
            incomplete(record);
        }
        Err(failure) => {
            status = failure.status.name().to_string();
            manifest::update(
                record,
                &status,
                exit_code(&status),
                &failure.reason,
                &failure.stage,
            );
            incomplete(record);
        }
    }
    trace::mark("status-written");
    if let Some(path) = &path {
        let supervisor = supervisor.filter(|_| positive(&status));
        status = manifest::terminal_checkpoint(path, record, supervisor, &positive, &exit_code);
    }
    trace::mark("checkpoint-final");
    u8::try_from(exit_code(&status)).unwrap_or(ERROR_EXIT)
}

#[cfg(test)]
mod strategy_tests {
    use super::*;

    #[test]
    fn new_selection_keeps_shares_lanes_and_the_complete_slice() {
        for schedule in [SEARCH_SCHEDULE, CASC_SEARCH_SCHEDULE] {
            let before = lrs_schedule(schedule);
            let after = strategy_schedule(schedule);
            let old: Vec<_> = before.split(';').collect();
            let new: Vec<_> = after.split(';').collect();
            assert_eq!(old.len(), new.len());
            for (index, (old, new)) in old.iter().zip(&new).enumerate() {
                assert_eq!(
                    old.split_once('/').unwrap().0,
                    new.split_once('/').unwrap().0
                );
                if index == 10 {
                    assert!(new.contains("selection:lookahead-any"));
                    assert!(new.contains("lrs:on,lrs_early:on"));
                    assert!(!new.contains("der:on"));
                    assert!(!new.contains("sine:"));
                } else {
                    assert_eq!(old, new);
                }
            }
        }
    }

    #[test]
    fn measured_schedules_keep_their_options() {
        for measured in [
            classify::portfolio(classify::Class::Cnf, 4).unwrap(),
            classify::selected(classify::Class::Cnf, 4).unwrap(),
        ] {
            assert_eq!(strategy_schedule(measured), lrs_schedule(measured));
            let casc = casc_schedule(measured);
            assert_eq!(strategy_schedule(&casc), lrs_schedule(&casc));
        }
    }
}
