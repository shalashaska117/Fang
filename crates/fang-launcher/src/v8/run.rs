// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The version-8 command: expanded TPTP input, the producers, the compiled Lean checkers, SZS status.
//!
//! Axiom-only single files go to the version-8 checker. Axiom-only inputs with include directives, distinct
//! objects or annotations go to the bundle producer and checker, and with --output tstp to the bundle exporter
//! after the checker accepted. Inputs with any role other than axiom, conjectures included, go to the signed
//! producer and checker, and with --output tstp the proved conjectures of a single file get one document each.
//! On every path, a compiled or unchecked run first takes the EPR step (`epr.rs`) when it is installed, then the
//! step order of `models.rs`: refutation pass 1, model slice A, the infinite-model step (`infinite.rs`),
//! refutation pass 2 and model slice B. With --check none the same steps run without any checker or exporter.
//! The run record and the first output line record which path ran; the second line names the checking mode.

use std::ffi::OsString;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use fang_json::{Object, Value};
use fang_supervisor::{
    Environment, Failure, Fault, Limits, Snapshot, Stage, StageOutput, Status, Supervisor,
};

use super::bundle;
use super::protocol::{self, ContractError};
use super::signed::{self, BundleFile, Checked, Item, Listing};
use super::stages::STAGE_ORDER;
use super::verify::{V8_MESSAGES, Verifier};
use crate::capability::{
    self, Capability, DEFAULT_CHECK, KERNEL_MINIMUMS, LANGUAGE, MAX_MODEL_BYTES, Pin,
};
use crate::older::forced::Published;

pub const PATHS: [(&str, &str); 3] = [
    ("single", "single file"),
    (
        "bundle",
        "bundle (include directives, distinct objects or annotations)",
    ),
    (
        "signed",
        "signed bundle (conjectures or other non-axiom roles)",
    ),
];
pub const POSITIVE: [&str; 4] = [
    "Unsatisfiable",
    "Theorem",
    "Satisfiable",
    "CounterSatisfiable",
];
pub const NONE_REASON: &str =
    "No checker ran on this result (--check none); the producer's candidate is reported as found";
pub const NONE_TSTP: &str = "TSTP output prints a checked refutation and is not available with --check none; rerun \
                             without --check for the compiled checker. No fallback was performed.";
pub const TSTP_UNAVAILABLE: &str = "TSTP output is not installed for version-8 input; rerun with --output status. No fallback was performed.";
pub const KERNEL_UNAVAILABLE: &str = "Kernel replay is not installed in this package; rerun without --check for the \
                                      compiled checker (the default; trusts the Lean compiler and runtime). No \
                                      fallback was performed.";
pub const KERNEL_SINGLE_ONLY: &str = "Kernel replay covers single-file axiom input; rerun without --check for the \
                                      compiled checker (the default). No fallback was performed.";
/// `--infinite-model-seconds` with kernel replay or an invalid slice; the command line refuses both first.
pub const INFINITE_KERNEL: &str = "Infinite-model search requires a finite positive slice and has no kernel replay; rerun \
                                   without --check kernel. No fallback was performed.";
pub const KERNEL_TSTP: &str = "TSTP output is not available with --check kernel; rerun with --output status, or \
                               without --check. No fallback was performed.";
/// A signed input whose documents no installed exporter covers: include directives, or the inputs task when
/// the conjecture exporter has no inputs mode.
pub const SIGNED_TSTP_SCOPE: &str = "TSTP output for this input is not available yet (include directives, or no conjecture to prove); no document \
     printed";
/// A signed single file with a distinct object: the conjecture exporter's decoder does not read objects.
pub const OBJECT_TSTP_SCOPE: &str = "TSTP output for a single file with conjectures and distinct objects is not available yet; no document printed";
/// The single-file exporter reads at most 1,000 statements.
pub const STATEMENT_LIMIT: usize = 1000;
pub const STATEMENT_LIMIT_NOTE: &str = "TSTP export stopped at the single-file exporter's limit of 1,000 statements; no document printed";

pub fn kernel_below() -> String {
    format!(
        "--check kernel needs at least {}; rerun with those flags, or without --check for the compiled checker (the \
         default). No fallback was performed.",
        super::cli::kernel_flags()
    )
}

fn mode_text(check: &str) -> &'static str {
    match check {
        "kernel" => "kernel replay requested",
        "none" => "not checked, the producer's result as found",
        _ => "checked by the compiled Lean checker",
    }
}

fn trust_text(check: &str) -> &'static str {
    match check {
        "kernel" => "Lean kernel trusted",
        "none" => "producer trusted, no checker ran",
        _ => "compiler and runtime trusted",
    }
}

/// Exit codes by status; the positive statuses exit 0.
pub fn exit_code(status: &str) -> i64 {
    if POSITIVE.contains(&status) {
        return 0;
    }
    Status::from_name(status)
        .map(|status| i64::from(status.exit_code()))
        .unwrap_or(6)
}

pub fn failure(status: Status, reason: impl Into<String>, stage: &str) -> Fault {
    Fault::Failure(Failure::new(status, reason, stage))
}

fn contract(error: ContractError, stage: &str) -> Fault {
    failure(Status::Error, error.0, stage)
}

/// Python's `bytes.decode("ascii", "replace")`: every byte above 127 becomes U+FFFD.
pub fn ascii_text(bytes: &[u8]) -> String {
    bytes
        .iter()
        .map(|&byte| {
            if byte.is_ascii() {
                char::from(byte)
            } else {
                '\u{fffd}'
            }
        })
        .collect()
}

/// Python's `str.strip()` on text decoded from ASCII.
pub fn python_strip(text: &str) -> &str {
    text.trim_matches(|character| {
        matches!(
            character,
            '\t' | '\n' | '\x0b' | '\x0c' | '\r' | '\x1c'..='\x1f' | ' '
        )
    })
}

/// The first line of a diagnostic, at most 200 characters: Python's
/// `(text.strip().splitlines() or ["no diagnostic"])[0][:200]` on the ASCII decoding.
pub fn first_line(bytes: &[u8]) -> String {
    let text = ascii_text(bytes);
    let stripped = python_strip(&text);
    if stripped.is_empty() {
        return "no diagnostic".to_string();
    }
    let end = stripped
        .find(['\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e'])
        .unwrap_or(stripped.len());
    stripped[..end].chars().take(200).collect()
}

/// An exit code as Python formats it: the number, or None for a child stopped by a signal.
pub fn python_code(code: Option<i32>) -> String {
    code.map_or_else(|| "None".to_string(), |code| code.to_string())
}

/// An exit code as the run record holds it: the number, or null.
pub fn code_value(code: Option<i32>) -> Value {
    code.map_or(Value::Null, |code| Value::from(i64::from(code)))
}

/// Write `data` to a new file at `path`; an existing file is an error, as Python's `open("xb")`.
pub fn write_new(path: &Path, data: &[u8]) -> Result<(), Fault> {
    std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .and_then(|mut file| std::io::Write::write_all(&mut file, data))
        .map_err(Fault::at(path))
}

/// The command's arguments after parsing and range checks.
#[derive(Clone, Debug)]
pub struct Args {
    pub input: PathBuf,
    pub artifacts: PathBuf,
    pub auto_artifacts: bool,
    pub tptp_root: Option<PathBuf>,
    pub check: String,
    pub check_source: String,
    pub output: String,
    pub max_solution_bytes: u64,
    pub wall_seconds: f64,
    pub infinite_model_seconds: Option<f64>,
    pub memory_mib: u64,
    pub search_workers: u64,
    pub search_cpu_ms: Option<u64>,
    pub max_input_bytes: u64,
    pub max_certificate_bytes: u64,
    pub max_log_bytes: u64,
    pub max_artifact_bytes: u64,
}

impl Args {
    pub fn from_values(values: &crate::cli::Values) -> Result<Args, Fault> {
        let text = |name: &str| values.text(name).map(str::to_string);
        let number = |name: &str| values.int(name).unwrap_or(0).max(0) as u64;
        let input = PathBuf::from(text("input").unwrap_or_default());
        let (artifacts, auto_artifacts) = match text("artifacts") {
            Some(path) => (PathBuf::from(path), false),
            None => {
                let token = fang_supervisor::fresh_token()?.replace('-', "");
                let current = std::env::current_dir().map_err(Fault::Os)?;
                (current.join(".local").join("runs").join(token), true)
            }
        };
        let tptp_root = text("tptp_root")
            .or_else(|| std::env::var("TPTP").ok().filter(|value| !value.is_empty()))
            .map(PathBuf::from);
        let (check, check_source) = if values.flag("casc") {
            ("none".to_string(), "casc".to_string())
        } else {
            match text("check") {
                Some(check) => (check, "explicit".to_string()),
                None => (DEFAULT_CHECK.to_string(), "default".to_string()),
            }
        };
        Ok(Args {
            input,
            artifacts,
            auto_artifacts,
            tptp_root,
            check,
            check_source,
            output: text("output").unwrap_or_else(|| "status".to_string()),
            max_solution_bytes: number("max_solution_bytes"),
            wall_seconds: values.float("wall_seconds").unwrap_or(60.0),
            infinite_model_seconds: values.float("infinite_model_seconds"),
            memory_mib: number("memory_mib"),
            search_workers: number("search_workers").max(1),
            search_cpu_ms: values.int("search_cpu_ms").map(|value| value as u64),
            max_input_bytes: number("max_input_bytes"),
            max_certificate_bytes: number("max_certificate_bytes"),
            max_log_bytes: number("max_log_bytes"),
            max_artifact_bytes: number("max_artifact_bytes"),
        })
    }

    fn minimum(&self, option: &str) -> f64 {
        match option {
            "--wall-seconds" => self.wall_seconds,
            "--memory-mib" => self.memory_mib as f64,
            _ => self.max_artifact_bytes as f64,
        }
    }
}

/// The SZS problem name: the input's base name without a trailing ".p", every control character replaced by `_`
/// so that the name cannot add a line to the output.
pub fn problem_name(path: &Path) -> String {
    let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    let name: String = absolute
        .file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
        .chars()
        .map(|character| {
            if character.is_control() {
                '_'
            } else {
                character
            }
        })
        .collect();
    match name.strip_suffix(".p") {
        Some(stem) if !stem.is_empty() => stem.to_string(),
        _ => name,
    }
}

/// Refuse kernel checking before any input is read: below its minimum limits, or when this installation has no
/// kernel mode, or with TSTP output. Other TSTP refusals come after routing, before search.
pub fn requested_features(args: &Args, capability_path: &Path) -> Result<(), Fault> {
    if let Some(seconds) = args.infinite_model_seconds {
        if !seconds.is_finite() || seconds <= 0.0 || args.check == "kernel" {
            return Err(failure(
                Status::Inappropriate,
                INFINITE_KERNEL,
                "capability",
            ));
        }
        // As for the default step, --check none needs only the producer.
        let capability = Capability::load(capability_path)?;
        let installed = |name: &str| capability.section_record("infinite_model", name).is_some();
        if !installed("producer") || (args.check != "none" && !installed("checker")) {
            return Err(failure(
                Status::Inappropriate,
                "Infinite-model search is not installed",
                "capability",
            ));
        }
    }
    if args.check == "kernel" {
        if KERNEL_MINIMUMS
            .iter()
            .any(|(option, minimum)| args.minimum(option) < *minimum as f64)
        {
            return Err(failure(Status::Inappropriate, kernel_below(), "capability"));
        }
        let installed = Capability::load(capability_path)
            .ok()
            .and_then(|capability| {
                capability
                    .section("kernel")
                    .or_else(|| capability.section("epr_kernel"))
                    .cloned()
            });
        if installed.is_none() {
            return Err(failure(
                Status::Inappropriate,
                KERNEL_UNAVAILABLE,
                "capability",
            ));
        }
        if args.output == "tstp" {
            return Err(failure(Status::Inappropriate, KERNEL_TSTP, "capability"));
        }
    }
    if args.check == "none" && args.output == "tstp" {
        return Err(failure(Status::Inappropriate, NONE_TSTP, "capability"));
    }
    Ok(())
}

pub fn kernel_limits_met(args: &Args) -> bool {
    KERNEL_MINIMUMS
        .iter()
        .all(|(option, minimum)| args.minimum(option) >= *minimum as f64)
}

/// One run of the command: its arguments, supervisor, record and pinned files.
pub struct Run {
    pub command_lifetime: Option<fang_epr_runtime::lifetime::Lifetime>,
    pub args: Args,
    pub supervisor: Supervisor,
    pub manifest: Object,
    pub root: PathBuf,
    pub capability: Capability,
    pub verifier: Verifier,
    pub environment: Environment,
    /// Original command deadline, before search and model slices narrow it.
    command_deadline: Instant,
    /// Where the record and the stage records are published for the Forced path, before and after each stage.
    pub published: Option<Published>,
    /// The search's share of the workers, memory and CPU while the model lane runs beside it (`models.rs`).
    pub search_split: Option<SearchSplit>,
    /// Refutation pass 1 on the first task, which the first producer call ran (`first_call`), and the instant that
    /// call started; pass 1 takes the output for its first task and counts its window from that instant.
    pub first: Option<(Result<StageOutput, Fault>, Instant)>,
    /// The single-process --casc (`inproc.rs`): the producers run in this process.
    pub inproc: Option<super::inproc::InProc>,
    /// The planned work of the next search producer (`stages::WorkPlan`), set by the step that runs it.
    pub search_work: Option<SearchWork>,
    /// The input class whose schedule the producers search with; absent on the version-8 path.
    pub search_class: Option<super::classify::Class>,
    pub search_formulas: u64,
}

/// The pass of a search producer, the work units of its lanes (`stages::WorkPlan`), and those of its last lane when it sleeps through the model window first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SearchWork {
    pub pass: super::stages::SearchPass,
    pub lane_units: u64,
    pub late_units: Option<u64>,
}

/// What the search keeps while the model lane runs beside it (`lane.rs`): its lanes, its memory in MiB, its
/// parallel CPU budget, and the instant until which its last lane sleeps (the end of the model window).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SearchSplit {
    pub lanes: u64,
    pub memory_mib: u64,
    pub cpu_ms: Option<u64>,
    pub late_until: Option<Instant>,
}

/// A refusal of the command lifetime with its status: the deadline is a Timeout, an event counter
/// a ResourceOut, anything else an Error.
fn command_failure(reason: String) -> Fault {
    let status = if reason == "global wall-time budget exhausted" {
        Status::Timeout
    } else if reason.starts_with("global resource budget exhausted:") {
        Status::ResourceOut
    } else {
        Status::Error
    };
    failure(status, reason, "command-budget")
}

impl Run {
    pub fn command_budget_check(&self) -> Result<(), Fault> {
        if let Some(lifetime) = &self.command_lifetime {
            lifetime.check().map_err(command_failure)?;
        }
        Ok(())
    }

    /// `command_budget_check` without the event counters, for a caller that reads a stage's own
    /// outcome before the counters can name the budget as its cause.
    pub fn command_running_check(&self) -> Result<(), Fault> {
        if let Some(lifetime) = &self.command_lifetime {
            lifetime.check_running().map_err(command_failure)?;
        }
        Ok(())
    }

    pub fn record_command_usage(&mut self) -> Result<(), Fault> {
        self.command_budget_check()?;
        self.record_usage()
    }

    fn record_usage(&mut self) -> Result<(), Fault> {
        if let Some(lifetime) = &self.command_lifetime {
            let mut record = Object::new();
            record.set("scope", lifetime.scope.as_str());
            record.set("slice", lifetime.slice.as_str());
            record.set("memory_max_bytes", lifetime.limits.memory_bytes());
            for (key, value) in lifetime
                .usage()
                .map_err(|e| failure(Status::Error, e, "command-budget"))?
            {
                record.set(key, value);
            }
            self.manifest.set("command_cgroup", Value::Object(record));
        }
        Ok(())
    }
    pub fn new(
        args: Args,
        supervisor: Supervisor,
        manifest: Object,
        root: PathBuf,
        capability: Capability,
    ) -> Run {
        let mut pins = capability.pins();
        // The running launcher is checked against the launcher's pin under the path it runs from.
        if let (Ok(running), Some(launcher)) = (
            std::env::current_exe(),
            pins.iter()
                .find(|pin| pin.path == capability.launcher().path)
                .cloned(),
        ) {
            pins.push(Pin {
                path: running,
                ..launcher
            });
        }
        let mut verifier = Verifier::new(pins, V8_MESSAGES);
        // --casc trusts the identity record everywhere; the default and kernel modes only on file systems whose ctime
        // the kernel maintains, and only for entries hashed within a day (`identity.rs`).
        let trust = if args.check == "none" {
            super::identity::Trust::Always
        } else {
            super::identity::Trust::KernelCtime
        };
        verifier.use_record(super::identity::Record::load(&capability.path).with_trust(trust));
        let mut environment = fang_supervisor::child_environment();
        environment.set("LEAN_NUM_THREADS", "1");
        Run {
            command_lifetime: None,
            args,
            command_deadline: supervisor.deadline(),
            supervisor,
            manifest,
            root,
            capability,
            verifier,
            environment,
            published: None,
            search_split: None,
            first: None,
            inproc: None,
            search_work: None,
            search_class: None,
            search_formulas: 0,
        }
    }

    fn publish(&self) {
        if let Some(published) = &self.published {
            published.publish(&self.manifest, Some(&self.supervisor));
        }
    }

    /// The path of a pinned binary of a section, for example ("bundle", "producer").
    pub fn binary(&self, section: &str, name: &str) -> PathBuf {
        if section.is_empty() {
            return self.capability.record(name).path;
        }
        self.capability
            .section_record(section, name)
            .map(|record| record.path)
            .unwrap_or_default()
    }

    /// Select the pinned version-9 executable only for a version-9 producer envelope.
    /// `stage` hashes the selected binary before execution.
    fn proof_binary(
        &self,
        section: &str,
        name: &str,
        split_name: &str,
        split: bool,
    ) -> Result<PathBuf, Fault> {
        if !split {
            return Ok(self.binary(section, name));
        }
        self.capability
            .section_record("split", split_name)
            .map(|record| record.path)
            .ok_or_else(|| {
                failure(
                    Status::Inappropriate,
                    "Version-9 split checking and export are not installed",
                    "adapter",
                )
            })
    }

    /// Hash the pinned files not hashed yet in this run, after those already in line, and list them in the
    /// record.
    pub fn verify(&mut self, paths: &[&Path]) -> Result<(), Fault> {
        self.command_budget_check()?;
        // In-process producers are the launcher's own code: their binaries are neither run nor verified.
        let paths = self.executed(paths);
        let paths = paths.as_slice();
        self.verifier.verify_checked(paths, &mut || {
            self.supervisor.check("adapter", 0.15).map_err(Fault::from)
        })?;
        self.manifest.set(
            "verified_before_run",
            Value::Array(
                self.verifier
                    .listed()
                    .into_iter()
                    .map(Value::from)
                    .collect(),
            ),
        );
        self.manifest.set(
            "verified_by_identity",
            Value::Array(
                self.verifier
                    .by_record()
                    .into_iter()
                    .map(Value::from)
                    .collect(),
            ),
        );
        Ok(())
    }

    /// The paths of `paths` that a stage executes: all of them, except the in-process producers.
    pub fn executed<'a>(&self, paths: &[&'a Path]) -> Vec<&'a Path> {
        paths
            .iter()
            .copied()
            .filter(|path| {
                self.inproc
                    .as_ref()
                    .is_none_or(|inproc| inproc.entry(path).is_none())
            })
            .collect()
    }

    /// Seal `data` for the stages: a 0400 snapshot file, or in memory on the single-process path.
    pub fn seal(&self, path: &Path, data: &[u8]) -> Result<Snapshot, Fault> {
        match &self.inproc {
            Some(inproc) => inproc.seal(path, data),
            None => Snapshot::create(path, data),
        }
    }

    /// Run one stage: its executable is verified at first use, then the supervisor runs it.
    pub fn stage(
        &mut self,
        name: &str,
        command: &[OsString],
        directory: &Path,
        stdin: Option<&Path>,
        stdout_limit: Option<u64>,
    ) -> Result<StageOutput, Fault> {
        self.stage_checked(name, command, directory, stdin, stdout_limit, true)
    }

    /// `stage` for a refutation producer: a result of the model lane may stop it (`models.rs`), and the
    /// supervisor then ends it with a Timeout that `Supervisor::lane_stopped_main` explains.
    pub fn search_stage(
        &mut self,
        name: &str,
        command: &[OsString],
        directory: &Path,
        stdin: Option<&Path>,
        stdout_limit: Option<u64>,
    ) -> Result<StageOutput, Fault> {
        if self.lane_stopped_main() {
            self.record_lane_stop();
            return Err(failure(Status::Timeout, fang_supervisor::LANE_STOP, name));
        }
        self.set_stoppable(true);
        let output = self.stage_checked(name, command, directory, stdin, stdout_limit, true);
        self.set_stoppable(false);
        output
    }

    // The lane (`lane.rs`) through the supervisor, or in process on the single-process path.

    pub fn start_lane(&mut self, lane: Box<dyn fang_supervisor::Lane>) -> Result<(), Fault> {
        match self.inproc.as_mut() {
            Some(inproc) => inproc.start_lane(&mut self.supervisor, lane),
            None => self.supervisor.start_lane(lane, &self.root.clone()),
        }
    }

    pub fn stop_lane(&mut self) -> bool {
        let stopped = match self.inproc.as_mut() {
            Some(inproc) => inproc.stop_lane(&mut self.supervisor),
            None => self.supervisor.stop_lane(),
        };
        self.record_panics();
        stopped
    }

    pub fn wait_lane(&mut self) -> Result<(), Fault> {
        match self.inproc.as_mut() {
            Some(inproc) => inproc.wait_lane(&mut self.supervisor),
            None => self.supervisor.wait_lane(&self.root.clone()),
        }
    }

    pub fn lane_stopped_main(&self) -> bool {
        match &self.inproc {
            Some(inproc) => inproc.lane_stopped_main(),
            None => self.supervisor.lane_stopped_main(),
        }
    }

    pub fn resume_lane(&mut self) {
        match self.inproc.as_mut() {
            Some(inproc) => inproc.resume_lane(),
            None => self.supervisor.resume_lane(),
        }
    }

    pub fn lane_stops(&self) -> u64 {
        match &self.inproc {
            Some(inproc) => inproc.lane_stops(),
            None => self.supervisor.lane_stops(),
        }
    }

    fn record_lane_stop(&mut self) {
        match self.inproc.as_mut() {
            Some(inproc) => inproc.record_lane_stop(),
            None => self.supervisor.record_lane_stop(),
        }
    }

    fn set_stoppable(&mut self, stoppable: bool) {
        match self.inproc.as_mut() {
            Some(inproc) => inproc.set_stoppable(stoppable),
            None => self.supervisor.set_stoppable(stoppable),
        }
    }

    /// The original command deadline, before any step narrows the supervisor's.
    pub fn command_deadline(&self) -> Instant {
        self.command_deadline
    }

    /// `stage` for a stage that reports its own outcome: after it, the command's deadline, limits
    /// and membership are checked but not its event counters, which the caller checks once it has
    /// read the stage's own outcome, so that a budget event never hides a rejection.
    pub fn stage_own_outcome(
        &mut self,
        name: &str,
        command: &[OsString],
        directory: &Path,
        stdin: Option<&Path>,
        stdout_limit: Option<u64>,
    ) -> Result<StageOutput, Fault> {
        self.stage_checked(name, command, directory, stdin, stdout_limit, false)
    }

    fn stage_checked(
        &mut self,
        name: &str,
        command: &[OsString],
        directory: &Path,
        stdin: Option<&Path>,
        stdout_limit: Option<u64>,
        events: bool,
    ) -> Result<StageOutput, Fault> {
        fang_supervisor::trace::mark_with("launcher-stage", name);
        let executable = PathBuf::from(&command[0]);
        self.verify(&[&executable])?;
        self.publish();
        fang_supervisor::trace::mark_with("launcher-stage-verified", name);
        let entry = self
            .inproc
            .as_ref()
            .and_then(|inproc| inproc.entry(&executable));
        let environment = self.environment.clone();
        let root = self.root.clone();
        let output = if let (Some(entry), Some(inproc)) = (entry, self.inproc.as_mut()) {
            inproc.run_stage(
                &mut self.supervisor,
                name,
                command,
                stdin,
                stdout_limit,
                entry,
            )
        } else {
            self.supervisor.run(&Stage {
                name,
                command,
                directory,
                run_root: &root,
                environment: Some(&environment),
                stdin,
                stdout_limit,
                cwd: None,
            })
        };
        self.record_panics();
        if events {
            self.record_command_usage()?;
        } else {
            self.command_running_check()?;
            self.record_usage()?;
        }
        self.publish();
        fang_supervisor::trace::mark_with("launcher-stage-end", name);
        output
    }

    /// The producer and search-lane panics of the single-process path (`inproc::take_panics`), added to the record's
    /// `in_process_panics`.
    pub fn record_panics(&mut self) {
        if self.inproc.is_none() {
            return;
        }
        let panics = super::inproc::take_panics();
        if panics.is_empty() {
            return;
        }
        let mut listed = match self.manifest.get("in_process_panics") {
            Some(Value::Array(items)) => items.clone(),
            _ => Vec::new(),
        };
        listed.extend(panics.into_iter().map(Value::from));
        self.manifest.set("in_process_panics", Value::Array(listed));
    }

    pub fn has_assumptions(&self) -> bool {
        self.manifest
            .get("assumption_roles")
            .and_then(Value::as_u64)
            .is_some_and(|count| count > 0)
    }

    /// Why this run searches with the version-8 schedule, if it does. Assumption-role checking and kernel replay
    /// accept only version-8 certificates, and an installation without the split checkers cannot check a
    /// version-9 one. With --check none nothing is checked, so that run keeps the default schedule.
    fn version8_reason(&self) -> Option<&'static str> {
        if self.has_assumptions() {
            Some("assumption-role checking requires certificate version 8")
        } else if self.args.check == "kernel" {
            Some("kernel replay requires certificate version 8")
        } else if self.args.check != "none" && self.capability.section("split").is_none() {
            Some("version-9 split checking is not installed")
        } else {
            None
        }
    }

    /// The parallel lanes of the search producer: the search workers, less the one the model lane takes.
    pub fn search_lanes(&self) -> u64 {
        self.search_split
            .map_or(self.args.search_workers, |split| split.lanes)
    }

    /// The search options of one producer run on `lanes` parallel lanes: its time limit is what is left of the
    /// current deadline less the checker reserve, its memory the command's limit less the margin the model steps
    /// also keep. While the model lane runs beside it, memory and CPU are the search's split (`SearchSplit`).
    pub fn search_options(&self, stats: &Path, lanes: u64) -> Vec<OsString> {
        let now = Instant::now();
        let left = self
            .supervisor
            .deadline()
            .saturating_duration_since(now)
            .as_secs_f64();
        let seconds = super::stages::search_seconds(left, &self.args.check);
        let late_ms = self
            .search_split
            .and_then(|split| split.late_until)
            .map(|until| until.saturating_duration_since(now).as_millis() as u64)
            .filter(|milliseconds| *milliseconds > 0 && lanes > 1);
        let memory = self.search_split.map_or_else(
            || {
                self.args
                    .memory_mib
                    .saturating_sub(STAGE_ORDER.memory_margin_mib)
                    .max(16)
            },
            |split| split.memory_mib,
        );
        let cpu_ms = self
            .search_split
            .map_or(self.args.search_cpu_ms, |split| split.cpu_ms);
        let mut result: Vec<OsString> = [
            "--search".to_string(),
            "v3".to_string(),
            "--time-limit".to_string(),
            seconds.to_string(),
            "--memory-mib".to_string(),
            memory.to_string(),
            "--set".to_string(),
            format!(
                "portfolio={}",
                if self.version8_reason().is_some() {
                    super::ASSUMPTION_SEARCH_SCHEDULE.to_string()
                } else {
                    super::classify::for_input(
                        self.search_class,
                        self.search_formulas,
                        lanes,
                        self.search_work
                            .is_some_and(|s| s.pass == super::stages::SearchPass::First),
                        self.args.check == "none",
                    )
                }
            ),
        ]
        .into_iter()
        .map(OsString::from)
        .collect();
        if lanes > 1 {
            result.extend(os([
                "--set".to_string(),
                format!("parallel_workers={lanes}"),
                "--set".to_string(),
                format!("parallel_cpu_ms={}", cpu_ms.unwrap_or(0)),
                "--stats".to_string(),
                stats.display().to_string(),
            ]));
            if let Some(milliseconds) = late_ms {
                result.extend(os([
                    "--set".to_string(),
                    format!("parallel_late_ms={milliseconds}"),
                ]));
            }
        }
        // Work units from the plan, not from the time left: the time limit above is only the outer cap. The version-8
        // route keeps the time-sliced search of its frozen schedule, which its kernel and assumption checks were
        // qualified with. The last lane gets its own units only when it starts late.
        if let Some(work) = self
            .search_work
            .filter(|_| self.version8_reason().is_none())
        {
            result.extend(os([
                "--set".to_string(),
                format!("work_limit={}", work.lane_units),
            ]));
            if let Some(late) = work.late_units.filter(|_| late_ms.is_some()) {
                result.extend(os(["--set".to_string(), format!("late_work_limit={late}")]));
            }
            // A checked pass paces its slices to the unchecked deadline (`stages::pace_extra_ms`).
            if let Some(extra) = super::stages::pace_extra_ms(work.pass, left, &self.args.check) {
                result.extend(os(["--set".to_string(), format!("pace_extra_ms={extra}")]));
            }
        }
        // One lane keeps a stats record too, so that an unsolved run states why each slice stopped. The version-8 route
        // keeps its frozen command line.
        if lanes <= 1 && self.version8_reason().is_none() {
            result.extend(os(["--stats".to_string(), stats.display().to_string()]));
        }
        result
    }

    /// Each sealed file is still the one handed to the stages: its identity and bytes on disk, or, for an in-memory
    /// file of the single-process path (`inproc.rs`), which has no file that could change, its bytes as held.
    pub fn verify_sealed(&self, snapshots: &[&Snapshot]) -> Result<(), Fault> {
        let mut check = || self.supervisor.check_default();
        for snapshot in snapshots {
            if !self
                .inproc
                .as_ref()
                .is_some_and(|inproc| inproc.holds(snapshot))
            {
                snapshot.verify(&mut check)?;
            }
        }
        Ok(())
    }

    /// After execution and before a positive status: the sealed files, the executed binaries' identities, the
    /// memory sample, the run tree's size and the deadline.
    pub fn confirm(&mut self, snapshots: &[&Snapshot], stage: &str) -> Result<(), Fault> {
        fang_supervisor::trace::mark_with("confirm", stage);
        self.record_command_usage()?;
        self.verify_sealed(snapshots)?;
        self.verifier.check_identities()?;
        self.supervisor.memory().map_err(Fault::Failure)?;
        self.supervisor.tree_bytes(&self.root)?;
        self.supervisor.check(stage, 0.15).map_err(Fault::Failure)?;
        fang_supervisor::trace::mark_with("confirmed", stage);
        Ok(())
    }

    fn read_regular(&self, path: &Path, limit: u64) -> Result<Vec<u8>, Fault> {
        let mut check = || self.supervisor.check_default();
        fang_supervisor::read_regular(path, limit, &mut check)
    }

    /// --check none: the producer's candidate stands as the result, with no checker run on it. The sealed files
    /// and certificates must still be the ones the producer read and wrote, and the executed binaries the ones
    /// hashed before they ran; only the checking step is left out. `route` names the producer: search, epr,
    /// model or infinite.
    pub fn unchecked(&mut self, snapshots: &[&Snapshot], route: &str) -> Result<(), Fault> {
        self.confirm(snapshots, "unchecked")?;
        let mut record = Object::new();
        record.set("reason", NONE_REASON);
        record.set("trust", "the producer");
        record.set("route", route);
        self.manifest.set("unchecked", Value::Object(record));
        Ok(())
    }

    /// Print the TSTP document of what the checker has accepted, or record why there is none. An export error,
    /// an invalid document, a resource stop or a time-out only removes the document; the status stays what the
    /// checker decided. Any other supervisor failure during the export is raised again.
    pub fn export_document(
        &mut self,
        command: &[OsString],
        label: &str,
        solution: &str,
    ) -> Result<(), Fault> {
        let name = self.input_name();
        // Export starts only after acceptance. Search slices no longer need
        // their remaining time; output may use the original command budget.
        // Keep that deadline for post-export integrity checks as well.
        let saved = self.command_deadline;
        let reserve = Duration::from_secs_f64(STAGE_ORDER.export_reserve_seconds);
        self.supervisor
            .set_deadline(saved.checked_sub(reserve).unwrap_or(saved));
        let mut record = Object::new();
        record.set("file_name", name.as_str());
        self.manifest.set("export", Value::Object(record.clone()));
        let directory = self.root.join(label);
        let limit = Some(self.args.max_solution_bytes);
        let outcome = self.stage(label, command, &directory, None, limit);
        self.supervisor.set_deadline(saved);
        let output = match outcome {
            Ok(output) => output,
            Err(Fault::Failure(error))
                if matches!(
                    error.status,
                    Status::Timeout | Status::MemoryOut | Status::ResourceOut
                ) =>
            {
                record.set("state", "resource");
                record.set("detail", error.status.name());
                self.manifest.set("export", Value::Object(record));
                self.manifest.set(
                    "export_note",
                    format!(
                        "TSTP export stopped at a resource limit ({}); no document printed",
                        error.status.name()
                    ),
                );
                return Ok(());
            }
            Err(other) => return Err(other),
        };
        let code = output.record.exit_code;
        record.set("exit_code", code_value(code));
        if code == Some(0) && output.stderr.is_empty() && is_document(&output.stdout) {
            let path = self.root.join(solution);
            write_new(&path, &output.stdout)?;
            record.set("state", "document");
            record.set("bytes", Value::from(output.stdout.len() as u64));
            record.set("sha256", fang_hash::sha256_hex(&output.stdout));
            record.set("path", path.display().to_string());
            self.manifest.set("export", Value::Object(record));
            return Ok(());
        }
        let first = first_line(&output.stderr);
        record.set("state", "failed");
        record.set("diagnostic", first.as_str());
        self.manifest.set("export", Value::Object(record));
        self.manifest.set(
            "export_note",
            format!(
                "TSTP export failed (exit {}: {first}); no document printed",
                python_code(code)
            ),
        );
        Ok(())
    }

    pub fn input_name(&self) -> String {
        std::path::absolute(&self.args.input)
            .ok()
            .and_then(|path| {
                path.file_name()
                    .map(|name| name.to_string_lossy().into_owned())
            })
            .unwrap_or_default()
    }
}

/// A document: one or more lines of printable ASCII.
fn is_document(bytes: &[u8]) -> bool {
    !bytes.is_empty()
        && bytes.ends_with(b"\n")
        && bytes
            .split(|&byte| byte == b'\n')
            .all(|line| line.iter().all(|&byte| (b' '..=b'~').contains(&byte)))
}

fn os(items: impl IntoIterator<Item = impl Into<OsString>>) -> Vec<OsString> {
    items.into_iter().map(Into::into).collect()
}

/// The status a model candidate stands for, checked or not: a countermodel for a goal task, a model of the
/// inputs otherwise. The model and infinite-model checkers accept by the same rule.
pub fn model_status(kind: &str) -> &'static str {
    if kind == "goal" {
        "CounterSatisfiable"
    } else {
        "Satisfiable"
    }
}

/// Record that a step of the order started: `epr`, `search-1`, `model-a`, `infinite`, `search-2`, `model-b`,
/// or `search` for a single refutation.
pub fn route_ran(run: &mut Run, step: &str) {
    if let Some(Value::Object(routes)) = run.manifest.get_mut("routes")
        && let Some(Value::Array(ran)) = routes.get_mut("ran")
    {
        ran.push(Value::from(step));
    }
}

/// Record the step that gave the pipeline's positive status, and whether a Lean checker accepted it.
pub fn route_answered(run: &mut Run, step: &str) {
    let checked = run.args.check != "none";
    if let Some(Value::Object(routes)) = run.manifest.get_mut("routes") {
        routes.set("answered", step);
        routes.set("checked", checked);
    }
}

/// The pipeline of one run after the record and run directory exist: routing, then the path's stages. The
/// `routes` record lists the steps that ran and the one that answered.
pub fn pipeline(run: &mut Run) -> Result<(String, String), Fault> {
    let mut routes = Object::new();
    routes.set("ran", Value::Array(Vec::new()));
    routes.set("answered", Value::Null);
    routes.set("checked", false);
    run.manifest.set("routes", Value::Object(routes));
    routed(run)
}

fn routed(run: &mut Run) -> Result<(String, String), Fault> {
    run.manifest
        .set("capability", Value::Object(run.capability.value().clone()));
    run.manifest
        .set("capability_sha256", run.capability.sha256.as_str());
    let launcher = std::env::current_exe()
        .map_err(|_| Fault::Value("Cannot locate the running launcher".to_string()))?;
    // Hashed from the start, before the input is routed: with --check none the signed path's conjecture lister,
    // which most inputs run first, and on every route that takes the EPR step the EPR producer, which runs first
    // or second. The launcher's own hash, needed first, starts at once beside them (`verify` below).
    let mut early = Vec::new();
    if run.capability.first_call() {
        // The first producer call runs the signed task producer first, in both modes: the single-file one for a
        // single file without includes, else the cited one, which also lists the goals with --check none.
        early.extend(
            run.capability
                .section_record("signed", "single_producer")
                .map(|record| record.path),
        );
        early.extend(
            run.capability
                .section_record("signed", "producer")
                .map(|record| record.path),
        );
    } else if run.args.check == "none"
        && let Some(lister) = run.capability.section_record("signed", "producer")
    {
        early.push(lister.path);
    }
    if super::epr::applies(run) {
        early.push(run.binary("epr", "producer"));
    }
    // In-process producers (`inproc.rs`) are neither run nor verified.
    let early: Vec<&Path> = run.executed(&early.iter().map(PathBuf::as_path).collect::<Vec<_>>());
    run.verifier.start(&early);
    fang_supervisor::trace::mark("launcher-hash");
    run.verify(&[&launcher])?;
    fang_supervisor::trace::mark("launcher-verified");
    let data = run.read_regular(&run.args.input.clone(), run.args.max_input_bytes)?;
    let source = run.seal(&run.root.join("input.p"), &data)?;
    let mut input = Object::new();
    input.set(
        "caller_path",
        std::path::absolute(&run.args.input)
            .unwrap_or_default()
            .display()
            .to_string(),
    );
    input.set("bytes", Value::from(data.len() as u64));
    input.set("sha256", source.sha256.as_str());
    input.set(
        "child_identity",
        if run.inproc.is_some() {
            "held in memory for the in-process producers (single-process --casc); its bytes are what they read"
        } else {
            "0400 file in the run directory; identity and hash checked after every child"
        },
    );
    run.manifest.set("input", Value::Object(input));
    let name = run.input_name();
    let plain_bundle = bundle::needs_bundle(&data);
    let mut files = vec![BundleFile {
        root: "base".to_string(),
        path: name.clone(),
        location: None,
        data: data.clone(),
    }];
    if plain_bundle {
        let base = std::path::absolute(&run.args.input)
            .ok()
            .and_then(|path| path.parent().map(Path::to_path_buf))
            .unwrap_or_default();
        let tptp = run
            .args
            .tptp_root
            .as_ref()
            .map(|root| std::path::absolute(root).unwrap_or_else(|_| root.clone()));
        let mut total = data.len() as u64;
        let supervisor = &run.supervisor;
        let mut read = |location: &Path| -> Result<Vec<u8>, Fault> {
            let mut check = || supervisor.check_default();
            let bytes = fang_supervisor::read_regular(location, signed::FILE_BYTES, &mut check)?;
            total += bytes.len() as u64;
            if total > signed::TOTAL_BYTES {
                return Err(failure(
                    Status::ResourceOut,
                    "Bundle total byte limit exceeded",
                    "bundle-discovery",
                ));
            }
            Ok(bytes)
        };
        files = signed::discover(&name, data.clone(), &base, tptp.as_deref(), &mut read)?;
    }
    fang_supervisor::trace::mark("discovered");
    let route = signed::route(&files, plain_bundle);
    run.manifest.set("path", route);
    // The existing EPR/model/export checkers frame every captured file before include selection.
    // They refuse an assumption role even when its formula is excluded by a selection.
    let assumptions = signed::assumption_count(&files);
    if assumptions > 0 {
        run.manifest
            .set("assumption_roles", Value::from(assumptions as u64));
        let mut selected = Object::new();
        selected.set("name", "v4-frozen-without-avatar");
        selected.set(
            "reason",
            "assumption-role checking requires certificate version 8",
        );
        selected.set("portfolio", super::ASSUMPTION_SEARCH_SCHEDULE);
        run.manifest.set("search_schedule", Value::Object(selected));
        if run.args.output == "tstp" {
            return Err(failure(
                Status::Inappropriate,
                signed::TSTP_ASSUMPTION,
                "capability",
            ));
        }
    }
    let tstp = run.capability.section("tstp").cloned();
    let has = |name: &str| {
        tstp.as_ref()
            .is_some_and(|section| section.contains_key(name))
    };
    if run.args.output == "tstp"
        && (tstp.is_none()
            || (route == "signed" && !has("goal_exporter"))
            || (route == "bundle" && !has("bundle_exporter")))
    {
        let message = match route {
            "single" => TSTP_UNAVAILABLE,
            "bundle" => bundle::TSTP_UNAVAILABLE,
            _ => signed::TSTP_UNAVAILABLE,
        };
        return Err(failure(Status::Inappropriate, message, "capability"));
    }
    let kernel_installed = run.capability.section("kernel").is_some();
    if run.args.check == "kernel" && run.capability.section("epr_kernel").is_some() {
        route_ran(run, "epr");
        if let Some(result) = super::epr_kernel::pipeline(run, &files, route == "signed")? {
            route_answered(run, "epr");
            return Ok(result);
        }
    }
    if run.args.check == "kernel" && (route != "single" || !kernel_installed) {
        let message = if kernel_installed {
            KERNEL_SINGLE_ONLY
        } else {
            KERNEL_UNAVAILABLE
        };
        return Err(failure(Status::Inappropriate, message, "capability"));
    }
    if route != "single" && run.capability.section(route).is_none() {
        let message = if route == "signed" {
            signed::NOT_INSTALLED
        } else {
            bundle::NOT_INSTALLED
        };
        return Err(failure(Status::Inappropriate, message, "capability"));
    }
    if run.args.check == "kernel"
        && run
            .capability
            .value()
            .get("engine_preparation")
            .and_then(Value::as_str)
            == Some("named")
        && run
            .capability
            .section_record("kernel", "producer")
            .is_none()
    {
        return Err(failure(
            Status::Inappropriate,
            "Kernel replay needs its pinned unnamed producer; the installed main engine uses naming",
            "capability",
        ));
    }
    // Input with assumption roles recorded its schedule above.
    if assumptions == 0 {
        if let Some(reason) = run.version8_reason() {
            let mut selected = Object::new();
            selected.set("name", "v4-frozen-without-avatar");
            selected.set("reason", reason);
            selected.set("portfolio", super::ASSUMPTION_SEARCH_SCHEDULE);
            run.manifest.set("search_schedule", Value::Object(selected));
        } else {
            let features = super::classify::features(&files);
            let class = super::classify::class(&features);
            run.search_class = Some(class);
            run.search_formulas = features.formulas();
            let mut record = super::classify::record(&features, class, run.args.search_workers);
            let order = |probe| {
                super::classify::for_input(
                    Some(class),
                    run.search_formulas,
                    run.args.search_workers,
                    probe,
                    run.args.check == "none",
                )
            };
            let full = order(false);
            if full.contains("premise_rank:32,") {
                record.set("name", "v15-ranked-coverage-strategy-lrs");
            }
            record.set("portfolio", full);
            record.set("probe_portfolio", order(true));
            run.manifest.set("search_schedule", Value::Object(record));
        }
    }
    let binaries = route_binaries(run, route, &files);
    let paths: Vec<&Path> = binaries.iter().map(PathBuf::as_path).collect();
    let paths = run.executed(&paths);
    fang_supervisor::trace::mark("routed");
    run.verifier.start(&paths);
    fang_supervisor::trace::mark("hashing-started");
    let mut stages = if assumptions > 0 {
        None
    } else {
        super::models::ModelStages::new(run, &files)?
    };
    if run.args.check == "compiled" {
        let checkers = checker_binaries(run, route, stages.is_some());
        let paths: Vec<&Path> = checkers.iter().map(PathBuf::as_path).collect();
        run.verifier.defer_beside(&paths);
    }
    fang_supervisor::trace::mark("model-stages");
    // The signed path takes the EPR step after its checker (with --check none, its producer) has listed the
    // conjectures; the infinite-model step runs inside the step order, which has that listing on every path.
    if route != "signed"
        && let Some(found) = super::epr::first_step(run, &files, None, None)?
    {
        return Ok(found);
    }
    match route {
        "signed" => signed_pipeline(run, &source, &files, stages.as_mut()),
        "bundle" => super::models::around(
            run,
            stages.as_mut(),
            &files,
            "bundle",
            None,
            &mut |run, attempt| bundle_pipeline(run, &source, attempt),
        ),
        _ => super::models::around(
            run,
            stages.as_mut(),
            &files,
            "single",
            None,
            &mut |run, attempt| single_pipeline(run, &source, attempt),
        ),
    }
}

/// The checkers of the later steps a compiled run on `route` may execute, in the order it may first need them:
/// the EPR checker when the EPR step applies, the model checker when the run has model steps, the infinite-model
/// checker and the unit-equality completion checker when their steps apply, and the route checker's version-9
/// variant when the schedule may produce version 9. The route checker itself is in the main line
/// (`route_binaries`). The run keeps these for a second background line with `BESIDE_THREADS` threads, which
/// starts when refutation pass 1 ends without an answer and a model or completion step follows
/// (`models::around`); one needed before that is hashed at once with the automatic thread count (see `PER_RUN`,
/// before_execution).
fn checker_binaries(run: &Run, route: &str, models: bool) -> Vec<PathBuf> {
    let record = |section: &str, name: &str| {
        run.capability
            .section_record(section, name)
            .map(|record| record.path)
    };
    let split = match route {
        "single" => "checker",
        "bundle" => "bundle_checker",
        _ => "signed_checker",
    };
    let mut paths = Vec::new();
    if super::epr::applies(run) {
        paths.extend(record("epr", "checker"));
    }
    if models {
        paths.extend(record("model", "checker"));
    }
    if super::infinite::applies(run) {
        paths.extend(record("infinite_model", "checker"));
    }
    // The completion step skips input with assumption roles.
    if super::ueq::applies(run) && !run.has_assumptions() {
        paths.extend(record("ueq_completion", "checker"));
    }
    if run.version8_reason().is_none() {
        paths.extend(record("split", split));
    }
    paths
}

/// The pinned files a run on `route` may execute in its refutation passes, in the order they first run, after
/// the EPR producer when the EPR step applies; the run starts hashing them once the input is routed (see
/// `PER_RUN`, before_execution). The checkers of later steps are left to `checker_binaries`.
fn route_binaries(run: &Run, route: &str, files: &[BundleFile]) -> Vec<PathBuf> {
    let check = run.args.check.as_str();
    let tstp = run.args.output == "tstp";
    let named = |section: &str, names: &[&str]| -> Vec<PathBuf> {
        names
            .iter()
            .filter_map(|name| run.capability.section_record(section, name))
            .map(|record| record.path)
            .collect()
    };
    let mut paths = match (route, check) {
        ("single", "kernel") => {
            let mut paths = vec![single_producer(run)];
            paths.extend(named("kernel", &["witness", "entry", "installation"]));
            paths
        }
        ("single", "none") => vec![run.binary("", "engine")],
        ("single", _) => vec![run.binary("", "engine"), run.binary("", "checker")],
        ("signed", "none") if run.capability.first_call() => vec![signed_producer(run, files).1],
        ("signed", "none") => vec![
            run.binary("signed", "producer"),
            signed_producer(run, files).1,
        ],
        // The checker lists the conjectures before the producer runs.
        ("signed", _) => vec![
            run.binary("signed", "checker"),
            signed_producer(run, files).1,
        ],
        (section, "none") => named(section, &["producer"]),
        (section, _) => named(section, &["producer", "checker"]),
    };
    if tstp && check == "compiled" {
        paths.extend(match route {
            "single" => named("tstp", &["exporter"]),
            "bundle" => named("tstp", &["bundle_exporter"]),
            _ => named(
                "tstp",
                &["goal_exporter", "inputs_exporter", "cited_exporter"],
            ),
        });
    }
    // The model producer and exporter are hashed when the model step first runs them; a run that ends in pass 1
    // never reads them. The EPR step runs its producer before the refutation passes, so it is hashed first (it
    // is already in line from the start of `routed`). The infinite-model producer, like the model producer, is
    // hashed when the infinite-model step first runs it.
    // With the model lane (`lane::applies`) both producers start beside refutation pass 2, so they are hashed
    // right after the search producer, which pass 1 needs first, whatever comes before it on the route.
    if super::lane::applies(run) {
        let mut lane = Vec::new();
        if super::infinite::applies(run) {
            lane.extend(named("infinite_model", &["producer"]));
        }
        lane.extend(named("model", &["producer"]));
        let producer = match route {
            "single" => single_producer(run),
            "signed" => signed_producer(run, files).1,
            section => run.binary(section, "producer"),
        };
        let at = paths
            .iter()
            .rposition(|path| *path == producer)
            .map_or(paths.len(), |index| index + 1);
        paths.splice(at..at, lane);
    }
    if super::epr::applies(run) {
        // With the first producer call the EPR producer runs only after it, on EPR input.
        let at = if route == "signed" && run.capability.first_call() {
            let producer = signed_producer(run, files).1;
            paths
                .iter()
                .position(|path| *path == producer)
                .map_or(0, |index| index + 1)
        } else {
            0
        };
        paths.splice(at..at, named("epr", &["producer"]));
    }
    paths
}

fn signed_producer(run: &Run, files: &[BundleFile]) -> (signed::Producer, PathBuf) {
    let Some(single) = run.capability.section_record("signed", "single_producer") else {
        return (
            signed::Producer::LegacyBundle,
            run.binary("signed", "producer"),
        );
    };
    if files.len() == 1 && !bundle::needs_bundle(&files[0].data) {
        (signed::Producer::NamedSingle, single.path)
    } else {
        (
            signed::Producer::CitedBundle,
            run.binary("signed", "producer"),
        )
    }
}

fn single_producer(run: &Run) -> PathBuf {
    if run.args.check == "kernel"
        && let Some(producer) = run.capability.section_record("kernel", "producer")
    {
        return producer.path;
    }
    run.binary("", "engine")
}

/// The suffix of a refutation pass's artifact names: none for pass 1, so a second pass never reuses a name.
pub fn pass_tag(attempt: u32) -> String {
    if attempt == 1 {
        String::new()
    } else {
        format!("-pass{attempt}")
    }
}

/// The producer's saturation claim: the prepared clauses saturated under a complete configuration, so they are
/// satisfiable. With --check none it is reported unchecked, as Satisfiable, or CounterSatisfiable for a goal task (the
/// axioms and that negated conjecture); no checker can confirm it, so in the checked modes it is GaveUp and the run
/// goes on to the model steps. Input with assumption roles gets no claim in any mode, as the model, EPR and completion
/// steps skip it.
fn saturation_status(
    run: &mut Run,
    snapshots: &[&Snapshot],
    goal: bool,
) -> Result<(String, String), Fault> {
    run.manifest.set("producer_outcome", "saturated");
    if run.has_assumptions() {
        return Ok((
            "GaveUp".to_string(),
            "The search saturated; input with assumption roles gets no saturation claim"
                .to_string(),
        ));
    }
    if run.args.check == "none" {
        run.unchecked(snapshots, "saturation")?;
        let status = if goal {
            "CounterSatisfiable"
        } else {
            "Satisfiable"
        };
        return Ok((status.to_string(), NONE_REASON.to_string()));
    }
    Ok((
        "GaveUp".to_string(),
        "The search saturated; a saturation claim has no checker".to_string(),
    ))
}

/// Single-file refutation: the engine's candidate, then the compiled checker or kernel replay.
fn single_pipeline(
    run: &mut Run,
    source: &Snapshot,
    attempt: u32,
) -> Result<(String, String), Fault> {
    let tag = pass_tag(attempt);
    let search_name = format!("search{tag}");
    let mut command = os([single_producer(run)]);
    command.extend(run.search_options(
        &run.root.join(format!("{search_name}-stats.json")),
        run.search_lanes(),
    ));
    let output = run.search_stage(
        &search_name,
        &command,
        &run.root.join(&search_name),
        Some(source.argument()),
        Some(run.args.max_certificate_bytes),
    )?;
    run.verify_sealed(&[source])?;
    let record = record_object(&output);
    let (status, reason) =
        protocol::engine_outcome(&record, &output.stdout, &output.stderr, &read_back(source))
            .map_err(|error| contract(error, "search"))?;
    if status == "saturated" {
        return saturation_status(run, &[source], false);
    }
    run.manifest.set("producer_outcome", status.as_str());
    if status != "candidate" {
        return Ok((status, reason));
    }
    let proof_name = format!("proof{tag}.fang");
    let certificate = run.seal(&run.root.join(&proof_name), &output.stdout)?;
    let version = protocol::certificate_version(&output.stdout).expect("producer contract checked");
    let mut details = Object::new();
    details.set("bytes", Value::from(output.stdout.len() as u64));
    details.set("sha256", certificate.sha256.as_str());
    details.set("version", Value::from(version));
    details.set("preprocessing", LANGUAGE);
    details.set("accepted", false);
    details.set("file", proof_name.as_str());
    run.manifest.set("certificate", Value::Object(details));
    if run.args.check == "kernel" {
        if version != 8 {
            return Err(failure(
                Status::Inappropriate,
                "Kernel replay requires certificate version 8",
                &search_name,
            ));
        }
        let result = super::kernel::kernel_check(run, source, &certificate)?;
        run.confirm(&[source, &certificate], "checked")?;
        set_accepted(run);
        return Ok(result);
    }
    if run.args.check == "none" {
        run.unchecked(&[source, &certificate], "search")?;
        return Ok(("Unsatisfiable".to_string(), NONE_REASON.to_string()));
    }
    let checker_name = format!("checker{tag}");
    let command = os([
        run.proof_binary("", "checker", "checker", version == 9)?
            .into_os_string(),
        source.argument().as_os_str().to_os_string(),
        certificate.argument().as_os_str().to_os_string(),
    ]);
    let output = run.stage(
        &checker_name,
        &command,
        &run.root.join(&checker_name),
        None,
        None,
    )?;
    let outcome =
        protocol::checker_outcome(&record_object(&output), &output.stdout, &output.stderr)
            .map_err(|error| contract(error, "checker"))?;
    let mut compiled = Object::new();
    compiled.set("outcome", outcome);
    compiled.set("accepted", outcome == "accepted");
    compiled.set("kernel_instance", false);
    compiled.set("trust", "Lean compiler, runtime and operating system");
    run.manifest.set("compiled_check", Value::Object(compiled));
    let (status, reason) = protocol::checked_status(outcome);
    if status != "Unsatisfiable" {
        return Err(failure(
            Status::from_name(status).unwrap_or(Status::Error),
            reason,
            "checker",
        ));
    }
    run.verify_sealed(&[source, &certificate])?;
    let captured = run.read_regular(
        &run.root.join(&search_name).join("stdout"),
        run.args.max_certificate_bytes,
    )?;
    if captured != output_bytes_of(&certificate) {
        return Err(failure(
            Status::Error,
            "Captured producer certificate changed",
            "checker",
        ));
    }
    if run.args.output == "tstp" {
        let command = os([
            run.proof_binary("tstp", "exporter", "exporter", version == 9)?
                .into_os_string(),
            source.argument().as_os_str().to_os_string(),
            certificate.argument().as_os_str().to_os_string(),
            run.input_name().into(),
        ]);
        run.export_document(
            &command,
            &format!("export{tag}"),
            &format!("solution{tag}.p"),
        )?;
        // The single-file exporter reads at most 1,000 statements; name that limit when it is the cause.
        let failed = run
            .manifest
            .get("export")
            .and_then(|record| record.get("state"))
            .and_then(Value::as_str)
            == Some("failed");
        if failed && signed::statements(&read_back(source)).len() > STATEMENT_LIMIT {
            run.manifest.set("export_note", STATEMENT_LIMIT_NOTE);
        }
    }
    run.confirm(&[source, &certificate], "checked")?;
    set_accepted(run);
    Ok((protocol::task_status(0, 1).to_string(), reason))
}

fn set_accepted(run: &mut Run) {
    if let Some(Value::Object(details)) = run.manifest.get_mut("certificate") {
        details.set("accepted", true);
    }
}

/// The bytes a snapshot holds, read back from its file; an in-memory seal of the single-process path (`inproc.rs`) has
/// no file, and its bytes are the ones held.
fn read_back(snapshot: &Snapshot) -> Vec<u8> {
    if super::inproc::in_memory(snapshot) {
        return snapshot.data.clone();
    }
    std::fs::read(snapshot.argument()).unwrap_or_default()
}

fn output_bytes_of(snapshot: &Snapshot) -> Vec<u8> {
    read_back(snapshot)
}

pub fn record_object(output: &StageOutput) -> Object {
    output
        .record
        .to_json()
        .as_object()
        .cloned()
        .unwrap_or_default()
}

/// Producer reads the bundle; every listed file is then read once, sealed, hashed and passed to the checker.
fn bundle_pipeline(
    run: &mut Run,
    source: &Snapshot,
    attempt: u32,
) -> Result<(String, String), Fault> {
    let tag = pass_tag(attempt);
    let tptp_root = run
        .args
        .tptp_root
        .as_ref()
        .map(|root| std::path::absolute(root).unwrap_or_else(|_| root.clone()));
    run.manifest.set(
        "tptp_root",
        tptp_root
            .as_ref()
            .map(|root| Value::from(root.display().to_string()))
            .unwrap_or(Value::Null),
    );
    let search_name = format!("search{tag}");
    let mut command = os([run.binary("bundle", "producer")]);
    command.extend(run.search_options(
        &run.root.join(format!("{search_name}-stats.json")),
        run.search_lanes(),
    ));
    command.push(
        std::path::absolute(&run.args.input)
            .unwrap_or_default()
            .into_os_string(),
    );
    if let Some(root) = &tptp_root {
        command.push("--tptp-root".into());
        command.push(root.clone().into_os_string());
    }
    let output = run.search_stage(
        &search_name,
        &command,
        &run.root.join(&search_name),
        None,
        Some(run.args.max_certificate_bytes),
    )?;
    run.verify_sealed(&[source])?;
    let outcome = bundle::producer_outcome(&record_object(&output), &output.stdout, &output.stderr)
        .map_err(|error| contract(error, "search"))?;
    let info = match outcome {
        bundle::Outcome::Status(status, _) if status == "saturated" => {
            return saturation_status(run, &[source], false);
        }
        bundle::Outcome::Status(status, reason) => {
            run.manifest.set("producer_outcome", status.as_str());
            return Ok((status, reason));
        }
        bundle::Outcome::Candidate(info) => info,
    };
    run.manifest.set("producer_outcome", "candidate");
    let places = bundle::locate(&info, &run.args.input, tptp_root.as_deref())
        .map_err(|error| contract(error, "search"))?;
    let source_data = read_back(source);
    let mut sealed: Vec<(String, String, PathBuf, Snapshot)> = Vec::new();
    let mut total = 0u64;
    let mut kept_source = None;
    for (index, (root_name, path, location)) in places.iter().enumerate() {
        let data = if index == 0 {
            source_data.clone()
        } else {
            run.read_regular(location, bundle::FILE_BYTES)?
        };
        total += data.len() as u64;
        if data.len() as u64 > bundle::FILE_BYTES || total > bundle::TOTAL_BYTES {
            return Err(failure(
                Status::ResourceOut,
                "Bundle file or total byte limit exceeded",
                "bundle-capture",
            ));
        }
        if index == 0 {
            kept_source = Some(data);
            continue;
        }
        let snapshot = run.seal(&run.root.join(format!("bundle{tag}-{index}.p")), &data)?;
        sealed.push((root_name.clone(), path.clone(), location.clone(), snapshot));
    }
    let source_data = kept_source.unwrap_or_default();
    let mut triples: Vec<(&str, &str, &[u8])> = vec![(
        places[0].0.as_str(),
        places[0].1.as_str(),
        source_data.as_slice(),
    )];
    let sealed_data: Vec<Vec<u8>> = sealed
        .iter()
        .map(|(_, _, _, snapshot)| read_back(snapshot))
        .collect();
    for ((root_name, path, _, _), data) in sealed.iter().zip(&sealed_data) {
        triples.push((root_name, path, data));
    }
    let captured = bundle::digest(&triples);
    let mut files_record = Vec::new();
    let all: Vec<(&str, &str, &Path, &Snapshot)> = std::iter::once((
        places[0].0.as_str(),
        places[0].1.as_str(),
        places[0].2.as_path(),
        source,
    ))
    .chain(sealed.iter().map(|(root, path, location, snapshot)| {
        (root.as_str(), path.as_str(), location.as_path(), snapshot)
    }))
    .collect();
    for (index, (root_name, path, location, snapshot)) in all.iter().enumerate() {
        let mut row = Object::new();
        row.set("index", Value::from(index as u64));
        row.set("root", *root_name);
        row.set("path", *path);
        row.set("read_from", location.display().to_string());
        row.set("bytes", Value::from(read_back(snapshot).len() as u64));
        row.set("sha256", snapshot.sha256.as_str());
        files_record.push(Value::Object(row));
    }
    let mut details = Object::new();
    details.set("files", Value::Array(files_record));
    details.set("producer_digest", info.bundle_sha256.as_str());
    details.set("captured_digest", captured.as_str());
    details.set("digests_equal", captured == info.bundle_sha256);
    details.set("declarations", info.declarations.clone());
    details.set("objects", info.objects.clone());
    run.manifest.set("bundle", Value::Object(details));
    let proof_name = format!("proof{tag}.fang");
    let certificate = run.seal(&run.root.join(&proof_name), &output.stdout)?;
    let version = protocol::certificate_version(&output.stdout).expect("producer contract checked");
    let mut cert = Object::new();
    cert.set("bytes", Value::from(output.stdout.len() as u64));
    cert.set("sha256", certificate.sha256.as_str());
    cert.set("version", Value::from(version));
    cert.set("preprocessing", LANGUAGE);
    cert.set("accepted", false);
    cert.set("file", proof_name.as_str());
    run.manifest.set("certificate", Value::Object(cert));
    let mut arguments: Vec<OsString> = Vec::new();
    for (root_name, path, _, snapshot) in &all {
        arguments.push((*root_name).into());
        arguments.push((*path).into());
        arguments.push(snapshot.argument().as_os_str().to_os_string());
    }
    let snapshots: Vec<&Snapshot> = all
        .iter()
        .map(|(_, _, _, snapshot)| *snapshot)
        .chain(std::iter::once(&certificate))
        .collect();
    if run.args.check == "none" {
        run.unchecked(&snapshots, "search")?;
        return Ok(("Unsatisfiable".to_string(), NONE_REASON.to_string()));
    }
    let checker_name = format!("checker{tag}");
    let mut command = os([
        run.proof_binary("bundle", "checker", "bundle_checker", version == 9)?
            .into_os_string(),
        certificate.argument().as_os_str().to_os_string(),
    ]);
    command.extend(arguments.iter().cloned());
    let output = run.stage(
        &checker_name,
        &command,
        &run.root.join(&checker_name),
        None,
        None,
    )?;
    let outcome = bundle::checker_outcome(&record_object(&output), &output.stdout, &output.stderr)
        .map_err(|error| contract(error, "checker"))?;
    let mut compiled = Object::new();
    compiled.set("outcome", outcome);
    compiled.set("accepted", outcome == "accepted");
    compiled.set("kernel_instance", false);
    compiled.set("checker", "bundle");
    compiled.set("trust", "Lean compiler, runtime and operating system");
    run.manifest.set("compiled_check", Value::Object(compiled));
    let (status, reason) = protocol::checked_status(outcome);
    if status != "Unsatisfiable" {
        return Err(failure(
            Status::from_name(status).unwrap_or(Status::Error),
            reason.replace("version-8", "bundle"),
            "checker",
        ));
    }
    run.verify_sealed(&snapshots)?;
    let captured = run.read_regular(
        &run.root.join(&search_name).join("stdout"),
        run.args.max_certificate_bytes,
    )?;
    if captured != read_back(&certificate) {
        return Err(failure(
            Status::Error,
            "Captured producer certificate changed",
            "checker",
        ));
    }
    if run.args.output == "tstp" {
        let mut command = os([
            run.proof_binary("tstp", "bundle_exporter", "bundle_exporter", version == 9)?
                .into_os_string(),
            certificate.argument().as_os_str().to_os_string(),
        ]);
        command.extend(arguments.iter().cloned());
        run.export_document(
            &command,
            &format!("export{tag}"),
            &format!("solution{tag}.p"),
        )?;
    }
    run.confirm(&snapshots, "checked")?;
    set_accepted(run);
    Ok((
        protocol::task_status(0, 1).to_string(),
        "The native bundle checker accepted the exact captured files and certificate".to_string(),
    ))
}

/// Signed tasks over the sealed bundle; statuses follow docs/DESIGN.md, "Status rules for conjectures". Every
/// file is sealed and hashed once and passed as ROOT PATH FILE triples to every producer and checker run. The
/// checker's own --goals listing decides the tasks; the whole command's limits cover all of them.
fn signed_pipeline(
    run: &mut Run,
    source: &Snapshot,
    files: &[BundleFile],
    stages: Option<&mut super::models::ModelStages>,
) -> Result<(String, String), Fault> {
    let result = signed_tasks(run, source, files, stages);
    match result {
        Err(Fault::Failure(error))
            if matches!(error.status, Status::Timeout | Status::MemoryOut) =>
        {
            Err(failure(
                Status::ResourceOut,
                format!(
                    "The command limits ran out before every signed task was accepted ({})",
                    error.status.name()
                ),
                &error.stage,
            ))
        }
        other => other,
    }
}

fn signed_tasks(
    run: &mut Run,
    source: &Snapshot,
    files: &[BundleFile],
    stages: Option<&mut super::models::ModelStages>,
) -> Result<(String, String), Fault> {
    let mut sealed: Vec<(String, String, Option<PathBuf>, Option<Snapshot>)> = Vec::new();
    for (index, file) in files.iter().enumerate() {
        let snapshot = if index == 0 {
            None
        } else {
            Some(run.seal(&run.root.join(format!("signed-{index}.p")), &file.data)?)
        };
        sealed.push((
            file.root.clone(),
            file.path.clone(),
            file.location.clone(),
            snapshot,
        ));
    }
    let snapshot_of = |entry: &(String, String, Option<PathBuf>, Option<Snapshot>)| -> PathBuf {
        entry.3.as_ref().map_or_else(
            || source.argument().to_path_buf(),
            |snapshot| snapshot.argument().to_path_buf(),
        )
    };
    let mut triples: Vec<OsString> = Vec::new();
    for entry in &sealed {
        triples.push(entry.0.clone().into());
        triples.push(entry.1.clone().into());
        triples.push(snapshot_of(entry).into_os_string());
    }
    let caller = std::path::absolute(&run.args.input).unwrap_or_default();
    let mut rows = Vec::new();
    for (index, entry) in sealed.iter().enumerate() {
        let data = &files[index].data;
        let mut row = Object::new();
        row.set("index", Value::from(index as u64));
        row.set("root", entry.0.as_str());
        row.set("path", entry.1.as_str());
        row.set(
            "read_from",
            entry
                .2
                .clone()
                .unwrap_or_else(|| caller.clone())
                .display()
                .to_string(),
        );
        row.set("bytes", Value::from(data.len() as u64));
        row.set("sha256", fang_hash::sha256_hex(data));
        rows.push(Value::Object(row));
    }
    let mut record = Object::new();
    record.set("files", Value::Array(rows));
    record.set("tasks", Value::Array(Vec::new()));
    run.manifest.set("signed", Value::Object(record));
    let checker = run.binary("signed", "checker");
    let (producer_kind, producer) = signed_producer(run, files);
    let unchecked = run.args.check == "none";
    // The first producer call (`first_call`): with --check none it lists the goals in place of the listing stage; in
    // both modes it classifies the tasks in place of the EPR step's classification stages and runs refutation pass 1
    // on the first task.
    let first = run.capability.first_call() && stages.is_some();
    let classify = signed::assumption_count(files) == 0 && super::epr::applies(run);
    let entry = FirstEntry {
        producer: &producer,
        kind: producer_kind,
        source,
        file: &sealed[0],
        triples: &triples,
        classify,
    };
    let mut called = None;
    if first && unchecked {
        match first_call(run, &entry)? {
            First::Called(call) => called = Some(call),
            First::Rejected(status, reason) => return Ok((status, reason)),
            First::Stopped => {}
        }
    }
    let listed = match &called {
        Some(call) => Ok(call.listed.clone()),
        None => goal_listing(run, &checker, &triples)?,
    };
    let listed = match listed {
        Ok(listed) => listed,
        Err(rejected) => return Ok(rejected),
    };
    if let Some(Value::Object(signed)) = run.manifest.get_mut("signed") {
        signed.set(
            "listing",
            Value::Array(
                listed
                    .iter()
                    .map(|(file, statement)| {
                        Value::Array(vec![Value::from(*file), Value::from(*statement)])
                    })
                    .collect(),
            ),
        );
    }
    if first && !unchecked {
        // Compiled mode: the checker listed the goals; the producer's own listing must agree with it.
        if let First::Called(call) = first_call(run, &entry)? {
            if call.listed != listed {
                return Err(failure(
                    Status::Error,
                    "The first producer call listed other conjectures than the signed checker",
                    "produce-first",
                ));
            }
            called = Some(call);
        }
    }
    let classified = called
        .as_ref()
        .filter(|_| classify)
        .map(|call| call.classes.clone());
    if signed::assumption_count(files) == 0
        && let Some(found) =
            super::epr::first_step(run, files, Some(&listed), classified.as_deref())?
    {
        return Ok(found);
    }
    if let Some(call) = called
        && let Some(output) = call.search
    {
        run.first = Some((output, call.started));
    }
    let single_file = sealed.len() == 1;
    let has_objects = files.first().is_some_and(|file| file.data.contains(&b'"'));
    let mut refute = |run: &mut Run, attempt: u32| -> Result<(String, String), Fault> {
        signed_attempt(
            run,
            source,
            &sealed,
            &triples,
            &listed,
            &producer,
            producer_kind,
            attempt,
            single_file,
            has_objects,
        )
    };
    super::models::around(run, stages, files, "signed", Some(&listed), &mut refute)
}

/// The goal listing stage: the signed checker's in compiled mode, the producer's with --check none. Its result is the
/// listing, or the status and reason of a rejection.
fn goal_listing(
    run: &mut Run,
    checker: &Path,
    triples: &[OsString],
) -> Result<Result<Vec<Item>, (String, String)>, Fault> {
    let unchecked = run.args.check == "none";
    let lister = if unchecked {
        run.binary("signed", "producer")
    } else {
        checker.to_path_buf()
    };
    let mut command = os([lister.into_os_string()]);
    if unchecked {
        // Unchecked runs list goals with the producer. `--search v3` gives the listing the final limits record that the
        // checker and the producer's tasks also use; without it the producer applies the second release's formula
        // height of 64.
        command.extend(os(["--search", "v3"]));
    }
    command.push("--goals".into());
    command.extend(triples.iter().cloned());
    let output = run.stage("goals", &command, &run.root.join("goals"), None, None)?;
    let listing = if unchecked {
        signed::producer_listing(&record_object(&output), &output.stdout, &output.stderr)
    } else {
        signed::listing(&record_object(&output), &output.stdout, &output.stderr)
    };
    match listing.map_err(|error| contract(error, "goals"))? {
        Listing::Rejected(status) => Ok(Err(listing_rejected(status, &output.stderr, unchecked))),
        Listing::Listed(items) => Ok(Ok(items)),
    }
}

fn listing_rejected(status: String, stderr: &[u8], unchecked: bool) -> (String, String) {
    let diagnostic = ascii_text(stderr);
    let diagnostic = python_strip(&diagnostic);
    (
        status,
        format!(
            "The signed {} rejected the bundle while listing goals: {diagnostic}",
            if unchecked { "producer" } else { "checker" }
        ),
    )
}

/// What the first producer call needs: the task producer and its kind, the sealed input, its first file and the
/// file triples, and whether to classify the tasks.
struct FirstEntry<'a> {
    producer: &'a Path,
    kind: signed::Producer,
    source: &'a Snapshot,
    file: &'a (String, String, Option<PathBuf>, Option<Snapshot>),
    triples: &'a [OsString],
    classify: bool,
}

/// The first producer call's result: the listing, the classification lines, the output of refutation pass 1 on the
/// first task (None when every task is EPR), or its failure when that output passes the certificate limit, and the
/// instant the call started, which starts pass 1.
struct FirstCall {
    listed: Vec<Item>,
    classes: Vec<(String, super::epr::Class)>,
    search: Option<Result<StageOutput, Fault>>,
    started: Instant,
}

enum First {
    Called(Box<FirstCall>),
    /// The producer rejected the bundle while listing goals (--check none): the status and reason.
    Rejected(String, String),
    /// The call stopped at a limit before its envelope, or (compiled mode) the producer could not list the bundle the
    /// checker listed: the listing and classification stages run as without the first call.
    Stopped,
}

/// Room for the first call's envelope beside the task's certificate in the stdout limit.
const FIRST_ENVELOPE_BYTES: u64 = 1 << 20;

/// The first producer call: `--first [--epr-classify]` on the task producer, with refutation pass 1's search options.
/// The producer's time limit counts from the end of its envelope; the stage deadline leaves the listing and the
/// classification the time the EPR step gives its classification, then pass 1's window.
fn first_call(run: &mut Run, entry: &FirstEntry) -> Result<First, Fault> {
    let saved = run.supervisor.deadline();
    let started = Instant::now();
    let window = Duration::from_secs_f64(
        super::stages::STAGE_ORDER.pass_one_seconds
            + super::stages::search_check_reserve(&run.args.check),
    );
    run.supervisor.set_deadline(saved.min(started + window));
    let mut command = os([entry.producer.as_os_str().to_os_string()]);
    // Pass 1's planned work (`stages::WorkPlan`), as `lane::pass` and `models::first_pass` give it.
    run.search_work = Some(SearchWork {
        pass: super::stages::SearchPass::First,
        lane_units: super::stages::pass_units(
            super::stages::SearchPass::First,
            run.args.wall_seconds,
            &run.args.check,
        ),
        late_units: None,
    });
    command.extend(run.search_options(
        &run.root.join("produce-first-stats.json"),
        run.search_lanes(),
    ));
    run.search_work = None;
    if entry.kind == signed::Producer::CitedBundle && run.args.check == "none" {
        command.push(signed::DISCOVERY_WHOLE_LIMIT.into());
    }
    command.push("--first".into());
    if entry.classify {
        command.push("--epr-classify".into());
    }
    if entry.kind == signed::Producer::NamedSingle {
        command.extend(os([entry.file.0.clone(), entry.file.1.clone()]));
        command.push(entry.source.argument().as_os_str().to_os_string());
    } else {
        command.extend(entry.triples.iter().cloned());
    }
    let preamble = if entry.classify {
        (run.supervisor.started
            + Duration::from_secs_f64(super::stages::EPR_STEP.share * run.args.wall_seconds))
        .max(started)
    } else {
        started
    };
    run.supervisor.set_deadline(saved.min(preamble + window));
    let limit = run
        .args
        .max_certificate_bytes
        .saturating_add(FIRST_ENVELOPE_BYTES);
    let name = "produce-first";
    let output = run.search_stage(name, &command, &run.root.join(name), None, Some(limit));
    run.supervisor.set_deadline(saved);
    let output = match output {
        Ok(output) => output,
        Err(Fault::Failure(error))
            if matches!(
                error.status,
                Status::Timeout | Status::ResourceOut | Status::MemoryOut
            ) && Instant::now() < saved =>
        {
            return Ok(First::Stopped);
        }
        Err(fault) => return Err(fault),
    };
    let record = record_object(&output);
    let Some((listed, classes, length)) =
        signed::first_envelope(&output.stdout).map_err(|error| contract(error, name))?
    else {
        if run.args.check != "none" {
            return Ok(First::Stopped);
        }
        return match signed::producer_listing(&record, &output.stdout, &output.stderr)
            .map_err(|error| contract(error, name))?
        {
            Listing::Rejected(status) => {
                let (status, reason) = listing_rejected(status, &output.stderr, true);
                Ok(First::Rejected(status, reason))
            }
            Listing::Listed(_) => Err(failure(
                Status::Error,
                "The first producer call listed goals without its envelope",
                name,
            )),
        };
    };
    let tasks = listed.len().max(1);
    let every = entry.classify
        && classes.len() == tasks
        && classes
            .iter()
            .all(|(_, class)| *class == super::epr::Class::Epr);
    let stopped = protocol::normal(&record).map_err(|error| contract(error, name))? == 0
        && output.stderr == format!("{}\n", FIRST_EVERY_TASK_EPR).as_bytes()
        && length == output.stdout.len();
    if every != stopped || (!entry.classify && !classes.is_empty()) {
        return Err(failure(
            Status::Error,
            "The first producer call broke its classification contract",
            name,
        ));
    }
    // The task's own output keeps the produce stage's certificate limit; the envelope had its own room.
    let search = (!stopped).then(|| {
        if (output.stdout.len() - length) as u64 > run.args.max_certificate_bytes {
            return Err(failure(
                Status::ResourceOut,
                "Child stdout/stderr byte limit reached",
                name,
            ));
        }
        Ok(StageOutput {
            record: output.record.clone(),
            stdout: output.stdout[length..].to_vec(),
            stderr: output.stderr.clone(),
        })
    });
    Ok(First::Called(Box::new(FirstCall {
        listed,
        classes,
        search,
        started,
    })))
}

/// The stderr line of a first call that stopped because every task is EPR (`fang_saturation::first_call`).
const FIRST_EVERY_TASK_EPR: &str = "first: every task is EPR";

#[allow(clippy::too_many_arguments)]
fn signed_attempt(
    run: &mut Run,
    source: &Snapshot,
    sealed: &[(String, String, Option<PathBuf>, Option<Snapshot>)],
    triples: &[OsString],
    listed: &[Item],
    producer: &Path,
    producer_kind: signed::Producer,
    attempt: u32,
    single_file: bool,
    has_objects: bool,
) -> Result<(String, String), Fault> {
    let tag = pass_tag(attempt);
    let tasks: Vec<Option<u64>> = if listed.is_empty() {
        vec![None]
    } else {
        (0..listed.len() as u64).map(Some).collect()
    };
    let mut outcomes: Vec<Checked> = Vec::new();
    let mut produced: Vec<Snapshot> = Vec::new();
    for task in tasks {
        let label = format!(
            "{}{tag}",
            task.map_or_else(|| "inputs".to_string(), |index| format!("goal-{index}"))
        );
        let selection: Vec<OsString> = match task {
            None => os(["--inputs"]),
            Some(index) => os(["--goal".to_string(), index.to_string()]),
        };
        let mut command = os([producer.as_os_str().to_os_string()]);
        command.extend(run.search_options(
            &run.root.join(format!("produce-{label}-stats.json")),
            run.search_lanes(),
        ));
        if producer_kind == signed::Producer::CitedBundle && run.args.check == "none" {
            // Nothing checks the replayed certificate, so premise discovery may use the whole limit.
            command.push(signed::DISCOVERY_WHOLE_LIMIT.into());
        }
        command.extend(selection.iter().cloned());
        let stdin = if producer_kind == signed::Producer::NamedSingle {
            Some(source.argument())
        } else {
            command.extend(triples.iter().cloned());
            None
        };
        let produce = format!("produce-{label}");
        // Pass 1 on the first task already ran in the first producer call.
        let first = if attempt == 1 { run.first.take() } else { None };
        let output = match first {
            Some((output, _)) => output?,
            None => run.search_stage(
                &produce,
                &command,
                &run.root.join(&produce),
                stdin,
                Some(run.args.max_certificate_bytes),
            )?,
        };
        let outcome = signed::producer_outcome_for(
            &record_object(&output),
            &output.stdout,
            &output.stderr,
            producer_kind,
        )
        .map_err(|error| contract(error, &produce))?;
        let mut entry = Object::new();
        entry.set("task", label.as_str());
        entry.set("producer", outcome);
        if outcome == "saturated" {
            push_task(run, entry);
            let mut all: Vec<&Snapshot> = vec![source];
            all.extend(sealed.iter().filter_map(|entry| entry.3.as_ref()));
            all.extend(produced.iter());
            let (status, reason) = saturation_status(run, &all, task.is_some())?;
            if status != "GaveUp" {
                return Ok((status, reason));
            }
            outcomes.push(Checked::Rejected(status));
            break;
        }
        if outcome != "candidate" {
            push_task(run, entry);
            outcomes.push(Checked::Rejected(outcome.to_string()));
            break;
        }
        let certificate = run.seal(
            &run.root.join(format!("proof-{label}.fang")),
            &output.stdout,
        )?;
        entry.set("certificate_sha256", certificate.sha256.as_str());
        let version =
            signed::certificate_version(&output.stdout).expect("producer contract checked");
        entry.set("certificate_version", version);
        if version != 8 && run.has_assumptions() {
            entry.set("checker", "not run (assumption role requires version 8)");
            push_task(run, entry);
            return Err(failure(
                Status::Inappropriate,
                "Version-9 splitting is not supported for assumption-role input",
                &produce,
            ));
        }
        if run.args.check == "none" {
            // In unchecked mode the Rust producer also lists the goals.
            entry.set("checker", "not run (--check none)");
            push_task(run, entry);
            outcomes.push(match task {
                None => Checked::Inputs,
                Some(index) => Checked::Goal(listed[index as usize]),
            });
            produced.push(certificate);
            continue;
        }
        let check_name = format!("check-{label}");
        let task_checker = run.proof_binary("signed", "checker", "signed_checker", version == 9)?;
        let mut command = os([task_checker.into_os_string()]);
        command.extend(selection.iter().cloned());
        command.push(certificate.argument().as_os_str().to_os_string());
        command.extend(triples.iter().cloned());
        let output = run.stage(
            &check_name,
            &command,
            &run.root.join(&check_name),
            None,
            None,
        )?;
        let record = record_object(&output);
        let result = match signed::accepted(&record, &output.stdout, &output.stderr, task)
            .map_err(|error| contract(error, &check_name))?
        {
            Some(checked) => checked,
            None => {
                let code =
                    protocol::normal(&record).map_err(|error| contract(error, &check_name))?;
                Checked::Rejected(
                    signed::rejection(code, &output.stdout, &output.stderr, false)
                        .map_err(|error| contract(error, &check_name))?,
                )
            }
        };
        entry.set(
            "checker",
            match &result {
                Checked::Goal((file, statement)) => {
                    Value::Array(vec![Value::from(*file), Value::from(*statement)])
                }
                Checked::Inputs => Value::from(true),
                Checked::Rejected(status) => Value::from(status.as_str()),
            },
        );
        push_task(run, entry);
        let rejected = matches!(result, Checked::Rejected(_));
        outcomes.push(result);
        produced.push(certificate);
        if rejected {
            break;
        }
    }
    let status = signed::final_status(listed, &outcomes);
    if let Some(Value::Object(signed)) = run.manifest.get_mut("signed") {
        signed.set(
            "status_rule",
            "docs/DESIGN.md, Status rules for conjectures",
        );
    }
    let mut all: Vec<&Snapshot> = vec![source];
    all.extend(sealed.iter().filter_map(|entry| entry.3.as_ref()));
    all.extend(produced.iter());
    if (status == "Theorem" || status == "Unsatisfiable") && run.args.check == "none" {
        run.unchecked(&all, "search")?;
        return Ok((status, NONE_REASON.to_string()));
    }
    if status == "Theorem" || status == "Unsatisfiable" {
        run.verify_sealed(&all)?;
        if run.args.output == "tstp" {
            signed_documents(
                run,
                source,
                &produced,
                listed,
                &status,
                single_file,
                has_objects,
                producer_kind,
                triples,
                &tag,
            )?;
        }
        run.confirm(&all, "checked")?;
        let reason = if status == "Theorem" {
            "The signed checker accepted a certificate for every listed conjecture"
        } else {
            "No conjecture is selected and the signed checker accepted the inputs certificate"
        };
        return Ok((status, reason.to_string()));
    }
    let listed_outcomes: Vec<String> = outcomes
        .iter()
        .map(|outcome| match outcome {
            Checked::Goal((file, statement)) => format!("({file}, {statement})"),
            Checked::Inputs => "True".to_string(),
            Checked::Rejected(status) => status.clone(),
        })
        .collect();
    Ok((
        status,
        format!(
            "Not every signed task was accepted: {}",
            listed_outcomes.join(", ")
        ),
    ))
}

fn push_task(run: &mut Run, entry: Object) {
    if let Some(Value::Object(signed)) = run.manifest.get_mut("signed")
        && let Some(Value::Array(tasks)) = signed.get_mut("tasks")
    {
        tasks.push(Value::Object(entry));
    }
}

/// Export every accepted signed task using the producer's certificate format and the sealed inputs.
/// Older installations retain their single-file scope when no cited exporter is pinned.
#[allow(clippy::too_many_arguments)]
fn signed_documents(
    run: &mut Run,
    source: &Snapshot,
    produced: &[Snapshot],
    listed: &[Item],
    status: &str,
    single_file: bool,
    has_objects: bool,
    producer_kind: signed::Producer,
    triples: &[OsString],
    tag: &str,
) -> Result<(), Fault> {
    let name = run.input_name();
    let not_covered = |run: &mut Run, note: &str| {
        let mut record = Object::new();
        record.set("file_name", name.as_str());
        record.set("state", "not-covered");
        run.manifest.set("export", Value::Object(record));
        run.manifest.set("export_note", note);
    };
    let cited_exporter = (producer_kind == signed::Producer::CitedBundle)
        .then(|| run.capability.section_record("tstp", "cited_exporter"))
        .flatten();
    if cited_exporter.is_none() && !single_file {
        not_covered(run, SIGNED_TSTP_SCOPE);
        return Ok(());
    }
    if cited_exporter.is_none() && has_objects {
        not_covered(run, OBJECT_TSTP_SCOPE);
        return Ok(());
    }
    if status == "Theorem" && produced.len() == listed.len() {
        let exporter = cited_exporter.as_ref().map_or_else(
            || run.binary("tstp", "goal_exporter"),
            |record| record.path.clone(),
        );
        let mut records = Vec::new();
        for (index, certificate) in produced.iter().enumerate() {
            let split = signed::certificate_version(&read_back(certificate)) == Some(9);
            let selected = if split {
                run.proof_binary("tstp", "goal_exporter", "goal_exporter", true)?
            } else {
                exporter.clone()
            };
            let command = signed_export_command(
                &selected,
                source,
                certificate,
                Some(index),
                &name,
                cited_exporter.as_ref().map(|_| triples),
            );
            run.export_document(
                &command,
                &format!("export-goal-{index}{tag}"),
                &format!("solution-goal-{index}{tag}.p"),
            )?;
            let mut row = run
                .manifest
                .get("export")
                .and_then(Value::as_object)
                .cloned()
                .unwrap_or_default();
            row.set("goal", Value::from(index as u64));
            let state = row.get("state").and_then(Value::as_str).map(str::to_string);
            records.push(Value::Object(row));
            if state.as_deref() != Some("document") {
                let mut record = Object::new();
                record.set("file_name", name.as_str());
                record.set("state", state.map(Value::from).unwrap_or(Value::Null));
                record.set("goals", Value::Array(records));
                run.manifest.set("export", Value::Object(record));
                return Ok(());
            }
        }
        let mut record = Object::new();
        record.set("file_name", name.as_str());
        record.set("state", "documents");
        record.set("documents", Value::Array(records));
        run.manifest.set("export", Value::Object(record));
        return Ok(());
    }
    if status == "Unsatisfiable"
        && produced.len() == 1
        && let Some(exporter) = cited_exporter
            .clone()
            .or_else(|| run.capability.section_record("tstp", "inputs_exporter"))
    {
        let split = signed::certificate_version(&read_back(&produced[0])) == Some(9);
        let selected = if split {
            run.proof_binary("tstp", "inputs_exporter", "goal_exporter", true)?
        } else {
            exporter.path
        };
        let command = signed_export_command(
            &selected,
            source,
            &produced[0],
            None,
            &name,
            cited_exporter.as_ref().map(|_| triples),
        );
        return run.export_document(
            &command,
            &format!("export-inputs{tag}"),
            &format!("solution-inputs{tag}.p"),
        );
    }
    not_covered(run, SIGNED_TSTP_SCOPE);
    Ok(())
}

fn signed_export_command(
    exporter: &Path,
    source: &Snapshot,
    certificate: &Snapshot,
    goal: Option<usize>,
    name: &str,
    triples: Option<&[OsString]>,
) -> Vec<OsString> {
    let mut command = vec![exporter.as_os_str().to_os_string()];
    if let Some(triples) = triples {
        if let Some(index) = goal {
            command.extend(os(["--bundle-goal".to_string(), index.to_string()]));
        } else {
            command.push("--bundle-inputs".into());
        }
        command.push(certificate.argument().as_os_str().to_os_string());
        command.extend(triples.iter().cloned());
    } else {
        if goal.is_none() {
            command.push("--inputs".into());
        }
        command.push(source.argument().as_os_str().to_os_string());
        command.push(certificate.argument().as_os_str().to_os_string());
        if let Some(index) = goal {
            command.push(index.to_string().into());
        }
        command.push(name.into());
    }
    command
}

/// The status block: the profile line, the mode line, an optional capability note, the status line and the
/// documents of a positive result.
pub fn output_bytes(manifest: &Object, status: &str, documents: &[Vec<u8>]) -> Vec<u8> {
    let path_key = manifest.get("path").and_then(Value::as_str).unwrap_or("");
    let path = PATHS
        .iter()
        .find(|(key, _)| *key == path_key)
        .map(|(_, text)| *text)
        .unwrap_or("not chosen");
    let check = manifest
        .get("check")
        .and_then(Value::as_str)
        .unwrap_or(DEFAULT_CHECK);
    let chosen = match manifest.get("check_source").and_then(Value::as_str) {
        Some("default") => "default mode".to_string(),
        Some("casc") => "--casc; --check none".to_string(),
        _ => format!("--check {check}"),
    };
    let model = manifest
        .get("model_check")
        .and_then(|record| record.get("accepted"))
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let infinite = manifest
        .get("infinite_model")
        .and_then(|record| record.get("outcome"))
        .and_then(Value::as_str)
        == Some("accepted");
    let completion = manifest
        .get("ueq_completion")
        .and_then(|record| record.get("outcome"))
        .and_then(Value::as_str)
        == Some("accepted");
    let mode = if infinite {
        "checked by the compiled Lean infinite-model checker"
    } else if completion {
        "checked by the compiled Lean completion checker"
    } else if model {
        super::models::MODE
    } else {
        mode_text(check)
    };
    let problem = manifest
        .get("problem_id")
        .and_then(Value::as_str)
        .unwrap_or("fang_unavailable");
    let mut lines = vec![
        format!("% Fang profile: v8, {path}"),
        format!("% fang: {mode} ({chosen}; {})", trust_text(check)),
    ];
    if manifest.get("stage").and_then(Value::as_str) == Some("capability") {
        lines.push(format!(
            "% Fang: {}",
            manifest
                .get("reason")
                .and_then(Value::as_str)
                .unwrap_or_default()
        ));
    }
    if POSITIVE.contains(&status)
        && let Some(count) = manifest.get("assumption_roles").and_then(Value::as_u64)
        && count > 0
    {
        lines.push(format!("% Fang: {}", signed::assumption_note(count)));
    }
    lines.push(format!("% SZS status {status} for {problem}"));
    let mut output = ascii(&(lines.join("\n") + "\n"));
    if POSITIVE.contains(&status) && !documents.is_empty() {
        let kind = if model {
            "FiniteModel"
        } else {
            "CNFRefutation"
        };
        for text in documents {
            output.extend(ascii(&format!("% SZS output start {kind} for {problem}\n")));
            output.extend_from_slice(text);
            output.extend(ascii(&format!("% SZS output end {kind} for {problem}\n")));
        }
    }
    output
}

/// Python's encode("ascii", errors="replace").
fn ascii(text: &str) -> Vec<u8> {
    text.chars()
        .map(|character| {
            if character.is_ascii() {
                character as u8
            } else {
                b'?'
            }
        })
        .collect()
}

/// The exported document bytes, checked against the run record, or none with a note.
pub fn read_documents(run: &mut Run) -> Vec<Vec<u8>> {
    let record = run
        .manifest
        .get("export")
        .and_then(Value::as_object)
        .cloned()
        .unwrap_or_default();
    let state = record.get("state").and_then(Value::as_str).unwrap_or("");
    if state != "document" && state != "documents" {
        return Vec::new();
    }
    let rows: Vec<Object> = if state == "documents" {
        record
            .get("documents")
            .and_then(Value::as_array)
            .map(|rows| {
                rows.iter()
                    .filter_map(|row| row.as_object().cloned())
                    .collect()
            })
            .unwrap_or_default()
    } else {
        vec![record.clone()]
    };
    let mut texts = Vec::new();
    for row in &rows {
        let path = row.get("path").and_then(Value::as_str).unwrap_or_default();
        let expected = row
            .get("sha256")
            .and_then(Value::as_str)
            .unwrap_or_default();
        match run.read_regular(Path::new(path), run.args.max_solution_bytes) {
            Ok(text) if fang_hash::sha256_hex(&text) == expected => texts.push(text),
            _ => {
                if let Some(Value::Object(export)) = run.manifest.get_mut("export") {
                    export.set("state", "unreadable");
                }
                run.manifest.set(
                    "export_note",
                    "TSTP document could not be read back; no document printed",
                );
                return Vec::new();
            }
        }
    }
    texts
}

/// The identity of a file for the record, as an integer list.
pub fn identity_value(path: &Path) -> Value {
    match std::fs::symlink_metadata(path) {
        Ok(metadata) => Value::Array(vec![
            Value::from(metadata.dev()),
            Value::from(metadata.ino()),
            Value::from(metadata.size()),
        ]),
        Err(_) => Value::Null,
    }
}

/// The checking mode's model-step memory bound.
pub fn model_limit(run: &Run) -> u64 {
    run.args.max_certificate_bytes.min(MAX_MODEL_BYTES)
}

/// The limits of a run, from its arguments.
pub fn limits(args: &Args) -> Limits {
    Limits {
        wall_seconds: args.wall_seconds,
        memory_mib: args.memory_mib,
        input_bytes: args.max_input_bytes,
        certificate_bytes: args.max_certificate_bytes,
        log_bytes: args.max_log_bytes,
        artifact_bytes: args.max_artifact_bytes,
        ..Limits::default()
    }
}

/// Whether the installed capability names this path for `section`.`name`.
pub fn installed(capability: &Capability, section: &str, name: &str) -> bool {
    capability::Capability::section_record(capability, section, name).is_some()
}

#[cfg(test)]
mod assumption_tests {
    use super::*;

    #[test]
    fn positive_status_states_the_assumption_roles() {
        let mut manifest = Object::new();
        manifest.set("path", "signed");
        manifest.set("problem_id", "SYN000");
        manifest.set("assumption_roles", Value::from(2u64));
        let text = String::from_utf8(output_bytes(&manifest, "Theorem", &[])).unwrap();
        assert!(
            text.contains(
                "% Fang: Input files contain 2 formulas with the role assumption; selected assumptions are treated as premises\n% SZS status Theorem for SYN000\n"
            ),
            "{text}"
        );
        let other = String::from_utf8(output_bytes(&manifest, "GaveUp", &[])).unwrap();
        assert!(!other.contains("assumption"), "{other}");
        manifest.set("assumption_roles", Value::from(0u64));
        let none = String::from_utf8(output_bytes(&manifest, "Theorem", &[])).unwrap();
        assert!(!none.contains("assumption"), "{none}");
    }
}
