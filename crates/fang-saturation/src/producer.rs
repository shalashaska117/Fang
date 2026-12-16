// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! What the three producer binaries share: the leading search flags, the third version's search on a prepared
//! problem, and the stats file. The binaries keep the installed producers' arguments, output and exit codes.

use crate::options::Options;
use crate::proof::ProofError;
use crate::search::{Limits, Search, Stop};
use crate::stats::{Json, quote};
use fang_equality_inference_core::Clause;
use fang_equality_search::InvalidPrepared;
use std::path::PathBuf;
use std::time::{Duration, Instant};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// The second release's search through the reviewed producer functions, byte for byte.
    V2,
    V3,
}

pub struct Flags {
    pub mode: Mode,
    pub time_limit: Option<f64>,
    pub memory_mib: Option<u64>,
    pub stats: Option<PathBuf>,
    pub settings: Vec<(String, String)>,
    pub started: Instant,
    /// Where to write the given-clause trace (debugging only; needs `trace_given`).
    pub trace: Option<PathBuf>,
}

/// Symbol names for a trace: functions, then predicates, by number.
#[derive(Default)]
pub struct Names {
    pub functions: Vec<String>,
    pub predicates: Vec<String>,
}

pub const FLAGS_USAGE: &str = "[--search v2|v3] [--time-limit SECONDS] [--memory-mib MIB] [--stats PATH] [--set KEY=VALUE]...";

/// Remove the leading search flags; the rest goes to the installed producer's own argument parser.
pub fn split(mut arguments: Vec<String>, started: Instant) -> Result<(Flags, Vec<String>), String> {
    let mut flags = Flags {
        mode: Mode::V2,
        time_limit: None,
        memory_mib: None,
        stats: None,
        settings: vec![],
        started,
        trace: None,
    };
    loop {
        let Some(flag) = arguments.first().cloned() else {
            break;
        };
        if !matches!(
            flag.as_str(),
            "--search" | "--time-limit" | "--memory-mib" | "--stats" | "--set" | "--trace"
        ) {
            break;
        }
        let value = arguments
            .get(1)
            .cloned()
            .ok_or(format!("{flag} needs a value"))?;
        arguments.drain(..2);
        match flag.as_str() {
            "--search" => {
                flags.mode = match value.as_str() {
                    "v2" => Mode::V2,
                    "v3" => Mode::V3,
                    _ => return Err("--search is v2 or v3".into()),
                }
            }
            "--time-limit" => {
                let seconds: f64 = value.parse().map_err(|_| "--time-limit needs seconds")?;
                if !(seconds.is_finite() && seconds > 0.0) {
                    return Err("--time-limit needs positive seconds".into());
                }
                flags.time_limit = Some(seconds);
            }
            "--memory-mib" => {
                flags.memory_mib = Some(value.parse().map_err(|_| "--memory-mib needs a number")?)
            }
            "--stats" => flags.stats = Some(PathBuf::from(value)),
            "--trace" => flags.trace = Some(PathBuf::from(value)),
            _ => {
                let (key, setting) = value.split_once('=').ok_or("--set needs KEY=VALUE")?;
                flags.settings.push((key.to_owned(), setting.to_owned()));
            }
        }
    }
    if flags.mode == Mode::V2 && !flags.settings.is_empty() {
        return Err("--set needs --search v3".into());
    }
    Ok((flags, arguments))
}

impl Flags {
    pub fn options(&self) -> Result<Options, String> {
        let options = Options::from_settings(&self.settings)?;
        if options.parallel_workers > 1 {
            if self.time_limit.is_none() || self.memory_mib.is_none_or(|mib| mib == 0) {
                return Err(
                    "parallel search requires --time-limit and a positive --memory-mib".into(),
                );
            }
            if self.trace.is_some() {
                return Err("--trace is unavailable with parallel search".into());
            }
            if self.stats.is_none() {
                return Err(
                    "parallel search requires --stats to retain strategy and resource records"
                        .into(),
                );
            }
        }
        Ok(options)
    }

    pub fn elapsed_ms(&self) -> u64 {
        self.started.elapsed().as_millis() as u64
    }

    /// Write the stats record; a failure to write it never changes the producer's result.
    pub fn write_stats(&self, json: &str) {
        if let Some(path) = &self.stats {
            let _ = std::fs::write(path, format!("{json}\n"));
        }
    }

    /// `write_stats` through a producer's own file writer (`fang_models::cli_io::Io::write`).
    pub fn write_stats_with(&self, json: &str, write: &fang_models::cli_io::WriteFile) {
        if let Some(path) = &self.stats {
            let _ = write(
                path.as_ref(),
                format!(
                    "{json}
"
                )
                .as_bytes(),
            );
        }
    }

    /// `write_parallel_stats` through a producer's own file writer.
    pub fn write_parallel_stats_with(
        &self,
        json: &str,
        write: &fang_models::cli_io::WriteFile,
    ) -> bool {
        self.stats.as_ref().is_some_and(|path| {
            write(
                path.as_ref(),
                format!(
                    "{json}
"
                )
                .as_bytes(),
            )
            .is_ok()
        })
    }

    /// Parallel search retains its records before publishing a candidate.
    pub fn write_parallel_stats(&self, json: &str) -> bool {
        self.stats
            .as_ref()
            .is_some_and(|path| std::fs::write(path, format!("{json}\n")).is_ok())
    }

    /// Stats for the second release's search: its own counters and the outcome.
    pub fn v2_stats(
        &self,
        outcome: &str,
        statistics: Option<&fang_equality_search::Statistics>,
        prepared: Option<usize>,
    ) {
        let mut json = Json::new();
        json.string("search", "v2")
            .string("outcome", outcome)
            .number("total_ms", self.elapsed_ms());
        if let Some(count) = prepared {
            json.number("prepared_clauses", count as u64);
        }
        if let Some(statistics) = statistics {
            json.number("processed", statistics.processed_clauses as u64)
                .number("attempts", statistics.attempted_inferences as u64)
                .number("derived", statistics.derived_clauses as u64)
                .number("stored_term_nodes", statistics.stored_term_nodes as u64);
        }
        self.write_stats(&json.finish());
    }
}

#[derive(Debug)]
pub enum Outcome {
    Candidate(String),
    /// Search ended without a refutation the format can state: saturation or a proof that needs a missing rule.
    Unknown {
        processed: u64,
        attempted: u64,
    },
    /// A time, memory or given-clause bound; the message goes into the existing `Resource("...")` shape.
    Stopped(&'static str),
    Invalid(InvalidPrepared),
    CertificateBytes,
    Internal(&'static str),
    /// A refutation that uses splitting, as an unchecked version-9 certificate (`avatar=on` only). Version-8
    /// checkers refuse it.
    SplitCandidate(String),
    /// The passive set emptied under a complete configuration with nothing dropped (`saturation_claim`): the
    /// prepared clauses are satisfiable. Unchecked; no certificate states it.
    Saturated {
        given: u64,
        active: u64,
    },
}

/// Run the third version's search on prepared numeric clauses and write the stats file.
pub fn run(
    flags: &Flags,
    options: &Options,
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    groups: Option<&crate::sine::Groups>,
    names: Option<&Names>,
) -> Outcome {
    if options.parallel_workers > 1 {
        return run_parallel(flags, options, clauses, functions, predicates, groups);
    }
    let prepare_ms = flags.elapsed_ms();
    let deadline = flags.time_limit.map(|seconds| {
        flags.started + Duration::from_secs_f64(crate::work::search_seconds(seconds))
    });
    let memory_kib = flags.memory_mib.map(|mib| mib * 1024 * 85 / 100);
    let mut json = Json::new();
    json.string("search", "v3")
        .string("preset", &options.preset)
        .string("options", &options.describe())
        .number("prepared_clauses", clauses.len() as u64)
        .number("functions", functions.len() as u64)
        .number("predicates", predicates.len() as u64)
        .number("prepare_ms", prepare_ms);
    let single = [(1, options.clone())];
    let slices: &[(u32, Options)] = if options.portfolio.is_empty() {
        &single
    } else {
        &options.portfolio
    };
    let mut remaining: u32 = slices.iter().map(|(share, _)| share).sum();
    let mut work_left = options.work_limit;
    // The pace of the run's work, fixed now: a slice's time cap is its nominal time at that pace.
    let pace = work_left.zip(deadline).map(|(units, end)| {
        crate::work::Pace::new(Instant::now(), end, units).extended(options.pace_extra())
    });
    let mut records = Vec::new();
    let mut counts = Vec::new();
    let mut last = None;
    for (index, (share, slice)) in slices.iter().enumerate() {
        // As `refute_prepared_portfolio`: no slice starts after the deadline, which ends the run with the last slice.
        if index > 0 && deadline.is_some_and(|end| Instant::now() >= end) {
            break;
        }
        // Each slice gets its share of the work or of the time that is left; a fresh search frees the previous
        // one's memory. With a work budget a slice stops on its work, and on time only at its `work::Pace` cap.
        let limits = match work_left {
            Some(left) => {
                let units = crate::work::slice_units(left, u64::from(*share), u64::from(remaining));
                Limits {
                    deadline: pace.map(|pace| pace.cap(Instant::now(), units)),
                    memory_kib,
                    work: Some(units),
                    storage_bytes: memory_kib.map(|kib| kib.saturating_mul(1024)),
                }
            }
            None => Limits {
                deadline: deadline.map(|end| {
                    let now = Instant::now();
                    now + end
                        .saturating_duration_since(now)
                        .mul_f64(*share as f64 / remaining as f64)
                }),
                memory_kib,
                ..Limits::default()
            },
        };
        remaining -= share;
        let before = crate::work::used();
        let (reason, outcome, mut record, slice_counts) = run_one(
            slice,
            clauses,
            functions,
            predicates,
            groups,
            flags.trace.as_deref().zip(names),
            limits,
        );
        if let Some(left) = work_left.as_mut() {
            *left = left.saturating_sub(crate::work::used() - before);
        }
        records.push(record.finish());
        counts.push(slice_counts);
        let finished = matches!(
            outcome,
            Outcome::Candidate(_)
                | Outcome::SplitCandidate(_)
                | Outcome::Saturated { .. }
                | Outcome::Invalid(_)
                | Outcome::Internal(_)
                | Outcome::CertificateBytes
        );
        last = Some((reason, outcome, records.len() - 1));
        if finished || index + 1 == slices.len() {
            break;
        }
    }
    let (reason, outcome, chosen) = last.expect("at least one slice");
    json.string("stop_reason", reason)
        .number("total_ms", flags.elapsed_ms())
        .raw("slices", &format!("[{}]", records.join(",")))
        .raw("final_slice", &records[chosen])
        // The counts of the slice that decided the outcome, where the harness tools read them.
        .raw("counts", &counts[chosen])
        .raw(
            "time_limit",
            &flags
                .time_limit
                .map_or("null".into(), |value| format!("{value:.3}")),
        )
        .raw(
            "memory_mib",
            &flags
                .memory_mib
                .map_or("null".into(), |value| value.to_string()),
        )
        .raw(
            "work_limit",
            &options
                .work_limit
                .map_or("null".into(), |value| value.to_string()),
        );
    flags.write_stats(&json.finish());
    outcome
}

enum StartError {
    Invalid(InvalidPrepared),
    Resource(&'static str),
}

fn parallel_verdict(outcome: &Outcome) -> crate::portfolio::Verdict {
    use crate::portfolio::Verdict;
    match outcome {
        Outcome::Candidate(_) | Outcome::SplitCandidate(_) | Outcome::Saturated { .. } => {
            Verdict::Candidate
        }
        Outcome::Internal(_) | Outcome::Invalid(_) => Verdict::Fatal,
        _ => Verdict::Continue,
    }
}

fn run_parallel(
    flags: &Flags,
    options: &Options,
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    groups: Option<&crate::sine::Groups>,
) -> Outcome {
    let Some(seconds) = flags.time_limit else {
        return Outcome::Internal("parallel search needs a time budget");
    };
    let Some(memory) = flags
        .memory_mib
        .and_then(|mib| mib.checked_mul(1024))
        .filter(|mib| *mib > 0)
    else {
        return Outcome::Internal("parallel search needs a memory budget");
    };
    let deadline = flags.started + Duration::from_secs_f64(crate::work::search_seconds(seconds));
    let mut report =
        crate::portfolio::run(options, deadline, memory / 100 * 85, |slice, limits| {
            let (reason, outcome, mut details, counts) =
                run_one(slice, clauses, functions, predicates, groups, None, limits);
            let mut recorded = Json::new();
            recorded
                .string("stop_reason", reason)
                .raw("counts", &counts)
                .raw("search", &details.finish());
            crate::portfolio::Task {
                verdict: parallel_verdict(&outcome),
                value: outcome,
                details: recorded.finish(),
            }
        });
    let mut stats = Json::new();
    stats
        .string("search", "v3")
        .number("prepared_clauses", clauses.len() as u64)
        .number("total_ms", flags.elapsed_ms())
        .string("options", &options.describe())
        .raw("parallel", &report.json());
    if !flags.write_parallel_stats(&stats.finish()) {
        return Outcome::Internal("parallel statistics write failed");
    }
    if let Some(outcome) = report.take_result() {
        return outcome;
    }
    match report.stop {
        crate::portfolio::Stop::Failure | crate::portfolio::Stop::Accounting => {
            Outcome::Internal(report.stop.name())
        }
        _ => Outcome::Stopped(report.stop.name()),
    }
}

fn refutation_verdict(outcome: &Refutation) -> crate::portfolio::Verdict {
    use crate::portfolio::Verdict;
    match outcome {
        Refutation::Candidate { .. }
        | Refutation::SplitCandidate { .. }
        | Refutation::Saturated { .. } => Verdict::Candidate,
        Refutation::Invalid(_) | Refutation::Internal(_) => Verdict::Fatal,
        Refutation::Unknown { .. }
        | Refutation::Stopped(_)
        | Refutation::CertificateBytes { .. } => Verdict::Continue,
    }
}

fn refute_parallel(
    prepared: &fang_tptp_signed_roles::Prepared,
    options: &Options,
    deadline: Option<Instant>,
    memory_mib: Option<u64>,
) -> Refutation {
    let Some(deadline) = deadline else {
        return Refutation::Internal("parallel search needs a time budget");
    };
    let Some(memory) = memory_mib
        .and_then(|mib| mib.checked_mul(1024))
        .filter(|mib| *mib > 0)
    else {
        return Refutation::Internal("parallel search needs a memory budget");
    };
    let mut report =
        crate::portfolio::run(options, deadline, memory / 100 * 85, |slice, limits| {
            let (outcome, record) = refute_recorded(prepared, slice, limits);
            crate::portfolio::Task {
                verdict: refutation_verdict(&outcome),
                details: slice_details(&outcome, &record),
                value: outcome,
            }
        });
    crate::portfolio::remember(report.json());
    if let Some(outcome) = report.take_result() {
        return outcome;
    }
    match report.stop {
        crate::portfolio::Stop::Failure | crate::portfolio::Stop::Accounting => {
            Refutation::Internal(report.stop.name())
        }
        _ => Refutation::Stopped(report.stop.name()),
    }
}

#[allow(clippy::too_many_arguments)]
fn search_with_goal_transform<'a>(
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    options: &'a Options,
    limits: Limits,
    selected: Option<&[bool]>,
    goals: Option<&[bool]>,
    levels: Option<&[u32]>,
) -> Result<(Search<'a>, Option<crate::goal_transform::Transform>), StartError> {
    let transform = if options.goal_transform {
        match crate::goal_transform::prepare(clauses, functions, limits.deadline) {
            Ok(value) => value,
            Err(crate::goal_transform::Refusal::Work) => None,
            Err(crate::goal_transform::Refusal::Deadline) => {
                return Err(StartError::Resource("time limit"));
            }
        }
    } else {
        None
    };
    let search = if let Some(transformed) = &transform {
        let added = transformed.definitions.len();
        let selected = selected.map(|mask| {
            let mut out = mask.to_vec();
            out.extend(vec![true; added]);
            out
        });
        let mut goals = goals.map_or_else(
            || {
                clauses
                    .iter()
                    .map(|c| c.iter().any(|l| !l.positive))
                    .collect::<Vec<_>>()
            },
            <[bool]>::to_vec,
        );
        goals.extend(vec![true; added]);
        let levels = levels.map(|levels| {
            let mut out = levels.to_vec();
            out.extend(vec![0; added]);
            out
        });
        Search::with_levels(
            &transformed.clauses,
            &transformed.functions,
            predicates,
            options,
            limits,
            selected.as_deref(),
            Some(&goals),
            levels.as_deref(),
        )
    } else {
        Search::with_levels(
            clauses, functions, predicates, options, limits, selected, goals, levels,
        )
    }
    .map_err(StartError::Invalid)?;
    Ok((search, transform))
}

fn certificate_with_goal_transform(
    search: &mut Search<'_>,
    empty: crate::clause::Id,
    original: &[Clause],
    transform: &Option<crate::goal_transform::Transform>,
    cap: usize,
    deadline: Option<Instant>,
) -> Result<crate::proof::Certificate, ProofError> {
    if let Some(transform) = transform {
        search.expanded_goal_certificate(empty, original, transform, cap, deadline)
    } else {
        search.certificate(empty, cap)
    }
}
/// One search with `options`: its stop reason, outcome and stats record.
fn run_one(
    options: &Options,
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    groups: Option<&crate::sine::Groups>,
    trace: Option<(&std::path::Path, &Names)>,
    limits: Limits,
) -> (&'static str, Outcome, Json, String) {
    let mut json = Json::new();
    json.string("preset", &options.preset);
    // Premise selection needs the goal, which only the signed producer knows.
    let selected = groups.and_then(|groups| groups.selected(clauses, options));
    let goals: Option<Vec<bool>> = groups.map(|groups| {
        let mut flags = vec![false; clauses.len()];
        for group in groups.groups.iter().filter(|group| group.goal) {
            for index in group.clauses.clone() {
                flags[index] = true;
            }
        }
        if options.goal_constants {
            widen_goals(clauses, &mut flags);
        }
        support_top_level(groups, options, &mut flags);
        flags
    });
    let levels: Option<Vec<u32>> = groups.and_then(|groups| groups.levels(clauses, options));
    let (mut search, transform) = match search_with_goal_transform(
        clauses,
        functions,
        predicates,
        options,
        limits,
        selected.as_deref(),
        goals.as_deref(),
        levels.as_deref(),
    ) {
        Ok(search) => search,
        Err(StartError::Invalid(kind)) => {
            if crate::portfolio::cancelled() {
                return (
                    "cancelled",
                    Outcome::Stopped("parallel cancelled"),
                    json,
                    "{}".into(),
                );
            }
            return (
                "invalid-input",
                Outcome::Invalid(kind),
                json,
                "{}".to_string(),
            );
        }
        Err(StartError::Resource(reason)) => {
            return (reason, Outcome::Stopped(reason), json, "{}".to_string());
        }
    };
    json.number(
        "goal_definitions",
        transform.as_ref().map_or(0, |t| t.definitions.len()) as u64,
    );
    let searched = Instant::now();
    let stop = search.run();
    if let Some((path, names)) = trace
        && options.trace_given > 0
    {
        let _ = std::fs::write(path, render_trace(&search, names));
    }
    search.stats.search_ms = searched.elapsed().as_millis() as u64;
    search.finish_stats();
    let (reason, outcome) = match stop {
        Stop::Proof(empty) => {
            let extracting = Instant::now();
            let result = certificate_with_goal_transform(
                &mut search,
                empty,
                clauses,
                &transform,
                options.max_certificate_bytes,
                limits.deadline,
            );
            search.stats.extract_ms = extracting.elapsed().as_millis() as u64;
            match result {
                Err(ProofError::Cancelled) => ("cancelled", Outcome::Stopped("parallel cancelled")),
                Ok(certificate) => {
                    search.stats.proof_nodes = certificate.nodes as u64;
                    search.stats.proof_rules = certificate.by_rule;
                    search.stats.unchecked_nodes = certificate.unchecked;
                    search.stats.goal_definition_inputs = certificate.goal_definition_inputs as u64;
                    json.number("certificate_bytes", certificate.text.len() as u64);
                    ("proof", Outcome::Candidate(certificate.text))
                }
                Err(ProofError::TransformLimit) => (
                    "goal-transform-limit",
                    Outcome::Stopped("goal transformation proof expansion limit"),
                ),
                Err(ProofError::TransformUnsupported) => (
                    "goal-transform-unsupported",
                    Outcome::Unknown {
                        processed: search.stats.given,
                        attempted: search.stats.attempts,
                    },
                ),
                Err(ProofError::NeedsEqualityFactoring) => (
                    "needs-equality-factoring",
                    Outcome::Unknown {
                        processed: search.stats.given,
                        attempted: search.stats.attempts,
                    },
                ),
                Err(ProofError::Bytes { needed }) => {
                    json.number("certificate_bytes_needed", needed as u64);
                    ("certificate-bytes", Outcome::CertificateBytes)
                }
                Err(ProofError::Internal(message)) => {
                    json.string("internal", message);
                    ("self-check", Outcome::Internal(message))
                }
            }
        }
        Stop::Saturated => match search.saturation_claim() {
            Ok(()) => {
                json.string("saturation_claim", "complete");
                (
                    "saturated-complete",
                    Outcome::Saturated {
                        given: search.stats.given,
                        active: search.stats.active_final,
                    },
                )
            }
            Err(reason) => {
                json.string("saturation_claim", reason);
                (
                    // After pruning or limited resource discards, an empty passive set is not a saturation of the
                    // clause set.
                    if search.stats.pruned > 0
                        || search.stats.lrs_discarded + search.stats.lrs_refused > 0
                    {
                        "passive-empty-after-pruning"
                    } else {
                        "saturated"
                    },
                    Outcome::Unknown {
                        processed: search.stats.given,
                        attempted: search.stats.attempts,
                    },
                )
            }
        },
        Stop::SplitRefutation => {
            let extracting = Instant::now();
            let result = search.split_certificate();
            search.stats.extract_ms = extracting.elapsed().as_millis() as u64;
            match result {
                Ok(certificate) => {
                    search.stats.proof_nodes = certificate.nodes as u64;
                    search.stats.unchecked_nodes = certificate.unchecked;
                    let mut kinds = Json::new();
                    for (kind, steps, bytes) in &certificate.by_kind {
                        kinds.raw(kind, &format!("[{steps},{bytes}]"));
                    }
                    json.number("split_certificate_bytes", certificate.text.len() as u64)
                        .number("split_certificate_nodes", certificate.nodes as u64)
                        .number(
                            "split_certificate_first_order_nodes",
                            certificate.first_order_nodes as u64,
                        )
                        .number("split_definitions", certificate.definitions as u64)
                        .number("splits_used", certificate.splits_used as u64)
                        .number("conflicts_used", certificate.conflicts_used as u64)
                        .number("split_inputs_used", certificate.inputs.len() as u64)
                        .raw("split_certificate_by_kind", &kinds.finish());
                    ("split-proof", Outcome::SplitCandidate(certificate.text))
                }
                Err(ProofError::NeedsEqualityFactoring) => (
                    "needs-equality-factoring",
                    Outcome::Unknown {
                        processed: search.stats.given,
                        attempted: search.stats.attempts,
                    },
                ),
                Err(ProofError::Internal(message)) => {
                    json.string("internal", message);
                    ("self-check", Outcome::Internal(message))
                }
                Err(ProofError::Cancelled) => ("cancelled", Outcome::Stopped("parallel cancelled")),
                Err(_) => (
                    "self-check",
                    Outcome::Internal("split certificate extraction"),
                ),
            }
        }
        Stop::Time => ("time", Outcome::Stopped("time limit")),
        Stop::Cancelled => ("cancelled", Outcome::Stopped("parallel cancelled")),
        Stop::Memory => ("memory", Outcome::Stopped("memory limit")),
        Stop::Work => ("work", Outcome::Stopped("work limit")),
        Stop::GivenLimit => ("given-limit", Outcome::Stopped("given clause limit")),
        Stop::StoredLimit => ("stored-limit", Outcome::Stopped("stored clause limit")),
        Stop::GeneratedLimit => (
            "generated-limit",
            Outcome::Stopped("generated clause limit"),
        ),
    };
    let counts = search.stats.json();
    json.string("stop_reason", reason).raw("counts", &counts);
    if let Some(avatar) = search.avatar_json() {
        json.raw("avatar", &avatar);
    }
    if let Some(trace) = search.samples_json() {
        json.raw("trace", &trace);
    }
    (reason, outcome, json, counts)
}

fn trace_term(search: &Search, names: &Names, term: crate::term::TermId, out: &mut String) {
    use crate::term::Head;
    match search.bank.head(term) {
        Head::Var(variable) => out.push_str(&format!("X{variable}")),
        Head::Sym(symbol) => {
            let symbol = symbol as usize;
            let name = if symbol < search.functions {
                names
                    .functions
                    .get(symbol)
                    .cloned()
                    .unwrap_or(format!("f{symbol}"))
            } else {
                let predicate = symbol - search.functions;
                names
                    .predicates
                    .get(predicate)
                    .cloned()
                    .unwrap_or(format!("p{predicate}"))
            };
            out.push_str(&name);
            let args = search.bank.args(term);
            if !args.is_empty() {
                out.push('(');
                for (index, &child) in args.iter().enumerate() {
                    if index > 0 {
                        out.push(',');
                    }
                    trace_term(search, names, child, out);
                }
                out.push(')');
            }
        }
    }
}

/// The recorded given clauses, one per line, with names (debugging only).
fn render_trace(search: &Search, names: &Names) -> String {
    let mut out = String::new();
    for (order, &id) in search.given_trace.iter().enumerate() {
        let record = &search.clauses[id as usize];
        out.push_str(&format!(
            "{order} #{id} weight={} goal={} {}: ",
            record.weight,
            record.goal,
            record.rule.name()
        ));
        for (index, literal) in search.store[record.lits].iter().enumerate() {
            if index > 0 {
                out.push_str(" | ");
            }
            match literal.atom {
                crate::clause::Atom::Pred(term) => {
                    if !literal.positive {
                        out.push('~');
                    }
                    trace_term(search, names, term, &mut out);
                }
                crate::clause::Atom::Eq(left, right) => {
                    trace_term(search, names, left, &mut out);
                    out.push_str(if literal.positive { " = " } else { " != " });
                    trace_term(search, names, right, &mut out);
                }
            }
        }
        out.push('\n');
    }
    out
}

/// The result of one search on a prepared signed task (`refute_prepared`).
#[derive(Debug)]
pub enum Refutation {
    /// An unchecked version-8 candidate certificate and the indices of the prepared clauses it uses, ascending.
    Candidate {
        text: String,
        inputs: Vec<usize>,
    },
    /// The search ended without a refutation the format can state. Counters
    /// describe this search, or the final slice when returned by the portfolio.
    Unknown {
        processed: u64,
        attempted: u64,
    },
    /// A time, memory or given-clause bound.
    Stopped(&'static str),
    Invalid(InvalidPrepared),
    /// A refutation whose certificate would exceed `options.max_certificate_bytes`.
    CertificateBytes {
        needed: usize,
    },
    /// A producer bug found by the self-check; no certificate.
    Internal(&'static str),
    /// A refutation that uses splitting (`avatar=on` only), as an unchecked version-9 certificate, and the
    /// indices of the prepared clauses it uses, ascending. Version-8 checkers refuse it.
    SplitCandidate {
        text: String,
        inputs: Vec<usize>,
    },
    /// The passive set emptied under a complete configuration with nothing dropped (`saturation_claim`): the
    /// prepared clauses are satisfiable. Unchecked; no certificate states it.
    Saturated {
        given: u64,
        active: u64,
    },
}

/// Search a prepared signed task with one option set (portfolio slices are the caller's: call once per slice) until
/// `deadline`, under `memory_mib` of resident memory. Goals and SInE groups come from `prepared.origins`; the
/// returned input indices refer to `prepared.clauses`, so a caller can map them through `origins` to declarations.
pub fn refute_prepared(
    prepared: &fang_tptp_signed_roles::Prepared,
    options: &Options,
    deadline: Option<Instant>,
    memory_mib: Option<u64>,
) -> Refutation {
    let limits = Limits {
        deadline,
        memory_kib: memory_mib.map(|mib| mib * 1024 * 85 / 100),
        ..Limits::default()
    };
    refute_with_limits(prepared, options, limits)
}

/// `refute_prepared` under explicit limits: a work budget and storage share (`Limits::work`) or a deadline and the
/// process memory. The certificate is built before `limits.deadline`.
pub fn refute_with_limits(
    prepared: &fang_tptp_signed_roles::Prepared,
    options: &Options,
    limits: Limits,
) -> Refutation {
    refute_recorded(prepared, options, limits).0
}

/// What one search of `refute_recorded` leaves for the stats record: why it ended, in the words of the process path's
/// `stop_reason`, the saturation claim's refusal when the passive set emptied, its counters and, with `trace_sample`,
/// its sampled trace.
pub struct SliceRecord {
    pub end: &'static str,
    pub claim: Option<&'static str>,
    pub counts: String,
    pub trace: Option<String>,
}

impl SliceRecord {
    fn early(end: &'static str) -> Self {
        Self {
            end,
            claim: None,
            counts: "{}".into(),
            trace: None,
        }
    }

    /// The record's fields, added to a slice's details.
    pub fn write(&self, json: &mut Json) {
        json.string("end", self.end);
        if let Some(reason) = self.claim {
            json.string("saturation_claim", reason);
        }
        json.raw("counts", &self.counts);
        if let Some(trace) = &self.trace {
            json.raw("trace", trace);
        }
    }
}

/// `refute_with_limits` with the search's record.
pub fn refute_recorded(
    prepared: &fang_tptp_signed_roles::Prepared,
    options: &Options,
    limits: Limits,
) -> (Refutation, SliceRecord) {
    let deadline = limits.deadline;
    let groups = crate::sine::Groups::of(prepared);
    let clauses = &prepared.clauses;
    let mut goals = vec![false; clauses.len()];
    for group in groups.groups.iter().filter(|group| group.goal) {
        for index in group.clauses.clone() {
            goals[index] = true;
        }
    }
    if options.goal_constants {
        widen_goals(clauses, &mut goals);
    }
    support_top_level(&groups, options, &mut goals);
    let selected = groups.selected(clauses, options);
    let levels = groups.levels(clauses, options);
    let (mut search, transform) = match search_with_goal_transform(
        clauses,
        &prepared.function_arities,
        &prepared.predicate_arities,
        options,
        limits,
        selected.as_deref(),
        Some(&goals),
        levels.as_deref(),
    ) {
        Ok(search) => search,
        Err(StartError::Invalid(kind)) => {
            return if crate::portfolio::cancelled() {
                (
                    Refutation::Stopped("parallel cancelled"),
                    SliceRecord::early("cancelled"),
                )
            } else {
                (
                    Refutation::Invalid(kind),
                    SliceRecord::early("invalid-input"),
                )
            };
        }
        Err(StartError::Resource(reason)) => {
            return (Refutation::Stopped(reason), SliceRecord::early(reason));
        }
    };
    let stop = search.run();
    record_guidance(&mut search, options, &stop);
    // `record_guidance` has finished the counters of a guided search that found no proof.
    if !options.guided() || matches!(stop, Stop::Proof(_) | Stop::SplitRefutation) {
        search.finish_stats();
    }
    let unknown = Refutation::Unknown {
        processed: search.stats.given,
        attempted: search.stats.attempts,
    };
    let mut claim = None;
    let (end, refutation) = match stop {
        Stop::Proof(empty) => match certificate_with_goal_transform(
            &mut search,
            empty,
            clauses,
            &transform,
            options.max_certificate_bytes,
            deadline,
        ) {
            Ok(certificate) => (
                "proof",
                Refutation::Candidate {
                    text: certificate.text,
                    inputs: certificate.inputs,
                },
            ),
            Err(ProofError::NeedsEqualityFactoring) => ("needs-equality-factoring", unknown),
            Err(ProofError::TransformUnsupported) => ("goal-transform-unsupported", unknown),
            Err(ProofError::TransformLimit) => (
                "goal-transform-limit",
                Refutation::Stopped("goal transformation proof expansion limit"),
            ),
            Err(ProofError::Bytes { needed }) => {
                ("certificate-bytes", Refutation::CertificateBytes { needed })
            }
            Err(ProofError::Internal(message)) => ("self-check", Refutation::Internal(message)),
            Err(ProofError::Cancelled) => ("cancelled", Refutation::Stopped("parallel cancelled")),
        },
        // Splitting excludes the goal transformation, so the certificate is over the prepared clauses.
        Stop::SplitRefutation => match search.split_certificate() {
            Ok(certificate) if certificate.text.len() > options.max_certificate_bytes => (
                "certificate-bytes",
                Refutation::CertificateBytes {
                    needed: certificate.text.len(),
                },
            ),
            Ok(certificate) => (
                "split-proof",
                Refutation::SplitCandidate {
                    text: certificate.text,
                    inputs: certificate.inputs,
                },
            ),
            Err(ProofError::Internal(message)) => ("self-check", Refutation::Internal(message)),
            Err(ProofError::Cancelled) => ("cancelled", unknown),
            Err(ProofError::NeedsEqualityFactoring) => ("needs-equality-factoring", unknown),
            Err(_) => ("split-certificate-unavailable", unknown),
        },
        Stop::Saturated => match search.saturation_claim() {
            Ok(()) => (
                "saturated-complete",
                Refutation::Saturated {
                    given: search.stats.given,
                    active: search.stats.active_final,
                },
            ),
            Err(reason) => {
                claim = Some(reason);
                (
                    // As `run_one`: after pruning or limited resource discards an empty passive set is not a
                    // saturation of the clause set.
                    if search.stats.pruned > 0
                        || search.stats.lrs_discarded + search.stats.lrs_refused > 0
                    {
                        "passive-empty-after-pruning"
                    } else {
                        "saturated"
                    },
                    unknown,
                )
            }
        },
        Stop::Time => ("time", Refutation::Stopped("time limit")),
        Stop::Cancelled => ("cancelled", Refutation::Stopped("parallel cancelled")),
        Stop::Memory => ("memory", Refutation::Stopped("memory limit")),
        Stop::Work => ("work", Refutation::Stopped("work limit")),
        Stop::GivenLimit => ("given-limit", Refutation::Stopped("given clause limit")),
        Stop::StoredLimit => ("stored-limit", Refutation::Stopped("stored clause limit")),
        Stop::GeneratedLimit => (
            "generated-limit",
            Refutation::Stopped("generated clause limit"),
        ),
    };
    let record = SliceRecord {
        end,
        claim,
        counts: search.stats.json(),
        trace: search.samples_json(),
    };
    (refutation, record)
}

/// The details of one slice of a signed or cited portfolio: a guided search's counters, the outcome's own fields, then
/// the search's record.
fn slice_details(outcome: &Refutation, record: &SliceRecord) -> String {
    let mut details = Json::new();
    let guidance = take_guidance();
    if !guidance.is_empty() {
        details.raw("guidance_counts", &guidance);
    }
    match outcome {
        Refutation::Candidate { text, .. } | Refutation::SplitCandidate { text, .. } => {
            details.number("certificate_bytes", text.len() as u64);
        }
        Refutation::Saturated { given, active } => {
            details
                .string("saturation_claim", "complete")
                .number("processed", *given)
                .number("active", *active);
        }
        Refutation::Unknown {
            processed,
            attempted,
        } => {
            details
                .number("processed", *processed)
                .number("attempted", *attempted);
        }
        Refutation::Stopped(reason) => {
            details.string("stop_reason", reason);
        }
        Refutation::CertificateBytes { needed } => {
            details.number("certificate_bytes_needed", *needed as u64);
        }
        Refutation::Invalid(_) | Refutation::Internal(_) => {}
    }
    record.write(&mut details);
    details.finish()
}

/// Run the portfolio on one prepared task and retain the used input indices.
/// Callers doing premise discovery and replay pass deadlines derived from the
/// same outer budget. This function never starts a fresh per-pass time budget.
pub fn refute_prepared_portfolio(
    prepared: &fang_tptp_signed_roles::Prepared,
    options: &Options,
    deadline: Option<Instant>,
    memory_mib: Option<u64>,
) -> Refutation {
    if options.parallel_workers > 1 {
        return refute_parallel(prepared, options, deadline, memory_mib);
    }
    let single = [(1, options.clone())];
    let slices = if options.portfolio.is_empty() {
        &single[..]
    } else {
        &options.portfolio[..]
    };
    let mut remaining: u64 = slices.iter().map(|(share, _)| u64::from(*share)).sum();
    if remaining == 0 || slices.iter().any(|(share, _)| *share == 0) {
        return Refutation::Internal("portfolio has a zero time share");
    }
    let mut last = Refutation::Internal("portfolio has no slices");
    let mut work_left = options.work_limit;
    let memory_kib = memory_mib.map(|mib| mib * 1024 * 85 / 100);
    let pace = work_left.zip(deadline).map(|(units, end)| {
        crate::work::Pace::new(Instant::now(), end, units).extended(options.pace_extra())
    });
    // The slices' records, kept as the parallel pass keeps its own (`portfolio::Report`).
    let started = Instant::now();
    let mut records = Vec::new();
    let mut stop = "exhausted";
    for (index, (share, slice)) in slices.iter().enumerate() {
        let now = Instant::now();
        if deadline.is_some_and(|end| now >= end) {
            last = Refutation::Stopped("time limit");
            stop = "time limit";
            break;
        }
        // With a work budget each slice gets its share of the work left and the deadline only caps the run.
        let limits = match work_left {
            Some(left) => {
                let units = crate::work::slice_units(left, u64::from(*share), remaining);
                Limits {
                    deadline: pace.map(|pace| pace.cap(now, units)),
                    memory_kib,
                    work: Some(units),
                    storage_bytes: memory_kib.map(|kib| kib.saturating_mul(1024)),
                }
            }
            None => Limits {
                deadline: deadline.map(|end| {
                    now + end
                        .duration_since(now)
                        .mul_f64(f64::from(*share) / remaining as f64)
                }),
                memory_kib,
                ..Limits::default()
            },
        };
        remaining -= u64::from(*share);
        let begin_ms = started.elapsed().as_millis() as u64;
        let before = crate::work::used();
        let (outcome, record) = refute_recorded(prepared, slice, limits);
        let work = crate::work::used() - before;
        if let Some(left) = work_left.as_mut() {
            *left = left.saturating_sub(work);
        }
        let verdict = refutation_verdict(&outcome);
        let mut row = Json::new();
        row.number("slice", index as u64)
            .number("share", u64::from(*share))
            .string("options", &slice.describe())
            .number("started_ms", begin_ms)
            .number("ended_ms", started.elapsed().as_millis() as u64)
            .number("work", work)
            .raw(
                "work_limit",
                &limits.work.map_or("null".into(), |units| units.to_string()),
            )
            .string(
                "outcome",
                match verdict {
                    crate::portfolio::Verdict::Continue => "no-candidate",
                    crate::portfolio::Verdict::Candidate => "candidate",
                    crate::portfolio::Verdict::Fatal => "error",
                },
            )
            .raw("details", &slice_details(&outcome, &record));
        records.push(row.finish());
        last = outcome;
        let ended = match &last {
            Refutation::Candidate { .. }
            | Refutation::SplitCandidate { .. }
            | Refutation::Saturated { .. } => Some("candidate"),
            Refutation::Invalid(_) | Refutation::Internal(_) => Some("worker failure"),
            // Later slices may find a smaller proof, just as in a parallel portfolio.
            Refutation::CertificateBytes { .. } if index + 1 == slices.len() => {
                Some("certificate bytes")
            }
            Refutation::CertificateBytes { .. } => None,
            Refutation::Unknown { .. } | Refutation::Stopped(_) => None,
        };
        if let Some(reason) = ended {
            stop = reason;
            break;
        }
    }
    let mut report = Json::new();
    report
        .string("mode", "sequential")
        .string("stop", stop)
        .number("planned_slices", slices.len() as u64)
        .raw(
            "work_limit",
            &options
                .work_limit
                .map_or("null".into(), |units| units.to_string()),
        )
        .raw("slices", &format!("[{}]", records.join(",")));
    crate::portfolio::remember(report.finish());
    last
}

thread_local! {
    /// The counters of the last search on this thread that ran with a guidance option on (`Options::guided`), as a
    /// JSON object; empty otherwise. The parallel portfolio reports them with the slice.
    static GUIDANCE_COUNTS: std::cell::RefCell<String> = const { std::cell::RefCell::new(String::new()) };
}

/// Keep the counters of a guided search for its slice report; the passive audit runs here, after the work is charged.
fn record_guidance(search: &mut Search, options: &Options, stop: &Stop) {
    if !options.guided() {
        return;
    }
    if !matches!(stop, Stop::Proof(_) | Stop::SplitRefutation) {
        search.finish_stats();
    }
    let counts = search.stats.json();
    GUIDANCE_COUNTS.with(|cell| *cell.borrow_mut() = counts);
}

/// The counters `record_guidance` kept on this thread, emptied.
pub(crate) fn take_guidance() -> String {
    GUIDANCE_COUNTS.with(|cell| std::mem::take(&mut *cell.borrow_mut()))
}

/// With `sos=top` the declarations of the top-level file join the goal set, and so the support set, in a task with
/// included files (`Group::top_level`); elsewhere nothing changes.
fn support_top_level(groups: &crate::sine::Groups, options: &Options, flags: &mut [bool]) {
    if options.sos == crate::options::Support::TopLevel {
        for group in groups.groups.iter().filter(|group| group.top_level) {
            for index in group.clauses.clone() {
                flags[index] = true;
            }
        }
    }
}

/// Add to the goal set every input clause that mentions a constant (a nullary function) of a goal clause.
fn widen_goals(clauses: &[Clause], flags: &mut [bool]) {
    fn constants(term: &fang::syntax::Term, found: &mut std::collections::BTreeSet<u32>) {
        if let fang::syntax::Term::Fun(symbol, arguments) = term {
            if arguments.is_empty() {
                found.insert(*symbol);
            }
            for argument in arguments {
                constants(argument, found);
            }
        }
    }
    let of = |clause: &Clause| {
        let mut found = std::collections::BTreeSet::new();
        for literal in clause {
            match &literal.atom {
                fang_equality_inference_core::Atom::Predicate(_, arguments) => arguments
                    .iter()
                    .for_each(|argument| constants(argument, &mut found)),
                fang_equality_inference_core::Atom::Equal(left, right) => {
                    constants(left, &mut found);
                    constants(right, &mut found);
                }
            }
        }
        found
    };
    let goal_constants: std::collections::BTreeSet<u32> = clauses
        .iter()
        .zip(flags.iter())
        .filter(|(_, goal)| **goal)
        .flat_map(|(clause, _)| of(clause))
        .collect();
    for (clause, flag) in clauses.iter().zip(flags.iter_mut()) {
        if !*flag
            && of(clause)
                .iter()
                .any(|symbol| goal_constants.contains(symbol))
        {
            *flag = true;
        }
    }
}

/// `split_candidate` on a producer's own streams: the certificate on stdout, the notice on stderr, exit status 6.
pub fn split_candidate_to(io: &mut fang_models::cli_io::Io, text: &str) -> u8 {
    if io.stdout.write_all(text.as_bytes()).is_err() {
        let _ = writeln!(io.stderr, "io: candidate output failed");
        return 74;
    }
    let _ = writeln!(
        io.stderr,
        "split-candidate: unchecked version-9 splitting certificate"
    );
    6
}

/// Exit status of a satisfiability claim from saturation (`Outcome::Saturated`, `Refutation::Saturated`).
pub const SATURATION_EXIT: u8 = 8;

/// Report a satisfiability claim from saturation: one line on standard error, nothing on standard output, exit status
/// 8. Unchecked; no certificate states it.
pub fn saturation_exit(given: u64, active: u64) -> std::process::ExitCode {
    eprintln!("saturation: complete given={given} active={active}");
    std::process::ExitCode::from(SATURATION_EXIT)
}

/// `saturation_exit` on a producer's own streams: the claim line on stderr, exit status 8.
pub fn saturation_exit_to(io: &mut fang_models::cli_io::Io, given: u64, active: u64) -> u8 {
    let _ = writeln!(
        io.stderr,
        "saturation: complete given={given} active={active}"
    );
    SATURATION_EXIT
}

/// Write an unchecked version-9 splitting certificate to standard output. Exit status 6 keeps it apart from
/// version-8 candidates.
pub fn split_candidate(text: &str) -> std::process::ExitCode {
    use std::io::Write;
    if std::io::stdout().lock().write_all(text.as_bytes()).is_err() {
        eprintln!("io: candidate output failed");
        return std::process::ExitCode::from(74);
    }
    eprintln!("split-candidate: unchecked version-9 splitting certificate");
    std::process::ExitCode::from(6)
}

/// The JSON string form, for binaries that add their own fields.
pub fn json_string(value: &str) -> String {
    quote(value)
}
