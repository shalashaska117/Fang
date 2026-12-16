// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
// Diagnostic candidate transport. Exit 0 never means an independently checked result.
#![forbid(unsafe_code)]

//! Experimental parameterised CLI for `signed-bundle-produce` (crates/tptp-signed-bundle): fang-v3-signed-bundle [FLAGS] [--render]
//! [--skolem-symbols N] [--discovery-whole-limit] (--goal N | --inputs | --goals | --first [--epr-classify])
//! ROOT PATH FILE..., with the same output and exit codes.
//! `--first` (with `--search v3`) is the first producer call of a signed run: see `fang_saturation::first_call`.
//! With `--search v2` (the default) it runs the reviewed producer unchanged; with `--search v3` it runs the
//! named whole-task discovery and a separately prepared cited replay.
//! ReplayConfig is supplied by the matching checker record; this source fixes
//! no adoption values. --render prints the named whole task without search.
//! The experimental cited route rejects --trace explicitly because its search
//! API does not expose the actual given-clause trace.

#[path = "../cited_bundle_adapter.rs"]
mod cited_adapter;

pub struct ReplayConfig {
    pub discovery_limits: fang_tptp_signed_roles::Limits,
    pub replay_limits: fang_tptp_signed_roles::Limits,
    /// The naming threshold of premise discovery and of `--render`. The certificate's kept task is always prepared
    /// at the record's `final_limits::NAMING_THRESHOLD`, the threshold the checker replays at.
    pub discovery_naming_threshold: usize,
    pub certificate_bytes: usize,
}

use fang_equality_search::{Error as SearchError, PreparedError};
use fang_models::cli_io::Io;
use fang_saturation::cited;
use fang_saturation::first_call;
use fang_saturation::producer::{self, FLAGS_USAGE, Mode, Refutation};
use fang_saturation::stats::Json;
use fang_tptp_coverage_candidate::Root;
use fang_tptp_signed_bundle::{
    Error as BundleError, error_kind, flatten, prepare_bundle_task, prepare_bundle_task_named,
    produce_bundle_task, sealed,
};
use fang_tptp_signed_roles::{Error as SignedError, Limits, Outcome, Selection, render};
use std::time::{Duration, Instant};

const USAGE: &str = "usage: signed-bundle-produce [--render] [--skolem-symbols N] [--discovery-whole-limit] \
                     (--goal N | --inputs | --goals | --first [--epr-classify]) ROOT PATH FILE [ROOT PATH FILE]...";
const FILE_BYTES: u64 = 1024 * 1024;

enum Mode2 {
    Goals,
    Task(Selection),
    /// The first producer call, with or without the EPR classification.
    First(bool),
}

fn usage(io: &mut Io) -> u8 {
    let _ = writeln!(io.stderr, "{USAGE}");
    64
}

fn read_files(io: &mut Io, arguments: &[String]) -> Result<Vec<(Root, String, Vec<u8>)>, u8> {
    if arguments.is_empty() || !arguments.len().is_multiple_of(3) {
        return Err(usage(io));
    }
    let mut files = Vec::new();
    for triple in arguments.chunks(3) {
        let root = match triple[0].as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return Err(usage(io)),
        };
        let Ok(bytes) = (io.read)(&triple[2], Some(FILE_BYTES + 1)) else {
            let _ = writeln!(io.stderr, "io: bundle file read failed");
            return Err(74);
        };
        if bytes.len() as u64 > FILE_BYTES {
            let _ = writeln!(io.stderr, "error: resource bundle file");
            return Err(1);
        }
        files.push((root, triple[1].clone(), bytes));
    }
    Ok(files)
}

/// The signed producer's error line for a third-version search outcome, in the reviewed shapes.
fn signed_error(io: &mut Io, error: SignedError) -> u8 {
    let error = BundleError::Signed(error);
    let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
    1
}

pub fn run_with_limits(
    arguments: Vec<String>,
    started: Instant,
    supplied: &ReplayConfig,
    io: &mut Io,
) -> u8 {
    let (flags, mut arguments) = match producer::split(arguments, started) {
        Ok(split) => split,
        Err(message) => {
            let _ = writeln!(
                io.stderr,
                "usage: fang-v3-signed-bundle {FLAGS_USAGE} ... ({message})"
            );
            return 64;
        }
    };
    let options = match flags.options() {
        Ok(options) => options,
        Err(message) => {
            let _ = writeln!(
                io.stderr,
                "usage: fang-v3-signed-bundle {FLAGS_USAGE} ... ({message})"
            );
            return 64;
        }
    };
    let render_only = arguments.first().is_some_and(|flag| flag == "--render");
    if render_only {
        arguments.remove(0);
    }
    if flags.mode == Mode::V3 && flags.trace.is_some() {
        let _ = writeln!(
            io.stderr,
            "usage: --trace is unavailable for the experimental two-pass cited route"
        );
        return 64;
    }
    let mut limits = if flags.mode == Mode::V2 {
        Limits::default()
    } else {
        supplied.replay_limits.clone()
    };
    let mut discovery_limits = supplied.discovery_limits.clone();
    if arguments
        .first()
        .is_some_and(|flag| flag == "--skolem-symbols")
    {
        match arguments.get(1).map(|value| value.parse()) {
            Some(Ok(count)) => {
                if flags.mode == Mode::V3
                    && count > supplied.replay_limits.skolem.max_skolem_symbols
                {
                    let _ = writeln!(
                        io.stderr,
                        "usage: --skolem-symbols exceeds the supplied replay record"
                    );
                    return 64;
                }
                limits.skolem.max_skolem_symbols = count;
                discovery_limits.skolem.max_skolem_symbols = count;
            }
            _ => return usage(io),
        }
        arguments.drain(..2);
    }
    // Premise discovery may use the whole time limit, the replay of the kept task what is left; without the
    // flag discovery stops a replay reserve before it (`discovery_deadline`).
    let whole_limit = arguments
        .first()
        .is_some_and(|flag| flag == "--discovery-whole-limit");
    if whole_limit {
        if flags.mode != Mode::V3 {
            let _ = writeln!(
                io.stderr,
                "usage: --discovery-whole-limit needs --search v3"
            );
            return 64;
        }
        arguments.remove(0);
    }
    let (mode, rest) = match arguments.as_slice() {
        [flag, rest @ ..] if flag == "--goals" => (Mode2::Goals, rest),
        [flag, classify, rest @ ..] if flag == "--first" && classify == "--epr-classify" => {
            (Mode2::First(true), rest)
        }
        [flag, rest @ ..] if flag == "--first" => (Mode2::First(false), rest),
        [flag, rest @ ..] if flag == "--inputs" => (Mode2::Task(Selection::Inputs), rest),
        [flag, value, rest @ ..] if flag == "--goal" => match value.parse() {
            Ok(index) => (Mode2::Task(Selection::Goal(index)), rest),
            Err(_) => return usage(io),
        },
        _ => return usage(io),
    };
    if matches!(mode, Mode2::First(_)) && (flags.mode != Mode::V3 || render_only) {
        return usage(io);
    }
    // The search time: the limit less a tenth of it, at most one second. A first call counts it from the end of its
    // envelope, every other call from the start of the process.
    let span = if flags.mode == Mode::V3 {
        match flags.time_limit {
            Some(seconds) => {
                let Ok(duration) =
                    Duration::try_from_secs_f64(fang_saturation::work::search_seconds(seconds))
                else {
                    return usage(io);
                };
                if started.checked_add(duration).is_none() {
                    return usage(io);
                }
                Some(duration)
            }
            None => None,
        }
    } else {
        None
    };
    let mut deadline = span.and_then(|duration| started.checked_add(duration));
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return signed_error(
            io,
            SignedError::Search(PreparedError::Search(SearchError::Resource("time limit"))),
        );
    }
    let files = match read_files(io, rest) {
        Ok(files) => files,
        Err(code) => return code,
    };
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return signed_error(
            io,
            SignedError::Search(PreparedError::Search(SearchError::Resource("time limit"))),
        );
    }
    let first_files = matches!(mode, Mode2::First(true)).then(|| files.clone());
    let bundle = sealed(files);
    let mut mode = mode;
    if let Mode2::First(classify) = mode {
        let flat = match first_call::listing(&bundle, &discovery_limits) {
            Ok(flat) => flat,
            Err(error) => {
                let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
                return 1;
            }
        };
        let (text, next) =
            first_call::envelope(&flat, first_files.as_deref().unwrap_or_default(), classify);
        if io.stdout.write_all(text.as_bytes()).is_err() || io.stdout.flush().is_err() {
            let _ = writeln!(io.stderr, "io: output failed");
            return 74;
        }
        match next {
            first_call::Next::Stop => {
                let _ = writeln!(io.stderr, "{}", first_call::EVERY_TASK_EPR);
                return 0;
            }
            first_call::Next::Search(selection) => {
                mode = Mode2::Task(selection);
                deadline = span.and_then(|duration| Instant::now().checked_add(duration));
            }
        }
    }
    let written = match mode {
        Mode2::First(_) => unreachable!("the first call continues as its task"),
        Mode2::Goals => match flatten(
            &bundle,
            if flags.mode == Mode::V2 {
                &limits
            } else {
                &discovery_limits
            },
        ) {
            Ok(flat) => {
                let mut text = format!("goals {}\n", flat.goals.len());
                for (index, (file, statement)) in flat.goals.iter().enumerate() {
                    text.push_str(&format!("goal {index} item {file} {statement}\n"));
                }
                if deadline.is_some_and(|end| Instant::now() >= end) {
                    return search_error(io, Refutation::Stopped("time limit"));
                }
                io.stdout.write_all(text.as_bytes())
            }
            Err(error) => {
                let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
                return 1;
            }
        },
        Mode2::Task(selection) if render_only => {
            let prepared = if flags.mode == Mode::V2 {
                prepare_bundle_task(&bundle, selection, &limits)
            } else {
                prepare_bundle_task_named(
                    &bundle,
                    selection,
                    &discovery_limits,
                    supplied.discovery_naming_threshold,
                )
            };
            match prepared {
                Ok((_, prepared)) => {
                    let text = render(&prepared);
                    if deadline.is_some_and(|end| Instant::now() >= end) {
                        return signed_error(
                            io,
                            SignedError::Search(PreparedError::Search(SearchError::Resource(
                                "time limit",
                            ))),
                        );
                    }
                    io.stdout.write_all(text.as_bytes())
                }
                Err(error) => {
                    let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
                    return 1;
                }
            }
        }
        Mode2::Task(selection) if flags.mode == Mode::V2 => {
            match produce_bundle_task(&bundle, selection, &limits) {
                Ok((_, produced)) => {
                    let prepared = Some(produced.prepared.clauses.len());
                    match produced.outcome {
                        Outcome::CandidateRefutation {
                            text, statistics, ..
                        } => {
                            flags.v2_stats("candidate", Some(&statistics), prepared);
                            let _ = writeln!(
                                io.stderr,
                                "candidate-certificate: unchecked signed bundle task"
                            );
                            io.stdout.write_all(text.as_bytes())
                        }
                        Outcome::Unknown(statistics) => {
                            flags.v2_stats("unknown", Some(&statistics), prepared);
                            let _ = writeln!(
                                io.stderr,
                                "unknown: processed={} attempted={}",
                                statistics.processed_clauses, statistics.attempted_inferences
                            );
                            return 2;
                        }
                    }
                }
                Err(error) => {
                    flags.v2_stats(error_kind(&error), None, None);
                    let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
                    return 1;
                }
            }
        }
        Mode2::Task(selection) => {
            let discovery_deadline = discovery_deadline(
                whole_limit,
                options.work_limit.is_some(),
                Instant::now(),
                deadline,
            );
            let config = cited_adapter::Config {
                discovery_limits: &discovery_limits,
                replay_limits: &limits,
                discovery_naming_threshold: supplied.discovery_naming_threshold,
                options: &options,
                discovery_deadline,
                deadline,
                memory_mib: flags.memory_mib,
                certificate_bytes: supplied
                    .certificate_bytes
                    .min(options.max_certificate_bytes),
            };
            let result = cited_adapter::produce_with_kind(&bundle, selection, &config);
            let mut stats = Json::new();
            stats
                .string("search", "v3")
                .string("route", "cited")
                .string(
                    "outcome",
                    match &result {
                        Ok((_, true)) => "split-candidate",
                        Ok(_) => "candidate",
                        Err(cited_adapter::Error::CertificateBytes) => "resource",
                        Err(error) => match cited_adapter::search_outcome(error) {
                            Some(Refutation::Unknown { .. }) => "unknown",
                            Some(Refutation::Saturated { .. }) => "unknown",
                            Some(Refutation::Stopped(_) | Refutation::CertificateBytes { .. }) => {
                                "resource"
                            }
                            _ => "error",
                        },
                    },
                )
                .number("total_ms", flags.elapsed_ms())
                .number(
                    "naming_threshold",
                    fang_saturation::final_limits::NAMING_THRESHOLD as u64,
                );
            if supplied.discovery_naming_threshold
                != fang_saturation::final_limits::NAMING_THRESHOLD
            {
                stats.number(
                    "discovery_naming_threshold",
                    supplied.discovery_naming_threshold as u64,
                );
            }
            if let Ok((text, _)) = &result {
                stats.number("certificate_bytes", text.len() as u64);
            }
            // The slices of every pass, so that an unsolved run states why each stopped.
            stats.raw(
                if options.parallel_workers > 1 {
                    "parallel_passes"
                } else {
                    "sequential_passes"
                },
                &fang_saturation::portfolio::take_reports(),
            );
            let stats = stats.finish();
            if options.parallel_workers > 1 {
                if !flags.write_parallel_stats_with(&stats, io.write) {
                    let _ = writeln!(io.stderr, "internal: parallel statistics write failed");
                    return 5;
                }
            } else {
                flags.write_stats_with(&stats, io.write);
            }
            match result {
                Ok((text, split)) => {
                    if deadline.is_some_and(|end| Instant::now() >= end) {
                        return search_error(io, Refutation::Stopped("time limit"));
                    }
                    if split {
                        // Exit status 6 keeps a version-9 certificate apart from version-8 candidates.
                        if io.stdout.write_all(text.as_bytes()).is_err() {
                            let _ = writeln!(io.stderr, "io: output failed");
                            return 74;
                        }
                        let _ = writeln!(
                            io.stderr,
                            "split-candidate: unchecked version-9 splitting certificate"
                        );
                        return 6;
                    }
                    let _ = writeln!(
                        io.stderr,
                        "candidate-certificate: unchecked signed bundle task"
                    );
                    io.stdout.write_all(text.as_bytes())
                }
                Err(error) => return cited_error(io, error),
            }
        }
    };
    if written.is_err() {
        let _ = writeln!(io.stderr, "io: output failed");
        return 74;
    }
    0
}

/// The replay reserve, in seconds, of a discovery without `--discovery-whole-limit` that has a work budget. In the
/// v12 benchmark runs the 1045 cited proofs needed after discovery a median of 6 ms, at most 144 ms in 90% and 1 s in
/// 98.5% of them, at most 2.5 s in 99% and 9.4 s once. The replay gets whatever discovery leaves, so a reserve only
/// matters for a discovery that ends within it of the deadline; 1 s covers the replays that rarely need more without
/// taking more from discovery than the producer's own time reserve does.
const REPLAY_RESERVE_SECONDS: f64 = 1.0;

/// The deadline of premise discovery, from `now`. With `--discovery-whole-limit` it is the whole deadline. Otherwise,
/// with a work budget, discovery keeps its whole plan and stops the replay reserve before the deadline, at most a tenth
/// of the time left so that a short pass keeps most of it; without one (the time-sliced search of the version-8
/// route), it stops at half of the time left, as in 875b49c.
fn discovery_deadline(
    whole_limit: bool,
    work_budget: bool,
    now: Instant,
    deadline: Option<Instant>,
) -> Option<Instant> {
    deadline.map(|end| {
        let left = end.saturating_duration_since(now);
        if whole_limit {
            end
        } else if work_budget {
            let reserve = left
                .mul_f64(0.1)
                .min(Duration::from_secs_f64(REPLAY_RESERVE_SECONDS));
            end.checked_sub(reserve).unwrap_or(end)
        } else {
            now + left / 2
        }
    })
}

fn bundle_error(io: &mut Io, error: BundleError) -> u8 {
    let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
    1
}

fn search_error(io: &mut Io, outcome: Refutation) -> u8 {
    match outcome {
        Refutation::Unknown {
            processed,
            attempted,
        } => {
            let _ = writeln!(
                io.stderr,
                "unknown: processed={processed} attempted={attempted}"
            );
            2
        }
        Refutation::Stopped(message) => signed_error(
            io,
            SignedError::Search(PreparedError::Search(SearchError::Resource(message))),
        ),
        Refutation::Invalid(kind) => {
            signed_error(io, SignedError::Search(PreparedError::Invalid(kind)))
        }
        Refutation::CertificateBytes { .. } => signed_error(
            io,
            SignedError::Serialization(SearchError::Resource("expanded certificate byte limit")),
        ),
        Refutation::Saturated { given, .. } => {
            // The cited route does not claim satisfiability; a saturated discovery is reported as unknown.
            let _ = writeln!(io.stderr, "unknown: processed={given} attempted=0");
            2
        }
        Refutation::Internal(message) => signed_error(io, SignedError::Internal(message)),
        Refutation::Candidate { .. } | Refutation::SplitCandidate { .. } => {
            signed_error(io, SignedError::Internal("candidate returned as an error"))
        }
    }
}

fn adapter_error(io: &mut Io, error: cited_adapter::AdapterError) -> u8 {
    match error {
        cited_adapter::AdapterError::Preparation(error) => bundle_error(io, error),
        cited_adapter::AdapterError::Mapping(error) => {
            let _ = writeln!(io.stderr, "error: internal cited premise mapping {error:?}");
            1
        }
        cited_adapter::AdapterError::CitationOrder => {
            signed_error(io, SignedError::Internal("cited premise order differs"))
        }
    }
}

fn cited_error(io: &mut Io, error: cited_adapter::Error) -> u8 {
    match error {
        cited_adapter::Error::Preparation(error) => bundle_error(io, error),
        cited_adapter::Error::Refutation(
            cited::Error::Discovery(outcome) | cited::Error::Replay(outcome),
        ) => search_error(io, outcome),
        cited_adapter::Error::Refutation(
            cited::Error::Mapping(error) | cited::Error::Preparation(error),
        ) => adapter_error(io, error),
        cited_adapter::Error::CertificateBytes => signed_error(
            io,
            SignedError::Serialization(SearchError::Resource("expanded certificate byte limit")),
        ),
        cited_adapter::Error::Deadline => search_error(io, Refutation::Stopped("time limit")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_discovery_keeps_all_but_the_replay_reserve() {
        let now = Instant::now();
        let end = now + Duration::from_secs(50);
        // With a work budget: the whole deadline less one second, or less a tenth of a short time left.
        assert_eq!(
            discovery_deadline(false, true, now, Some(end)),
            Some(end - Duration::from_secs(1))
        );
        let short = now + Duration::from_millis(900);
        assert_eq!(
            discovery_deadline(false, true, now, Some(short)),
            Some(short - Duration::from_millis(90))
        );
        // The whole-limit flag keeps the whole deadline; the time-sliced search keeps 875b49c's half.
        assert_eq!(discovery_deadline(true, true, now, Some(end)), Some(end));
        assert_eq!(discovery_deadline(true, false, now, Some(end)), Some(end));
        assert_eq!(
            discovery_deadline(false, false, now, Some(end)),
            Some(now + Duration::from_secs(25))
        );
        // A deadline already passed leaves discovery none, and no deadline stays none.
        let past = now - Duration::from_secs(1);
        assert_eq!(discovery_deadline(false, true, now, Some(past)), Some(past));
        assert_eq!(discovery_deadline(false, true, now, None), None);
    }
}
