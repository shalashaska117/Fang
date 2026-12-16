// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
// Diagnostic candidate transport. Exit 0 never means independently checked UNSAT.

//! Drop-in for `fang-bundle-candidate` (crates/tptp-bundle-v8): fang-v3-bundle [FLAGS] TOP [--tptp-root DIR]
//! [--flat PATH], with the same output and exit codes. With `--search v2` (the default) it runs the reviewed
//! producer unchanged; with `--search v3` it runs the reviewed capture, rendering and preparation, then the
//! saturation search.

use fang_equality_search::{Error as SearchError, PreparedError};
use fang_models::cli_io::Io;
use fang_saturation::producer::{self, FLAGS_USAGE, Mode, Outcome as V3};
use fang_tptp_bundle_v8::{Error, flat_limits, produce_bundle, render};
use fang_tptp_coverage_candidate::{Expanded, Root, capture};
use fang_tptp_expanded_integration::Error as AdapterError;
use fang_tptp_expanded_v8::{Outcome, native_limits};
use std::path::PathBuf;
use std::time::Instant;

fn json(text: &str) -> String {
    let mut output = String::from("\"");
    for character in text.chars() {
        match character {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                output.push_str(&format!("\\u{:04x}", c as u32))
            }
            c => output.push(c),
        }
    }
    output.push('"');
    output
}

/// The JSON line the reviewed producer prints first on standard error.
fn bundle_line(expanded: &Expanded) -> String {
    let digest: String = expanded
        .bundle
        .digest()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    let files: Vec<String> = expanded
        .bundle
        .files
        .iter()
        .map(|file| {
            format!(
                "[{},{}]",
                json(match file.key.root {
                    Root::Base => "base",
                    Root::Tptp => "tptp",
                }),
                json(&file.key.path.join("/"))
            )
        })
        .collect();
    format!(
        "{{\"bundle_sha256\":\"{digest}\",\"files\":[{}],\"declarations\":{},\"objects\":{}}}",
        files.join(","),
        expanded.parsed.declarations.len(),
        expanded.distinct_objects.len()
    )
}

fn usage(io: &mut Io, message: &str) -> u8 {
    let _ = writeln!(
        io.stderr,
        "usage: fang-v3-bundle {FLAGS_USAGE} TOP [--tptp-root DIR] [--flat PATH] ({message})"
    );
    64
}

/// Run the producer on its arguments (without the program name); the exit code.
pub fn run(arguments: Vec<String>, io: &mut Io) -> u8 {
    let started = Instant::now();
    let (flags, arguments) = match producer::split(arguments, started) {
        Ok(split) => split,
        Err(message) => return usage(io, &message),
    };
    let options = match flags.options() {
        Ok(options) => options,
        Err(message) => return usage(io, &message),
    };
    let mut top = None;
    let mut tptp = None;
    let mut flat_path = None;
    let mut index = 0;
    while index < arguments.len() {
        match arguments[index].as_str() {
            "--tptp-root" if index + 1 < arguments.len() => {
                tptp = Some(PathBuf::from(&arguments[index + 1]));
                index += 2;
            }
            "--flat" if index + 1 < arguments.len() => {
                flat_path = Some(PathBuf::from(&arguments[index + 1]));
                index += 2;
            }
            value if top.is_none() && !value.starts_with("--") => {
                top = Some(PathBuf::from(value));
                index += 1;
            }
            _ => {
                let _ = writeln!(
                    io.stderr,
                    "usage: fang-bundle-candidate TOP [--tptp-root DIR] [--flat PATH]"
                );
                return 64;
            }
        }
    }
    let Some(top) = top else {
        let _ = writeln!(
            io.stderr,
            "usage: fang-bundle-candidate TOP [--tptp-root DIR] [--flat PATH]"
        );
        return 64;
    };
    let limits = native_limits();
    if flags.mode == Mode::V2 {
        return match produce_bundle(&top, tptp.as_deref(), &limits) {
            Ok(run) => {
                let _ = writeln!(io.stderr, "{}", bundle_line(&run.expanded));
                if let Some(path) = flat_path
                    && std::fs::write(path, run.flat.as_bytes()).is_err()
                {
                    let _ = writeln!(io.stderr, "io: flat output failed");
                    return 74;
                }
                let prepared = Some(run.produced.prepared.clauses.len());
                match run.produced.outcome {
                    Outcome::CandidateRefutation {
                        text, statistics, ..
                    } => {
                        flags.v2_stats("candidate", Some(&statistics), prepared);
                        if io.stdout.write_all(text.as_bytes()).is_err() {
                            let _ = writeln!(io.stderr, "io: candidate output failed");
                            return 74;
                        }
                        let _ =
                            writeln!(io.stderr, "candidate-certificate: unchecked bundle input");
                        0
                    }
                    Outcome::Unknown(statistics) => {
                        flags.v2_stats("unknown", Some(&statistics), prepared);
                        let _ = writeln!(
                            io.stderr,
                            "unknown: processed={} attempted={}",
                            statistics.processed_clauses, statistics.attempted_inferences
                        );
                        2
                    }
                }
            }
            Err(Error::Capture(error)) => {
                flags.v2_stats("capture-error", None, None);
                let _ = writeln!(
                    io.stderr,
                    "capture: {:?} {:?} file={:?} offset={:?}",
                    error.kind, error.reason, error.file, error.offset
                );
                3
            }
            Err(Error::Render(message)) => {
                flags.v2_stats("render-error", None, None);
                let _ = writeln!(io.stderr, "render: {message}");
                5
            }
            Err(Error::Producer(fang_tptp_expanded_v8::Error::Adapter(error))) => {
                flags.v2_stats("adapter-error", None, None);
                let _ = writeln!(io.stderr, "adapter: {error:?}");
                3
            }
            Err(Error::Producer(fang_tptp_expanded_v8::Error::Serialization(error))) => {
                flags.v2_stats("serialization-error", None, None);
                let _ = writeln!(io.stderr, "serialization: {error:?}");
                4
            }
            Err(Error::Producer(fang_tptp_expanded_v8::Error::WrongTraceVersion)) => {
                flags.v2_stats("internal-error", None, None);
                let _ = writeln!(io.stderr, "internal: ordered serializer envelope mismatch");
                5
            }
        };
    }
    let coverage_limits = fang_tptp_coverage_candidate::Limits::default();
    let expanded = match capture(&top, tptp.as_deref(), &coverage_limits) {
        Ok(expanded) => expanded,
        Err(error) => {
            let _ = writeln!(
                io.stderr,
                "capture: {:?} {:?} file={:?} offset={:?}",
                error.kind, error.reason, error.file, error.offset
            );
            return 3;
        }
    };
    let flat = match render(&expanded) {
        Ok(flat) => flat,
        Err(Error::Render(message)) => {
            let _ = writeln!(io.stderr, "render: {message}");
            return 5;
        }
        Err(_) => {
            let _ = writeln!(io.stderr, "render: unexpected rendering error");
            return 5;
        }
    };
    let widened = flat_limits(&limits, &expanded, &flat);
    let prepared = match fang_tptp_expanded_integration::prepare(flat.as_bytes(), &widened) {
        Ok(prepared) => prepared,
        Err(error) => {
            let _ = writeln!(io.stderr, "adapter: {error:?}");
            return 3;
        }
    };
    let charged = prepared
        .adapter_operations
        .saturating_add(prepared.functions.len() + prepared.predicates.len());
    if charged > widened.max_adapter_operations {
        let _ = writeln!(
            io.stderr,
            "adapter: {:?}",
            AdapterError::Resource("equality adapter operation cap")
        );
        return 3;
    }
    let functions: Vec<usize> = prepared
        .functions
        .iter()
        .map(|symbol| symbol.arity)
        .collect();
    let predicates: Vec<usize> = prepared
        .predicates
        .iter()
        .map(|symbol| symbol.arity)
        .collect();
    let outcome = producer::run(
        &flags,
        &options,
        &prepared.clauses,
        &functions,
        &predicates,
        None,
        None,
    );
    if matches!(
        outcome,
        V3::Candidate(_) | V3::SplitCandidate(_) | V3::Unknown { .. } | V3::Saturated { .. }
    ) {
        let _ = writeln!(io.stderr, "{}", bundle_line(&expanded));
        if let Some(path) = flat_path
            && std::fs::write(path, flat.as_bytes()).is_err()
        {
            let _ = writeln!(io.stderr, "io: flat output failed");
            return 74;
        }
    }
    match outcome {
        V3::Candidate(text) => {
            if io.stdout.write_all(text.as_bytes()).is_err() {
                let _ = writeln!(io.stderr, "io: candidate output failed");
                return 74;
            }
            let _ = writeln!(io.stderr, "candidate-certificate: unchecked bundle input");
            0
        }
        V3::Unknown {
            processed,
            attempted,
        } => {
            let _ = writeln!(
                io.stderr,
                "unknown: processed={processed} attempted={attempted}"
            );
            2
        }
        V3::Stopped(message) => {
            let error = AdapterError::Search(PreparedError::Search(SearchError::Resource(message)));
            let _ = writeln!(io.stderr, "adapter: {error:?}");
            3
        }
        V3::Invalid(kind) => {
            let _ = writeln!(
                io.stderr,
                "adapter: {:?}",
                AdapterError::Search(PreparedError::Invalid(kind))
            );
            3
        }
        V3::CertificateBytes => {
            let _ = writeln!(
                io.stderr,
                "serialization: {:?}",
                SearchError::Resource("expanded certificate byte limit")
            );
            4
        }
        V3::Internal(message) => {
            let _ = writeln!(io.stderr, "internal: {message}");
            5
        }
        V3::SplitCandidate(text) => producer::split_candidate_to(io, &text),
        V3::Saturated { given, active } => producer::saturation_exit_to(io, given, active),
    }
}
