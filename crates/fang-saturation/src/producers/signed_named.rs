// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
// Diagnostic candidate transport. Exit 0 never means an independently checked result.

//! Single-file signed producer with naming:
//! `fang-v3-signed-named --search v3 [FLAGS] [--render] (--goal N | --inputs) < input`, or the first producer call of
//! a signed run, `--first [--epr-classify] ROOT PATH FILE` (see `fang_saturation::first_call`).
//! The task is prepared as the single-file signed checker with naming replays it, under the final limits record
//! and at its naming threshold, then the third version's portfolio searches the prepared clauses; the schedule
//! comes from `--set portfolio=...`. The certificate is bounded by the record's certificate limit. Exit 0 writes an
//! unchecked candidate certificate, 2 means the search gave up, 1 is a typed error, 64 a usage error and 74 an
//! input or output error; none of these is a checked result.

use crate::final_limits;

use fang_equality_search::{Error as SearchError, PreparedError};
use fang_models::cli_io::Io;
use fang_saturation::first_call;
use fang_saturation::producer::{self, FLAGS_USAGE, Mode, Refutation};
use fang_saturation::stats::Json;
use fang_tptp_coverage_candidate::Root;
use fang_tptp_signed_bundle::{error_kind as bundle_error_kind, sealed};
use fang_tptp_signed_roles::{
    Error as SignedError, Selection, error_kind, prepare_task_named, render,
};
use std::io::Read;
use std::time::{Duration, Instant};

fn usage(io: &mut Io, detail: &str) -> u8 {
    let _ = writeln!(
        io.stderr,
        "usage: fang-v3-signed-named --search v3 {FLAGS_USAGE} ([--render] (--goal N | --inputs) < input | \
         --first [--epr-classify] ROOT PATH FILE){detail}"
    );
    64
}

fn signed_error(io: &mut Io, error: SignedError) -> u8 {
    let _ = writeln!(io.stderr, "error: {} {error:?}", error_kind(&error));
    1
}

/// Run the producer on its arguments (without the program name); the exit code.
pub fn run(arguments: Vec<String>, io: &mut Io) -> u8 {
    let started = Instant::now();
    let (flags, mut arguments) = match producer::split(arguments, started) {
        Ok(split) => split,
        Err(message) => return usage(io, &format!(" ({message})")),
    };
    if flags.mode != Mode::V3 {
        return usage(io, " (--search v3 is required)");
    }
    if flags.trace.is_some() {
        return usage(io, " (--trace is unavailable on this route)");
    }
    let mut options = match flags.options() {
        Ok(options) => options,
        Err(message) => return usage(io, &format!(" ({message})")),
    };
    let render_only = arguments.first().is_some_and(|flag| flag == "--render");
    if render_only {
        arguments.remove(0);
    }
    // A first call (`--first [--epr-classify] ROOT PATH FILE`, see `fang_saturation::first_call`) reads its one file
    // from FILE instead of stdin and names its task after the listing.
    let (mut selection, first) = match arguments.as_slice() {
        [flag] if flag == "--inputs" => (Selection::Inputs, None),
        [flag, value] if flag == "--goal" => match value.parse() {
            Ok(index) => (Selection::Goal(index), None),
            Err(_) => return usage(io, ""),
        },
        [flag, classify, root, path, file]
            if flag == "--first" && classify == "--epr-classify" && !render_only =>
        {
            (Selection::Inputs, Some((true, root, path, file)))
        }
        [flag, root, path, file] if flag == "--first" && !render_only => {
            (Selection::Inputs, Some((false, root, path, file)))
        }
        _ => return usage(io, ""),
    };
    let limits = final_limits::replay_limits();
    options = options.with_certificate_bytes(final_limits::CERTIFICATE_BYTES);
    // The same reserve as the third version's single-file producer: a tenth of the limit, at most one second.
    let span = flags
        .time_limit
        .map(|seconds| Duration::from_secs_f64(fang_saturation::work::search_seconds(seconds)));
    let mut deadline = span.map(|span| started + span);
    let maximum = u64::try_from(limits.input.input.max_input_bytes)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut input = Vec::new();
    let read = match first {
        Some((_, _, _, file)) => (io.read)(file, Some(maximum)).map(|bytes| {
            let length = bytes.len();
            input = bytes;
            length
        }),
        None => (&mut *io.stdin).take(maximum).read_to_end(&mut input),
    };
    if read.is_err() {
        let _ = writeln!(io.stderr, "io: input read failed");
        return 74;
    }
    if let Some((classify, root, path, _)) = first {
        // The cited producer's bundle file limit, so that a first call refuses the same inputs as the listing did.
        if input.len() > 1 << 20 {
            let _ = writeln!(io.stderr, "error: resource bundle file");
            return 1;
        }
        let root = match root.as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return usage(io, ""),
        };
        let files = vec![(root, path.clone(), input.clone())];
        let flat = match first_call::listing(&sealed(files.clone()), &limits) {
            Ok(flat) => flat,
            Err(error) => {
                let _ = writeln!(io.stderr, "error: {} {error:?}", bundle_error_kind(&error));
                return 1;
            }
        };
        let (text, next) = first_call::envelope(&flat, &files, classify);
        if io.stdout.write_all(text.as_bytes()).is_err() || io.stdout.flush().is_err() {
            let _ = writeln!(io.stderr, "io: output failed");
            return 74;
        }
        match next {
            first_call::Next::Stop => {
                let _ = writeln!(io.stderr, "{}", first_call::EVERY_TASK_EPR);
                return 0;
            }
            first_call::Next::Search(task) => {
                selection = task;
                deadline = span.map(|span| Instant::now() + span);
            }
        }
    }
    let prepared =
        match prepare_task_named(&input, selection, &limits, final_limits::NAMING_THRESHOLD) {
            Ok(prepared) => prepared,
            Err(error) => return signed_error(io, error),
        };
    if render_only {
        if io.stdout.write_all(render(&prepared).as_bytes()).is_err() {
            let _ = writeln!(io.stderr, "io: output failed");
            return 74;
        }
        return 0;
    }
    let result =
        producer::refute_prepared_portfolio(&prepared, &options, deadline, flags.memory_mib);
    let mut stats = Json::new();
    stats
        .string("search", "v3")
        .string("route", "signed-named")
        .string(
            "outcome",
            match &result {
                Refutation::Candidate { .. } => "candidate",
                Refutation::SplitCandidate { .. } => "split-candidate",
                Refutation::Unknown { .. } => "unknown",
                Refutation::Saturated { .. } => "saturated-complete",
                Refutation::Stopped(_) | Refutation::CertificateBytes { .. } => "resource",
                _ => "error",
            },
        )
        .number("prepared_clauses", prepared.clauses.len() as u64)
        .number("total_ms", flags.elapsed_ms())
        .number("naming_threshold", final_limits::NAMING_THRESHOLD as u64);
    if let Refutation::Candidate { text, .. } | Refutation::SplitCandidate { text, .. } = &result {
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
        Refutation::Candidate { text, .. } => {
            if io.stdout.write_all(text.as_bytes()).is_err() {
                let _ = writeln!(io.stderr, "io: candidate output failed");
                return 74;
            }
            let _ = writeln!(io.stderr, "candidate-certificate: unchecked signed task");
            0
        }
        Refutation::SplitCandidate { text, .. } => producer::split_candidate_to(io, &text),
        Refutation::Saturated { given, active } => producer::saturation_exit_to(io, given, active),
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
        Refutation::Internal(message) => signed_error(io, SignedError::Internal(message)),
    }
}
