// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
// Diagnostic candidate transport. Exit 0 never means independently checked UNSAT.

//! `fang-v3-single` with naming: input on stdin, the same output and exit codes as its search
//! path. The preparation is the checker's expanded entry with naming at the record's threshold,
//! under the final limits record; then the saturation search runs on the prepared clauses.

use fang_equality_inference_core::Clause;
use fang_equality_search::{Error as SearchError, PreparedError};
use fang_models::cli_io::Io;
use fang_saturation::producer::{self, FLAGS_USAGE, Outcome as V3};
use fang_tptp_expanded_integration::Error as AdapterError;
use fang_tptp_expanded_integration::final_limits::{NAMING_THRESHOLD, final_limits};
use fang_tptp_expanded_integration::{Limits, prepare_named};
use fang_tptp_signed_roles::{Selection, prepare_task_named};
use std::io::Read;
use std::time::Instant;

struct Problem {
    clauses: Vec<Clause>,
    functions: Vec<usize>,
    predicates: Vec<usize>,
}

fn prepare(
    input: &[u8],
    limits: &Limits,
    flags: &producer::Flags,
) -> Result<Problem, AdapterError> {
    let prepared = match prepare_named(input, limits, NAMING_THRESHOLD) {
        Ok(prepared) => prepared,
        Err(AdapterError::Preprocessing(error))
            if error.exhausted_clausification_budget()
                && !fang_models::cli_io::stopped()
                && flags.time_limit.is_none_or(|seconds| {
                    flags.started.elapsed().as_secs_f64() < crate::work::search_seconds(seconds)
                }) =>
        {
            // The expanded parser has already accepted the whole file as axioms.
            // Recompute the complete task with the native per-block limits. Mixing
            // blocks from the two preparations could change fresh predicate IDs.
            let native = crate::final_limits::replay_limits();
            return match prepare_task_named(input, Selection::Inputs, &native, NAMING_THRESHOLD) {
                Ok(task) => Ok(Problem {
                    clauses: task.clauses,
                    functions: task.function_arities,
                    predicates: task.predicate_arities,
                }),
                Err(fang_tptp_signed_roles::Error::Internal(message)) => {
                    Err(AdapterError::Internal(message))
                }
                Err(_) => Err(AdapterError::Preprocessing(error)),
            };
        }
        Err(error) => return Err(error),
    };
    let charged = prepared
        .adapter_operations
        .saturating_add(prepared.functions.len() + prepared.predicates.len());
    if charged > limits.max_adapter_operations {
        return Err(AdapterError::Resource("equality adapter operation cap"));
    }
    Ok(Problem {
        clauses: prepared.clauses,
        functions: prepared
            .functions
            .iter()
            .map(|symbol| symbol.arity)
            .collect(),
        predicates: prepared
            .predicates
            .iter()
            .map(|symbol| symbol.arity)
            .collect(),
    })
}

/// Run the producer on its arguments (without the program name); the exit code.
pub fn run(arguments: Vec<String>, io: &mut Io) -> u8 {
    let started = Instant::now();
    let usage = format!("usage: fang-v3-single-named {FLAGS_USAGE} < input");
    let (flags, rest) = match producer::split(arguments, started) {
        Ok(split) => split,
        Err(message) => {
            let _ = writeln!(io.stderr, "{usage} ({message})");
            return 64;
        }
    };
    let options = match flags.options() {
        Ok(options) => options,
        Err(message) => {
            let _ = writeln!(io.stderr, "{usage} ({message})");
            return 64;
        }
    };
    if !rest.is_empty() {
        let _ = writeln!(io.stderr, "{usage}");
        return 64;
    }
    let limits = final_limits();
    let maximum = u64::try_from(limits.input.input.max_input_bytes)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut input = Vec::new();
    if (&mut *io.stdin)
        .take(maximum)
        .read_to_end(&mut input)
        .is_err()
    {
        let _ = writeln!(io.stderr, "io: input read failed");
        return 74;
    }
    let prepared = match prepare(&input, &limits, &flags) {
        Ok(prepared) => prepared,
        Err(error) => {
            let _ = writeln!(io.stderr, "adapter: {error:?}");
            return 3;
        }
    };
    match producer::run(
        &flags,
        &options,
        &prepared.clauses,
        &prepared.functions,
        &prepared.predicates,
        None,
        None,
    ) {
        V3::Candidate(text) => {
            if io.stdout.write_all(text.as_bytes()).is_err() {
                let _ = writeln!(io.stderr, "io: candidate output failed");
                return 74;
            }
            let _ = writeln!(io.stderr, "candidate-certificate: unchecked original input");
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retry_the_whole_axiom_task_only_while_the_search_is_live() {
        let body = vec!["p"; 96].join("&");
        let text = format!("fof(a,axiom,({body})).cnf(b,axiom,~p).");
        let input = text.as_bytes();
        let mut limits = final_limits();
        limits.preprocessing.core.max_stored_nodes = 1024;
        let original = prepare_named(input, &limits, NAMING_THRESHOLD).unwrap_err();
        assert!(
            matches!(
                original,
                AdapterError::Preprocessing(ref e) if e.exhausted_clausification_budget()
            ),
            "{original:?}"
        );
        let (mut flags, _) = producer::split(Vec::new(), Instant::now()).unwrap();
        let problem = prepare(input, &limits, &flags).unwrap();
        let full = prepare_named(input, &final_limits(), NAMING_THRESHOLD).unwrap();
        assert_eq!(problem.clauses, full.clauses);
        assert_eq!(problem.predicates, [0]);
        assert!(problem.functions.is_empty());
        flags.time_limit = Some(0.);
        assert!(matches!(
            prepare(input, &limits, &flags),
            Err(AdapterError::Preprocessing(e)) if e.exhausted_clausification_budget()
        ));
    }

    #[test]
    fn respect_input_and_adapter_refusals() {
        let (flags, _) = producer::split(Vec::new(), Instant::now()).unwrap();
        let mut limits = final_limits();
        assert!(matches!(
            prepare(b"fof(a,conjecture,p).", &limits, &flags),
            Err(AdapterError::Input(_))
        ));
        limits.max_adapter_operations = 0;
        assert!(matches!(
            prepare(b"fof(a,axiom,p).", &limits, &flags),
            Err(AdapterError::Resource(_))
        ));
    }
}
