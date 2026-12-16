// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The command line of `fang-model-find` (run by the binary and by the launcher's single-process --casc).
//!
//! Finite model search for one task. Prints a candidate model certificate; only the Lean model checker turns it into
//! a result.
//!
//! fang-model-find (--single | --bundle | --inputs | --goal N | --list) [--seconds S] [--memory-mib M]
//!     [--resume-memory-mib R] [--from-domain A] [--to-domain B] [--symmetry-terms K] [--symmetry-arity A] [--initial-conflicts C] [--self-check] [--no-split] [--no-sorts] [--no-ground-naming]
//!     [--engine sliced|incremental] [--sort-sizes] [--reset-heuristics] [--no-herbrand] [--report] [--estimate] [--trace]
//!     ROOT PATH FILE [ROOT PATH FILE]...
//!
//! `--list` prints `goals N`, the number of selected conjectures, and exits 0.
//!
//! `--resume-memory-mib R` names the memory a later run resuming at the stopped domain would get. When the sliced engine
//! stops on the instance size at a domain that R MiB cannot ground either, the reason reads
//! `(instance size, also beyond the resume memory)` instead of `(instance size)`.
//!
//! `--engine incremental` keeps one solver for all domain sizes; `--sort-sizes` lets monotone sorts keep smaller
//! sizes in it; `--reset-heuristics` resets its branching heuristic at each new common size. `--report` adds one `report:` line on standard error after the outcome; `--estimate` prints, for each
//! domain size from A to B, the installed engine's instance estimate, and exits 0. Neither is part of the
//! producer's contract.
//!
//! For a task whose clausal form is Horn, range-restricted and without equality, the least Herbrand model is tried first
//! (`herbrand.rs`), with a quarter of `--seconds` and only from domain size 1; the search runs when it writes nothing.
//! `--no-herbrand` skips it.
//!
//! When the default sliced engine stops because the next equal-size instance passes the literal budget, the time
//! left goes to the incremental engine with per-sort sizes. Its stop is reported unless that search finds a model whose
//! extension passes the check of the original formulas and whose certificate is written, all within `--seconds`:
//! the search, the extended tables, the check and the certificate each read the deadline.
//!
//! Exit 0 with the certificate on standard output and `candidate-model: unchecked domain N` on standard error;
//! exit 2 with `no-model: ...` when no model was found within the bounds; exit 3 for an input the frontend or the
//! task refuses; exit 5 for an internal fault; exit 64 for a usage error.

use crate::cli_io::Io;
use crate::problem::{self, Task};
use crate::{Details, Engine, FindError, Found, Settings, find_reporting, prepare, search};
use fang_tptp_coverage_candidate::Root;
use std::time::{Duration, Instant};

fn usage(io: &mut Io, message: &str) -> u8 {
    let _ = writeln!(io.stderr, "usage: {message}");
    64
}

fn report(io: &mut Io, engine: Engine, details: &Details) {
    let sizes: Vec<String> = details.sizes.iter().map(u32::to_string).collect();
    let _ = writeln!(
        io.stderr,
        "report: engine {} sorts {} monotone {} sizes {} extended {} check {} fallback {} per-sort-after-instance {} herbrand {}",
        if engine == Engine::Sliced {
            "sliced"
        } else {
            "incremental"
        },
        details.sorts,
        details.monotone,
        if sizes.is_empty() {
            "-".to_string()
        } else {
            sizes.join(",")
        },
        details.extended,
        if details.extension_check.is_empty() {
            "-"
        } else {
            details.extension_check
        },
        details.fallback,
        details.per_sort_after_instance,
        if details.herbrand.is_empty() {
            "-"
        } else {
            details.herbrand
        }
    );
}

/// Run the model finder on its arguments (without the program name); the exit code.
pub fn run(arguments: Vec<String>, io: &mut Io) -> u8 {
    let started = Instant::now();
    let mut task = None;
    let mut seconds = 10.0f64;
    let mut memory_mib = 1024usize;
    let mut resume_mib = None;
    let mut from = 1u32;
    let mut to = 64u32;
    let mut self_check = false;
    let mut split = true;
    let mut ground_naming = true;
    let mut sorts = true;
    let mut list = false;
    let mut symmetry_terms = 16usize;
    let mut symmetry_arity = 4usize;
    let mut initial_conflicts = 1000u64;
    let mut trace = false;
    let mut engine = Engine::Sliced;
    let mut sort_sizes = false;
    let mut reset_heuristics = false;
    let mut reporting = false;
    let mut estimating = false;
    let mut herbrand = true;
    let mut depth = fang_tptp_coverage_candidate::FORMULA_DEPTH_CEILING;
    let mut index = 0;
    while index < arguments.len() && arguments[index].starts_with("--") {
        let option = arguments[index].as_str();
        let value = arguments.get(index + 1);
        match option {
            "--single" => task = Some(Task::All),
            "--bundle" => {
                task = Some(Task::All);
                depth = fang_tptp_coverage_candidate::Limits::default().max_formula_depth;
            }
            "--inputs" => task = Some(Task::Inputs),
            "--self-check" => self_check = true,
            "--no-split" => split = false,
            "--no-ground-naming" => ground_naming = false,
            "--no-sorts" => sorts = false,
            "--list" => list = true,
            "--trace" => trace = true,
            "--sort-sizes" => sort_sizes = true,
            "--reset-heuristics" => reset_heuristics = true,
            "--report" => reporting = true,
            "--estimate" => estimating = true,
            "--no-herbrand" => herbrand = false,
            "--goal"
            | "--seconds"
            | "--memory-mib"
            | "--resume-memory-mib"
            | "--from-domain"
            | "--to-domain"
            | "--symmetry-terms"
            | "--symmetry-arity"
            | "--initial-conflicts"
            | "--engine" => {
                let Some(value) = value else {
                    return usage(io, "missing option value");
                };
                let ok = match option {
                    "--goal" => value
                        .parse()
                        .map(|goal| task = Some(Task::Goal(goal)))
                        .is_ok(),
                    "--seconds" => value.parse().map(|parsed| seconds = parsed).is_ok(),
                    "--memory-mib" => value.parse().map(|parsed| memory_mib = parsed).is_ok(),
                    "--resume-memory-mib" => value
                        .parse::<usize>()
                        .map(|parsed| resume_mib = Some(parsed))
                        .is_ok(),
                    "--from-domain" => value.parse().map(|parsed| from = parsed).is_ok(),
                    "--symmetry-terms" => {
                        value.parse().map(|parsed| symmetry_terms = parsed).is_ok()
                    }
                    "--symmetry-arity" => {
                        value.parse().map(|parsed| symmetry_arity = parsed).is_ok()
                    }
                    "--initial-conflicts" => value
                        .parse()
                        .map(|parsed| initial_conflicts = parsed)
                        .is_ok(),
                    "--engine" => match value.as_str() {
                        "sliced" => {
                            engine = Engine::Sliced;
                            true
                        }
                        "incremental" => {
                            engine = Engine::Incremental;
                            true
                        }
                        _ => false,
                    },
                    _ => value.parse().map(|parsed| to = parsed).is_ok(),
                };
                if !ok {
                    return usage(io, "invalid option value");
                }
                index += 1;
            }
            _ => return usage(io, "unknown option"),
        }
        index += 1;
    }
    if task.is_none() && !list {
        return usage(io, "one of --single, --bundle, --inputs, --goal N, --list");
    }
    if !(seconds.is_finite() && seconds > 0.0) || from == 0 || to < from {
        return usage(io, "invalid bounds");
    }
    if sort_sizes && engine != Engine::Incremental {
        return usage(io, "--sort-sizes needs --engine incremental");
    }
    let rest = &arguments[index..];
    if rest.is_empty() || !rest.len().is_multiple_of(3) {
        return usage(io, "bundle files come as ROOT PATH FILE triples");
    }
    let mut files = Vec::new();
    for triple in rest.chunks(3) {
        let root = match triple[0].as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return usage(io, "unknown root"),
        };
        match (io.read)(&triple[2], None) {
            Ok(bytes) => files.push((root, triple[1].clone(), bytes)),
            Err(error) => {
                let _ = writeln!(io.stderr, "io-error: {error}");
                return 74;
            }
        }
    }
    let problem = match problem::load_to_depth(files, depth) {
        Ok(problem) => problem,
        Err(error) => {
            let _ = writeln!(io.stderr, "refused: {error}");
            return 3;
        }
    };
    let Some(task) = task else {
        let goals = problem
            .statements
            .iter()
            .filter(|statement| statement.role == problem::Role::Goal)
            .count();
        let _ = writeln!(io.stdout, "goals {goals}");
        return 0;
    };
    let mut settings = Settings::new(started + Duration::from_secs_f64(seconds));
    settings.from = from;
    settings.to = to;
    settings.memory_bytes = memory_mib.saturating_mul(1 << 20);
    settings.resume_memory_bytes = resume_mib.map(|mib| mib.saturating_mul(1 << 20));
    settings.self_check = self_check;
    settings.split = split;
    settings.ground_naming = ground_naming;
    settings.sorts = sorts;
    settings.symmetry_terms = symmetry_terms;
    settings.symmetry_arity = symmetry_arity;
    settings.initial_conflicts = initial_conflicts;
    settings.trace = trace;
    settings.engine = engine;
    settings.sort_sizes = sort_sizes;
    settings.reset_heuristics = reset_heuristics;
    settings.herbrand = herbrand;
    if estimating {
        let prepared = match prepare(&problem, task, &settings) {
            Ok(prepared) => prepared,
            Err(error) => {
                let _ = writeln!(io.stderr, "refused: task {error:?}");
                return 3;
            }
        };
        let inferred = crate::sorts::infer(&prepared.signature, &prepared.flat, sorts);
        let _ = writeln!(
            io.stdout,
            "clauses {} sorts {} monotone {} literal-budget {} planned-budget {}",
            prepared.flat.len(),
            inferred.count,
            inferred.monotone.iter().filter(|&&flag| flag).count(),
            settings.memory_bytes / 24,
            settings.memory_bytes as u64 / 4 * 3
        );
        for size in from..=to {
            let (literals, planned) =
                search::instance_estimate(size, &prepared.signature, &prepared.flat);
            let _ = match literals {
                Some(literals) => writeln!(
                    io.stdout,
                    "size {size} literals {literals} planned {planned}"
                ),
                None => writeln!(io.stdout, "size {size} literals overflow planned {planned}"),
            };
        }
        return 0;
    }
    let (found, details) = find_reporting(&problem, task, &settings);
    let code = match found {
        Ok(Found::Certificate {
            size,
            text,
            self_checked,
            ..
        }) => {
            let stdout = &mut *io.stdout;
            if stdout
                .write_all(text.as_bytes())
                .and_then(|_| stdout.flush())
                .is_err()
            {
                return 74;
            }
            let _ = writeln!(io.stderr, "candidate-model: unchecked domain {size}");
            if self_check && !self_checked {
                let _ = writeln!(io.stderr, "self-check: skipped at its step limit");
            }
            0
        }
        Ok(Found::Exhausted { last }) => {
            let _ = writeln!(io.stderr, "no-model: no model up to domain {last}");
            2
        }
        Ok(Found::FunctionFreeExhausted { last }) => {
            let _ = writeln!(
                io.stderr,
                "no-model: function-free bound exhausted at domain {last}"
            );
            2
        }
        Ok(Found::Stopped { size, reason }) => {
            let _ = writeln!(io.stderr, "no-model: stopped at domain {size} ({reason})");
            2
        }
        Err(FindError::Task(error)) => {
            let _ = writeln!(io.stderr, "refused: task {error:?}");
            3
        }
        Err(FindError::SelfCheck(message)) => {
            let _ = writeln!(io.stderr, "internal: self-check failed: {message}");
            5
        }
    };
    if reporting {
        report(io, engine, &details);
    }
    code
}
