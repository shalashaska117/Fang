// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
#![forbid(unsafe_code)]

//! Finite model search for Fang. The input is read with the checkers' frontend, clausified and flattened for the
//! search only, grounded for one domain size at a time and solved with a CDCL solver. A found model is written as the
//! certificate the Lean model checker reads; it is a candidate until that checker accepts it.

pub mod certificate;
pub mod clausify;
pub mod cli_io;
pub mod evaluate;
pub mod find_cli;
pub mod flatten;
pub mod herbrand;
pub mod incremental;
pub mod naming;
pub mod problem;
mod projection;
pub mod sat;
pub mod search;
pub mod sorts;

use problem::{Formula, Problem, Task, TaskError, Term};
use std::time::Instant;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Engine {
    /// One solver per domain size, sizes interleaved by conflict budgets (the installed finder).
    Sliced,
    /// One solver for all sizes; see `incremental`.
    Incremental,
}

/// What a search did, for measurements; not part of the producer's contract.
#[derive(Clone, Debug, Default)]
pub struct Details {
    pub sorts: usize,
    pub monotone: usize,
    /// Size of each sort at the answer (incremental engine).
    pub sizes: Vec<u32>,
    /// The model extended a smaller sort by copying an element.
    pub extended: bool,
    /// `passed`, `skipped` (step limit) or `failed` for an extended model; empty otherwise.
    pub extension_check: &'static str,
    /// The per-sort answer failed its check and the search ran again with equal sizes.
    pub fallback: bool,
    /// The sliced engine stopped on the instance size and the per-sort search ran for the time left.
    pub per_sort_after_instance: bool,
    /// `built` when the least Herbrand model was written, else why it was not; empty when it was not tried.
    pub herbrand: &'static str,
}

pub struct Settings {
    pub from: u32,
    pub to: u32,
    pub deadline: Instant,
    /// Bytes the ground problem and the learned clauses may take.
    pub memory_bytes: usize,
    /// Distribution in the clausal form may create at most this many clauses before a disjunct is named.
    pub distribution_bound: usize,
    /// Evaluate the original formulas on a found model before writing it.
    pub self_check: bool,
    /// Split flat clauses to lower their number of variables.
    pub split: bool,
    /// Ground terms over the constants named by new constants for the symmetry breaking.
    pub symmetry_terms: usize,
    /// Largest arity of the function symbols applied to constants in those terms.
    pub symmetry_arity: usize,
    /// Conflicts a domain size gets before the next size is tried; it doubles on every pass.
    pub initial_conflicts: u64,
    /// Print the search's attempts on standard error.
    pub trace: bool,
    /// Break the symmetry in each inferred sort separately.
    pub sorts: bool,
    pub engine: Engine,
    /// With the incremental engine, let monotone sorts keep smaller sizes; the model extends them by copying an
    /// element and is checked against the original formulas before it is written.
    pub sort_sizes: bool,
    /// With the incremental engine, reset the branching heuristic at each new common size.
    pub reset_heuristics: bool,
    /// When the sliced engine stops because the next equal-size instance passes the literal budget, spend the time
    /// left on the incremental engine with per-sort sizes, whose smaller sorts can keep the instance within it. The
    /// sliced engine's stop is reported unless that search finds a model whose extension passes its check and whose
    /// certificate is written before the deadline.
    pub per_sort_after_instance: bool,
    /// From the first domain size, try the least Herbrand model (`herbrand`) first, with a quarter of the time left;
    /// the search runs when it writes nothing.
    pub herbrand: bool,
    /// Name ground terms by constants and ground literals by nullary predicates before flattening (`naming`).
    pub ground_naming: bool,
    /// The memory in bytes a later run resuming at the stopped domain would get. When the sliced engine stops on the
    /// instance size at a domain that memory cannot ground either, the stop reason says so (`BEYOND_RESUME`).
    pub resume_memory_bytes: Option<usize>,
}

/// The stop reason of an instance-size stop at a domain that the resume memory cannot ground either.
pub const BEYOND_RESUME: &str = "instance size, also beyond the resume memory";

impl Settings {
    pub fn new(deadline: Instant) -> Self {
        Settings {
            from: 1,
            to: 64,
            deadline,
            memory_bytes: 1 << 30,
            distribution_bound: 32,
            self_check: false,
            split: true,
            symmetry_terms: 16,
            symmetry_arity: 4,
            initial_conflicts: 1000,
            trace: false,
            sorts: true,
            engine: Engine::Sliced,
            sort_sizes: false,
            reset_heuristics: false,
            per_sort_after_instance: true,
            herbrand: false,
            ground_naming: true,
            resume_memory_bytes: None,
        }
    }
}

#[derive(Debug)]
pub enum Found {
    /// The certificate text, its domain size and, for a goal task, the goal's bundle item.
    Certificate {
        size: u32,
        text: String,
        item: Option<(usize, usize)>,
        /// The self-check evaluated every original formula on the model (false when it was not asked for or passed
        /// its step limit).
        self_checked: bool,
    },
    /// No model: every size up to `last` was refuted, or the search stopped at `size`.
    Exhausted {
        last: u32,
    },
    /// All domains from one through the function-free small-model bound were
    /// exhausted. This is an unverified search outcome, not a refutation.
    FunctionFreeExhausted {
        last: u32,
    },
    Stopped {
        size: u32,
        reason: &'static str,
    },
}

#[derive(Debug)]
pub enum FindError {
    Task(TaskError),
    /// The model failed the evaluation of the original formulas; a producer fault.
    SelfCheck(String),
}

/// A universal, function-free clause set has a model on the interpretations of
/// its constants (or any one element when there are no constants). Restricting
/// predicates to that subdomain preserves every universal clause, including
/// equality. Count Skolem constants too, and refuse the bound as soon as any
/// active function has arguments. This bounds candidate search, not acceptance.
fn function_free_bound(signature: &search::Signature) -> Option<u32> {
    let mut constants = 0u32;
    for (&arity, &active) in signature.functions.iter().zip(&signature.active_functions) {
        if !active {
            continue;
        }
        if arity != 0 {
            return None;
        }
        constants = constants.checked_add(1)?;
    }
    Some(constants.max(1))
}

/// Search a model for the task.
pub fn find(problem: &Problem, task: Task, settings: &Settings) -> Result<Found, FindError> {
    find_reporting(problem, task, settings).0
}

/// The flat clauses of the task and their signature, as both engines search them.
pub struct Prepared {
    pub signature: search::Signature,
    pub flat: Vec<flatten::FlatClause>,
    pub formulas: Vec<Formula>,
    pub item: Option<(usize, usize)>,
    pub used_functions: std::collections::BTreeSet<u32>,
    pub used_predicates: std::collections::BTreeSet<u32>,
}

/// As `find`, with what the search did.
pub fn find_reporting(
    problem: &Problem,
    task: Task,
    settings: &Settings,
) -> (Result<Found, FindError>, Details) {
    let mut details = Details::default();
    let prepared = match prepare(problem, task, settings) {
        Ok(prepared) => prepared,
        Err(error) => return (Err(error), details),
    };
    if settings.herbrand && settings.from <= 1 {
        let now = Instant::now();
        let deadline = now + settings.deadline.saturating_duration_since(now) / 4;
        match herbrand::build(
            problem,
            &prepared.formulas,
            &prepared.used_functions,
            &prepared.used_predicates,
            settings.distribution_bound,
            deadline,
        ) {
            Ok(built) => {
                details.herbrand = "built";
                if settings.trace {
                    eprintln!(
                        "trace: least Herbrand model, {} elements, {} facts, {} rounds, estimate {}",
                        built.size, built.facts, built.rounds, built.estimate
                    );
                }
                let found = Found::Certificate {
                    size: built.size,
                    text: built.text,
                    item: prepared.item,
                    self_checked: false,
                };
                return (Ok(found), details);
            }
            Err(reason) => details.herbrand = reason,
        }
    }
    let signature = &prepared.signature;
    let flat = &prepared.flat;
    let bound = function_free_bound(signature);
    let to = bound.map_or(settings.to, |bound| {
        // An explicit lower bound can request a larger domain. Try that size,
        // while still avoiding a scan through all larger sizes on exhaustion.
        settings.to.min(bound.max(settings.from))
    });
    if settings.trace && to < settings.to {
        eprintln!("trace: function-free clauses cap candidate search at domain {to}");
    }
    let incremental_options = |sort_sizes: bool| incremental::Options {
        from: settings.from,
        to,
        deadline: settings.deadline,
        initial_conflicts: settings.initial_conflicts,
        literal_budget: settings.memory_bytes / 24,
        memory_bytes: settings.memory_bytes as u64 / 4 * 3,
        trace: settings.trace,
        sorts: settings.sorts,
        sort_sizes,
        reset_heuristics: settings.reset_heuristics,
    };
    // On the per-sort path after an instance-size stop, the sliced engine's stop, reported unless a certificate of a
    // checked extension is written within the time limit.
    let mut sliced_stop = None;
    let mut outcome = match settings.engine {
        Engine::Sliced => {
            // Every size below the pairwise distinct constants has no model, so equal sizes start there.
            let distinct = search::distinct_constants(signature, flat);
            if settings.trace && distinct > settings.from {
                eprintln!("trace: {distinct} pairwise distinct constants; equal sizes start there");
            }
            let options = search::Options {
                initial_conflicts: settings.initial_conflicts,
                trace: settings.trace,
                from: settings.from.max(distinct),
                to,
                deadline: settings.deadline,
                literal_budget: settings.memory_bytes / 24,
                memory_bytes: settings.memory_bytes as u64 / 4 * 3,
            };
            match search::search(signature, flat, &options) {
                stopped @ search::Search::Stopped {
                    reason: "instance size",
                    size,
                } if settings.per_sort_after_instance && Instant::now() < settings.deadline => {
                    if settings.trace {
                        eprintln!(
                            "trace: equal sizes pass the literal budget; per-sort sizes for the time left"
                        );
                    }
                    details.per_sort_after_instance = true;
                    let compact = projection::costly(&prepared, size);
                    let answer = incremental::search_for_finder(
                        signature,
                        flat,
                        &incremental_options(true),
                        compact,
                    );
                    details.sorts = answer.sorts;
                    details.monotone = answer.monotone;
                    if let search::Search::Model(ref model) = answer.search {
                        details.sizes = answer.sizes;
                        details.extended = answer.extended;
                        if compact {
                            if let Some(text) =
                                projection::checked(problem, &prepared, model, settings.deadline)
                            {
                                details.extension_check = "passed";
                                return (
                                    Ok(Found::Certificate {
                                        size: model.size,
                                        text,
                                        item: prepared.item,
                                        self_checked: true,
                                    }),
                                    details,
                                );
                            }
                            details.extension_check = "skipped";
                            details.extended = false;
                            stopped
                        } else {
                            sliced_stop = Some((size, "instance size"));
                            answer.search
                        }
                    } else {
                        stopped
                    }
                }
                outcome => outcome,
            }
        }
        Engine::Incremental => {
            let answer =
                incremental::search(signature, flat, &incremental_options(settings.sort_sizes));
            details.sorts = answer.sorts;
            details.monotone = answer.monotone;
            details.sizes = answer.sizes;
            details.extended = answer.extended;
            answer.search
        }
    };
    if let search::Search::Stopped {
        size,
        reason: "instance size",
    } = &outcome
        && settings.engine == Engine::Sliced
        && settings.per_sort_after_instance
        && details.extension_check.is_empty()
        && *size <= to
        && !cli_io::past(settings.deadline)
        && let Some(text) = projection::try_model(problem, task, &prepared, *size, settings)
    {
        return (
            Ok(Found::Certificate {
                size: *size,
                text,
                item: prepared.item,
                self_checked: true,
            }),
            details,
        );
    }
    if details.extended
        && let search::Search::Model(model) = &outcome
    {
        // The extension by copying is checked on the original formulas within the time limit, by the evaluation
        // that lets each variable skip the copies of element 0 (`evaluate::check_extension`). A check cut short is
        // skipped, and the Lean checker decides; a failure falls back to equal sizes. On the per-sort path after an
        // instance-size stop only a passed check is written: equal sizes cannot be grounded there, and a rejected
        // candidate would end the whole command.
        details.extension_check = match evaluate::check_extension(
            model,
            &prepared.formulas,
            &problem.objects,
            Some(settings.deadline),
        ) {
            Ok(true) => "passed",
            Ok(false) => "skipped",
            Err(_) => "failed",
        };
        if details.extension_check != "passed"
            && let Some(stopped) = sliced_stop.take()
        {
            if settings.trace {
                eprintln!(
                    "trace: extension check {}; the equal-size stop stands",
                    details.extension_check
                );
            }
            outcome = search::Search::Stopped {
                size: stopped.0,
                reason: stopped.1,
            };
        } else if details.extension_check == "failed" {
            if settings.trace {
                eprintln!("trace: extended model failed its check; equal sizes again");
            }
            details.fallback = true;
            let answer = incremental::search(signature, flat, &incremental_options(false));
            details.sizes = answer.sizes;
            details.extended = answer.extended;
            outcome = answer.search;
        }
    }
    let found = match outcome {
        search::Search::Model(model) => {
            let self_checked = if details.extension_check == "passed" {
                true
            } else if settings.self_check {
                match evaluate::check(&model, &prepared.formulas, &problem.objects) {
                    Ok(checked) => checked,
                    Err(message) => return (Err(FindError::SelfCheck(message)), details),
                }
            } else {
                false
            };
            // An extended model can have very large tables, so its rendering keeps the time limit.
            match certificate::render_until(
                problem,
                &model,
                &prepared.used_functions,
                &prepared.used_predicates,
                details.extended.then_some(settings.deadline),
            ) {
                Ok(text) => Found::Certificate {
                    size: model.size,
                    text,
                    item: prepared.item,
                    self_checked,
                },
                Err(reason) => match sliced_stop {
                    // On the per-sort path after an instance-size stop, that stop stands.
                    Some((size, stop)) => Found::Stopped { size, reason: stop },
                    // The model is not written; nothing is claimed about the sizes below it.
                    None => Found::Stopped {
                        size: settings.from,
                        reason,
                    },
                },
            }
        }
        search::Search::Exhausted { last }
            if settings.from <= 1 && bound.is_some_and(|bound| last >= bound) =>
        {
            Found::FunctionFreeExhausted { last }
        }
        search::Search::Exhausted { last } => Found::Exhausted { last },
        search::Search::Stopped { size, reason } => Found::Stopped { size, reason },
    };
    // A later run with the resume memory would stop at once at a domain that memory cannot ground either.
    let found = match (found, settings.engine, settings.resume_memory_bytes) {
        (
            Found::Stopped {
                size,
                reason: "instance size",
            },
            Engine::Sliced,
            Some(bytes),
        ) if !search::fits(size, signature, flat, bytes / 24, bytes as u64 / 4 * 3) => {
            Found::Stopped {
                size,
                reason: BEYOND_RESUME,
            }
        }
        (found, ..) => found,
    };
    (Ok(found), details)
}

/// Clausify, flatten, split and name the ground terms of the task, as the search sees it.
pub fn prepare(problem: &Problem, task: Task, settings: &Settings) -> Result<Prepared, FindError> {
    prepare_with_split(problem, task, settings, settings.split)
}

fn prepare_with_split(
    problem: &Problem,
    task: Task,
    settings: &Settings,
    split: bool,
) -> Result<Prepared, FindError> {
    let (formulas, item) = problem::task_formulas(problem, task).map_err(FindError::Task)?;
    let mut constrained = formulas.clone();
    for (index, &left) in problem.objects.iter().enumerate() {
        for &right in &problem.objects[index + 1..] {
            constrained.push(Formula::Not(Box::new(Formula::Equal(
                Term::App(left, Vec::new()),
                Term::App(right, Vec::new()),
            ))));
        }
    }
    let function_arities: Vec<usize> = problem
        .functions
        .iter()
        .map(|symbol| symbol.arity)
        .collect();
    let predicate_arities: Vec<usize> = problem
        .predicates
        .iter()
        .map(|symbol| symbol.arity)
        .collect();
    let (clauses, mut added) = clausify::clausify(
        &constrained,
        &function_arities,
        &predicate_arities,
        settings.distribution_bound,
    );
    let clauses = if settings.ground_naming {
        naming::name_ground(&clauses, &mut added)
    } else {
        clauses
    };
    let mut flat: Vec<flatten::FlatClause> = Vec::new();
    for clause in clauses.iter().filter_map(flatten::flatten) {
        if split {
            flatten::split(clause, &mut added.predicates, &mut flat);
        } else {
            flat.push(clause);
        }
    }
    let (used_functions, used_predicates) = problem::used_symbols(problem);
    let active = |symbol: usize| {
        symbol >= function_arities.len() || used_functions.contains(&(symbol as u32))
    };
    // Name ground terms over the constants by new constants, so the least-number symmetry reaches them too.
    let mut named: Vec<u32> = (0..added.functions.len())
        .filter(|&symbol| added.functions[symbol] == 0 && active(symbol))
        .map(|symbol| symbol as u32)
        .collect();
    let operators: Vec<(u32, usize)> = (0..added.functions.len())
        .filter(|&symbol| {
            (1..=settings.symmetry_arity).contains(&added.functions[symbol]) && active(symbol)
        })
        .map(|symbol| (symbol as u32, added.functions[symbol]))
        .collect();
    let mut generated = 0;
    'naming: for _ in 0..2 {
        let base = named.clone();
        for &(operator, arity) in &operators {
            let mut tuples: Vec<Vec<u32>> = vec![Vec::new()];
            for _ in 0..arity {
                tuples = tuples
                    .iter()
                    .flat_map(|prefix| {
                        base.iter().map(move |&item| {
                            let mut tuple = prefix.clone();
                            tuple.push(item);
                            tuple
                        })
                    })
                    .take(settings.symmetry_terms + 1)
                    .collect();
            }
            for tuple in tuples {
                if generated >= settings.symmetry_terms {
                    break 'naming;
                }
                let symbol = added.functions.len() as u32;
                added.functions.push(0);
                let mut literals: Vec<flatten::Flat> = tuple
                    .iter()
                    .enumerate()
                    .map(|(position, &constant)| flatten::Flat::Function {
                        positive: false,
                        symbol: constant,
                        arguments: Vec::new(),
                        value: position as u32,
                    })
                    .collect();
                let value = tuple.len() as u32;
                literals.push(flatten::Flat::Function {
                    positive: false,
                    symbol,
                    arguments: Vec::new(),
                    value,
                });
                literals.push(flatten::Flat::Function {
                    positive: true,
                    symbol: operator,
                    arguments: (0..tuple.len() as u32).collect(),
                    value,
                });
                flat.push(flatten::FlatClause {
                    literals,
                    variables: value + 1,
                });
                named.push(symbol);
                generated += 1;
            }
        }
    }
    let mut signature = search::Signature {
        active_functions: (0..added.functions.len())
            .map(|symbol| {
                symbol >= function_arities.len() || used_functions.contains(&(symbol as u32))
            })
            .collect(),
        active_predicates: (0..added.predicates.len())
            .map(|symbol| {
                symbol >= predicate_arities.len() || used_predicates.contains(&(symbol as u32))
            })
            .collect(),
        functions: added.functions,
        predicates: added.predicates,
        value_sorts: Vec::new(),
    };
    if settings.sorts {
        signature.value_sorts = search::infer_sorts(&signature, &flat);
    }
    Ok(Prepared {
        signature,
        flat,
        formulas,
        item,
        used_functions,
        used_predicates,
    })
}
