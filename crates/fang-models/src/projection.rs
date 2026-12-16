// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! A last chance after grounding fails. Search tables constant in all but a small set of
//! coordinates. A restricted failure returns the original stop. Only a complete evaluation
//! of the original task permits writing a candidate for the Lean checker.

use crate::flatten::{self, Flat, FlatClause};
use crate::problem::{Problem, Task};
use crate::search::{self, Model, Signature};
use crate::{Prepared, Settings, certificate, cli_io, evaluate};
use std::fmt::Write;
use std::time::Instant;

// Table sizes in the certificate are checked even when the table is folded. A single
// bit mask covers every axis of a writable symbol on a nontrivial domain.
#[derive(Default, Clone, Copy)]
struct Score {
    result: bool,
    positive: Option<u32>,
    negative: Option<u32>,
    shared: usize,
    guards: u64,
}

impl Score {
    fn key(self, shared: usize) -> (bool, bool, bool, usize, usize) {
        let both = self.positive.is_some() && self.negative.is_some();
        (
            self.result || (both && self.positive != self.negative),
            both,
            self.positive.is_some() || self.negative.is_some(),
            shared,
            self.shared,
        )
    }
}

/// Prefer coordinates that distinguish required and forbidden tuples. If an implication
/// changes such a coordinate, retain the inputs that guard that change. A poor choice can
/// prevent a solution, so neither the ranking nor an unsuccessful probe can refute a size.
fn rank(prepared: &Prepared, size: u32, deadline: Instant) -> Option<Vec<Vec<usize>>> {
    let signature = &prepared.signature;
    let offset = signature.functions.len();
    let mut scores: Vec<_> = signature
        .functions
        .iter()
        .chain(&signature.predicates)
        .map(|&arity| {
            if search::power(size as u64, arity).is_none_or(|n| n > certificate::DENSE_CELLS as u64)
            {
                vec![Score::default(); arity]
            } else {
                Vec::new()
            }
        })
        .collect();
    for clause in &prepared.flat {
        if cli_io::past(deadline) {
            return None;
        }
        let mut linked = vec![false; clause.variables as usize];
        let mut constants = vec![None; clause.variables as usize];
        let mut unit = true;
        let mut count = 0;
        let mut premise = None;
        for literal in &clause.literals {
            match literal {
                Flat::Same { left, right, .. } => {
                    linked[*left as usize] = true;
                    linked[*right as usize] = true;
                    unit = false;
                }
                Flat::Function {
                    arguments,
                    value,
                    symbol,
                    positive,
                } => {
                    linked[*value as usize] = true;
                    if !positive && arguments.is_empty() {
                        constants[*value as usize] = Some(*symbol);
                    } else if scores[*symbol as usize].is_empty() {
                        for &v in arguments {
                            linked[v as usize] = true;
                        }
                        unit = false;
                    } else {
                        count += 1;
                    }
                }
                Flat::Predicate {
                    arguments,
                    symbol,
                    positive,
                } => {
                    if scores[offset + *symbol as usize].is_empty() {
                        for &v in arguments {
                            linked[v as usize] = true;
                        }
                        unit = false;
                    } else {
                        if !positive && arguments.len() <= u64::BITS as usize {
                            premise = Some((offset + *symbol as usize, arguments));
                        }
                        count += 1;
                    }
                }
            }
        }
        let guard = premise.map(|(_, args)| {
            args.iter().enumerate().fold(0u64, |mask, (i, &v)| {
                mask | ((constants[v as usize].is_some() as u64) << i)
            })
        });
        for literal in &clause.literals {
            let (index, arguments, sign) = match literal {
                Flat::Predicate {
                    symbol,
                    arguments,
                    positive,
                } => (offset + *symbol as usize, arguments, *positive),
                Flat::Function {
                    symbol,
                    arguments,
                    positive,
                    ..
                } => (*symbol as usize, arguments, *positive),
                Flat::Same { .. } => continue,
            };
            for (i, (score, &v)) in scores[index].iter_mut().zip(arguments).enumerate() {
                score.result |= matches!(literal, Flat::Function { value, .. } if *value == v);
                score.shared += usize::from(linked[v as usize]);
                if unit
                    && count == 1
                    && let Some(c) = constants[v as usize]
                {
                    let slot = if sign {
                        &mut score.positive
                    } else {
                        &mut score.negative
                    };
                    slot.get_or_insert(c);
                }
                if sign
                    && let Some((s, lhs)) = premise
                    && s == index
                    && lhs[i] != v
                {
                    score.guards |= guard.unwrap_or_default();
                }
            }
        }
    }
    // Definitions often share an argument list. Keep their projections aligned so that
    // one definition can pass information about its inputs to the next.
    let mut totals = std::collections::BTreeMap::new();
    for row in &scores {
        let total = totals
            .entry(row.len())
            .or_insert_with(|| vec![0usize; row.len()]);
        for (sum, column) in total.iter_mut().zip(row) {
            *sum += column.shared;
        }
    }
    Some(
        scores
            .into_iter()
            .map(|scores| {
                let mut order: Vec<_> = (0..scores.len()).collect();
                let shared = &totals[&scores.len()];
                order.sort_by_key(|&i| std::cmp::Reverse(scores[i].key(shared[i])));
                if order.len() <= u64::BITS as usize && scores.iter().any(|s| s.guards != 0) {
                    let mut weight = vec![0; order.len()];
                    for i in 1..order.len() {
                        let guards = scores[order[i - 1]].guards;
                        for &j in &order[i..] {
                            weight[j] += (guards >> j) & 1;
                        }
                        order[i..].sort_by_key(|&j| std::cmp::Reverse(weight[j]));
                    }
                }
                order
            })
            .collect(),
    )
}

fn restrict(clause: &FlatClause, bounds: &[Vec<u32>], offset: usize) -> FlatClause {
    let mut literals = clause.literals.clone();
    for literal in &mut literals {
        let (index, arguments) = match literal {
            Flat::Predicate {
                symbol, arguments, ..
            } => (offset + *symbol as usize, arguments),
            Flat::Function {
                symbol, arguments, ..
            } => (*symbol as usize, arguments),
            Flat::Same { .. } => continue,
        };
        let mut positions = bounds[index].iter();
        arguments.retain(|_| positions.next() != Some(&1));
    }
    flatten::renumbered(literals)
}

/// Above this threshold avoid materializing copies even if each individual table fits.
pub(crate) fn costly(prepared: &Prepared, size: u32) -> bool {
    let signature = &prepared.signature;
    let mut total = 0u64;
    for arity in prepared
        .used_functions
        .iter()
        .map(|&i| signature.functions[i as usize])
        .chain(
            prepared
                .used_predicates
                .iter()
                .map(|&i| signature.predicates[i as usize]),
        )
    {
        let Some(cells) = search::power(size as u64, arity) else {
            return false;
        };
        if u128::from(cells) > crate::herbrand::MAXIMUM_CELLS {
            return false;
        }
        total = total.saturating_add(cells);
    }
    total > crate::incremental::MODEL_CELLS
}

pub(crate) fn checked(
    problem: &Problem,
    prepared: &Prepared,
    model: &Model,
    deadline: Instant,
) -> Option<String> {
    if model.size == 0 || model.size as usize > crate::herbrand::MAXIMUM_DOMAIN {
        return None;
    }
    let mut text = format!("fang-model 1\ndomain {}\n", model.size);
    let mut written = 0usize;
    for (kind, symbols, used, bounds) in [
        (
            "function",
            &problem.functions,
            &prepared.used_functions,
            &model.function_bounds,
        ),
        (
            "predicate",
            &problem.predicates,
            &prepared.used_predicates,
            &model.predicate_bounds,
        ),
    ] {
        for &id in used {
            if cli_io::past(deadline) {
                return None;
            }
            let id = id as usize;
            let symbol = &symbols[id];
            let axes = &bounds[id];
            if axes.len() != symbol.arity
                || axes.iter().any(|&b| b == 0 || b > model.size)
                || u128::from(search::power(model.size as u64, symbol.arity)?)
                    > crate::herbrand::MAXIMUM_CELLS
            {
                return None;
            }
            let count = axes
                .iter()
                .try_fold(1usize, |n, &axis| n.checked_mul(axis as usize))?;
            written = written.checked_add(count)?;
            if written > certificate::MAXIMUM_WRITTEN_CELLS {
                return None;
            }
            write!(
                text,
                "{kind} {} {}",
                certificate::hex(&symbol.name),
                symbol.arity
            )
            .ok()?;
            if axes.iter().any(|&b| b < model.size) {
                text.push_str(" folded");
                for axis in axes {
                    write!(text, " {axis}").ok()?;
                }
            }
            text.push_str(" dense");
            if kind == "function" {
                if model.functions[id].len() != count {
                    return None;
                }
                for cell in &model.functions[id] {
                    write!(text, " {cell}").ok()?;
                }
            } else {
                if model.predicates[id].len() != count {
                    return None;
                }
                for &cell in &model.predicates[id] {
                    text.push_str(if cell { " 1" } else { " 0" });
                }
            }
            text.push('\n');
            if text.len() > certificate::MAXIMUM_BYTES {
                return None;
            }
        }
    }
    text.push_str("end\n");
    (text.len() <= certificate::MAXIMUM_BYTES
        && !cli_io::past(deadline)
        && evaluate::check_projection(model, &prepared.formulas, &problem.objects, deadline)
            == Ok(true)
        && !cli_io::past(deadline))
    .then_some(text)
}

pub(crate) fn try_model(
    problem: &Problem,
    task: Task,
    prepared: &Prepared,
    size: u32,
    settings: &Settings,
) -> Option<String> {
    if size < 2
        || size as usize > crate::herbrand::MAXIMUM_DOMAIN
        || cli_io::past(settings.deadline)
    {
        return None;
    }
    let mut wide = false;
    for symbol in prepared
        .used_functions
        .iter()
        .map(|&i| &problem.functions[i as usize])
        .chain(
            prepared
                .used_predicates
                .iter()
                .map(|&i| &problem.predicates[i as usize]),
        )
    {
        let cells = search::power(size as u64, symbol.arity)?;
        if u128::from(cells) > crate::herbrand::MAXIMUM_CELLS {
            return None;
        }
        wide |= cells > certificate::DENSE_CELLS as u64;
    }
    if !wide {
        return None;
    }
    // Splitting introduces predicates on shared variables. Choosing their projections
    // independently of the original symbols can destroy the implications we need.
    let unsplit;
    let prepared = if settings.split {
        unsplit = crate::prepare_with_split(problem, task, settings, false).ok()?;
        &unsplit
    } else {
        prepared
    };
    let base = &prepared.signature;
    let ranking = rank(prepared, size, settings.deadline)?;
    let offset = base.functions.len();
    let options = search::Options {
        from: size,
        to: size,
        initial_conflicts: settings.initial_conflicts,
        deadline: settings.deadline,
        trace: settings.trace,
        literal_budget: settings.memory_bytes / 24,
        memory_bytes: settings.memory_bytes as u64 / 4 * 3,
    };
    for width in [1, 2, 4, 8, 16] {
        if search::power(size as u64, width).is_none_or(|n| n > certificate::DENSE_CELLS as u64) {
            break;
        }
        if cli_io::past(settings.deadline) {
            return None;
        }
        let mut bounds: Vec<_> = base
            .functions
            .iter()
            .chain(&base.predicates)
            .zip(&ranking)
            .map(|(&arity, order)| {
                if order.is_empty() {
                    return vec![size; arity];
                }
                let mut axes = vec![1; arity];
                for &i in order.iter().take(width) {
                    axes[i] = size;
                }
                axes
            })
            .collect();
        let arities = |tables: &[Vec<u32>]| {
            tables
                .iter()
                .map(|axes| axes.iter().filter(|&&b| b > 1).count())
                .collect()
        };
        let mut signature = Signature {
            functions: arities(&bounds[..offset]),
            predicates: arities(&bounds[offset..]),
            active_functions: base.active_functions.clone(),
            active_predicates: base.active_predicates.clone(),
            value_sorts: Vec::new(),
        };
        let flat: Vec<_> = prepared
            .flat
            .iter()
            .map(|c| restrict(c, &bounds, offset))
            .collect();
        if settings.sorts {
            signature.value_sorts = search::infer_sorts(&signature, &flat);
        }
        if settings.trace {
            eprintln!(
                "trace: projected search at size {size} with at most {width} retained arguments per large table"
            );
        }
        let Some(mut model) = search::probe(&signature, &flat, &options) else {
            continue;
        };
        model.predicate_bounds = bounds.split_off(offset);
        model.function_bounds = bounds;
        if cli_io::past(settings.deadline) {
            return None;
        }
        return checked(problem, prepared, &model, settings.deadline);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Found, find};
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;

    fn task(source: String) -> Problem {
        crate::problem::load(vec![(Root::Base, "t.p".into(), source.into_bytes())]).unwrap()
    }

    fn options() -> Settings {
        let mut settings = Settings::new(Instant::now() + Duration::from_secs(10));
        settings.memory_bytes = 16 << 20;
        settings.to = 2;
        settings
    }

    fn contrast(arity: usize, position: usize) -> Problem {
        let mut args = vec!["a"; arity];
        let positive = args.join(",");
        args[position] = "b";
        task(format!(
            "cnf(a,axiom,p({positive})).\ncnf(b,axiom,~p({})).\n",
            args.join(",")
        ))
    }

    #[test]
    fn argument_order_preserved() {
        for i in [0, 15, 31] {
            let p = contrast(32, i);
            let Found::Certificate {
                size: 2,
                self_checked: true,
                text,
                ..
            } = find(&p, Task::All, &options()).unwrap()
            else {
                panic!("no checked candidate");
            };
            let mut bounds = vec!["1"; 32];
            bounds[i] = "2";
            assert!(text.contains(&format!(
                "predicate 70 32 folded {} dense",
                bounds.join(" ")
            )));
        }
    }

    #[test]
    fn function_projection() {
        let p = task(format!(
            "cnf(a,axiom,a != b).\ncnf(b,axiom,f({}X) = X).\n",
            "a,".repeat(31)
        ));
        let Found::Certificate {
            size: 2,
            self_checked: true,
            text,
            ..
        } = find(&p, Task::All, &options()).unwrap()
        else {
            panic!("no checked candidate");
        };
        assert!(text.contains(&format!(
            "function 66 32 folded {}2 dense 0 1",
            "1 ".repeat(31)
        )));
    }

    #[test]
    fn impossible_projection_does_not_exhaust_the_domain() {
        // A satisfiable problem requiring every coordinate. Removing even one merges
        // a required tuple with a forbidden one.
        let mut source = format!("cnf(a,axiom,p({})).\n", vec!["a"; 18].join(","));
        for i in 0..18 {
            let mut args = vec!["a"; 18];
            args[i] = "b";
            writeln!(source, "cnf(b{i},axiom,~p({})).", args.join(",")).unwrap();
        }
        let p = task(source);
        assert!(matches!(
            find(&p, Task::All, &options()).unwrap(),
            Found::Stopped {
                size: 2,
                reason: "instance size"
            }
        ));
    }

    #[test]
    fn folded_tables_obey_original_power_bound() {
        let p = contrast(41, 5);
        assert!(matches!(
            find(&p, Task::All, &options()).unwrap(),
            Found::Stopped { size: 2, .. }
        ));
    }

    #[test]
    fn extract_without_expanding_copies() {
        let variables = (0..24)
            .map(|i| format!("X{i}"))
            .collect::<Vec<_>>()
            .join(",");
        let p = task(format!(
            "cnf(d,axiom,a != b).\ncnf(f,axiom,p({variables})).\n"
        ));
        let (found, details) = crate::find_reporting(&p, Task::All, &options());
        assert!(details.extended && details.extension_check == "passed");
        let Ok(Found::Certificate {
            size: 2,
            self_checked: true,
            text,
            ..
        }) = found
        else {
            panic!("missing folded model")
        };
        assert!(text.contains(&format!(
            "predicate 70 24 folded {}dense 1",
            "1 ".repeat(24)
        )));
    }

    #[test]
    fn intermediate_radix_copies_zero() {
        use crate::problem::{Formula, Term};
        let formula = Formula::Atom(0, vec![Term::App(1, vec![Term::App(0, vec![])])]);
        let mut model = Model {
            size: 3,
            functions: vec![vec![2], vec![1, 0]],
            predicates: vec![vec![false, true]],
            function_bounds: vec![vec![], vec![2]],
            predicate_bounds: vec![vec![2]],
        };
        let input = &[formula];
        assert_eq!(
            evaluate::check_projection(&model, input, &[], options().deadline),
            Ok(true)
        );
        model.functions[0][0] = 1;
        assert!(evaluate::check_projection(&model, input, &[], options().deadline).is_err());
    }

    #[test]
    fn rejection_and_deadline() {
        let p = contrast(32, 0);
        let settings = options();
        let prepared = crate::prepare(&p, Task::All, &settings).unwrap();
        let model = Model {
            size: 2,
            functions: vec![vec![0], vec![1]],
            predicates: vec![vec![true]],
            function_bounds: vec![vec![], vec![]],
            predicate_bounds: vec![vec![1; 32]],
        };
        assert!(
            evaluate::check_projection(&model, &prepared.formulas, &[], settings.deadline).is_err()
        );
        let expired = Settings::new(Instant::now());
        assert!(try_model(&p, Task::All, &prepared, 2, &expired).is_none());
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true));
        assert!(
            cli_io::with_stop(stop, || try_model(&p, Task::All, &prepared, 2, &settings)).is_none()
        );
    }
}
