// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Evaluation of the original statements over a found model, for tests and the harness. It is not part of any
//! result: the Lean checker decides.

use crate::problem::{Formula, Term};
use crate::search::Model;
use std::collections::HashMap;
use std::time::Instant;

/// Node evaluations a self-check may spend; a larger check is skipped, not failed.
pub const STEP_LIMIT: u64 = 200_000_000;

/// The deadline is read once per this many node evaluations.
const DEADLINE_STRIDE: u64 = 1 << 16;

/// For each quantifier node, how many elements its variable ranges over; a node not listed ranges over the domain.
type Limits = HashMap<*const Formula, u32>;

struct Evaluator<'a> {
    model: &'a Model,
    compact: bool,
    steps: u64,
    deadline: Option<Instant>,
    limits: Limits,
}

impl Evaluator<'_> {
    fn index(
        &self,
        valuation: &[(u32, u32)],
        arguments: &[Term],
        bounds: Option<&Vec<u32>>,
    ) -> usize {
        if self.compact {
            let axes = bounds.expect("compact table bounds");
            arguments.iter().zip(axes).fold(0, |index, (arg, &radix)| {
                let value = self.term(valuation, arg);
                index * radix as usize + if value < radix { value as usize } else { 0 }
            })
        } else {
            arguments.iter().fold(0, |index, arg| {
                index * self.model.size as usize + self.term(valuation, arg) as usize
            })
        }
    }

    fn term(&self, valuation: &[(u32, u32)], value: &Term) -> u32 {
        match value {
            Term::Var(variable) => valuation
                .iter()
                .rev()
                .find(|(name, _)| name == variable)
                .map(|(_, value)| *value)
                .unwrap_or(0),
            Term::App(symbol, arguments) => {
                let index = self.index(
                    valuation,
                    arguments,
                    self.model.function_bounds.get(*symbol as usize),
                );
                self.model.functions[*symbol as usize][index]
            }
        }
    }

    /// The truth value, or `None` once the step limit or the deadline is reached.
    fn holds(&mut self, valuation: &mut Vec<(u32, u32)>, formula: &Formula) -> Option<bool> {
        self.steps += 1;
        if self.steps > STEP_LIMIT {
            return None;
        }
        if self.steps.is_multiple_of(DEADLINE_STRIDE)
            && self.deadline.is_some_and(crate::cli_io::past)
        {
            return None;
        }
        Some(match formula {
            Formula::Atom(symbol, arguments) => {
                let index = self.index(
                    valuation,
                    arguments,
                    self.model.predicate_bounds.get(*symbol as usize),
                );
                self.model.predicates[*symbol as usize][index]
            }
            Formula::Equal(left, right) => {
                self.term(valuation, left) == self.term(valuation, right)
            }
            Formula::Constant(value) => *value,
            Formula::Not(body) => !self.holds(valuation, body)?,
            Formula::And(left, right) => {
                self.holds(valuation, left)? && self.holds(valuation, right)?
            }
            Formula::Or(left, right) => {
                self.holds(valuation, left)? || self.holds(valuation, right)?
            }
            Formula::Implies(left, right) => {
                !self.holds(valuation, left)? || self.holds(valuation, right)?
            }
            Formula::Forall(variable, body) | Formula::Exists(variable, body) => {
                let universal = matches!(formula, Formula::Forall(..));
                let count = self
                    .limits
                    .get(&(formula as *const Formula))
                    .copied()
                    .unwrap_or(self.model.size);
                for value in 0..count {
                    valuation.push((*variable, value));
                    let result = self.holds(valuation, body);
                    valuation.pop();
                    if result? != universal {
                        return Some(!universal);
                    }
                }
                universal
            }
        })
    }
}

/// Raise `limit` to the bound of every direct occurrence of `variable` among `arguments` of a symbol with `bounds`;
/// an occurrence at a position without a bound counts as the whole domain.
fn argument_limit(
    model: &Model,
    variable: u32,
    bounds: Option<&Vec<u32>>,
    arguments: &[Term],
    limit: &mut u32,
) {
    for (position, argument) in arguments.iter().enumerate() {
        match argument {
            Term::Var(other) if *other == variable => {
                let bound = bounds
                    .and_then(|bounds| bounds.get(position))
                    .copied()
                    .filter(|bound| (1..=model.size).contains(bound))
                    .unwrap_or(model.size);
                *limit = (*limit).max(bound);
            }
            Term::Var(_) => {}
            Term::App(symbol, inner) => argument_limit(
                model,
                variable,
                model.function_bounds.get(*symbol as usize),
                inner,
                limit,
            ),
        }
    }
}

/// Raise `limit` for the occurrences of `variable` in `formula` that the quantifier binding it reaches.
fn occurrence_limit(model: &Model, variable: u32, formula: &Formula, limit: &mut u32) {
    match formula {
        Formula::Atom(symbol, arguments) => argument_limit(
            model,
            variable,
            model.predicate_bounds.get(*symbol as usize),
            arguments,
            limit,
        ),
        Formula::Equal(left, right) => {
            for side in [left, right] {
                match side {
                    Term::Var(other) if *other == variable => *limit = model.size,
                    Term::Var(_) => {}
                    Term::App(symbol, inner) => argument_limit(
                        model,
                        variable,
                        model.function_bounds.get(*symbol as usize),
                        inner,
                        limit,
                    ),
                }
            }
        }
        Formula::Constant(_) => {}
        Formula::Not(body) => occurrence_limit(model, variable, body, limit),
        Formula::And(left, right) | Formula::Or(left, right) | Formula::Implies(left, right) => {
            occurrence_limit(model, variable, left, limit);
            occurrence_limit(model, variable, right, limit);
        }
        Formula::Forall(other, body) | Formula::Exists(other, body) => {
            // A quantifier over the same variable binds the occurrences below it.
            if *other != variable {
                occurrence_limit(model, variable, body, limit);
            }
        }
    }
}

/// Record the limit of every quantifier of `formula`.
fn quantifier_limits(model: &Model, formula: &Formula, limits: &mut Limits) {
    match formula {
        Formula::Forall(variable, body) | Formula::Exists(variable, body) => {
            let mut limit = 1;
            occurrence_limit(model, *variable, body, &mut limit);
            limits.insert(formula as *const Formula, limit.min(model.size).max(1));
            quantifier_limits(model, body, limits);
        }
        Formula::Not(body) => quantifier_limits(model, body, limits),
        Formula::And(left, right) | Formula::Or(left, right) | Formula::Implies(left, right) => {
            quantifier_limits(model, left, limits);
            quantifier_limits(model, right, limits);
        }
        _ => {}
    }
}

fn run(
    model: &Model,
    formulas: &[Formula],
    objects: &[u32],
    deadline: Option<Instant>,
    limits: Limits,
    compact: bool,
) -> Result<bool, String> {
    let mut evaluator = Evaluator {
        model,
        compact,
        steps: 0,
        deadline,
        limits,
    };
    for (index, formula) in formulas.iter().enumerate() {
        match evaluator.holds(&mut Vec::new(), formula) {
            Some(true) => {}
            Some(false) => return Err(format!("formula {index} is false in the model")),
            None => return Ok(false),
        }
    }
    let values: Vec<u32> = objects
        .iter()
        .map(|&object| model.functions[object as usize][0])
        .collect();
    for (left, first) in values.iter().enumerate() {
        if values[left + 1..].contains(first) {
            return Err("two distinct objects share an element".into());
        }
    }
    Ok(true)
}

/// Every formula holds and the distinct objects are pairwise different. `Ok(false)` when the evaluation would pass
/// `STEP_LIMIT` node evaluations and was skipped.
pub fn check(model: &Model, formulas: &[Formula], objects: &[u32]) -> Result<bool, String> {
    check_until(model, formulas, objects, None)
}

/// As `check`, also skipped (`Ok(false)`) once the deadline passes, so the check does not run past a time limit.
pub fn check_until(
    model: &Model,
    formulas: &[Formula],
    objects: &[u32],
    deadline: Option<Instant>,
) -> Result<bool, String> {
    run(model, formulas, objects, deadline, Limits::new(), false)
}

/// As `check_until`, for a model whose tables read every argument at or above its position's bound as element 0, as
/// the incremental engine builds an extended model (`function_bounds` and `predicate_bounds`). A quantified variable
/// then ranges only over the elements below the largest bound of its direct occurrences, and over the whole domain
/// when one occurrence is an equation side or sits at a position without a bound: any larger element reads like
/// element 0 at every occurrence, so it gives the formula the value element 0 gives it (the copy argument the Lean
/// checker proves as `formula_copy`). The result is the full evaluation's result, at a fraction of the steps.
pub fn check_extension(
    model: &Model,
    formulas: &[Formula],
    objects: &[u32],
    deadline: Option<Instant>,
) -> Result<bool, String> {
    let mut limits = Limits::new();
    for formula in formulas {
        quantifier_limits(model, formula, &mut limits);
    }
    run(model, formulas, objects, deadline, limits, false)
}

/// Evaluate the original terms and formulas using the compact table layout in the certificate.
pub(crate) fn check_projection(
    model: &Model,
    formulas: &[Formula],
    objects: &[u32],
    deadline: Instant,
) -> Result<bool, String> {
    let mut limits = Limits::new();
    for formula in formulas {
        if crate::cli_io::past(deadline) {
            return Ok(false);
        }
        quantifier_limits(model, formula, &mut limits);
    }
    run(model, formulas, objects, Some(deadline), limits, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    /// `! [X1..X20] : X1 = X1` over two elements: about two million node evaluations, every one true.
    fn wide() -> (Model, Vec<Formula>) {
        let mut formula = Formula::Equal(Term::Var(1), Term::Var(1));
        for variable in (1..=20).rev() {
            formula = Formula::Forall(variable, Box::new(formula));
        }
        let model = Model {
            size: 2,
            functions: Vec::new(),
            predicates: Vec::new(),
            function_bounds: Vec::new(),
            predicate_bounds: Vec::new(),
        };
        (model, vec![formula])
    }

    #[test]
    fn a_passed_deadline_skips_the_check_and_no_deadline_completes_it() {
        let (model, formulas) = wide();
        assert_eq!(check(&model, &formulas, &[]), Ok(true));
        let future = Instant::now() + Duration::from_secs(3600);
        assert_eq!(check_until(&model, &formulas, &[], Some(future)), Ok(true));
        let past = Instant::now() - Duration::from_secs(1);
        assert_eq!(check_until(&model, &formulas, &[], Some(past)), Ok(false));
    }

    #[test]
    fn a_false_statement_found_before_the_deadline_is_still_a_failure() {
        let (model, _) = wide();
        let formulas = vec![Formula::Forall(
            1,
            Box::new(Formula::Equal(Term::Var(1), Term::Var(2))),
        )];
        let past = Instant::now() - Duration::from_secs(1);
        assert!(check_until(&model, &formulas, &[], Some(past)).is_err());
    }

    /// A deterministic sequence for the tables and formulas below.
    struct Sequence(u64);
    impl Sequence {
        fn next(&mut self, below: u32) -> u32 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            ((self.0 >> 33) % u64::from(below)) as u32
        }
    }

    /// A model of size 3 with a binary predicate `p` (bounds 1 and 3), a unary function `f` (bound 2) and a constant
    /// `c`; every table reads an argument at or above its bound as element 0.
    fn copied_model(sequence: &mut Sequence) -> Model {
        let size = 3u32;
        let clamp = |value: u32, bound: u32| if value < bound { value } else { 0 };
        let mut small_p = vec![false; 3];
        for cell in &mut small_p {
            *cell = sequence.next(2) == 1;
        }
        let mut predicates = vec![false; 9];
        for x in 0..size {
            for y in 0..size {
                predicates[(x * size + y) as usize] = small_p[(clamp(x, 1) * 3 + y) as usize % 3];
            }
        }
        let small_f: Vec<u32> = (0..2).map(|_| sequence.next(size)).collect();
        let f: Vec<u32> = (0..size).map(|x| small_f[clamp(x, 2) as usize]).collect();
        Model {
            size,
            functions: vec![f, vec![sequence.next(size)]],
            predicates: vec![predicates],
            function_bounds: vec![vec![2], vec![]],
            predicate_bounds: vec![vec![1, 3]],
        }
    }

    fn formulas(sequence: &mut Sequence) -> Vec<Formula> {
        let p = |x: Term, y: Term| Formula::Atom(0, vec![x, y]);
        let f = |x: Term| Term::App(0, vec![x]);
        let c = Term::App(1, vec![]);
        let v = Term::Var;
        let all = |x, body| Formula::Forall(x, Box::new(body));
        let some = |x, body| Formula::Exists(x, Box::new(body));
        let candidates = vec![
            all(1, some(2, p(v(1), v(2)))),
            some(1, all(2, p(v(1), v(2)))),
            all(
                1,
                all(
                    2,
                    Formula::Implies(Box::new(p(v(1), v(2))), Box::new(p(v(2), v(1)))),
                ),
            ),
            all(1, p(f(v(1)), c.clone())),
            all(1, Formula::Equal(f(v(1)), c.clone())),
            all(1, some(2, Formula::Equal(f(v(1)), v(2)))),
            all(1, Formula::Not(Box::new(p(v(1), f(v(1)))))),
            some(
                1,
                Formula::And(Box::new(p(v(1), c.clone())), Box::new(p(c.clone(), v(1)))),
            ),
            all(1, all(1, p(v(1), v(1)))),
            all(
                1,
                Formula::Or(
                    Box::new(p(v(1), v(1))),
                    Box::new(all(1, p(c.clone(), v(1)))),
                ),
            ),
        ];
        let pick = sequence.next(candidates.len() as u32) as usize;
        vec![candidates[pick].clone()]
    }

    #[test]
    fn the_restricted_check_agrees_with_the_full_check_on_copied_tables() {
        let mut sequence = Sequence(7);
        for _ in 0..400 {
            let model = copied_model(&mut sequence);
            let statements = formulas(&mut sequence);
            assert_eq!(
                check(&model, &statements, &[]).is_ok(),
                check_extension(&model, &statements, &[], None).is_ok(),
                "{statements:?}"
            );
        }
    }

    #[test]
    fn an_equation_on_the_variable_keeps_the_whole_domain() {
        // `! [X,Y] : X = Y` is false over two elements, although no table bounds anything.
        let model = Model {
            size: 2,
            functions: Vec::new(),
            predicates: Vec::new(),
            function_bounds: Vec::new(),
            predicate_bounds: Vec::new(),
        };
        let formula = Formula::Forall(
            1,
            Box::new(Formula::Forall(
                2,
                Box::new(Formula::Equal(Term::Var(1), Term::Var(2))),
            )),
        );
        assert!(check_extension(&model, &[formula], &[], None).is_err());
    }

    #[test]
    fn bounded_positions_save_steps() {
        // Twenty variables, each only at a position bounded by 1, over two elements: one assignment instead of 2^20.
        let arguments: Vec<Term> = (1..=20).map(Term::Var).collect();
        let mut formula = Formula::Atom(0, arguments);
        for variable in (1..=20).rev() {
            formula = Formula::Forall(variable, Box::new(formula));
        }
        let model = Model {
            size: 2,
            functions: Vec::new(),
            predicates: vec![vec![true; 1 << 20]],
            function_bounds: Vec::new(),
            predicate_bounds: vec![vec![1; 20]],
        };
        let past = Instant::now() - Duration::from_secs(1);
        // The full check needs about two million steps and stops at the passed deadline; the restricted one needs 21.
        assert_eq!(
            check_until(&model, &[formula.clone()], &[], Some(past)),
            Ok(false)
        );
        assert_eq!(
            check_extension(&model, &[formula], &[], Some(past)),
            Ok(true)
        );
    }
}
