// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Semantic guidance by an interpretation (as Prover9's interpretations, here found by the search itself). A small
//! finite model of the input clauses outside the goal set orders the passive set of a `false` queue
//! (`Options::queues`), clauses false in it first. A clause derived from those inputs alone is true in the model, so
//! a false clause has a goal ancestor. The model only orders clauses: no step reads it and no certificate names it,
//! so a search with it derives only what a search without it may derive.
//!
//! The model is found by grounding the flat clauses of `fang_models::flatten` at domain sizes 2 up to the option's
//! bound, then 1, and solving each with the CDCL solver of `fang_models::sat` under a conflict budget. Budgets count
//! ground literals and conflicts, never time, so the same input finds the same model unless the search's own
//! deadline passes first.

use crate::clause::{Atom, Lit};
use crate::term::{Bank, Head, TermId};
use fang_models::clausify::Literal as ModelLiteral;
use fang_models::flatten::{Flat, FlatClause};
use fang_models::problem::Term as ModelTerm;
use fang_models::sat::{self, Outcome, Solver};
use std::time::{Duration, Instant};

/// Separate bounds on ground literals and SAT variables for each domain size.
/// A predicate can repeat the same variable in many argument positions.
const GROUND_LITERALS: u64 = 400_000;
/// Conflicts the solver may use at one domain size.
const CONFLICTS: u64 = 2_000;
/// Steps charged per conflict, beside one step per ground literal.
const CONFLICT_STEPS: u64 = 100;
/// Ground instances of a clause evaluated at most; a clause with more is not classified.
pub const EVALUATIONS: u64 = 1024;

/// A finite interpretation of the search's function and predicate symbols over elements `0..size`.
#[derive(Clone, Debug)]
pub struct Interpretation {
    pub size: u32,
    /// Bank symbols below this are functions; a predicate's bank symbol is its number plus this.
    functions: u32,
    /// Row-major values of each function, first argument most significant; empty for a symbol no clause uses (its
    /// value is 0 everywhere).
    function_tables: Vec<Vec<u32>>,
    /// The same for each predicate; empty reads as false.
    predicate_tables: Vec<Vec<bool>>,
}

/// The interpretation found, if any, and the steps the search for it took (charged as work).
pub struct Found {
    pub interpretation: Option<Interpretation>,
    pub steps: u64,
}

fn model_term(term: &fang::syntax::Term) -> ModelTerm {
    match term {
        fang::syntax::Term::Var(variable) => ModelTerm::Var(*variable),
        fang::syntax::Term::Fun(symbol, arguments) => {
            ModelTerm::App(*symbol, arguments.iter().map(model_term).collect())
        }
    }
}

fn model_clause(clause: &fang_equality_inference_core::Clause) -> Vec<ModelLiteral> {
    clause
        .iter()
        .map(|literal| match &literal.atom {
            fang_equality_inference_core::Atom::Predicate(symbol, arguments) => {
                ModelLiteral::Predicate(
                    literal.positive,
                    *symbol,
                    arguments.iter().map(model_term).collect(),
                )
            }
            fang_equality_inference_core::Atom::Equal(left, right) => {
                ModelLiteral::Equal(literal.positive, model_term(left), model_term(right))
            }
        })
        .collect()
}

/// `size` to the power `exponent`, None past `u64`.
fn power(size: u32, exponent: usize) -> Option<u64> {
    (0..exponent).try_fold(1u64, |product, _| product.checked_mul(u64::from(size)))
}

/// The SAT variables of one domain size: the first variable of each used function's cells (one per argument tuple
/// and value) and of each used predicate's cells (one per tuple).
struct Layout {
    size: u32,
    functions: Vec<Option<u32>>,
    predicates: Vec<Option<u32>>,
    variables: u32,
}

impl Layout {
    fn new(
        size: u32,
        functions: &[usize],
        predicates: &[usize],
        used: &(Vec<bool>, Vec<bool>),
    ) -> Option<Self> {
        let mut next = 0u64;
        let mut place = |arity: usize, used: bool, per_tuple: u64| -> Option<Option<u32>> {
            if !used {
                return Some(None);
            }
            let start = next;
            next = next.checked_add(power(size, arity)?.checked_mul(per_tuple)?)?;
            (next <= GROUND_LITERALS && next <= u64::from(u32::MAX / 2))
                .then_some(Some(start as u32))
        };
        let function_starts = functions
            .iter()
            .zip(&used.0)
            .map(|(&arity, &used)| place(arity, used, u64::from(size)))
            .collect::<Option<Vec<_>>>()?;
        let predicate_starts = predicates
            .iter()
            .zip(&used.1)
            .map(|(&arity, &used)| place(arity, used, 1))
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            size,
            functions: function_starts,
            predicates: predicate_starts,
            variables: next as u32,
        })
    }

    fn tuple(&self, arguments: &[u32], assignment: &[u32]) -> u32 {
        arguments.iter().fold(0, |index, &variable| {
            index * self.size + assignment[variable as usize]
        })
    }
}

/// Symbols used by some flat clause: functions, then predicates.
fn used_symbols(
    clauses: &[FlatClause],
    functions: usize,
    predicates: usize,
) -> (Vec<bool>, Vec<bool>) {
    let mut used = (vec![false; functions], vec![false; predicates]);
    for clause in clauses {
        for literal in &clause.literals {
            match literal {
                Flat::Predicate { symbol, .. } => used.1[*symbol as usize] = true,
                Flat::Function { symbol, .. } => used.0[*symbol as usize] = true,
                Flat::Same { .. } => {}
            }
        }
    }
    used
}

/// Ground literals the instance of one size holds, None past `u64`.
fn ground_literals(layout: &Layout, functions: &[usize], clauses: &[FlatClause]) -> Option<u64> {
    let size = u64::from(layout.size);
    let mut total = 0u64;
    for (&arity, start) in functions.iter().zip(&layout.functions) {
        if start.is_some() {
            // Totality, and functionality as pairs.
            let per_tuple = size + size * size.saturating_sub(1);
            total = total.checked_add(power(layout.size, arity)?.checked_mul(per_tuple)?)?;
        }
    }
    for clause in clauses {
        let instances = power(layout.size, clause.variables as usize)?;
        total = total.checked_add(instances.checked_mul(clause.literals.len() as u64)?)?;
    }
    Some(total)
}

/// Find a model of `clauses` (input clauses over `functions` and `predicates`) at a domain size from 2 to `largest`,
/// then 1. Sizes whose instance passes `GROUND_LITERALS`, sizes without a model and sizes whose solver uses
/// `CONFLICTS` are given up.
pub fn find(
    clauses: &[&fang_equality_inference_core::Clause],
    functions: &[usize],
    predicates: &[usize],
    largest: u32,
    deadline: Option<Instant>,
) -> Found {
    let mut found = Found {
        interpretation: None,
        steps: 0,
    };
    if largest == 0 {
        return found;
    }
    let flat: Vec<FlatClause> = clauses
        .iter()
        .filter_map(|clause| fang_models::flatten::flatten(&model_clause(clause)))
        .collect();
    found.steps += flat
        .iter()
        .map(|clause| clause.literals.len() as u64)
        .sum::<u64>();
    let used = used_symbols(&flat, functions.len(), predicates.len());
    let deadline = deadline.unwrap_or_else(|| Instant::now() + Duration::from_secs(3600));
    for size in (2..=largest).chain(1..=1) {
        if crate::portfolio::cancelled() || Instant::now() >= deadline {
            break;
        }
        let Some(layout) = Layout::new(size, functions, predicates, &used) else {
            continue;
        };
        if ground_literals(&layout, functions, &flat).is_none_or(|count| count > GROUND_LITERALS) {
            continue;
        }
        let (solver, literals) = ground(&layout, functions, &flat);
        found.steps += literals;
        let Some(mut solver) = solver else {
            continue;
        };
        let outcome = solver.solve_limited(deadline, CONFLICTS);
        found.steps += solver.conflicts * CONFLICT_STEPS;
        if outcome == Outcome::Satisfiable {
            found.interpretation = Some(extract(&layout, functions, predicates, &solver));
            return found;
        }
    }
    found
}

/// The ground instance of one size: totality and functionality of every used function, the constants ordered to
/// break the symmetry of renaming elements, and every clause over every assignment. None when a ground clause is
/// empty (no model at this size). Also returns the ground literals added.
fn ground(layout: &Layout, functions: &[usize], clauses: &[FlatClause]) -> (Option<Solver>, u64) {
    let size = layout.size;
    let mut solver = Solver::new(layout.variables as usize);
    let mut literals = 0u64;
    let mut constant = 0u32;
    for (&arity, start) in functions.iter().zip(&layout.functions) {
        let Some(start) = *start else {
            continue;
        };
        let tuples = power(size, arity).unwrap_or(0) as u32;
        for tuple in 0..tuples {
            let cell = start + tuple * size;
            let every: Vec<sat::Lit> = (0..size).map(|value| sat::positive(cell + value)).collect();
            literals += every.len() as u64;
            solver.add_clause(&every);
            for first in 0..size {
                for second in first + 1..size {
                    literals += 2;
                    solver.add_clause(&[sat::negative(cell + first), sat::negative(cell + second)]);
                }
            }
        }
        // The k-th constant takes a value at most k: renaming the elements in the order constants first name them
        // turns any model into one of this form.
        if arity == 0 {
            for value in constant + 1..size {
                literals += 1;
                solver.add_clause(&[sat::negative(start + value)]);
            }
            constant += 1;
        }
    }
    let mut assignment: Vec<u32> = Vec::new();
    let mut ground: Vec<sat::Lit> = Vec::new();
    for clause in clauses {
        let variables = clause.variables as usize;
        assignment.clear();
        assignment.resize(variables, 0);
        loop {
            ground.clear();
            let mut satisfied = false;
            for literal in &clause.literals {
                match literal {
                    Flat::Predicate {
                        positive,
                        symbol,
                        arguments,
                    } => {
                        let start = layout.predicates[*symbol as usize].expect("used predicate");
                        let variable = start + layout.tuple(arguments, &assignment);
                        ground.push(if *positive {
                            sat::positive(variable)
                        } else {
                            sat::negative(variable)
                        });
                    }
                    Flat::Function {
                        positive,
                        symbol,
                        arguments,
                        value,
                    } => {
                        let start = layout.functions[*symbol as usize].expect("used function");
                        let variable = start
                            + layout.tuple(arguments, &assignment) * size
                            + assignment[*value as usize];
                        ground.push(if *positive {
                            sat::positive(variable)
                        } else {
                            sat::negative(variable)
                        });
                    }
                    Flat::Same {
                        positive,
                        left,
                        right,
                    } => {
                        if (assignment[*left as usize] == assignment[*right as usize]) == *positive
                        {
                            satisfied = true;
                            break;
                        }
                    }
                }
            }
            if !satisfied {
                if ground.is_empty() {
                    return (None, literals);
                }
                literals += ground.len() as u64;
                solver.add_clause(&ground);
            }
            // The next assignment, the last variable fastest.
            let mut position = variables;
            loop {
                if position == 0 {
                    break;
                }
                position -= 1;
                assignment[position] += 1;
                if assignment[position] < size {
                    break;
                }
                assignment[position] = 0;
            }
            if assignment.iter().all(|&value| value == 0) {
                break;
            }
        }
    }
    (Some(solver), literals)
}

fn extract(
    layout: &Layout,
    functions: &[usize],
    predicates: &[usize],
    solver: &Solver,
) -> Interpretation {
    let size = layout.size;
    let function_tables = functions
        .iter()
        .zip(&layout.functions)
        .map(|(&arity, start)| match *start {
            None => Vec::new(),
            Some(start) => (0..power(size, arity).unwrap_or(0) as u32)
                .map(|tuple| {
                    (0..size)
                        .find(|&value| solver.model_value(start + tuple * size + value))
                        .unwrap_or(0)
                })
                .collect(),
        })
        .collect();
    let predicate_tables = predicates
        .iter()
        .zip(&layout.predicates)
        .map(|(&arity, start)| match *start {
            None => Vec::new(),
            Some(start) => (0..power(size, arity).unwrap_or(0) as u32)
                .map(|tuple| solver.model_value(start + tuple))
                .collect(),
        })
        .collect();
    Interpretation {
        size,
        functions: functions.len() as u32,
        function_tables,
        predicate_tables,
    }
}

impl Interpretation {
    /// Symbols used only in goals have empty tables. Their arity can exceed
    /// what fits in a row-major index, so return the default before indexing.
    fn lookup<T: Copy>(
        &self,
        table: &[T],
        bank: &Bank,
        term: TermId,
        variables: &[u32],
        assignment: &[u32],
    ) -> Option<T> {
        if table.is_empty() {
            return None;
        }
        let index = bank.args(term).iter().fold(0usize, |index, &argument| {
            index * self.size as usize + self.value(bank, argument, variables, assignment) as usize
        });
        table.get(index).copied()
    }

    /// The value of `term` under `assignment`, which gives the element of each variable in `variables`.
    fn value(&self, bank: &Bank, term: TermId, variables: &[u32], assignment: &[u32]) -> u32 {
        match bank.head(term) {
            Head::Var(variable) => {
                let position = variables
                    .iter()
                    .position(|&seen| seen == variable)
                    .expect("collected variable");
                assignment[position]
            }
            Head::Sym(symbol) => self
                .function_tables
                .get(symbol as usize)
                .and_then(|table| self.lookup(table, bank, term, variables, assignment))
                .unwrap_or(0),
        }
    }

    fn holds(&self, bank: &Bank, literal: Lit, variables: &[u32], assignment: &[u32]) -> bool {
        let truth = match literal.atom {
            Atom::Eq(left, right) => {
                self.value(bank, left, variables, assignment)
                    == self.value(bank, right, variables, assignment)
            }
            Atom::Pred(atom) => match bank.head(atom) {
                Head::Sym(symbol) if symbol >= self.functions => self
                    .predicate_tables
                    .get((symbol - self.functions) as usize)
                    .and_then(|table| self.lookup(table, bank, atom, variables, assignment))
                    .unwrap_or(false),
                _ => false,
            },
        };
        truth == literal.positive
    }

    /// Whether some ground instance of the clause makes every literal false: Some(true) when the clause is false in
    /// the interpretation, Some(false) when it is true, None when it has more than `EVALUATIONS` instances. Also
    /// returns the literal evaluations made.
    pub fn falsified(
        &self,
        bank: &Bank,
        lits: &[Lit],
        variables: &mut Vec<u32>,
    ) -> (Option<bool>, u64) {
        fn collect(bank: &Bank, term: TermId, variables: &mut Vec<u32>) {
            match bank.head(term) {
                Head::Var(variable) => {
                    if !variables.contains(&variable) {
                        variables.push(variable);
                    }
                }
                Head::Sym(_) => {
                    if !bank.ground(term) {
                        for &argument in bank.args(term) {
                            collect(bank, argument, variables);
                        }
                    }
                }
            }
        }
        variables.clear();
        for literal in lits {
            let (left, right) = crate::clause::atom_terms(literal.atom);
            collect(bank, left, variables);
            if let Some(right) = right {
                collect(bank, right, variables);
            }
        }
        if power(self.size, variables.len()).is_none_or(|instances| instances > EVALUATIONS) {
            return (None, 1);
        }
        let mut assignment = vec![0u32; variables.len()];
        let mut steps = 0u64;
        loop {
            let mut true_literal = false;
            for &literal in lits {
                steps += 1;
                if self.holds(bank, literal, variables, &assignment) {
                    true_literal = true;
                    break;
                }
            }
            if !true_literal {
                return (Some(true), steps);
            }
            let mut position = assignment.len();
            loop {
                if position == 0 {
                    break;
                }
                position -= 1;
                assignment[position] += 1;
                if assignment[position] < self.size {
                    break;
                }
                assignment[position] = 0;
            }
            if assignment.iter().all(|&value| value == 0) {
                return (Some(false), steps);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_bounds_predicate_cells_before_allocating_the_solver() {
        let used = (vec![], vec![true]);
        // A single repeated variable produces two instances but needs 2^30 cells.
        assert!(Layout::new(2, &[], &[30], &used).is_none());
        let pair = (vec![], vec![true, true]);
        assert!(Layout::new(2, &[], &[18, 18], &pair).is_none());
        assert_eq!(
            Layout::new(2, &[], &[18], &used).unwrap().variables,
            1 << 18
        );
    }

    #[test]
    fn unused_high_arity_symbols_keep_their_defaults() {
        let guide = Interpretation {
            size: 2,
            functions: 1,
            function_tables: vec![vec![]],
            predicate_tables: vec![vec![]],
        };
        let mut bank = Bank::new();
        let x = bank.var(0);
        let args = vec![x; usize::BITS as usize + 1];
        let f = bank.app(0, &args);
        let p = bank.app(1, &args);
        assert_eq!(guide.value(&bank, f, &[0], &[1]), 0);
        for positive in [false, true] {
            let literal = Lit {
                positive,
                atom: Atom::Pred(p),
            };
            assert_eq!(guide.holds(&bank, literal, &[0], &[1]), !positive);
        }
    }
}
