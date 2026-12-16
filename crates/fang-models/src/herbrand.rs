// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The least Herbrand model of a Horn clausal form without equality, built by forward chaining to a fixpoint and
//! written as a model certificate with sparse tables. It applies when every clause has at most one positive literal and
//! every variable of that literal occurs in a negative literal (range restriction). The domain is the ground terms
//! reached and one junk element; a function maps its arguments to the term they form when that term was reached and to
//! the junk element otherwise, so a constant the chaining never reaches, such as a Skolem constant of a negative clause,
//! is the junk element, and a model with no reached term has the junk element alone; a predicate holds on the facts
//! derived. Range
//! restriction makes this a model of the clausal form: an assignment that makes every negative literal of a clause true
//! sends its terms to reached terms, so it is an instance the forward chaining matched, and the head was derived. The
//! model is a candidate only; the Lean model checker decides it against the original input.
//!
//! Nothing is written that the checker would refuse for its resource bounds: at most `MAXIMUM_DOMAIN` elements, at
//! most `MAXIMUM_CELLS` cells per function table, the certificate byte and cell bounds of `certificate`, and an
//! estimate of the checker's entry-driven work (`ModelJoin.lean`) below `JOIN_STEPS`. A predicate table past the cell
//! bound is written in the entries layout (`ModelJoinTables.lean`) when its arity and tuple count are within that
//! layout's bounds. A candidate the checker refused for resources would end the command.

use crate::certificate::{MAXIMUM_BYTES, MAXIMUM_WRITTEN_CELLS, hex};
use crate::clausify::{self, Literal};
use crate::problem::{Formula, Problem, Term};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::time::Instant;

/// The checker's domain bound (`Model.defaultLimits.maximumDomain`).
pub const MAXIMUM_DOMAIN: usize = 256;

/// The checker's cell bound per table (`Model.defaultLimits.maximumCells`).
pub const MAXIMUM_CELLS: u128 = 1 << 40;

/// The bounds of the checker's entries layout (`maximumEntries` and `maximumEntryArity` of `ModelJoinTables.lean`).
pub const MAXIMUM_ENTRIES: usize = 65_536;
pub const MAXIMUM_ENTRY_ARITY: usize = 12;

/// Facts the forward chaining may derive.
pub const MAXIMUM_FACTS: usize = 1 << 21;

/// Half of the checker's step budget for the new check (`fastWork`, 153,589,175 steps).
pub const JOIN_STEPS: u64 = 76_794_587;

/// Matches between deadline checks.
const DEADLINE_STRIDE: u64 = 4096;

/// A built model: its domain size, certificate and what the chaining did.
#[derive(Debug)]
pub struct Built {
    pub size: u32,
    pub text: String,
    pub facts: usize,
    pub rounds: usize,
    pub estimate: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Pattern {
    Var(usize),
    App(u32, Vec<Pattern>),
}

#[derive(Clone, Debug)]
struct Atom {
    predicate: u32,
    arguments: Vec<Pattern>,
}

#[derive(Clone, Debug)]
struct Rule {
    body: Vec<Atom>,
    head: Option<Atom>,
    variables: usize,
}

fn pattern(term: &Term, variables: &mut Vec<u32>) -> Pattern {
    match term {
        Term::Var(variable) => {
            let index = match variables.iter().position(|item| item == variable) {
                Some(index) => index,
                None => {
                    variables.push(*variable);
                    variables.len() - 1
                }
            };
            Pattern::Var(index)
        }
        Term::App(symbol, arguments) => Pattern::App(
            *symbol,
            arguments
                .iter()
                .map(|argument| pattern(argument, variables))
                .collect(),
        ),
    }
}

fn pattern_variables(pattern: &Pattern, output: &mut HashSet<usize>) {
    match pattern {
        Pattern::Var(index) => {
            output.insert(*index);
        }
        Pattern::App(_, arguments) => arguments
            .iter()
            .for_each(|argument| pattern_variables(argument, output)),
    }
}

/// The rule of a Horn, range-restricted clause without equality, or why the clause has none.
fn rule(clause: &[Literal]) -> Result<Rule, &'static str> {
    let mut variables = Vec::new();
    let mut body = Vec::new();
    let mut head = None;
    for literal in clause {
        match literal {
            Literal::Equal(..) => return Err("equality"),
            Literal::Predicate(positive, predicate, arguments) => {
                let atom = Atom {
                    predicate: *predicate,
                    arguments: arguments
                        .iter()
                        .map(|argument| pattern(argument, &mut variables))
                        .collect(),
                };
                if *positive {
                    if head.is_some() {
                        return Err("not Horn");
                    }
                    head = Some(atom);
                } else {
                    body.push(atom);
                }
            }
        }
    }
    if let Some(head) = &head {
        let mut bound = HashSet::new();
        for atom in &body {
            atom.arguments
                .iter()
                .for_each(|argument| pattern_variables(argument, &mut bound));
        }
        let mut used = HashSet::new();
        head.arguments
            .iter()
            .for_each(|argument| pattern_variables(argument, &mut used));
        if !used.is_subset(&bound) {
            return Err("not range-restricted");
        }
    }
    Ok(Rule {
        body,
        head,
        variables: variables.len(),
    })
}

/// Ground terms by number; each is its symbol and the numbers of its arguments.
struct Terms {
    nodes: Vec<(u32, Vec<u32>)>,
    index: HashMap<(u32, Vec<u32>), u32>,
    limit: usize,
}

impl Terms {
    fn intern(&mut self, symbol: u32, arguments: Vec<u32>) -> Result<u32, &'static str> {
        let key = (symbol, arguments);
        if let Some(&found) = self.index.get(&key) {
            return Ok(found);
        }
        if self.nodes.len() >= self.limit {
            return Err("domain");
        }
        let number = self.nodes.len() as u32;
        self.nodes.push(key.clone());
        self.index.insert(key, number);
        Ok(number)
    }
}

/// The facts of each predicate in derivation order, and the set of all facts.
struct Facts {
    rows: Vec<Vec<Vec<u32>>>,
    known: HashSet<(u32, Vec<u32>)>,
}

/// The chaining state shared by the joins.
struct Chaining<'a> {
    terms: &'a mut Terms,
    facts: &'a Facts,
    deadline: Instant,
    matches: u64,
}

impl Chaining<'_> {
    fn tick(&mut self) -> Result<(), &'static str> {
        self.matches += 1;
        if self.matches.is_multiple_of(DEADLINE_STRIDE) && crate::cli_io::past(self.deadline) {
            return Err("time");
        }
        Ok(())
    }
}

/// Match a pattern against an element, extending the binding; the trail records the variables bound.
fn matches(
    pattern: &Pattern,
    element: u32,
    terms: &Terms,
    binding: &mut [Option<u32>],
    trail: &mut Vec<usize>,
) -> bool {
    match pattern {
        Pattern::Var(index) => match binding[*index] {
            Some(value) => value == element,
            None => {
                binding[*index] = Some(element);
                trail.push(*index);
                true
            }
        },
        Pattern::App(symbol, arguments) => {
            let (found, values) = &terms.nodes[element as usize];
            found == symbol
                && values.len() == arguments.len()
                && arguments
                    .iter()
                    .zip(values)
                    .all(|(argument, &value)| matches(argument, value, terms, binding, trail))
        }
    }
}

fn undo(binding: &mut [Option<u32>], trail: &mut Vec<usize>, mark: usize) {
    while trail.len() > mark {
        let index = trail.pop().unwrap();
        binding[index] = None;
    }
}

fn instantiate(
    pattern: &Pattern,
    binding: &[Option<u32>],
    terms: &mut Terms,
) -> Result<u32, &'static str> {
    match pattern {
        Pattern::Var(index) => binding[*index].ok_or("unbound head variable"),
        Pattern::App(symbol, arguments) => {
            let mut values = Vec::with_capacity(arguments.len());
            for argument in arguments {
                values.push(instantiate(argument, binding, terms)?);
            }
            terms.intern(*symbol, values)
        }
    }
}

/// What a complete match of a rule's body is passed to.
type Complete<'a> = dyn FnMut(&mut Chaining, &[Option<u32>]) -> Result<(), &'static str> + 'a;

/// Every match of a rule's body in which atom `delta` takes a fact of `ranges[delta]` and atom `j` one of `ranges[j]`;
/// each complete match is passed to `found`. Atom `delta` is matched first.
#[allow(clippy::too_many_arguments)]
fn join(
    rule: &Rule,
    order: &[usize],
    depth: usize,
    ranges: &[(usize, usize)],
    state: &mut Chaining,
    binding: &mut [Option<u32>],
    trail: &mut Vec<usize>,
    found: &mut Complete,
) -> Result<(), &'static str> {
    if depth == order.len() {
        return found(state, binding);
    }
    let position = order[depth];
    let atom = &rule.body[position];
    let (start, end) = ranges[position];
    for row in start..end {
        state.tick()?;
        let mark = trail.len();
        let fact = &state.facts.rows[atom.predicate as usize][row];
        let fits = atom
            .arguments
            .iter()
            .zip(fact)
            .all(|(argument, &value)| matches(argument, value, state.terms, binding, trail));
        if fits {
            join(rule, order, depth + 1, ranges, state, binding, trail, found)?;
        }
        undo(binding, trail, mark);
    }
    Ok(())
}

/// The least Herbrand model of the clausal form of `formulas`, written for the symbols the checker's coverage rule
/// requires, or why none is written.
pub fn build(
    problem: &Problem,
    formulas: &[Formula],
    used_functions: &BTreeSet<u32>,
    used_predicates: &BTreeSet<u32>,
    distribution_bound: usize,
    deadline: Instant,
) -> Result<Built, &'static str> {
    if !problem.objects.is_empty() {
        return Err("distinct objects");
    }
    let function_arities: Vec<usize> = problem.functions.iter().map(|item| item.arity).collect();
    let predicate_arities: Vec<usize> = problem.predicates.iter().map(|item| item.arity).collect();
    let (clauses, signature) = clausify::clausify(
        formulas,
        &function_arities,
        &predicate_arities,
        distribution_bound,
    );
    let mut rules = Vec::with_capacity(clauses.len());
    for clause in &clauses {
        rules.push(rule(clause)?);
    }
    if rules
        .iter()
        .any(|rule| rule.body.is_empty() && rule.head.is_none())
    {
        return Err("empty clause");
    }
    let mut terms = Terms {
        nodes: Vec::new(),
        index: HashMap::new(),
        // One element is kept for the junk element.
        limit: MAXIMUM_DOMAIN - 1,
    };
    // Every constant of the statements is an element, reached or not.
    for &symbol in used_functions {
        if problem.functions[symbol as usize].arity == 0 {
            terms.intern(symbol, Vec::new())?;
        }
    }
    let mut facts = Facts {
        rows: vec![Vec::new(); signature.predicates.len()],
        known: HashSet::new(),
    };
    // Round 0: the facts of the unit clauses, which range restriction makes ground.
    let mut fresh: Vec<(u32, Vec<u32>)> = Vec::new();
    for rule in rules.iter().filter(|rule| rule.body.is_empty()) {
        let head = rule.head.as_ref().expect("a nonempty clause");
        let binding = vec![None; rule.variables];
        let mut values = Vec::with_capacity(head.arguments.len());
        for argument in &head.arguments {
            values.push(instantiate(argument, &binding, &mut terms)?);
        }
        if facts.known.insert((head.predicate, values.clone())) {
            fresh.push((head.predicate, values));
        }
    }
    let mut old_end = vec![0usize; facts.rows.len()];
    let mut rounds = 0usize;
    let mut matches_total = 0u64;
    loop {
        for (predicate, values) in fresh.drain(..) {
            facts.rows[predicate as usize].push(values);
        }
        if facts.known.len() > MAXIMUM_FACTS {
            return Err("facts");
        }
        let delta_end: Vec<usize> = facts.rows.iter().map(Vec::len).collect();
        if delta_end == old_end {
            break;
        }
        rounds += 1;
        let mut derived: Vec<(u32, Vec<u32>)> = Vec::new();
        let mut seen: HashSet<(u32, Vec<u32>)> = HashSet::new();
        for rule in rules.iter().filter(|rule| !rule.body.is_empty()) {
            for delta in 0..rule.body.len() {
                let predicate = rule.body[delta].predicate as usize;
                if old_end[predicate] == delta_end[predicate] {
                    continue;
                }
                let ranges: Vec<(usize, usize)> = rule
                    .body
                    .iter()
                    .enumerate()
                    .map(|(position, atom)| {
                        let predicate = atom.predicate as usize;
                        match position.cmp(&delta) {
                            std::cmp::Ordering::Less => (0, old_end[predicate]),
                            std::cmp::Ordering::Equal => (old_end[predicate], delta_end[predicate]),
                            std::cmp::Ordering::Greater => (0, delta_end[predicate]),
                        }
                    })
                    .collect();
                let order: Vec<usize> = std::iter::once(delta)
                    .chain((0..rule.body.len()).filter(|&position| position != delta))
                    .collect();
                let mut binding = vec![None; rule.variables];
                let mut trail = Vec::new();
                let mut state = Chaining {
                    terms: &mut terms,
                    facts: &facts,
                    deadline,
                    matches: matches_total,
                };
                let mut found =
                    |state: &mut Chaining, binding: &[Option<u32>]| -> Result<(), &'static str> {
                        let Some(head) = &rule.head else {
                            return Err("a negative clause fails in the least model");
                        };
                        let mut values = Vec::with_capacity(head.arguments.len());
                        for argument in &head.arguments {
                            values.push(instantiate(argument, binding, state.terms)?);
                        }
                        let key = (head.predicate, values);
                        if !state.facts.known.contains(&key) && seen.insert(key.clone()) {
                            derived.push(key);
                        }
                        Ok(())
                    };
                join(
                    rule,
                    &order,
                    0,
                    &ranges,
                    &mut state,
                    &mut binding,
                    &mut trail,
                    &mut found,
                )?;
                matches_total = state.matches;
            }
        }
        old_end = delta_end;
        for key in derived {
            facts.known.insert(key.clone());
            fresh.push(key);
        }
    }
    let estimate = join_estimate(&rules, &mut terms, &facts, deadline)?;
    if estimate > JOIN_STEPS {
        return Err("check estimate");
    }
    let size = terms.nodes.len() + 1;
    let text = render(
        problem,
        &terms,
        &facts,
        size,
        used_functions,
        used_predicates,
    )?;
    Ok(Built {
        size: size as u32,
        text,
        facts: facts.known.len(),
        rounds,
        estimate,
    })
}

/// The checker's entry-driven work on the clausal form, as `ModelJoin.lean` counts it: each statement decodes the
/// entries of its guards, visits entries at each guard (scanning the tables its inversions read) and evaluates the clause at each complete match. An estimate
/// only; it decides whether a candidate is written.
fn join_estimate(
    rules: &[Rule],
    terms: &mut Terms,
    facts: &Facts,
    deadline: Instant,
) -> Result<u64, &'static str> {
    let mut total = 0u64;
    // The checker inverts the sparse table of a function applied in a guard; a visit scans those tables.
    let mut sizes: HashMap<u32, u64> = HashMap::new();
    for (symbol, arguments) in &terms.nodes {
        if !arguments.is_empty() {
            *sizes.entry(*symbol).or_default() += 1;
        }
    }
    for rule in rules {
        let decoded: u64 = rule
            .body
            .iter()
            .map(|atom| {
                facts.rows[atom.predicate as usize].len() as u64 * (1 + atom.arguments.len() as u64)
            })
            .sum();
        let ranges: Vec<(usize, usize)> = rule
            .body
            .iter()
            .map(|atom| (0, facts.rows[atom.predicate as usize].len()))
            .collect();
        let order: Vec<usize> = (0..rule.body.len()).collect();
        let mut binding = vec![None; rule.variables];
        let mut trail = Vec::new();
        let mut state = Chaining {
            terms,
            facts,
            deadline,
            matches: 0,
        };
        let visit = 1 + rule
            .body
            .iter()
            .map(|atom| {
                atom.arguments
                    .iter()
                    .map(|argument| inversion_cost(argument, &sizes))
                    .sum::<u64>()
            })
            .max()
            .unwrap_or(0);
        let literals = rule.body.len() as u64 + u64::from(rule.head.is_some()) + 1;
        let mut leaves = 0u64;
        let mut count = |_: &mut Chaining, _: &[Option<u32>]| -> Result<(), &'static str> {
            leaves += 1;
            if leaves > JOIN_STEPS {
                return Err("check estimate");
            }
            Ok(())
        };
        join(
            rule,
            &order,
            0,
            &ranges,
            &mut state,
            &mut binding,
            &mut trail,
            &mut count,
        )?;
        total = total
            .saturating_add(decoded)
            .saturating_add(state.matches.saturating_mul(visit))
            .saturating_add(leaves.saturating_mul(2 * literals));
        if total > JOIN_STEPS {
            return Err("check estimate");
        }
    }
    Ok(total)
}

/// Table entries the checker may scan to invert the function applications of a pattern.
fn inversion_cost(pattern: &Pattern, sizes: &HashMap<u32, u64>) -> u64 {
    match pattern {
        Pattern::Var(_) => 0,
        Pattern::App(symbol, arguments) => {
            let own = if arguments.is_empty() {
                0
            } else {
                sizes.get(symbol).copied().unwrap_or(0)
            };
            own + arguments
                .iter()
                .map(|argument| inversion_cost(argument, sizes))
                .sum::<u64>()
        }
    }
}

fn cells(size: usize, arity: usize) -> u128 {
    let mut product = 1u128;
    for _ in 0..arity {
        product = product.saturating_mul(size as u128);
        if product > MAXIMUM_CELLS {
            return product;
        }
    }
    product
}

/// The certificate: constants dense, other functions sparse with the junk element as default, predicates of arity 0
/// dense and the others sparse with default false.
fn render(
    problem: &Problem,
    terms: &Terms,
    facts: &Facts,
    size: usize,
    used_functions: &BTreeSet<u32>,
    used_predicates: &BTreeSet<u32>,
) -> Result<String, &'static str> {
    let mut output = format!("fang-model 1\ndomain {size}\n");
    let mut written = 0usize;
    let mut by_symbol: HashMap<u32, Vec<u32>> = HashMap::new();
    for (number, (symbol, _)) in terms.nodes.iter().enumerate() {
        by_symbol.entry(*symbol).or_default().push(number as u32);
    }
    for &symbol in used_functions {
        let entry = &problem.functions[symbol as usize];
        if cells(size, entry.arity) > MAXIMUM_CELLS {
            return Err("cells");
        }
        let members = by_symbol.get(&symbol).map(Vec::as_slice).unwrap_or(&[]);
        if entry.arity == 0 {
            let value = members.first().ok_or("missing constant")?;
            writeln!(output, "function {} 0 dense {value}", hex(&entry.name)).unwrap();
            written += 1;
        } else {
            write!(
                output,
                "function {} {} sparse {} {}",
                hex(&entry.name),
                entry.arity,
                size - 1,
                members.len()
            )
            .unwrap();
            for &member in members {
                for argument in &terms.nodes[member as usize].1 {
                    write!(output, " {argument}").unwrap();
                }
                write!(output, " {member}").unwrap();
            }
            output.push('\n');
            written += members.len();
        }
        if written > MAXIMUM_WRITTEN_CELLS || output.len() > MAXIMUM_BYTES {
            return Err("certificate size");
        }
    }
    for &symbol in used_predicates {
        let entry = &problem.predicates[symbol as usize];
        let rows = &facts.rows[symbol as usize];
        // Past the cell bound, a predicate is written by its entries when the entries layout's bounds allow it.
        let listed = cells(size, entry.arity) > MAXIMUM_CELLS;
        if listed && (entry.arity > MAXIMUM_ENTRY_ARITY || rows.len() > MAXIMUM_ENTRIES) {
            return Err("cells");
        }
        if entry.arity == 0 {
            writeln!(
                output,
                "predicate {} 0 dense {}",
                hex(&entry.name),
                usize::from(!rows.is_empty())
            )
            .unwrap();
            written += 1;
        } else {
            write!(
                output,
                "predicate {} {} {} {}",
                hex(&entry.name),
                entry.arity,
                if listed { "entries" } else { "sparse 0" },
                rows.len()
            )
            .unwrap();
            for row in rows {
                for value in row {
                    write!(output, " {value}").unwrap();
                }
            }
            output.push('\n');
            written += rows.len();
        }
        if written > MAXIMUM_WRITTEN_CELLS || output.len() > MAXIMUM_BYTES {
            return Err("certificate size");
        }
    }
    output.push_str("end\n");
    if output.len() > MAXIMUM_BYTES {
        return Err("certificate size");
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::problem::{self, Task};
    use fang_tptp_coverage_candidate::Root;
    use std::time::Duration;

    fn built(text: &str) -> Result<Built, &'static str> {
        let problem = problem::load(vec![(
            Root::Base,
            "input.p".into(),
            text.as_bytes().to_vec(),
        )])
        .expect("input");
        let (formulas, _) = problem::task_formulas(&problem, Task::All).expect("task");
        let (functions, predicates) = problem::used_symbols(&problem);
        build(
            &problem,
            &formulas,
            &functions,
            &predicates,
            32,
            Instant::now() + Duration::from_secs(10),
        )
    }

    #[test]
    fn a_chain_reaches_its_fixpoint() {
        let model = built(
            "cnf(a,axiom,p(a)).\ncnf(b,axiom,~p(X) | q(X,f(X))).\ncnf(c,axiom,~q(X,Y) | r(Y)).\ncnf(d,axiom,~r(a)).\n",
        )
        .expect("model");
        // Elements: a (0), f(a) (1) and the junk element (2).
        assert_eq!(model.size, 3);
        assert_eq!(model.facts, 3);
        assert_eq!(
            model.text,
            "fang-model 1\ndomain 3\nfunction 61 0 dense 0\nfunction 66 1 sparse 2 1 0 1\npredicate 70 1 sparse 0 1 0\n\
             predicate 71 2 sparse 0 1 0 1\npredicate 72 1 sparse 0 1 1\nend\n"
        );
    }

    #[test]
    fn two_body_atoms_join_on_a_shared_variable() {
        let model = built(
            "cnf(a,axiom,e(a,b)).\ncnf(b,axiom,e(b,c)).\ncnf(t,axiom,~e(X,Y) | ~e(Y,Z) | e(X,Z)).\n",
        )
        .expect("model");
        // a, b, c and the junk element.
        assert_eq!(model.size, 4);
        // e(a,b), e(b,c), e(a,c).
        assert_eq!(model.facts, 3);
        assert!(
            model
                .text
                .contains("predicate 65 2 sparse 0 3 0 1 1 2 0 2\n")
        );
    }

    #[test]
    fn a_skolem_witness_is_an_element_without_a_table() {
        let model = built("fof(a,axiom,p(a)).\nfof(b,axiom,![X]:(p(X) => ?[Y]: q(X,Y))).\n")
            .expect("model");
        // a, the witness of a, and the junk element for the Skolem function; no table for the Skolem symbol.
        assert_eq!(model.size, 3);
        assert_eq!(model.text.lines().count(), 6);
        assert!(model.text.contains("predicate 71 2 sparse 0 1 0 1\n"));
    }

    #[test]
    fn refusals() {
        assert_eq!(
            built("cnf(a,axiom,p(a) | q(a)).\n").unwrap_err(),
            "not Horn"
        );
        assert_eq!(built("cnf(a,axiom,a = b).\n").unwrap_err(), "equality");
        assert_eq!(
            built("cnf(a,axiom,~p(X) | q(X,Y)).\ncnf(b,axiom,p(a)).\n").unwrap_err(),
            "not range-restricted"
        );
        assert_eq!(
            built("cnf(a,axiom,p(a)).\ncnf(b,axiom,~p(a)).\n").unwrap_err(),
            "a negative clause fails in the least model"
        );
        // An infinite least model stops at the domain bound.
        assert_eq!(
            built("cnf(a,axiom,p(o)).\ncnf(b,axiom,~p(X) | p(s(X))).\n").unwrap_err(),
            "domain"
        );
        assert_eq!(built("fof(a,axiom,$false).\n").unwrap_err(), "empty clause");
    }

    #[test]
    fn tables_past_the_cell_bound() {
        // 30 constants: a 9-ary predicate has 30^9 cells, past 2^40, and is written by its entries.
        let mut constants = String::new();
        for index in 0..30 {
            writeln!(constants, "cnf(c{index},axiom,c(k{index})).").unwrap();
        }
        let nine = "k0,k1,k2,k3,k4,k5,k6,k7,k8";
        let model = built(&format!("{constants}cnf(w,axiom,w({nine})).\n")).expect("model");
        assert!(
            model
                .text
                .contains("predicate 77 9 entries 1 0 1 2 3 4 5 6 7 8\n")
        );
        // A predicate past the entries layout's arity bound is refused.
        let thirteen = format!("{nine},k0,k1,k2,k3");
        assert_eq!(
            built(&format!("{constants}cnf(w,axiom,w({thirteen})).\n")).unwrap_err(),
            "cells"
        );
        // A function table keeps the cell bound.
        assert_eq!(
            built(&format!("{constants}cnf(w,axiom,c(g({nine}))).\n")).unwrap_err(),
            "cells"
        );
    }
}
