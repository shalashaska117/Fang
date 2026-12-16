// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Model-guided instantiation for function-free clauses whose full grounding exceeds the static
//! bounds. Instances are added only when the current candidate model falsifies them, so a
//! refutation cites a subset of the instances `ground` would list, in the same form, and a
//! model is returned only when no instance of any clause is false in it.
use crate::{GroundAtom, GroundClause, Grounded, Limits, Refusal, cdcl, rup, theory};
use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause};
use std::collections::{BTreeMap, BTreeSet};

/// Violating instances taken from one clause in one round.
pub const PER_CLAUSE: usize = 8;

/// The result of instantiation.
pub enum Outcome {
    Refutation {
        grounded: Grounded,
        proof: rup::Refutation,
        lemmas: Vec<theory::Lemma>,
    },
    Model {
        grounded: Grounded,
        values: Vec<bool>,
        classes: Vec<u32>,
    },
}

struct Instantiator<'a> {
    clauses: &'a [Clause],
    /// Distinct variable IDs of each clause, ascending.
    variables: Vec<Vec<u32>>,
    limits: &'a Limits,
    grounded: Grounded,
    atom_ids: BTreeMap<GroundAtom, u32>,
    seen: BTreeSet<(usize, Vec<u32>)>,
    stored_literals: usize,
    operations: usize,
}

impl Instantiator<'_> {
    fn tick(&mut self) -> Result<(), Refusal> {
        if self.operations >= self.limits.operations {
            return Err(Refusal::Resource("grounding operations"));
        }
        self.operations += 1;
        if self.operations.is_multiple_of(256)
            && self.limits.deadline.is_some_and(fang_models::cli_io::past)
        {
            return Err(Refusal::Resource("deadline"));
        }
        Ok(())
    }

    /// Adds the instance of clause `input` that maps its i-th variable to `values[i]`. Returns
    /// false when this instance was already considered.
    fn add(&mut self, input: usize, values: &[u32]) -> Result<bool, Refusal> {
        if !self.seen.insert((input, values.to_vec())) {
            return Ok(false);
        }
        if self.grounded.instances >= self.limits.instances {
            return Err(Refusal::Resource("instances"));
        }
        self.grounded.instances += 1;
        let assignment: Vec<(u32, u32)> = self.variables[input]
            .iter()
            .copied()
            .zip(values.iter().copied())
            .collect();
        let mut literals = Vec::new();
        for literal in &self.clauses[input] {
            self.tick()?;
            if self.stored_literals.saturating_add(literals.len()) >= self.limits.literals {
                return Err(Refusal::Resource("literals"));
            }
            let (predicate, args): (u32, Vec<&Term>) = match &literal.atom {
                Atom::Predicate(predicate, args) => (*predicate, args.iter().collect()),
                Atom::Equal(left, right) => (u32::MAX, vec![left, right]),
            };
            let mut arguments = Vec::with_capacity(args.len());
            for term in args {
                arguments.push(match term {
                    Term::Fun(symbol, _) => *symbol,
                    Term::Var(variable) => {
                        let index = assignment
                            .binary_search_by_key(variable, |&(v, _)| v)
                            .map_err(|_| Refusal::Invalid("unassigned variable"))?;
                        assignment[index].1
                    }
                });
            }
            let atom = GroundAtom {
                predicate,
                arguments,
            };
            let id = if let Some(&id) = self.atom_ids.get(&atom) {
                id
            } else {
                if self.grounded.atoms.len() >= self.limits.atoms
                    || self.grounded.atoms.len() > (u32::MAX / 2) as usize
                {
                    return Err(Refusal::Resource("atoms"));
                }
                let id = self.grounded.atoms.len() as u32;
                self.grounded.atoms.push(atom.clone());
                self.atom_ids.insert(atom, id);
                id
            };
            literals.push(2 * id + u32::from(!literal.positive));
        }
        literals.sort_unstable();
        literals.dedup();
        if literals.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
            self.grounded.tautologies += 1;
        } else {
            self.stored_literals = self
                .stored_literals
                .checked_add(literals.len())
                .ok_or(Refusal::Resource("literal overflow"))?;
            self.grounded.clauses.push(GroundClause {
                input,
                assignment,
                literals,
            });
        }
        Ok(true)
    }
}

/// The finite interpretation `render` builds from a coherent assignment: constants map to their
/// classes, a predicate holds on a tuple of classes when a true atom has those classes, and is
/// false elsewhere.
struct Model {
    classes: Vec<u32>,
    /// The smallest constant of each class, in class order.
    representatives: Vec<u32>,
    true_cells: BTreeSet<(u32, Vec<u32>)>,
}

impl Model {
    fn new(atoms: &[GroundAtom], values: &[bool], classes: &[u32]) -> Result<Model, Refusal> {
        if atoms.len() != values.len() {
            return Err(Refusal::Invalid("assignment length"));
        }
        let count = classes.iter().max().map_or(0, |&c| c as usize + 1);
        let mut representatives = vec![u32::MAX; count];
        for (constant, &class) in classes.iter().enumerate() {
            let slot = &mut representatives[class as usize];
            if *slot == u32::MAX {
                *slot = constant as u32;
            }
        }
        if representatives.contains(&u32::MAX) {
            return Err(Refusal::Invalid("class without constant"));
        }
        let mut true_cells = BTreeSet::new();
        for (atom, &value) in atoms.iter().zip(values) {
            if atom.predicate != u32::MAX && value {
                let mut cell = Vec::with_capacity(atom.arguments.len());
                for &argument in &atom.arguments {
                    cell.push(
                        *classes
                            .get(argument as usize)
                            .ok_or(Refusal::Invalid("atom constant"))?,
                    );
                }
                true_cells.insert((atom.predicate, cell));
            }
        }
        Ok(Model {
            classes: classes.to_vec(),
            representatives,
            true_cells,
        })
    }

    fn class(&self, term: &Term, binding: &BTreeMap<u32, u32>) -> Option<u32> {
        match term {
            Term::Fun(symbol, _) => self.classes.get(*symbol as usize).copied(),
            Term::Var(variable) => binding
                .get(variable)
                .and_then(|&constant| self.classes.get(constant as usize).copied()),
        }
    }

    /// The literal's value once all its variables are bound; None while one is free.
    fn literal(
        &self,
        literal: &fang_equality_inference_core::Literal,
        binding: &BTreeMap<u32, u32>,
    ) -> Option<bool> {
        let holds = match &literal.atom {
            Atom::Equal(left, right) => self.class(left, binding)? == self.class(right, binding)?,
            Atom::Predicate(predicate, args) => {
                let mut cell = Vec::with_capacity(args.len());
                for term in args {
                    cell.push(self.class(term, binding)?);
                }
                self.true_cells.contains(&(*predicate, cell))
            }
        };
        Some(holds == literal.positive)
    }
}

fn literal_variables(literal: &fang_equality_inference_core::Literal) -> Vec<u32> {
    let terms: Vec<&Term> = match &literal.atom {
        Atom::Predicate(_, args) => args.iter().collect(),
        Atom::Equal(left, right) => vec![left, right],
    };
    let mut out: Vec<u32> = terms
        .into_iter()
        .filter_map(|term| match term {
            Term::Var(variable) => Some(*variable),
            Term::Fun(..) => None,
        })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// Up to `wanted` bindings of `variables` under which every literal of `component` is false.
fn falsify(
    model: &Model,
    component: &[&fang_equality_inference_core::Literal],
    variables: &[u32],
    wanted: usize,
    state: &mut Instantiator<'_>,
) -> Result<Vec<BTreeMap<u32, u32>>, Refusal> {
    let mut found = Vec::new();
    if variables.is_empty() {
        return Ok(found);
    }
    // completing[d]: the literals whose last variable in this order is variables[d]. Each is
    // evaluated once, when that variable is bound; a binding that survives every depth makes
    // every literal false.
    let position: BTreeMap<u32, usize> = variables
        .iter()
        .enumerate()
        .map(|(index, &variable)| (variable, index))
        .collect();
    let mut completing: Vec<Vec<&fang_equality_inference_core::Literal>> =
        vec![vec![]; variables.len()];
    for literal in component {
        let last = literal_variables(literal)
            .iter()
            .map(|variable| position.get(variable).copied())
            .try_fold(0usize, |acc, at| at.map(|at| acc.max(at)))
            .ok_or(Refusal::Invalid("component variable"))?;
        completing[last].push(literal);
    }
    let mut binding = BTreeMap::new();
    let mut choice = vec![0usize; variables.len()];
    let mut depth = 0usize;
    // Iterative backtracking: choice[d] is the next representative index to try at depth d.
    loop {
        state.tick()?;
        if depth == variables.len() {
            found.push(binding.clone());
            if found.len() >= wanted {
                return Ok(found);
            }
            depth -= 1;
            binding.remove(&variables[depth]);
            continue;
        }
        if choice[depth] >= model.representatives.len() {
            choice[depth] = 0;
            if depth == 0 {
                return Ok(found);
            }
            depth -= 1;
            binding.remove(&variables[depth]);
            continue;
        }
        binding.insert(variables[depth], model.representatives[choice[depth]]);
        choice[depth] += 1;
        // Prune when a literal completed at this depth is true.
        let mut pruned = false;
        for literal in &completing[depth] {
            state.tick()?;
            if model.literal(literal, &binding) != Some(false) {
                pruned = true;
                break;
            }
        }
        if pruned {
            binding.remove(&variables[depth]);
        } else {
            depth += 1;
        }
    }
}

/// A variable order that completes negative literals early: they hold, and so prune, unless
/// their atom is one of the model's few true cells.
fn order_variables(literals: &[&fang_equality_inference_core::Literal]) -> Vec<u32> {
    let mut order: Vec<u32> = Vec::new();
    let mut placed = BTreeSet::new();
    let sets: Vec<(bool, Vec<u32>)> = literals
        .iter()
        .map(|literal| (literal.positive, literal_variables(literal)))
        .collect();
    loop {
        let next = sets
            .iter()
            .filter_map(|(positive, variables)| {
                let missing: Vec<u32> = variables
                    .iter()
                    .copied()
                    .filter(|variable| !placed.contains(variable))
                    .collect();
                (!missing.is_empty()).then_some((*positive, missing.len(), missing))
            })
            .min_by_key(|(positive, missing, _)| (*positive, *missing));
        let Some((_, _, missing)) = next else {
            return order;
        };
        for variable in missing {
            placed.insert(variable);
            order.push(variable);
        }
    }
}

/// Instances of clause `input` false in `model`, at most `wanted`, as value lists in the
/// clause's variable order.
fn violations(
    model: &Model,
    input: usize,
    wanted: usize,
    state: &mut Instantiator<'_>,
) -> Result<Vec<Vec<u32>>, Refusal> {
    let clause = &state.clauses[input];
    let empty = BTreeMap::new();
    let mut groups: Vec<(BTreeSet<u32>, Vec<&fang_equality_inference_core::Literal>)> = Vec::new();
    for literal in clause {
        let variables = literal_variables(literal);
        if variables.is_empty() {
            if model.literal(literal, &empty) != Some(false) {
                return Ok(vec![]);
            }
            continue;
        }
        let mut merged: (BTreeSet<u32>, Vec<_>) = (variables.into_iter().collect(), vec![literal]);
        let mut index = 0;
        while index < groups.len() {
            if groups[index].0.intersection(&merged.0).next().is_some() {
                let (set, literals) = groups.swap_remove(index);
                merged.0.extend(set);
                merged.1.extend(literals);
            } else {
                index += 1;
            }
        }
        groups.push(merged);
    }
    let mut solutions = Vec::new();
    for (_, literals) in &groups {
        let order = order_variables(literals);
        let found = falsify(model, literals, &order, wanted, state)?;
        if found.is_empty() {
            return Ok(vec![]);
        }
        solutions.push(found);
    }
    // Combine one binding per component, varying the earliest components first.
    let mut out = Vec::new();
    let mut indices = vec![0usize; solutions.len()];
    loop {
        state.tick()?;
        let mut binding = BTreeMap::new();
        for (component, &index) in solutions.iter().zip(&indices) {
            binding.extend(component[index].iter().map(|(&k, &v)| (k, v)));
        }
        let values: Vec<u32> = state.variables[input]
            .iter()
            .map(|variable| binding.get(variable).copied().unwrap_or(0))
            .collect();
        out.push(values);
        if out.len() >= wanted {
            return Ok(out);
        }
        let mut position = 0;
        loop {
            if position == indices.len() {
                return Ok(out);
            }
            indices[position] += 1;
            if indices[position] < solutions[position].len() {
                break;
            }
            indices[position] = 0;
            position += 1;
        }
    }
}

/// Validates the clauses as `ground` does, without its static instance and variable bounds, and
/// runs the instantiation loop with the theory solver. `sat` supplies every CDCL bound except the
/// atom count, which follows the instances.
pub fn solve(
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    limits: &Limits,
    sat: &cdcl::Limits,
    maximum_lemmas: usize,
) -> Result<Outcome, Refusal> {
    if limits.deadline.is_some_and(fang_models::cli_io::past) {
        return Err(Refusal::Resource("deadline"));
    }
    let domain = functions.len().max(1);
    if domain > limits.constants || domain > u32::MAX as usize {
        return Err(Refusal::Resource("constants"));
    }
    if functions.iter().any(|&arity| arity != 0) {
        return Err(Refusal::Unsupported("positive-arity function"));
    }
    let mut variables = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut set = BTreeSet::new();
        for literal in clause {
            let args: Vec<&Term> = match &literal.atom {
                Atom::Predicate(predicate, args) => {
                    if *predicate == u32::MAX
                        || predicates.get(*predicate as usize) != Some(&args.len())
                    {
                        return Err(Refusal::Invalid("predicate signature"));
                    }
                    args.iter().collect()
                }
                Atom::Equal(left, right) => vec![left, right],
            };
            for term in args {
                match term {
                    Term::Var(variable) => {
                        set.insert(*variable);
                    }
                    Term::Fun(symbol, args)
                        if args.is_empty() && (*symbol as usize) < functions.len() => {}
                    _ => return Err(Refusal::Invalid("function-free term")),
                }
            }
        }
        variables.push(set.into_iter().collect::<Vec<u32>>());
    }
    let mut state = Instantiator {
        clauses,
        variables,
        limits,
        grounded: Grounded {
            constants: (0..domain as u32).collect(),
            atoms: vec![],
            clauses: vec![],
            instances: 0,
            tautologies: 0,
        },
        atom_ids: BTreeMap::new(),
        seen: BTreeSet::new(),
        stored_literals: 0,
        operations: 0,
    };
    // Seed: every clause once, with each variable at the first constant.
    for input in 0..clauses.len() {
        state.tick()?;
        let zeros = vec![0u32; state.variables[input].len()];
        state.add(input, &zeros)?;
    }
    loop {
        let inputs: Vec<Vec<u32>> = state
            .grounded
            .clauses
            .iter()
            .map(|clause| clause.literals.clone())
            .collect();
        let mut caps = *sat;
        caps.proof.atoms = state.grounded.atoms.len();
        let candidate = theory::solve(
            &inputs,
            &state.grounded.atoms,
            domain,
            &caps,
            maximum_lemmas,
        )
        .map_err(|refusal| match refusal {
            rup::Refusal::Resource => Refusal::Resource("sat"),
            _ => Refusal::Invalid("sat"),
        })?;
        let (values, classes) = match candidate {
            theory::Candidate::Refutation { proof, lemmas } => {
                return Ok(Outcome::Refutation {
                    grounded: state.grounded,
                    proof,
                    lemmas,
                });
            }
            theory::Candidate::Assignment { values, classes } => (values, classes),
        };
        let model = Model::new(&state.grounded.atoms, &values, &classes)?;
        let mut pending = Vec::new();
        for input in 0..clauses.len() {
            for values in violations(&model, input, PER_CLAUSE, &mut state)? {
                pending.push((input, values));
            }
        }
        if pending.is_empty() {
            return Ok(Outcome::Model {
                grounded: state.grounded,
                values,
                classes,
            });
        }
        let mut added = false;
        for (input, values) in pending {
            added |= state.add(input, &values)?;
        }
        if !added {
            // A falsified instance is never one the solver has already satisfied.
            return Err(Refusal::Invalid("lazy instantiation repeated an instance"));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::theory_witness;
    use fang_equality_inference_core::Literal;
    use std::time::Duration;
    use std::time::Instant;

    fn sat_limits() -> cdcl::Limits {
        let deadline = Instant::now() + Duration::from_secs(60);
        cdcl::Limits {
            proof: rup::Limits {
                atoms: 0,
                nodes: 100_000,
                literals: 1_000_000,
                operations: 20_000_000,
                deadline: Some(deadline),
            },
            trace_units: 1_000_000,
            sat_literals: 1_000_000,
            conflicts: 100_000,
            deadline,
        }
    }

    struct Random(u64);
    impl Random {
        fn next(&mut self, bound: u64) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            (z ^ (z >> 31)) % bound
        }
    }

    fn term(random: &mut Random, constants: u32) -> Term {
        let pick = random.next(u64::from(constants) + 2) as u32;
        if pick < constants {
            Term::Fun(pick, vec![])
        } else {
            Term::Var(10 + 7 * (pick - constants))
        }
    }

    /// Random clause sets over `constants` constants, a unary and a binary predicate and
    /// equality, with up to two variables per clause.
    fn problem(random: &mut Random, constants: u32) -> Vec<Clause> {
        let count = 1 + random.next(4) as usize;
        (0..count)
            .map(|_| {
                let width = 1 + random.next(3) as usize;
                (0..width)
                    .map(|_| {
                        let positive = random.next(2) == 0;
                        let atom = match random.next(4) {
                            0 => Atom::Predicate(0, vec![term(random, constants)]),
                            1 | 2 => Atom::Predicate(
                                1,
                                vec![term(random, constants), term(random, constants)],
                            ),
                            _ => Atom::Equal(term(random, constants), term(random, constants)),
                        };
                        Literal { positive, atom }
                    })
                    .collect()
            })
            .collect()
    }

    /// Whether the interpretation `render` would build satisfies every instance of the full
    /// grounding.
    fn satisfies_all(full: &Grounded, model: &Model) -> bool {
        full.clauses.iter().all(|clause| {
            clause.literals.iter().any(|&literal| {
                let atom = &full.atoms[(literal >> 1) as usize];
                let holds = if atom.predicate == u32::MAX {
                    model.classes[atom.arguments[0] as usize]
                        == model.classes[atom.arguments[1] as usize]
                } else {
                    let cell = atom
                        .arguments
                        .iter()
                        .map(|&c| model.classes[c as usize])
                        .collect();
                    model.true_cells.contains(&(atom.predicate, cell))
                };
                holds == (literal & 1 == 0)
            })
        })
    }

    #[test]
    fn agrees_with_full_grounding_on_random_problems() {
        let mut random = Random(0x6570_725f_6c61_7a79);
        let (mut refutations, mut models) = (0, 0);
        for round in 0..3000 {
            let constants = 1 + (round % 3) as u32;
            let clauses = problem(&mut random, constants);
            let functions = vec![0; constants as usize];
            let predicates = [1, 2];
            let limits = Limits::default();
            let full = crate::ground(&clauses, &functions, &predicates, &limits).unwrap();
            let inputs: Vec<_> = full.clauses.iter().map(|c| c.literals.clone()).collect();
            let mut caps = sat_limits();
            caps.proof.atoms = full.atoms.len();
            let expected =
                theory::solve(&inputs, &full.atoms, full.constants.len(), &caps, 1024).unwrap();
            let lazy = solve(
                &clauses,
                &functions,
                &predicates,
                &limits,
                &sat_limits(),
                1024,
            )
            .unwrap();
            match (expected, lazy) {
                (
                    theory::Candidate::Refutation { .. },
                    Outcome::Refutation {
                        grounded,
                        proof,
                        lemmas,
                    },
                ) => {
                    for clause in &grounded.clauses {
                        assert!(full.clauses.iter().any(|f| f.input == clause.input
                            && f.assignment == clause.assignment
                            && f.literals.len() == clause.literals.len()));
                    }
                    theory_witness::expand(
                        &clauses,
                        &functions,
                        &predicates,
                        &grounded,
                        &proof,
                        &lemmas,
                        crate::proof::Limits::default(),
                    )
                    .unwrap();
                    refutations += 1;
                }
                (
                    theory::Candidate::Assignment { .. },
                    Outcome::Model {
                        grounded,
                        values,
                        classes,
                    },
                ) => {
                    let model = Model::new(&grounded.atoms, &values, &classes).unwrap();
                    assert!(satisfies_all(&full, &model), "round {round}");
                    models += 1;
                }
                _ => panic!("lazy and full grounding disagree in round {round}"),
            }
        }
        assert!(refutations > 300 && models > 300, "{refutations} {models}");
    }

    fn p(positive: bool, args: Vec<Term>) -> Literal {
        Literal {
            positive,
            atom: Atom::Predicate(0, args),
        }
    }

    #[test]
    fn refutes_beyond_the_static_variable_bound_with_few_instances() {
        // p(X1) | ... | p(X9), ~p(a), ~p(b): nine variables, over the static bound of eight.
        let wide: Clause = (0..9).map(|v| p(true, vec![Term::Var(v)])).collect();
        let clauses = vec![
            wide,
            vec![p(false, vec![Term::Fun(0, vec![])])],
            vec![p(false, vec![Term::Fun(1, vec![])])],
        ];
        let functions = [0, 0];
        let predicates = [1];
        assert!(matches!(
            crate::ground(&clauses, &functions, &predicates, &Limits::default()),
            Err(Refusal::Resource("variables per clause"))
        ));
        let Outcome::Refutation {
            grounded,
            proof,
            lemmas,
        } = solve(
            &clauses,
            &functions,
            &predicates,
            &Limits::default(),
            &sat_limits(),
            1024,
        )
        .unwrap()
        else {
            panic!("expected a refutation");
        };
        assert!(grounded.instances <= 4, "{}", grounded.instances);
        theory_witness::expand(
            &clauses,
            &functions,
            &predicates,
            &grounded,
            &proof,
            &lemmas,
            crate::proof::Limits::default(),
        )
        .unwrap();
    }

    #[test]
    fn models_satisfy_every_instance_of_the_full_grounding() {
        // ~p(X, Y) | q(Y, Z) | ~q(Z, X) over 40 constants: 64,000 instances of the first clause,
        // of which the model-guided loop needs only a few.
        let q = |positive, args| Literal {
            positive,
            atom: Atom::Predicate(1, args),
        };
        let clauses = vec![
            vec![
                Literal {
                    positive: false,
                    atom: Atom::Predicate(0, vec![Term::Var(0), Term::Var(1)]),
                },
                q(true, vec![Term::Var(1), Term::Var(2)]),
                q(false, vec![Term::Var(2), Term::Var(0)]),
            ],
            vec![Literal {
                positive: true,
                atom: Atom::Predicate(0, vec![Term::Fun(0, vec![]), Term::Fun(1, vec![])]),
            }],
            vec![q(true, vec![Term::Var(5), Term::Var(5)])],
        ];
        let functions = vec![0; 40];
        let predicates = [2, 2];
        let limits = Limits {
            instances: 70_000,
            ..Limits::default()
        };
        let Outcome::Model {
            grounded,
            values,
            classes,
        } = solve(
            &clauses,
            &functions,
            &predicates,
            &limits,
            &sat_limits(),
            1024,
        )
        .unwrap()
        else {
            panic!("expected a model");
        };
        assert!(grounded.instances < 2_000, "{}", grounded.instances);
        let model = Model::new(&grounded.atoms, &values, &classes).unwrap();
        let full = crate::ground(&clauses, &functions, &predicates, &limits).unwrap();
        assert!(satisfies_all(&full, &model));
    }

    #[test]
    fn instance_and_operation_limits_refuse_without_partial_results() {
        let wide: Clause = (0..9).map(|v| p(true, vec![Term::Var(v)])).collect();
        let clauses = vec![wide, vec![p(false, vec![Term::Fun(0, vec![])])]];
        for limits in [
            Limits {
                instances: 1,
                ..Limits::default()
            },
            Limits {
                operations: 10,
                ..Limits::default()
            },
            Limits {
                deadline: Some(Instant::now()),
                ..Limits::default()
            },
        ] {
            assert!(matches!(
                solve(&clauses, &[0, 0], &[1], &limits, &sat_limits(), 1024),
                Err(Refusal::Resource(_))
            ));
        }
        assert!(matches!(
            solve(
                &clauses,
                &[1],
                &[1],
                &Limits::default(),
                &sat_limits(),
                1024
            ),
            Err(Refusal::Unsupported(_))
        ));
    }
}
