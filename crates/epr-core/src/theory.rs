// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Equality and predicate congruence for finite EPR abstractions.
//! Theory explanations are producer evidence; they are not accepted proof leaves.
use crate::{GroundAtom, cdcl, rup};
use std::collections::{BTreeMap, VecDeque};
use std::time::Instant;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Conclusion {
    Equality(u32),
    Predicate { antecedent: u32, consequent: u32 },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lemma {
    /// Atom IDs of positive equalities explaining the conclusion.
    pub edges: Vec<u32>,
    pub conclusion: Conclusion,
}
impl Lemma {
    pub fn literals(&self) -> Vec<u32> {
        let mut literals: Vec<_> = self.edges.iter().map(|id| 2 * id + 1).collect();
        match self.conclusion {
            Conclusion::Equality(id) => literals.push(2 * id),
            Conclusion::Predicate {
                antecedent,
                consequent,
            } => {
                literals.push(2 * antecedent + 1);
                literals.push(2 * consequent);
            }
        }
        literals.sort_unstable();
        literals.dedup();
        literals
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Check {
    Coherent { classes: Vec<u32> },
    Conflict(Lemma),
}
pub struct Work {
    pub remaining: usize,
    pub deadline: Instant,
}
impl Work {
    pub(crate) fn tick(&mut self) -> Result<(), rup::Refusal> {
        if self.remaining == 0 || fang_models::cli_io::past(self.deadline) {
            return Err(rup::Refusal::Resource);
        }
        self.remaining -= 1;
        Ok(())
    }
}
fn root(parent: &[usize], mut at: usize, work: &mut Work) -> Result<usize, rup::Refusal> {
    while parent[at] != at {
        work.tick()?;
        at = parent[at];
    }
    Ok(at)
}
fn path(
    graph: &[Vec<(u32, u32)>],
    from: u32,
    to: u32,
    work: &mut Work,
) -> Result<Vec<u32>, rup::Refusal> {
    let mut previous = vec![None; graph.len()];
    let mut queue = VecDeque::from([from]);
    previous[from as usize] = Some((from, u32::MAX));
    while let Some(at) = queue.pop_front() {
        work.tick()?;
        if at == to {
            break;
        }
        for &(next, edge) in &graph[at as usize] {
            work.tick()?;
            if previous[next as usize].is_none() {
                previous[next as usize] = Some((at, edge));
                queue.push_back(next);
            }
        }
    }
    let mut at = to;
    let mut edges = vec![];
    while at != from {
        work.tick()?;
        let (prior, edge) = previous[at as usize].ok_or(rup::Refusal::Invalid)?;
        edges.push(edge);
        at = prior;
    }
    Ok(edges)
}

pub fn inspect(
    atoms: &[GroundAtom],
    values: &[bool],
    constants: usize,
    work: &mut Work,
) -> Result<Check, rup::Refusal> {
    work.tick()?;
    if constants == 0 || constants > 64 || atoms.len() > 100_000 {
        return Err(rup::Refusal::Resource);
    }
    if atoms.len() != values.len() {
        return Err(rup::Refusal::Invalid);
    }
    let mut parent: Vec<_> = (0..constants).collect();
    let mut graph = vec![vec![]; constants];
    for (id, atom) in atoms.iter().enumerate() {
        work.tick()?;
        for &argument in &atom.arguments {
            work.tick()?;
            if argument as usize >= constants {
                return Err(rup::Refusal::Invalid);
            }
        }
        if atom.predicate == u32::MAX {
            let &[a, b] = atom.arguments.as_slice() else {
                return Err(rup::Refusal::Invalid);
            };
            if values[id] {
                let x = root(&parent, a as usize, work)?;
                let y = root(&parent, b as usize, work)?;
                if x != y {
                    parent[y] = x;
                    graph[a as usize].push((b, id as u32));
                    graph[b as usize].push((a, id as u32));
                }
            }
        }
    }
    let mut names = BTreeMap::new();
    let mut classes = vec![];
    for constant in 0..constants {
        work.tick()?;
        let representative = root(&parent, constant, work)?;
        let next = names.len() as u32;
        classes.push(*names.entry(representative).or_insert(next));
    }
    let mut predicates = BTreeMap::<(u32, Vec<u32>), u32>::new();
    for (id, atom) in atoms.iter().enumerate() {
        work.tick()?;
        if atom.predicate == u32::MAX {
            let a = atom.arguments[0];
            let b = atom.arguments[1];
            if !values[id] && classes[a as usize] == classes[b as usize] {
                let mut edges = path(&graph, a, b, work)?;
                edges.sort_unstable();
                edges.dedup();
                return Ok(Check::Conflict(Lemma {
                    edges,
                    conclusion: Conclusion::Equality(id as u32),
                }));
            }
        } else {
            let mut arguments = vec![];
            for &arg in &atom.arguments {
                work.tick()?;
                arguments.push(classes[arg as usize]);
            }
            if let Some(&prior) = predicates.get(&(atom.predicate, arguments.clone())) {
                if values[prior as usize] != values[id] {
                    let mut edges = vec![];
                    for (&a, &b) in atoms[prior as usize].arguments.iter().zip(&atom.arguments) {
                        edges.extend(path(&graph, a, b, work)?);
                    }
                    edges.sort_unstable();
                    edges.dedup();
                    let (antecedent, consequent) = if values[id] {
                        (id as u32, prior)
                    } else {
                        (prior, id as u32)
                    };
                    return Ok(Check::Conflict(Lemma {
                        edges,
                        conclusion: Conclusion::Predicate {
                            antecedent,
                            consequent,
                        },
                    }));
                }
            } else {
                predicates.insert((atom.predicate, arguments), id as u32);
            }
        }
    }
    Ok(Check::Coherent { classes })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Candidate {
    Refutation {
        proof: rup::Refutation,
        lemmas: Vec<Lemma>,
    },
    Assignment {
        values: Vec<bool>,
        classes: Vec<u32>,
    },
}
pub fn solve(
    inputs: &[Vec<u32>],
    atoms: &[GroundAtom],
    constants: usize,
    limits: &cdcl::Limits,
    maximum_lemmas: usize,
) -> Result<Candidate, rup::Refusal> {
    if atoms.len() != limits.proof.atoms {
        return Err(rup::Refusal::Invalid);
    }
    if inputs.len() > limits.proof.nodes || atoms.len() > 100_000 {
        return Err(rup::Refusal::Resource);
    }
    let mut count = 0usize;
    for clause in inputs {
        count = count
            .checked_add(clause.len())
            .filter(|&n| n <= limits.sat_literals)
            .ok_or(rup::Refusal::Resource)?;
    }
    let mut clauses = inputs.to_vec();
    let mut lemmas = vec![];
    let mut work = Work {
        remaining: limits.proof.operations,
        deadline: limits
            .proof
            .deadline
            .map_or(limits.deadline, |end| end.min(limits.deadline)),
    };
    loop {
        work.tick()?;
        match cdcl::solve(&clauses, limits)? {
            cdcl::Candidate::Refutation(proof) => {
                return Ok(Candidate::Refutation { proof, lemmas });
            }
            cdcl::Candidate::Assignment(values) => {
                match inspect(atoms, &values, constants, &mut work)? {
                    Check::Coherent { classes } => {
                        return Ok(Candidate::Assignment { values, classes });
                    }
                    Check::Conflict(lemma) => {
                        if lemmas.len() >= maximum_lemmas {
                            return Err(rup::Refusal::Resource);
                        }
                        let clause = lemma.literals();
                        if clause
                            .iter()
                            .any(|literal| values[(literal >> 1) as usize] == (literal & 1 == 0))
                        {
                            return Err(rup::Refusal::Invalid);
                        }
                        clauses.push(clause);
                        lemmas.push(lemma);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    fn work() -> Work {
        Work {
            remaining: 1_000_000,
            deadline: Instant::now() + Duration::from_secs(20),
        }
    }
    fn atom(predicate: u32, args: &[u32]) -> GroundAtom {
        GroundAtom {
            predicate,
            arguments: args.to_vec(),
        }
    }
    fn truth(atom: &GroundAtom, classes: &[u32], bits: u32) -> bool {
        if atom.predicate == u32::MAX {
            classes[atom.arguments[0] as usize] == classes[atom.arguments[1] as usize]
        } else {
            bits & (1 << classes[atom.arguments[0] as usize]) != 0
        }
    }
    #[test]
    fn all_three_constant_assignments_have_sound_explanations_or_coherent_quotients() {
        let mut atoms = vec![];
        for a in 0..3 {
            for b in 0..3 {
                atoms.push(atom(u32::MAX, &[a, b]));
            }
        }
        for a in 0..3 {
            atoms.push(atom(0, &[a]));
        }
        let mut coherent = 0;
        let mut conflicts = 0;
        for assignment in 0u32..4096 {
            let values: Vec<_> = (0..12)
                .map(|index| assignment & (1 << index) != 0)
                .collect();
            match inspect(&atoms, &values, 3, &mut work()).unwrap() {
                Check::Coherent { classes } => {
                    coherent += 1;
                    for (id, entry) in atoms.iter().enumerate().take(9) {
                        assert_eq!(
                            values[id],
                            classes[entry.arguments[0] as usize]
                                == classes[entry.arguments[1] as usize]
                        );
                    }
                    for a in 0..3 {
                        for b in 0..3 {
                            if classes[a] == classes[b] {
                                assert_eq!(values[9 + a], values[9 + b]);
                            }
                        }
                    }
                }
                Check::Conflict(lemma) => {
                    conflicts += 1;
                    let clause = lemma.literals();
                    assert!(
                        !clause
                            .iter()
                            .any(|literal| values[(literal >> 1) as usize] == (literal & 1 == 0))
                    );
                    for a in 0..3 {
                        for b in 0..3 {
                            for c in 0..3 {
                                for bits in 0..8 {
                                    assert!(clause.iter().any(|literal| truth(
                                        &atoms[(literal >> 1) as usize],
                                        &[a, b, c],
                                        bits
                                    ) == (literal & 1 == 0)));
                                }
                            }
                        }
                    }
                }
            }
        }
        assert_eq!(coherent, 22);
        assert_eq!(conflicts, 4074);
    }
    #[test]
    fn four_thousand_equality_formulas_match_finite_interpretations() {
        let atoms = vec![atom(u32::MAX, &[0, 1]), atom(0, &[0]), atom(0, &[1])];
        let mut vocabulary = vec![];
        for code in 1..27 {
            let mut n = code;
            let mut clause = vec![];
            for variable in 0..3 {
                match n % 3 {
                    1 => clause.push(2 * variable),
                    2 => clause.push(2 * variable + 1),
                    _ => {}
                }
                n /= 3;
            }
            vocabulary.push(clause);
        }
        let mut random = 0x51f15e5du32;
        let mut refined = 0;
        for _ in 0..4096 {
            random ^= random << 13;
            random ^= random >> 17;
            random ^= random << 5;
            let inputs: Vec<_> = vocabulary
                .iter()
                .enumerate()
                .filter(|(id, _)| random & (1 << id) != 0)
                .map(|(_, clause)| clause.clone())
                .collect();
            let satisfiable = [vec![0, 0], vec![0, 1]].iter().any(|classes| {
                (0..4).any(|bits| {
                    inputs.iter().all(|clause| {
                        clause.iter().any(|literal| {
                            truth(&atoms[(literal >> 1) as usize], classes, bits)
                                == (literal & 1 == 0)
                        })
                    })
                })
            });
            let limits = cdcl::Limits {
                proof: rup::Limits {
                    atoms: 3,
                    nodes: 1000,
                    literals: 10000,
                    operations: 100000,
                    deadline: None,
                },
                trace_units: 10000,
                sat_literals: 10000,
                conflicts: 1000,
                deadline: Instant::now() + Duration::from_secs(20),
            };
            match solve(&inputs, &atoms, 2, &limits, 16).unwrap() {
                Candidate::Assignment { values, classes } => {
                    assert!(satisfiable);
                    assert!(inputs.iter().all(|clause| {
                        clause
                            .iter()
                            .any(|literal| values[(literal >> 1) as usize] == (literal & 1 == 0))
                    }));
                    assert!(matches!(
                        inspect(&atoms, &values, classes.len(), &mut work()),
                        Ok(Check::Coherent { .. })
                    ));
                }
                Candidate::Refutation { proof, lemmas } => {
                    assert!(!satisfiable);
                    assert!(proof.nodes[proof.root].clause.is_empty());
                    if !lemmas.is_empty() {
                        refined += 1;
                    }
                }
            }
        }
        assert!(refined > 0);
    }
    #[test]
    fn invalid_atoms_and_exhausted_theory_work_are_refused() {
        assert_eq!(
            inspect(&[atom(u32::MAX, &[0])], &[true], 1, &mut work()),
            Err(rup::Refusal::Invalid)
        );
        assert_eq!(
            inspect(&[atom(0, &[2])], &[true], 2, &mut work()),
            Err(rup::Refusal::Invalid)
        );
        let mut empty = work();
        empty.remaining = 0;
        assert_eq!(
            inspect(&[], &[], 1, &mut empty),
            Err(rup::Refusal::Resource)
        );
    }
}
