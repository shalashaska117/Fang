// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! SAT discovery with bounded learned-clause logging and independent RUP replay.
//! Returned evidence is still a producer candidate, not an accepted FOL result.
use crate::{rup, sat};
use std::time::Instant;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Candidate {
    Refutation(rup::Refutation),
    Assignment(Vec<bool>),
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub proof: rup::Limits,
    pub trace_units: usize,
    pub sat_literals: usize,
    pub conflicts: u64,
    pub deadline: Instant,
}

pub fn solve(inputs: &[Vec<u32>], limits: &Limits) -> Result<Candidate, rup::Refusal> {
    let deadline = limits
        .proof
        .deadline
        .map_or(limits.deadline, |end| end.min(limits.deadline));
    if fang_models::cli_io::past(deadline) || limits.proof.atoms > 100_000 {
        return Err(rup::Refusal::Resource);
    }
    if inputs.len() > limits.proof.nodes {
        return Err(rup::Refusal::Resource);
    }
    let mut stored = 0usize;
    for clause in inputs {
        if clause.len() > limits.sat_literals.saturating_sub(stored) {
            return Err(rup::Refusal::Resource);
        }
        stored += clause.len();
        for &literal in clause {
            if (literal >> 1) as usize >= limits.proof.atoms {
                return Err(rup::Refusal::Invalid);
            }
        }
        if fang_models::cli_io::past(deadline) {
            return Err(rup::Refusal::Resource);
        }
    }
    let mut solver = sat::Solver::new(limits.proof.atoms);
    solver.literal_budget = limits.sat_literals;
    if !solver.enable_trace(limits.trace_units) {
        return Err(rup::Refusal::Invalid);
    }
    for clause in inputs {
        if fang_models::cli_io::past(deadline) {
            return Err(rup::Refusal::Resource);
        }
        if !solver.add_clause(clause) {
            break;
        }
    }
    let outcome = solver.solve_limited(deadline, limits.conflicts);
    if fang_models::cli_io::past(deadline) {
        return Err(rup::Refusal::Resource);
    }
    match outcome {
        sat::Outcome::Stopped => Err(rup::Refusal::Resource),
        sat::Outcome::Unsatisfiable => {
            let proof_limits = rup::Limits {
                deadline: Some(deadline),
                ..limits.proof
            };
            let proof = rup::refute(
                inputs,
                solver.learned_trace().ok_or(rup::Refusal::Invalid)?,
                &proof_limits,
            )?;
            Ok(Candidate::Refutation(proof))
        }
        sat::Outcome::Satisfiable => {
            let assignment: Vec<_> = (0..limits.proof.atoms)
                .map(|index| solver.model_value(index as u32))
                .collect();
            for clause in inputs {
                if !clause
                    .iter()
                    .any(|literal| assignment[(literal >> 1) as usize] == (literal & 1 == 0))
                {
                    return Err(rup::Refusal::Invalid);
                }
                if fang_models::cli_io::past(deadline) {
                    return Err(rup::Refusal::Resource);
                }
            }
            Ok(Candidate::Assignment(assignment))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn limits(atoms: usize) -> Limits {
        Limits {
            proof: rup::Limits {
                atoms,
                nodes: 100_000,
                literals: 1_000_000,
                operations: 20_000_000,
                deadline: None,
            },
            trace_units: 100_000,
            sat_literals: 1_000_000,
            conflicts: 100_000,
            deadline: Instant::now() + Duration::from_secs(20),
        }
    }
    fn valid(proof: &rup::Refutation, inputs: &[Vec<u32>]) {
        for (id, node) in proof.nodes.iter().enumerate() {
            let mut clause = match node.rule {
                rup::Rule::Input(index) => inputs[index].clone(),
                rup::Rule::Resolve {
                    left,
                    right,
                    variable,
                } => {
                    assert!(left < id && right < id);
                    let a = &proof.nodes[left].clause;
                    let b = &proof.nodes[right].clause;
                    assert!(
                        a.contains(&(2 * variable)) && b.contains(&(2 * variable + 1))
                            || b.contains(&(2 * variable)) && a.contains(&(2 * variable + 1))
                    );
                    a.iter()
                        .chain(b)
                        .filter(|lit| **lit >> 1 != variable)
                        .copied()
                        .collect()
                }
            };
            clause.sort_unstable();
            clause.dedup();
            assert_eq!(node.clause, clause);
        }
        assert!(proof.nodes[proof.root].clause.is_empty());
    }
    #[test]
    fn four_thousand_three_variable_formulas_match_truth_tables_and_replay() {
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
        let mut random = 0x9e3779b9u32;
        let mut sat_count = 0;
        let mut unsat_count = 0;
        for _ in 0..4096 {
            random ^= random << 13;
            random ^= random >> 17;
            random ^= random << 5;
            let inputs: Vec<_> = vocabulary
                .iter()
                .enumerate()
                .filter(|(index, _)| random & (1 << index) != 0)
                .map(|(_, clause)| clause.clone())
                .collect();
            let satisfiable = (0..8).any(|bits| {
                inputs.iter().all(|clause| {
                    clause
                        .iter()
                        .any(|literal| ((bits >> (literal >> 1)) & 1 == 1) == (literal & 1 == 0))
                })
            });
            match solve(&inputs, &limits(3)).unwrap() {
                Candidate::Assignment(assignment) => {
                    sat_count += 1;
                    assert!(satisfiable);
                    assert!(inputs.iter().all(|clause| {
                        clause.iter().any(|literal| {
                            assignment[(literal >> 1) as usize] == (literal & 1 == 0)
                        })
                    }));
                }
                Candidate::Refutation(proof) => {
                    unsat_count += 1;
                    assert!(!satisfiable);
                    valid(&proof, &inputs);
                }
            }
        }
        assert!(sat_count > 0 && unsat_count > 0);
    }
    fn pigeons(pigeons: u32, holes: u32) -> Vec<Vec<u32>> {
        let mut clauses = vec![];
        for pigeon in 0..pigeons {
            clauses.push((0..holes).map(|hole| 2 * (pigeon * holes + hole)).collect());
        }
        for hole in 0..holes {
            for a in 0..pigeons {
                for b in a + 1..pigeons {
                    clauses.push(vec![2 * (a * holes + hole) + 1, 2 * (b * holes + hole) + 1]);
                }
            }
        }
        clauses
    }
    #[test]
    fn learned_clauses_and_trace_exhaustion_are_exercised() {
        for holes in [3, 4] {
            let input = pigeons(holes + 1, holes);
            let cap = limits(((holes + 1) * holes) as usize);
            let mut solver = sat::Solver::new(cap.proof.atoms);
            assert!(solver.enable_trace(cap.trace_units));
            for clause in &input {
                assert!(solver.add_clause(clause));
            }
            assert_eq!(solver.solve(cap.deadline), sat::Outcome::Unsatisfiable);
            let learned = solver.learned_trace().unwrap();
            assert!(!learned.is_empty());
            valid(&rup::refute(&input, learned, &cap.proof).unwrap(), &input);
            let Candidate::Refutation(proof) = solve(&input, &cap).unwrap() else {
                panic!("expected refutation")
            };
            valid(&proof, &input);
            assert_eq!(
                solve(
                    &input,
                    &Limits {
                        trace_units: 0,
                        ..cap
                    }
                ),
                Err(rup::Refusal::Resource)
            );
        }
    }
    #[test]
    fn invalid_inputs_and_limits_do_not_yield_candidates() {
        let cap = limits(1);
        let input = vec![vec![0], vec![1]];
        assert!(matches!(solve(&input, &cap), Ok(Candidate::Refutation(_))));
        assert_eq!(solve(&[vec![2]], &cap), Err(rup::Refusal::Invalid));
        assert_eq!(
            solve(
                &input,
                &Limits {
                    sat_literals: 1,
                    ..cap
                }
            ),
            Err(rup::Refusal::Resource)
        );
        assert_eq!(
            solve(
                &input,
                &Limits {
                    deadline: Instant::now(),
                    ..cap
                }
            ),
            Err(rup::Refusal::Resource)
        );
        let mut solver = sat::Solver::new(1);
        assert!(solver.add_clause(&[0]));
        assert!(!solver.enable_trace(100));
    }
}
