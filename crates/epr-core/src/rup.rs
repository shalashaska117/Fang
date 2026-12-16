// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Reconstruct learned propositional clauses by reverse unit propagation.
//! Inputs are untrusted ground instances; original-input replay remains separate.
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub atoms: usize,
    pub nodes: usize,
    pub literals: usize,
    pub operations: usize,
    pub deadline: Option<Instant>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rule {
    Input(usize),
    Resolve {
        left: usize,
        right: usize,
        variable: u32,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub clause: Vec<u32>,
    pub rule: Rule,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refutation {
    pub nodes: Vec<Node>,
    pub root: usize,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Invalid,
    NotRup,
    Resource,
}

struct Builder<'a> {
    limits: &'a Limits,
    operations: usize,
    stored: usize,
    nodes: Vec<Node>,
    database: Vec<usize>,
}
impl Builder<'_> {
    fn tick(&mut self) -> Result<(), Refusal> {
        if self.operations >= self.limits.operations {
            return Err(Refusal::Resource);
        }
        self.operations += 1;
        if self.operations.is_multiple_of(256)
            && self.limits.deadline.is_some_and(fang_models::cli_io::past)
        {
            return Err(Refusal::Resource);
        }
        Ok(())
    }
    fn normalize(&mut self, input: &[u32]) -> Result<Vec<u32>, Refusal> {
        if input.len() > self.limits.literals {
            return Err(Refusal::Resource);
        }
        for &literal in input {
            self.tick()?;
            if (literal >> 1) as usize >= self.limits.atoms {
                return Err(Refusal::Invalid);
            }
        }
        let mut output = input.to_vec();
        output.sort_unstable();
        output.dedup();
        Ok(output)
    }
    fn push(&mut self, clause: Vec<u32>, rule: Rule) -> Result<usize, Refusal> {
        self.tick()?;
        if self.nodes.len() >= self.limits.nodes
            || clause.len() > self.limits.literals.saturating_sub(self.stored)
        {
            return Err(Refusal::Resource);
        }
        self.stored += clause.len();
        let id = self.nodes.len();
        self.nodes.push(Node { clause, rule });
        Ok(id)
    }
    fn resolve(&mut self, left: usize, right: usize, variable: u32) -> Result<usize, Refusal> {
        self.tick()?;
        let a = &self.nodes[left].clause;
        let b = &self.nodes[right].clause;
        let positive = 2 * variable;
        let negative = positive + 1;
        let ap = a.binary_search(&positive).is_ok();
        let an = a.binary_search(&negative).is_ok();
        let bp = b.binary_search(&positive).is_ok();
        let bn = b.binary_search(&negative).is_ok();
        if ap == an || bp == bn || ap == bp {
            return Err(Refusal::Invalid);
        }
        let size = a.len().checked_add(b.len()).ok_or(Refusal::Resource)?;
        if size > self.limits.literals {
            return Err(Refusal::Resource);
        }
        let mut clause: Vec<_> = a
            .iter()
            .chain(b)
            .copied()
            .filter(|literal| literal >> 1 != variable)
            .collect();
        for _ in 0..size {
            self.tick()?;
        }
        clause.sort_unstable();
        clause.dedup();
        if clause.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
            return Err(Refusal::Invalid);
        }
        self.push(
            clause,
            Rule::Resolve {
                left,
                right,
                variable,
            },
        )
    }
    fn rup(&mut self, target: &[u32]) -> Result<usize, Refusal> {
        let mut value = vec![0i8; self.limits.atoms];
        let mut reason = vec![None; self.limits.atoms];
        let mut trail = Vec::new();
        for &literal in target {
            self.tick()?;
            let variable = (literal >> 1) as usize;
            value[variable] = if literal & 1 == 0 { -1 } else { 1 };
            trail.push(variable);
        }
        let conflict = 'propagate: loop {
            let mut changed = false;
            for index in 0..self.database.len() {
                self.tick()?;
                let id = self.database[index];
                let mut satisfied = false;
                let mut unassigned = 0;
                let mut unit = 0;
                for offset in 0..self.nodes[id].clause.len() {
                    self.tick()?;
                    let literal = self.nodes[id].clause[offset];
                    let truth =
                        value[(literal >> 1) as usize] * if literal & 1 == 0 { 1 } else { -1 };
                    if truth > 0 {
                        satisfied = true;
                        break;
                    }
                    if truth == 0 {
                        unassigned += 1;
                        unit = literal;
                    }
                }
                if satisfied {
                    continue;
                }
                if unassigned == 0 {
                    break 'propagate id;
                }
                if unassigned == 1 {
                    let variable = (unit >> 1) as usize;
                    value[variable] = if unit & 1 == 0 { 1 } else { -1 };
                    reason[variable] = Some(id);
                    trail.push(variable);
                    changed = true;
                }
            }
            if !changed {
                return Err(Refusal::NotRup);
            }
        };
        let mut root = conflict;
        for variable in trail.into_iter().rev() {
            self.tick()?;
            if let Some(parent) = reason[variable]
                && self.nodes[root]
                    .clause
                    .iter()
                    .any(|literal| (literal >> 1) as usize == variable)
            {
                root = self.resolve(root, parent, variable as u32)?;
            }
        }
        if self.nodes[root]
            .clause
            .iter()
            .any(|literal| target.binary_search(literal).is_err())
        {
            return Err(Refusal::Invalid);
        }
        Ok(root)
    }
}

/// Every learned clause is rederived. Assumptions used by RUP never become proof
/// nodes. A stronger derived subclause replaces its requested learned clause.
pub fn refute(
    inputs: &[Vec<u32>],
    learned: &[Vec<u32>],
    limits: &Limits,
) -> Result<Refutation, Refusal> {
    if limits.deadline.is_some_and(fang_models::cli_io::past) {
        return Err(Refusal::Resource);
    }
    if limits.atoms > 100_000 {
        return Err(Refusal::Resource);
    }
    let mut builder = Builder {
        limits,
        operations: 0,
        stored: 0,
        nodes: vec![],
        database: vec![],
    };
    for (index, input) in inputs.iter().enumerate() {
        let clause = builder.normalize(input)?;
        let id = builder.push(clause, Rule::Input(index))?;
        builder.database.push(id);
    }
    let empty = vec![];
    for target in learned.iter().chain(std::iter::once(&empty)) {
        let target = builder.normalize(target)?;
        if target.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
            continue;
        }
        let root = builder.rup(&target)?;
        if builder.nodes[root].clause.is_empty() {
            if limits.deadline.is_some_and(fang_models::cli_io::past) {
                return Err(Refusal::Resource);
            }
            return Ok(Refutation {
                nodes: builder.nodes,
                root,
            });
        }
        builder.database.push(root);
    }
    Err(Refusal::NotRup)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn limits() -> Limits {
        Limits {
            atoms: 2,
            nodes: 1000,
            literals: 10_000,
            operations: 100_000,
            deadline: None,
        }
    }
    fn validate(proof: &Refutation, inputs: &[Vec<u32>]) {
        for (id, node) in proof.nodes.iter().enumerate() {
            let mut expected = match node.rule {
                Rule::Input(index) => inputs[index].clone(),
                Rule::Resolve {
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
                        .filter(|literal| **literal >> 1 != variable)
                        .copied()
                        .collect()
                }
            };
            expected.sort_unstable();
            expected.dedup();
            assert_eq!(node.clause, expected);
        }
        assert!(proof.nodes[proof.root].clause.is_empty());
    }
    #[test]
    fn all_two_variable_clause_sets_agree_with_truth_tables_and_have_valid_proofs() {
        let clauses = [
            vec![0],
            vec![1],
            vec![2],
            vec![3],
            vec![0, 2],
            vec![0, 3],
            vec![1, 2],
            vec![1, 3],
        ];
        for mask in 0u32..256 {
            let input: Vec<_> = clauses
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1 << index) != 0)
                .map(|(_, clause)| clause.clone())
                .collect();
            let sat = (0u32..4).any(|assignment| {
                input.iter().all(|clause| {
                    clause.iter().any(|literal| {
                        ((assignment >> (literal >> 1)) & 1 == 1) == (literal & 1 == 0)
                    })
                })
            });
            let result = refute(&input, &[vec![0]], &limits());
            assert_eq!(result.is_ok(), !sat, "mask {mask}");
            if let Ok(proof) = result {
                validate(&proof, &input);
            }
        }
    }
    #[test]
    fn unsupported_learned_claims_and_invalid_atoms_are_refused() {
        assert_eq!(
            refute(&[vec![0, 2]], &[vec![0]], &limits()),
            Err(Refusal::NotRup)
        );
        assert_eq!(refute(&[vec![4]], &[], &limits()), Err(Refusal::Invalid));
        assert_eq!(refute(&[vec![0, 1]], &[], &limits()), Err(Refusal::NotRup));
        let input = vec![vec![0], vec![1]];
        validate(&refute(&input, &[vec![0, 2]], &limits()).unwrap(), &input);
    }
    #[test]
    fn exact_storage_and_deadline_bounds_never_return_a_partial_refutation() {
        let input = vec![vec![0], vec![1]];
        let exact = Limits {
            nodes: 3,
            literals: 2,
            ..limits()
        };
        validate(&refute(&input, &[], &exact).unwrap(), &input);
        for bound in [
            Limits { nodes: 2, ..exact },
            Limits {
                literals: 1,
                ..exact
            },
            Limits {
                operations: 0,
                ..exact
            },
            Limits {
                deadline: Some(Instant::now()),
                ..exact
            },
        ] {
            assert_eq!(refute(&input, &[], &bound), Err(Refusal::Resource));
        }
    }
}
