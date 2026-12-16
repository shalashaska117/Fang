// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Bounded grounding for an isolated EPR producer. No solver result is accepted here.
#![forbid(unsafe_code)]
pub mod ackermann;
pub mod cdcl;
pub mod lazy;
pub mod model;
pub mod proof;
pub mod rup;
pub mod sat;
pub mod theory;
pub mod theory_witness;
use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub constants: usize,
    pub variables_per_clause: usize,
    pub instances: usize,
    pub literals: usize,
    pub atoms: usize,
    pub operations: usize,
    pub deadline: Option<Instant>,
}
impl Default for Limits {
    fn default() -> Self {
        Self {
            constants: 64,
            variables_per_clause: 8,
            instances: 100_000,
            literals: 1_000_000,
            atoms: 100_000,
            operations: 10_000_000,
            deadline: None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    Unsupported(&'static str),
    Invalid(&'static str),
    Resource(&'static str),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct GroundAtom {
    /// u32::MAX denotes equality, with exactly two arguments.
    pub predicate: u32,
    /// Original constant IDs, or the single abstract element 0 when no constant exists.
    pub arguments: Vec<u32>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroundClause {
    pub input: usize,
    /// Original variable ID to constant ID (abstract element 0 for constant-free inputs).
    pub assignment: Vec<(u32, u32)>,
    /// Atom `i` is encoded as `2*i` when positive, `2*i+1` when negative.
    /// Sorted and deduplicated; proof elaboration must recover original order.
    pub literals: Vec<u32>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Grounded {
    pub constants: Vec<u32>,
    pub atoms: Vec<GroundAtom>,
    pub clauses: Vec<GroundClause>,
    pub instances: usize,
    pub tautologies: usize,
}

struct Work<'a> {
    limits: &'a Limits,
    operations: usize,
}
impl Work<'_> {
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
}

/// Equality-free, function-free clauses. A constant-free signature uses one
/// abstract element; proof expansion represents it by a variable, not a new axiom.
pub fn ground(
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    limits: &Limits,
) -> Result<Grounded, Refusal> {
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
    let constants: Vec<u32> = (0..domain as u32).collect();
    let mut output = Grounded {
        constants,
        atoms: vec![],
        clauses: vec![],
        instances: 0,
        tautologies: 0,
    };
    let mut atom_ids = BTreeMap::<GroundAtom, u32>::new();
    let mut work = Work {
        limits,
        operations: 0,
    };
    let mut stored_literals = 0usize;
    for (input, clause) in clauses.iter().enumerate() {
        work.tick()?;
        let mut variables = BTreeSet::new();
        for literal in clause {
            work.tick()?;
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
                work.tick()?;
                match term {
                    Term::Var(variable) => {
                        variables.insert(*variable);
                    }
                    Term::Fun(symbol, args)
                        if args.is_empty() && (*symbol as usize) < functions.len() => {}
                    _ => return Err(Refusal::Invalid("function-free term")),
                }
                if variables.len() > limits.variables_per_clause {
                    return Err(Refusal::Resource("variables per clause"));
                }
            }
        }
        let variables: Vec<_> = variables.into_iter().collect();
        let mut count = 1usize;
        for _ in &variables {
            count = count
                .checked_mul(domain)
                .ok_or(Refusal::Resource("instance overflow"))?;
            if count > limits.instances.saturating_sub(output.instances) {
                return Err(Refusal::Resource("instances"));
            }
        }
        if count > limits.instances.saturating_sub(output.instances) {
            return Err(Refusal::Resource("instances"));
        }
        for ordinal in 0..count {
            work.tick()?;
            output.instances += 1;
            let mut digits = ordinal;
            let assignment: Vec<_> = variables
                .iter()
                .map(|&variable| {
                    let constant = (digits % domain) as u32;
                    digits /= domain;
                    (variable, constant)
                })
                .collect();
            let mut literals = Vec::new();
            for literal in clause {
                work.tick()?;
                if stored_literals.saturating_add(literals.len()) >= limits.literals {
                    return Err(Refusal::Resource("literals"));
                }
                let (predicate, args): (u32, Vec<&Term>) = match &literal.atom {
                    Atom::Predicate(predicate, args) => (*predicate, args.iter().collect()),
                    Atom::Equal(left, right) => (u32::MAX, vec![left, right]),
                };
                let mut arguments = Vec::new();
                for term in args {
                    work.tick()?;
                    arguments.push(match term {
                        Term::Fun(symbol, _) => *symbol,
                        Term::Var(variable) => {
                            assignment[assignment
                                .binary_search_by_key(variable, |&(v, _)| v)
                                .expect("validated variable")]
                            .1
                        }
                    });
                }
                let atom = GroundAtom {
                    predicate,
                    arguments,
                };
                let id = if let Some(&id) = atom_ids.get(&atom) {
                    id
                } else {
                    if output.atoms.len() >= limits.atoms
                        || output.atoms.len() > (u32::MAX / 2) as usize
                    {
                        return Err(Refusal::Resource("atoms"));
                    }
                    let id = output.atoms.len() as u32;
                    output.atoms.push(atom.clone());
                    atom_ids.insert(atom, id);
                    id
                };
                literals.push(2 * id + u32::from(!literal.positive));
            }
            literals.sort_unstable();
            literals.dedup();
            if literals.windows(2).any(|pair| pair[0] ^ 1 == pair[1]) {
                output.tautologies += 1;
            } else {
                stored_literals = stored_literals
                    .checked_add(literals.len())
                    .ok_or(Refusal::Resource("literal overflow"))?;
                output.clauses.push(GroundClause {
                    input,
                    assignment,
                    literals,
                });
            }
        }
    }
    if limits.deadline.is_some_and(fang_models::cli_io::past) {
        return Err(Refusal::Resource("deadline"));
    }
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fang_equality_inference_core::Literal;
    fn p(positive: bool, args: Vec<Term>) -> Literal {
        Literal {
            positive,
            atom: Atom::Predicate(0, args),
        }
    }
    #[test]
    fn sparse_variable_ids_and_exact_limits_keep_original_origins() {
        let input = vec![vec![p(true, vec![Term::Var(7), Term::Var(u32::MAX)])]];
        let limits = Limits {
            instances: 4,
            literals: 4,
            atoms: 4,
            ..Limits::default()
        };
        let result = ground(&input, &[0, 0], &[2], &limits).unwrap();
        assert_eq!(result.instances, 4);
        assert_eq!(result.clauses[3].assignment, vec![(7, 1), (u32::MAX, 1)]);
        assert!(result.clauses.iter().all(|clause| clause.input == 0));
        for smaller in [
            Limits {
                instances: 3,
                ..limits
            },
            Limits {
                literals: 3,
                ..limits
            },
            Limits { atoms: 3, ..limits },
            Limits {
                variables_per_clause: 1,
                ..limits
            },
            Limits {
                operations: 0,
                ..limits
            },
        ] {
            assert!(matches!(
                ground(&input, &[0, 0], &[2], &smaller),
                Err(Refusal::Resource(_))
            ));
        }
    }
    #[test]
    fn every_two_element_interpretation_agrees_with_universal_instances() {
        let x = Term::Var(7);
        let y = Term::Var(99);
        let terms = [
            x.clone(),
            y.clone(),
            Term::Fun(0, vec![]),
            Term::Fun(1, vec![]),
        ];
        let mut compared = 0;
        for a in 0..4 {
            for b in 0..4 {
                for signs in 0..4 {
                    let clause = vec![
                        p(signs & 1 == 0, vec![terms[a].clone()]),
                        p(signs & 2 == 0, vec![terms[b].clone()]),
                    ];
                    let result = ground(
                        std::slice::from_ref(&clause),
                        &[0, 0],
                        &[1],
                        &Limits::default(),
                    )
                    .unwrap();
                    for table in 0u8..4 {
                        let expected = (0..2).all(|x| {
                            (0..2).all(|y| {
                                clause.iter().any(|literal| {
                                    let Atom::Predicate(_, args) = &literal.atom else {
                                        unreachable!()
                                    };
                                    let value = match args[0] {
                                        Term::Var(7) => x,
                                        Term::Var(99) => y,
                                        Term::Fun(f, _) => f,
                                        _ => unreachable!(),
                                    };
                                    ((table >> value) & 1 == 1) == literal.positive
                                })
                            })
                        });
                        let actual = result.clauses.iter().all(|clause| {
                            clause.literals.iter().any(|&literal| {
                                let atom = &result.atoms[(literal >> 1) as usize];
                                ((table >> atom.arguments[0]) & 1 == 1) == (literal & 1 == 0)
                            })
                        });
                        assert_eq!(actual, expected);
                        compared += 1;
                    }
                }
            }
        }
        assert_eq!(compared, 256);
    }
    #[test]
    fn unsupported_or_invalid_tasks_never_return_partial_grounding() {
        let valid = vec![p(true, vec![Term::Var(0)])];
        let equality = vec![Literal {
            positive: true,
            atom: Atom::Equal(Term::Var(0), Term::Var(0)),
        }];
        let with_equality =
            ground(&[valid.clone(), equality], &[0], &[1], &Limits::default()).unwrap();
        assert_eq!(with_equality.atoms[1].predicate, u32::MAX);
        let abstract_ground =
            ground(std::slice::from_ref(&valid), &[], &[1], &Limits::default()).unwrap();
        assert_eq!(abstract_ground.constants, vec![0]);
        assert_eq!(abstract_ground.clauses[0].assignment, vec![(0, 0)]);
        assert!(matches!(
            ground(std::slice::from_ref(&valid), &[1], &[1], &Limits::default()),
            Err(Refusal::Unsupported(_))
        ));
        assert!(matches!(
            ground(std::slice::from_ref(&valid), &[0], &[2], &Limits::default()),
            Err(Refusal::Invalid(_))
        ));
        assert!(matches!(
            ground(
                &[valid],
                &[0],
                &[1],
                &Limits {
                    deadline: Some(Instant::now()),
                    ..Limits::default()
                }
            ),
            Err(Refusal::Resource("deadline"))
        ));
        let empty = ground(&[vec![]], &[0], &[], &Limits::default()).unwrap();
        assert_eq!(empty.clauses.len(), 1);
        assert!(empty.clauses[0].literals.is_empty());
    }
}
