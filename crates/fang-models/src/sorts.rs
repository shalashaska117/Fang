// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Sorts of the flat clauses, as in Paradox: the positions one clause variable links share a sort, namely a
//! function's value and arguments, a predicate's arguments and the two sides of an equation. Each sort is also
//! classified as monotone or not.
//!
//! A sort is monotone when no clause has a naked variable of that sort: a variable that occurs in a positive
//! equation (either side of `x = y`, or the value of `f(..) = y`) and is not the value of a negative literal
//! `g(..) != y` of the same clause. A model whose monotone sort has `n` elements extends to any larger size of that
//! sort: every new element copies one old element `e` in every argument position, and no function takes it as a
//! value. Under this extension each literal of a ground instance keeps the truth value it has when every new element
//! is read as `e`, except a positive equation with a new element, which becomes false, and a negative `g(..) != y`
//! with `y` new, which becomes true. A clause without naked variables of the sort therefore stays true in every
//! instance. Claessen, Lillieström and Smallbone call such a sort monotonic ("Sort It Out with Monotonicity", CADE
//! 2011); this is their simplest sufficient test, on flat clauses.

use crate::flatten::{Flat, FlatClause};
use crate::search::Signature;

/// No sort: the position of an inactive symbol.
pub const NONE: u32 = u32::MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sorts {
    pub count: usize,
    /// For each function symbol, the sorts of its arguments then of its value; empty for an inactive symbol.
    pub functions: Vec<Vec<u32>>,
    /// For each predicate symbol, the sorts of its arguments; empty for an inactive symbol.
    pub predicates: Vec<Vec<u32>>,
    /// For each clause, the sort of each of its variables.
    pub variables: Vec<Vec<u32>>,
    pub monotone: Vec<bool>,
}

struct Union {
    parent: Vec<usize>,
}

impl Union {
    fn find(&mut self, item: usize) -> usize {
        let mut root = item;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        let mut current = item;
        while self.parent[current] != root {
            let next = self.parent[current];
            self.parent[current] = root;
            current = next;
        }
        root
    }

    fn join(&mut self, first: usize, second: usize) {
        let (first, second) = (self.find(first), self.find(second));
        if first != second {
            self.parent[first] = second;
        }
    }
}

/// The variables of a clause that occur in a positive equation and are not the value of a negative function
/// literal.
pub fn naked(clause: &FlatClause) -> Vec<bool> {
    let count = clause.variables as usize;
    let mut equated = vec![false; count];
    let mut defined = vec![false; count];
    for literal in &clause.literals {
        match literal {
            Flat::Same {
                positive: true,
                left,
                right,
            } => {
                equated[*left as usize] = true;
                equated[*right as usize] = true;
            }
            Flat::Function {
                positive, value, ..
            } => {
                if *positive {
                    equated[*value as usize] = true;
                } else {
                    defined[*value as usize] = true;
                }
            }
            _ => {}
        }
    }
    (0..count)
        .map(|variable| equated[variable] && !defined[variable])
        .collect()
}

/// Infer the sorts. With `separate` false every position is in one sort, which is then monotone only if no clause
/// has a naked variable at all.
pub fn infer(signature: &Signature, clauses: &[FlatClause], separate: bool) -> Sorts {
    let mut next = 0usize;
    let mut function_start = Vec::with_capacity(signature.functions.len());
    for &arity in &signature.functions {
        function_start.push(next);
        next += 1 + arity;
    }
    let mut predicate_start = Vec::with_capacity(signature.predicates.len());
    for &arity in &signature.predicates {
        predicate_start.push(next);
        next += arity;
    }
    let mut clause_start = Vec::with_capacity(clauses.len());
    for clause in clauses {
        clause_start.push(next);
        next += clause.variables as usize;
    }
    let mut union = Union {
        parent: (0..next).collect(),
    };
    for (clause, &offset) in clauses.iter().zip(&clause_start) {
        for literal in &clause.literals {
            match literal {
                Flat::Same { left, right, .. } => {
                    union.join(offset + *left as usize, offset + *right as usize)
                }
                Flat::Predicate {
                    symbol, arguments, ..
                } => {
                    for (place, &argument) in arguments.iter().enumerate() {
                        union.join(
                            predicate_start[*symbol as usize] + place,
                            offset + argument as usize,
                        );
                    }
                }
                Flat::Function {
                    symbol,
                    arguments,
                    value,
                    ..
                } => {
                    let start = function_start[*symbol as usize];
                    union.join(start, offset + *value as usize);
                    for (place, &argument) in arguments.iter().enumerate() {
                        union.join(start + 1 + place, offset + argument as usize);
                    }
                }
            }
        }
    }
    // Number the sorts in order of first use: functions, predicates, then clause variables.
    let mut number = vec![NONE; next];
    let mut count = 0usize;
    let mut sort_of = |position: usize, union: &mut Union| -> u32 {
        if !separate {
            count = 1;
            return 0;
        }
        let root = union.find(position);
        if number[root] == NONE {
            number[root] = count as u32;
            count += 1;
        }
        number[root]
    };
    let mut functions = Vec::with_capacity(signature.functions.len());
    for (symbol, &arity) in signature.functions.iter().enumerate() {
        if !signature.active_functions[symbol] {
            functions.push(Vec::new());
            continue;
        }
        let start = function_start[symbol];
        let mut sorts: Vec<u32> = (0..arity)
            .map(|place| sort_of(start + 1 + place, &mut union))
            .collect();
        sorts.push(sort_of(start, &mut union));
        functions.push(sorts);
    }
    let mut predicates = Vec::with_capacity(signature.predicates.len());
    for (symbol, &arity) in signature.predicates.iter().enumerate() {
        if !signature.active_predicates[symbol] {
            predicates.push(Vec::new());
            continue;
        }
        let start = predicate_start[symbol];
        predicates.push(
            (0..arity)
                .map(|place| sort_of(start + place, &mut union))
                .collect(),
        );
    }
    let mut variables = Vec::with_capacity(clauses.len());
    for (clause, &offset) in clauses.iter().zip(&clause_start) {
        variables.push(
            (0..clause.variables as usize)
                .map(|variable| sort_of(offset + variable, &mut union))
                .collect::<Vec<u32>>(),
        );
    }
    let mut monotone = vec![true; count];
    for (clause, sorts) in clauses.iter().zip(&variables) {
        for (variable, bare) in naked(clause).into_iter().enumerate() {
            if bare {
                monotone[sorts[variable] as usize] = false;
            }
        }
    }
    Sorts {
        count,
        functions,
        predicates,
        variables,
        monotone,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn signature(functions: Vec<usize>, predicates: Vec<usize>) -> Signature {
        Signature {
            active_functions: vec![true; functions.len()],
            active_predicates: vec![true; predicates.len()],
            functions,
            predicates,
            value_sorts: Vec::new(),
        }
    }

    #[test]
    fn predicate_positions_separate_and_equations_decide_monotonicity() {
        // f/1 into p's second argument; q's argument is a sort of its own; x = y on q's sort.
        let signature = signature(vec![1], vec![2, 1]);
        let clauses = vec![
            FlatClause {
                variables: 2,
                literals: vec![
                    Flat::Function {
                        positive: false,
                        symbol: 0,
                        arguments: vec![0],
                        value: 1,
                    },
                    Flat::Predicate {
                        positive: true,
                        symbol: 0,
                        arguments: vec![0, 1],
                    },
                ],
            },
            FlatClause {
                variables: 2,
                literals: vec![
                    Flat::Predicate {
                        positive: false,
                        symbol: 1,
                        arguments: vec![0],
                    },
                    Flat::Same {
                        positive: true,
                        left: 0,
                        right: 1,
                    },
                ],
            },
        ];
        let sorts = infer(&signature, &clauses, true);
        assert_eq!(sorts.count, 3);
        assert_eq!(sorts.functions[0], vec![0, 1]);
        assert_eq!(sorts.predicates, vec![vec![0, 1], vec![2]]);
        assert_eq!(sorts.variables, vec![vec![0, 1], vec![2, 2]]);
        assert_eq!(sorts.monotone, vec![true, true, false]);
        let single = infer(&signature, &clauses, false);
        assert_eq!(single.count, 1);
        assert_eq!(single.monotone, vec![false]);
    }

    #[test]
    fn a_defined_value_is_not_naked() {
        // g(x) != y | f(x) = y: y is defined by g, so the clause stays true when y is a copy.
        let clause = FlatClause {
            variables: 2,
            literals: vec![
                Flat::Function {
                    positive: false,
                    symbol: 1,
                    arguments: vec![0],
                    value: 1,
                },
                Flat::Function {
                    positive: true,
                    symbol: 0,
                    arguments: vec![0],
                    value: 1,
                },
            ],
        };
        assert_eq!(naked(&clause), vec![false, false]);
        // f(x) = x: x is naked.
        let identity = FlatClause {
            variables: 1,
            literals: vec![Flat::Function {
                positive: true,
                symbol: 0,
                arguments: vec![0],
                value: 0,
            }],
        };
        assert_eq!(naked(&identity), vec![true]);
    }
}
