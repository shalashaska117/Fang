// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Name ground structure before flattening. Flattening gives every term occurrence, constants included, a clause
//! variable, so a clause with k distinct ground terms has domain^k instances: a ground clause over 18 terms is out of
//! reach at domain 2. Here every ground term f(t1..tn) with n > 0 becomes a fresh constant c with the definition
//! f(c1..cn) = c, and, in a clause with more than one literal, every ground literal becomes a fresh nullary predicate
//! q with the two definitions ~q | A and q | ~A for its atom A. A definition has at most one variable per argument
//! and one for the value.
//!
//! The named set is a conservative extension of the input: in any model of the definitions c denotes the value of t
//! and q has the truth value of A, so every rewritten clause takes the truth value of its original under every
//! assignment; conversely every model of the input extends to the definitions over the same domain. Model sizes are
//! therefore unchanged, and a model of the named set restricted to the input's symbols is a model of the input. The
//! certificate writes only the input's symbols, and the Lean model checker evaluates the original formulas on it, so
//! the naming is never trusted.
use crate::clausify::{Clause, Literal, Signature};
use crate::problem::Term;
use std::collections::HashMap;

struct Namer<'a> {
    signature: &'a mut Signature,
    terms: HashMap<(u32, Vec<Term>), u32>,
    atoms: HashMap<Literal, u32>,
    definitions: Vec<Clause>,
}

fn ground(term: &Term) -> bool {
    match term {
        Term::Var(_) => false,
        Term::App(_, arguments) => arguments.iter().all(ground),
    }
}

impl Namer<'_> {
    /// The term with every ground subterm of positive arity replaced by its constant.
    fn term(&mut self, term: &Term) -> Term {
        let Term::App(symbol, arguments) = term else {
            return term.clone();
        };
        if arguments.is_empty() {
            return term.clone();
        }
        let named: Vec<Term> = arguments.iter().map(|item| self.term(item)).collect();
        if !named.iter().all(ground) {
            return Term::App(*symbol, named);
        }
        let key = (*symbol, named);
        if let Some(&constant) = self.terms.get(&key) {
            return Term::App(constant, Vec::new());
        }
        let constant = self.signature.functions.len() as u32;
        self.signature.functions.push(0);
        self.definitions.push(vec![Literal::Equal(
            true,
            Term::App(key.0, key.1.clone()),
            Term::App(constant, Vec::new()),
        )]);
        self.terms.insert(key, constant);
        Term::App(constant, Vec::new())
    }

    fn literal(&mut self, literal: &Literal) -> Literal {
        match literal {
            Literal::Predicate(sign, symbol, arguments) => Literal::Predicate(
                *sign,
                *symbol,
                arguments.iter().map(|item| self.term(item)).collect(),
            ),
            Literal::Equal(sign, left, right) => {
                Literal::Equal(*sign, self.term(left), self.term(right))
            }
        }
    }

    /// The nullary predicate naming the positive atom of a ground literal.
    fn atom(&mut self, literal: &Literal) -> Literal {
        let (sign, atom) = match literal {
            Literal::Predicate(sign, symbol, arguments) => {
                (*sign, Literal::Predicate(true, *symbol, arguments.clone()))
            }
            Literal::Equal(sign, left, right) => {
                (*sign, Literal::Equal(true, left.clone(), right.clone()))
            }
        };
        let name = match self.atoms.get(&atom) {
            Some(&name) => name,
            None => {
                let name = self.signature.predicates.len() as u32;
                self.signature.predicates.push(0);
                let negated = match &atom {
                    Literal::Predicate(_, symbol, arguments) => {
                        Literal::Predicate(false, *symbol, arguments.clone())
                    }
                    Literal::Equal(_, left, right) => {
                        Literal::Equal(false, left.clone(), right.clone())
                    }
                };
                self.definitions.push(vec![
                    Literal::Predicate(false, name, Vec::new()),
                    atom.clone(),
                ]);
                self.definitions
                    .push(vec![Literal::Predicate(true, name, Vec::new()), negated]);
                self.atoms.insert(atom, name);
                name
            }
        };
        Literal::Predicate(sign, name, Vec::new())
    }
}

fn literal_ground(literal: &Literal) -> bool {
    match literal {
        Literal::Predicate(_, _, arguments) => arguments.iter().all(ground),
        Literal::Equal(_, left, right) => ground(left) && ground(right),
    }
}

/// Whether naming a ground literal removes at least one flattened variable: it has a term argument.
fn worth_naming(literal: &Literal) -> bool {
    match literal {
        Literal::Predicate(_, _, arguments) => !arguments.is_empty(),
        Literal::Equal(..) => true,
    }
}

/// The clauses with ground terms and ground literals named, followed by the definitions; `signature` gains the new
/// constants (arity 0 functions) and nullary predicates.
pub fn name_ground(clauses: &[Clause], signature: &mut Signature) -> Vec<Clause> {
    let mut namer = Namer {
        signature,
        terms: HashMap::new(),
        atoms: HashMap::new(),
        definitions: Vec::new(),
    };
    let mut named = Vec::with_capacity(clauses.len());
    for clause in clauses {
        let mut rewritten: Clause = clause
            .iter()
            .map(|literal| namer.literal(literal))
            .collect();
        if rewritten.len() > 1 {
            for literal in &mut rewritten {
                if literal_ground(literal) && worth_naming(literal) {
                    *literal = namer.atom(literal);
                }
            }
        }
        named.push(rewritten);
    }
    named.append(&mut namer.definitions);
    named
}

#[cfg(test)]
mod tests {
    use super::*;

    fn app(symbol: u32, arguments: Vec<Term>) -> Term {
        Term::App(symbol, arguments)
    }

    #[test]
    fn ground_terms_and_literals_get_names_with_definitions() {
        // f is 0 (binary), a is 1 and b is 2 (constants); p is predicate 0 (unary).
        let mut signature = Signature {
            functions: vec![2, 0, 0],
            predicates: vec![1],
        };
        let fab = app(0, vec![app(1, vec![]), app(2, vec![])]);
        let clauses = vec![
            vec![
                Literal::Equal(true, fab.clone(), app(1, vec![])),
                Literal::Predicate(false, 0, vec![fab.clone()]),
            ],
            vec![Literal::Predicate(
                true,
                0,
                vec![app(0, vec![Term::Var(0), app(1, vec![])])],
            )],
        ];
        let named = name_ground(&clauses, &mut signature);
        // One constant for f(a,b), two nullary predicates for the two ground literals.
        assert_eq!(signature.functions, vec![2, 0, 0, 0]);
        assert_eq!(signature.predicates, vec![1, 0, 0]);
        assert_eq!(
            named[0],
            vec![
                Literal::Predicate(true, 1, vec![]),
                Literal::Predicate(false, 2, vec![])
            ]
        );
        // The non-ground term keeps its structure.
        assert_eq!(named[1], clauses[1]);
        // f(a,b) = c3, then the two definitions of each named atom.
        assert_eq!(named[2], vec![Literal::Equal(true, fab, app(3, vec![]))]);
        assert_eq!(named.len(), 2 + 1 + 4);
        assert_eq!(
            named[3],
            vec![
                Literal::Predicate(false, 1, vec![]),
                Literal::Equal(true, app(3, vec![]), app(1, vec![]))
            ]
        );
    }

    #[test]
    fn unit_ground_clauses_keep_their_literal() {
        let mut signature = Signature {
            functions: vec![0, 0],
            predicates: vec![],
        };
        let clauses = vec![vec![Literal::Equal(false, app(0, vec![]), app(1, vec![]))]];
        let named = name_ground(&clauses, &mut signature);
        assert_eq!(named, clauses);
        assert_eq!(signature.functions.len(), 2);
    }
}
