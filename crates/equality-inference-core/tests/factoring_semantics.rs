#![forbid(unsafe_code)]

use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause, Limits, Literal, equality_factoring};

// A separate finite interpretation oracle. It does not use substitution,
// unification, or clause evaluation from the inference implementation.
struct Model {
    constants: [usize; 2],
    function: [usize; 2],
    predicate: [bool; 2],
}

impl Model {
    fn from_bits(bits: usize) -> Self {
        Self {
            constants: [bits & 1, (bits >> 1) & 1],
            function: [(bits >> 2) & 1, (bits >> 3) & 1],
            predicate: [bits & 16 != 0, bits & 32 != 0],
        }
    }

    fn term(&self, term: &Term, assignment: usize) -> usize {
        match term {
            Term::Var(0) => assignment & 1,
            Term::Var(7) => (assignment >> 1) & 1,
            Term::Var(9) => (assignment >> 2) & 1,
            Term::Fun(symbol @ 0..=1, args) if args.is_empty() => self.constants[*symbol as usize],
            Term::Fun(2, args) if args.len() == 1 => self.function[self.term(&args[0], assignment)],
            _ => panic!("term outside the test signature"),
        }
    }

    fn clause(&self, clause: &[Literal], assignment: usize) -> bool {
        clause.iter().any(|literal| {
            let value = match &literal.atom {
                Atom::Equal(left, right) => {
                    self.term(left, assignment) == self.term(right, assignment)
                }
                Atom::Predicate(0, args) if args.len() == 1 => {
                    self.predicate[self.term(&args[0], assignment)]
                }
                _ => panic!("atom outside the test signature"),
            };
            literal.positive == value
        })
    }

    fn universally_true(&self, clause: &[Literal]) -> bool {
        (0..8).all(|assignment| self.clause(clause, assignment))
    }
}

fn constant(symbol: u32) -> Term {
    Term::Fun(symbol, vec![])
}

fn function(term: Term) -> Term {
    Term::Fun(2, vec![term])
}

fn equal(left: Term, right: Term) -> Literal {
    Literal {
        positive: true,
        atom: Atom::Equal(left, right),
    }
}

fn reconstruct(premise: &[Literal], first: usize, second: usize) -> Clause {
    equality_factoring(
        premise,
        first,
        second,
        &[(0, Term::Var(9)), (7, Term::Var(9))],
        &[0, 0, 1],
        &[1],
        &Limits::default(),
    )
    .expect("well-formed factoring instance")
    .clause
}

#[test]
fn factoring_preserves_truth_in_all_two_element_interpretations() {
    let terms = [
        constant(0),
        constant(1),
        Term::Var(0),
        Term::Var(7),
        Term::Var(9),
        function(Term::Var(0)),
        function(Term::Var(7)),
        function(Term::Var(9)),
    ];
    let mut true_premises = 0;
    let mut false_premises = 0;
    for left_right in &terms {
        for right_right in &terms {
            for first in 0..3 {
                for second in 0..3 {
                    if first == second {
                        continue;
                    }
                    for positive in [false, true] {
                        let residual = Literal {
                            positive,
                            atom: Atom::Predicate(0, vec![Term::Var(7)]),
                        };
                        let mut premise = vec![residual; 3];
                        premise[first] = equal(function(Term::Var(0)), left_right.clone());
                        premise[second] = equal(function(Term::Var(7)), right_right.clone());
                        let conclusion = reconstruct(&premise, first, second);
                        for bits in 0..64 {
                            let model = Model::from_bits(bits);
                            if model.universally_true(&premise) {
                                true_premises += 1;
                                assert!(
                                    model.universally_true(&conclusion),
                                    "model {bits}, positions {first}/{second}, premise {premise:?}, conclusion {conclusion:?}"
                                );
                            } else {
                                false_premises += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    assert!(true_premises > 0 && false_premises > 0);
    assert_eq!(true_premises + false_premises, 49_152);
}

#[test]
fn semantic_oracle_detects_wrong_polarity_and_missing_retained_equation() {
    let premise = vec![
        equal(function(Term::Var(0)), constant(0)),
        equal(function(Term::Var(7)), constant(1)),
    ];
    let model = Model::from_bits(2); // a=0, b=1, f is constantly 0.
    let conclusion = reconstruct(&premise, 0, 1);
    assert!(model.universally_true(&premise));
    assert!(model.universally_true(&conclusion));
    let mut wrong_polarity = conclusion;
    wrong_polarity[0].positive = true;
    assert!(!model.universally_true(&wrong_polarity));

    let premise = vec![equal(constant(0), constant(0)); 2];
    let model = Model::from_bits(0);
    let mut conclusion = reconstruct(&premise, 0, 1);
    assert!(model.universally_true(&premise));
    assert!(model.universally_true(&conclusion));
    conclusion.pop().expect("retained second equality");
    assert!(!model.universally_true(&conclusion));
}
