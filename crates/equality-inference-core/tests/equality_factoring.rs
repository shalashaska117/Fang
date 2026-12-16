use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Error, Limits, Literal, equality_factoring};

fn c(symbol: u32) -> Term {
    Term::Fun(symbol, vec![])
}
fn f(symbol: u32, argument: Term) -> Term {
    Term::Fun(symbol, vec![argument])
}
fn eq(left: Term, right: Term) -> Literal {
    Literal {
        positive: true,
        atom: Atom::Equal(left, right),
    }
}
fn pred(positive: bool, symbol: u32, argument: Term) -> Literal {
    Literal {
        positive,
        atom: Atom::Predicate(symbol, vec![argument]),
    }
}
fn premise() -> Vec<Literal> {
    vec![
        pred(true, 0, Term::Var(9)),
        eq(f(0, Term::Var(9)), f(3, Term::Var(9))),
        pred(false, 1, c(2)),
        eq(f(0, c(1)), c(2)),
        pred(true, 0, Term::Var(9)),
    ]
}
fn replay(
    input: &[Literal],
    first: usize,
    second: usize,
    limits: Limits,
) -> Result<Vec<Literal>, Error> {
    equality_factoring(
        input,
        first,
        second,
        &[(9, c(1))],
        &[1, 0, 0, 1],
        &[1, 1],
        &limits,
    )
    .map(|result| result.clause)
}

#[test]
fn keeps_order_multiplicity_and_certificate_variable_numbers() {
    let expected = vec![
        Literal {
            positive: false,
            atom: Atom::Equal(f(3, c(1)), c(2)),
        },
        pred(true, 0, c(1)),
        pred(false, 1, c(2)),
        eq(f(0, c(1)), c(2)),
        pred(true, 0, c(1)),
    ];
    assert_eq!(replay(&premise(), 1, 3, Limits::default()), Ok(expected));
}

#[test]
fn distinct_identical_equation_occurrences_are_allowed() {
    let input = vec![eq(c(1), c(2)), eq(c(1), c(2))];
    let result = replay(&input, 0, 1, Limits::default()).unwrap();
    assert_eq!(
        result,
        vec![
            Literal {
                positive: false,
                atom: Atom::Equal(c(2), c(2))
            },
            eq(c(1), c(2))
        ]
    );
    assert_eq!(
        replay(&input, 0, 0, Limits::default()),
        Err(Error::SameOccurrence)
    );
}

#[test]
fn rejects_polarity_predicates_bad_indices_and_unequal_left_sides() {
    for index in [1, 3] {
        let mut input = premise();
        input[index].positive = false;
        assert_eq!(
            replay(&input, 1, 3, Limits::default()),
            Err(Error::ExpectedPositiveEquality)
        );
    }
    assert_eq!(
        replay(&premise(), 0, 3, Limits::default()),
        Err(Error::ExpectedPositiveEquality)
    );
    assert_eq!(
        replay(&premise(), 1, 0, Limits::default()),
        Err(Error::ExpectedPositiveEquality)
    );
    assert_eq!(
        replay(&premise(), usize::MAX, 3, Limits::default()),
        Err(Error::PivotIndex)
    );
    assert_eq!(
        replay(&premise(), 1, 5, Limits::default()),
        Err(Error::PivotIndex)
    );
    let mut input = premise();
    input[3] = eq(f(0, c(2)), c(1));
    assert_eq!(
        replay(&input, 1, 3, Limits::default()),
        Err(Error::NotEqualized)
    );
}

#[test]
fn substitutions_are_simultaneous_and_ordered() {
    let input = vec![eq(Term::Var(9), c(0)), eq(Term::Var(9), c(1))];
    let result = equality_factoring(
        &input,
        0,
        1,
        &[(3, c(0)), (9, Term::Var(3))],
        &[0, 0],
        &[],
        &Limits::default(),
    )
    .unwrap();
    assert_eq!(
        result.clause,
        vec![
            Literal {
                positive: false,
                atom: Atom::Equal(c(0), c(1))
            },
            eq(Term::Var(3), c(1))
        ]
    );
    for sigma in [vec![(9, c(0)), (3, c(1))], vec![(9, c(0)), (9, c(1))]] {
        assert_eq!(
            equality_factoring(&input, 0, 1, &sigma, &[0, 0], &[], &Limits::default()),
            Err(Error::SubstitutionOrder)
        );
    }
}

#[test]
fn every_existing_resource_budget_is_enforced() {
    for (limits, error) in [
        (
            Limits {
                max_literals: 4,
                ..Limits::default()
            },
            Error::Literals,
        ),
        (
            Limits {
                max_bindings: 0,
                ..Limits::default()
            },
            Error::Bindings,
        ),
        (
            Limits {
                max_operations: 0,
                ..Limits::default()
            },
            Error::Operations,
        ),
        (
            Limits {
                max_output_nodes: 0,
                ..Limits::default()
            },
            Error::OutputNodes,
        ),
        (
            Limits {
                max_depth: 0,
                ..Limits::default()
            },
            Error::Depth,
        ),
    ] {
        assert_eq!(replay(&premise(), 1, 3, limits), Err(error));
    }
}

#[test]
fn validates_signatures_even_for_the_removed_literal() {
    assert_eq!(
        equality_factoring(
            &premise(),
            1,
            3,
            &[(9, c(1))],
            &[0, 0, 0, 1],
            &[1, 1],
            &Limits::default()
        ),
        Err(Error::FunctionArity)
    );
    assert_eq!(
        equality_factoring(
            &premise(),
            1,
            3,
            &[(9, c(1))],
            &[1, 0, 0, 1],
            &[],
            &Limits::default()
        ),
        Err(Error::UnknownPredicate)
    );
    assert_eq!(
        equality_factoring(
            &premise(),
            1,
            3,
            &[(9, c(17))],
            &[1, 0, 0, 1],
            &[1, 1],
            &Limits::default()
        ),
        Err(Error::UnknownFunction)
    );
}
