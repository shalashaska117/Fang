// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Splitting: refutations through split clauses, their definitional certificates (written with every ordinary
//! step replayed and every new step checked against its definition), and agreement with brute force on small
//! ground-instantiable problems.

use super::*;
use crate::proof::SPLIT_HEADER;
use fang::syntax::Term;
use fang_equality_inference_core::{Atom as InputAtom, Clause, Literal};

fn constant(id: u32) -> Term {
    Term::Fun(id, vec![])
}

fn app(id: u32, arguments: Vec<Term>) -> Term {
    Term::Fun(id, arguments)
}

fn var(id: u32) -> Term {
    Term::Var(id)
}

fn pred(positive: bool, predicate: u32, arguments: Vec<Term>) -> Literal {
    Literal {
        positive,
        atom: InputAtom::Predicate(predicate, arguments),
    }
}

fn eq(positive: bool, left: Term, right: Term) -> Literal {
    Literal {
        positive,
        atom: InputAtom::Equal(left, right),
    }
}

const STRATEGY: [(&str, &str); 7] = [
    ("preset", "step5"),
    ("index", "on"),
    ("prune_passive", "on"),
    ("der", "on"),
    ("simplify_new", "on"),
    ("selection", "lookahead"),
    ("age_weight", "1:1"),
];

fn options(settings: &[(&str, &str)], avatar: bool) -> Options {
    // A bound turns a search that never ends into a reported `GivenLimit`.
    let mut all: Vec<(String, String)> = [("given_limit", "20000")]
        .iter()
        .chain(settings)
        .map(|(key, value)| (key.to_string(), value.to_string()))
        .collect();
    all.push(("avatar".into(), if avatar { "on" } else { "off" }.into()));
    Options::from_settings(&all).expect("options")
}

/// The defined names are `base`, `base + 1`, ... in order, and no other name is used.
fn assert_dense(text: &str, base: usize) {
    let defined: Vec<usize> = text
        .split("(define ")
        .skip(1)
        .map(|rest| rest.split(' ').next().unwrap().parse().unwrap())
        .collect();
    assert!(!defined.is_empty(), "{text}");
    for (rank, name) in defined.iter().enumerate() {
        assert_eq!(*name, base + rank, "{text}");
    }
    for rest in text.split("(component ").skip(1) {
        let name: usize = rest.split(' ').nth(1).unwrap().parse().unwrap();
        assert!(name >= base && name < base + defined.len(), "{text}");
    }
}

/// Run with splitting; a split refutation must yield a self-checked definitional certificate.
fn split_run(
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    settings: &[(&str, &str)],
) -> (Stop, Option<String>) {
    split_run_within(clauses, functions, predicates, settings, Limits::default())
}

/// `split_run` under `limits`.
fn split_run_within(
    clauses: &[Clause],
    functions: &[usize],
    predicates: &[usize],
    settings: &[(&str, &str)],
    limits: Limits,
) -> (Stop, Option<String>) {
    let options = options(settings, true);
    let mut search = Search::new(clauses, functions, predicates, &options, limits).expect("valid");
    let stop = search.run();
    let text = match stop {
        Stop::SplitRefutation => {
            let certificate = search.split_certificate().expect("split certificate");
            assert!(certificate.text.starts_with(SPLIT_HEADER));
            assert!(certificate.text.ends_with("))\n"));
            assert_eq!(certificate.unchecked, 0, "every ordinary step replayed");
            assert!(certificate.splits_used > 0);
            assert_dense(&certificate.text, predicates.len());
            Some(certificate.text)
        }
        Stop::Proof(empty) => {
            let certificate = search.certificate(empty, 1 << 24).expect("certificate");
            assert_eq!(certificate.unchecked, 0);
            Some(certificate.text)
        }
        _ => None,
    };
    (stop, text)
}

const SETTINGS: [&[(&str, &str)]; 4] = [
    &STRATEGY,
    &[("preset", "step1")],
    &[("preset", "step3"), ("index", "on")],
    &[("preset", "step5"), ("simplify_new", "on"), ("index", "on")],
];

#[test]
fn variable_disjoint_components_are_split_and_refuted() {
    // p(X) | q(Y), ~p(a), ~q(b).
    let clauses = vec![
        vec![pred(true, 0, vec![var(0)]), pred(true, 1, vec![var(1)])],
        vec![pred(false, 0, vec![constant(0)])],
        vec![pred(false, 1, vec![constant(1)])],
    ];
    for settings in SETTINGS {
        let (stop, text) = split_run(&clauses, &[0, 0], &[1, 1], settings);
        assert_eq!(stop, Stop::SplitRefutation, "{settings:?}");
        let text = text.unwrap();
        assert!(
            text.contains("(define 2 (clause (pos (pred 0 (v 0)))))"),
            "{text}"
        );
        assert!(text.contains("(split "), "{text}");
        assert!(text.contains("(component "), "{text}");
    }
}

#[test]
fn ground_components_share_a_name_with_their_complements() {
    // p(a) | q(b), ~p(a) | s(c), ~q(b) | s(c), ~s(c): every clause but the last splits into ground literals.
    let clauses = vec![
        vec![
            pred(true, 0, vec![constant(0)]),
            pred(true, 1, vec![constant(1)]),
        ],
        vec![
            pred(false, 0, vec![constant(0)]),
            pred(true, 2, vec![constant(2)]),
        ],
        vec![
            pred(false, 1, vec![constant(1)]),
            pred(true, 2, vec![constant(2)]),
        ],
        vec![pred(false, 2, vec![constant(2)])],
    ];
    for settings in SETTINGS {
        let (stop, text) = split_run(&clauses, &[0, 0, 0], &[1, 1, 1], settings);
        assert_eq!(stop, Stop::SplitRefutation, "{settings:?}");
        let text = text.unwrap();
        // Three ground names: p(a), q(b) and s(c), each defined once by its positive literal.
        assert_eq!(text.matches("(define ").count(), 3, "{text}");
        assert!(text.contains(" neg (lits"), "{text}");
    }
}

#[test]
fn dependencies_combine_across_two_splits() {
    // p(X) | q(Y), r(Z) | s(W), and every pair of one component from each clause is contradictory.
    let mut clauses = vec![
        vec![pred(true, 0, vec![var(0)]), pred(true, 1, vec![var(1)])],
        vec![pred(true, 2, vec![var(0)]), pred(true, 3, vec![var(1)])],
    ];
    for first in [0, 1] {
        for second in [2, 3] {
            clauses.push(vec![
                pred(false, first, vec![constant(0)]),
                pred(false, second, vec![constant(0)]),
            ]);
        }
    }
    for settings in SETTINGS {
        let (stop, text) = split_run(&clauses, &[0], &[1, 1, 1, 1], settings);
        assert_eq!(stop, Stop::SplitRefutation, "{settings:?}");
        assert!(text.unwrap().contains("(resolve "));
    }
}

#[test]
fn equational_components_carry_names_through_paramodulation() {
    // f(X) = a | g(Y) = b, f(c) != a | h(c) = a, h(c) != a, g(d) != b.
    let f = |x| app(2, vec![x]);
    let g = |x| app(3, vec![x]);
    let h = |x| app(6, vec![x]);
    let clauses = vec![
        vec![
            eq(true, f(var(0)), constant(0)),
            eq(true, g(var(1)), constant(1)),
        ],
        vec![
            eq(false, f(constant(4)), constant(0)),
            eq(true, h(constant(4)), constant(0)),
        ],
        vec![eq(false, h(constant(4)), constant(0))],
        vec![eq(false, g(constant(5)), constant(1))],
    ];
    let functions = [0, 0, 1, 1, 0, 0, 1];
    for settings in SETTINGS {
        let (stop, text) = split_run(&clauses, &functions, &[], settings);
        assert!(
            matches!(stop, Stop::SplitRefutation | Stop::Proof(_)),
            "{settings:?}: {stop:?}"
        );
        if stop == Stop::SplitRefutation {
            let text = text.unwrap();
            // Without ordering (step1) equations are also resolved directly.
            assert!(text.contains("(split ") && text.contains("(eq "), "{text}");
        }
    }
}

#[test]
fn a_satisfiable_split_problem_saturates() {
    let clauses = vec![
        vec![pred(true, 0, vec![var(0)]), pred(true, 1, vec![var(1)])],
        vec![pred(false, 0, vec![constant(0)])],
    ];
    for settings in SETTINGS {
        let (stop, _) = split_run(&clauses, &[0, 0], &[1, 1], settings);
        assert_eq!(stop, Stop::Saturated, "{settings:?}");
    }
}

#[test]
fn avatar_excludes_options_with_their_own_proof_expansion() {
    for key in ["goal_transform", "ground_joinability", "connectedness"] {
        let settings = [
            ("preset".to_string(), "step5".to_string()),
            ("avatar".to_string(), "on".to_string()),
            (key.to_string(), "on".to_string()),
        ];
        assert!(Options::from_settings(&settings).is_err(), "{key}");
    }
}

/// Unary predicates over two constants and two variables: every problem has a finite Herbrand expansion.
fn random_problem(next: &mut impl FnMut() -> u64) -> Vec<Clause> {
    let count = 2 + (next() % 7) as usize;
    (0..count)
        .map(|_| {
            let width = 1 + (next() % 3) as usize;
            (0..width)
                .map(|_| {
                    let argument = match next() % 4 {
                        0 => constant(0),
                        1 => constant(1),
                        2 => var(0),
                        _ => var(1),
                    };
                    pred(
                        next().is_multiple_of(2),
                        (next() % 3) as u32,
                        vec![argument],
                    )
                })
                .collect()
        })
        .collect()
}

/// Brute force over the six ground atoms p_i(c_j).
fn satisfiable(clauses: &[Clause]) -> bool {
    let value = |bits: u32, literal: &Literal, x: u32, y: u32| {
        let InputAtom::Predicate(predicate, arguments) = &literal.atom else {
            unreachable!("predicates only")
        };
        let constant = match &arguments[0] {
            Term::Fun(id, _) => *id,
            Term::Var(0) => x,
            Term::Var(_) => y,
        };
        let atom = bits >> (predicate * 2 + constant) & 1 == 1;
        atom == literal.positive
    };
    (0u32..64).any(|bits| {
        clauses.iter().all(|clause| {
            (0..2).all(|x| (0..2).all(|y| clause.iter().any(|l| value(bits, l, x, y))))
        })
    })
}

#[test]
fn split_outcomes_agree_with_brute_force() {
    let mut state = 0x2545_f491_4f6c_dd1du64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut split_refutations = 0;
    for round in 0..600 {
        let clauses = random_problem(&mut next);
        let expected = satisfiable(&clauses);
        // Step 1 keeps repeated literals, so its clause space is infinite here; it has its own test below.
        let settings = [SETTINGS[0], SETTINGS[2], SETTINGS[3]][round % 3];
        let (stop, _) = split_run(&clauses, &[0, 0], &[1, 1, 1], settings);
        match stop {
            Stop::Saturated => assert!(expected, "{clauses:?} {settings:?}"),
            Stop::Proof(_) => assert!(!expected, "{clauses:?} {settings:?}"),
            Stop::SplitRefutation => {
                split_refutations += 1;
                assert!(!expected, "{clauses:?} {settings:?}");
            }
            other => panic!("{other:?} {clauses:?} {settings:?}"),
        }
        let plain = options(settings, false);
        let mut search =
            Search::new(&clauses, &[0, 0], &[1, 1, 1], &plain, Limits::default()).unwrap();
        assert_eq!(
            matches!(search.run(), Stop::Saturated),
            expected,
            "{clauses:?}"
        );
    }
    assert!(split_refutations > 20, "{split_refutations}");
}

/// Unit equations and disequations over three constants, a unary predicate and two variables.
fn random_equational_problem(next: &mut impl FnMut() -> u64) -> Vec<Clause> {
    let term = |value: u64| match value % 5 {
        0 => constant(0),
        1 => constant(1),
        2 => constant(2),
        3 => var(0),
        _ => var(1),
    };
    let count = 3 + (next() % 6) as usize;
    // Every element is a or b, or p holds everywhere: a split whose first component invites equality factoring.
    let seed = vec![
        eq(true, var(0), constant(0)),
        eq(true, var(0), constant(1)),
        pred(true, 0, vec![var(1)]),
    ];
    std::iter::once(seed)
        .chain((0..count).map(|_| {
            let width = 1 + (next() % 3) as usize;
            (0..width)
                .map(|_| {
                    if next().is_multiple_of(3) {
                        pred(next().is_multiple_of(2), 0, vec![term(next())])
                    } else {
                        eq(!next().is_multiple_of(3), term(next()), term(next()))
                    }
                })
                .collect()
        }))
        .collect()
}

#[test]
fn split_certificates_self_check_with_equality_factoring_on() {
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let settings: [(&str, &str); 5] = [
        ("given_limit", "2000"),
        ("preset", "step5"),
        ("index", "on"),
        ("simplify_new", "on"),
        ("equality_factoring", "on"),
    ];
    let mut split = 0;
    for _ in 0..600 {
        let clauses = random_equational_problem(&mut next);
        // A deadline keeps a search that grows without bound from holding up the test.
        let limits = Limits {
            deadline: Some(std::time::Instant::now() + std::time::Duration::from_millis(300)),
            ..Limits::default()
        };
        let (stop, text) = split_run_within(&clauses, &[0, 0, 0], &[1], &settings, limits);
        if stop == Stop::SplitRefutation {
            assert!(text.is_some());
            split += 1;
        }
    }
    assert!(split > 20, "{split}");
}

#[test]
fn a_search_without_redundancy_elimination_still_stops_at_its_limit() {
    // ~q(X) | p(Y) | q(a), ~r(X) | p(b) | ~r(X), ~r(b) | r(Y) | r(Y), q(X) | ~p(X) | r(b), q(Y) | r(b) | ~p(Y),
    // q(X) | p(b), which is satisfiable: without splitting step 1 derives ever longer clauses.
    let (p, q, r) = (0, 1, 2);
    let (a, b) = (constant(0), constant(1));
    let clauses = vec![
        vec![
            pred(false, q, vec![var(0)]),
            pred(true, p, vec![var(1)]),
            pred(true, q, vec![a.clone()]),
        ],
        vec![
            pred(false, r, vec![var(0)]),
            pred(true, p, vec![b.clone()]),
            pred(false, r, vec![var(0)]),
        ],
        vec![
            pred(false, r, vec![b.clone()]),
            pred(true, r, vec![var(1)]),
            pred(true, r, vec![var(1)]),
        ],
        vec![
            pred(true, q, vec![var(0)]),
            pred(false, p, vec![var(0)]),
            pred(true, r, vec![b.clone()]),
        ],
        vec![
            pred(true, q, vec![var(1)]),
            pred(true, r, vec![b.clone()]),
            pred(false, p, vec![var(1)]),
        ],
        vec![pred(true, q, vec![var(0)]), pred(true, p, vec![b])],
    ];
    let (stop, _) = split_run(
        &clauses,
        &[0, 0],
        &[1, 1, 1],
        &[("preset", "step1"), ("given_limit", "300")],
    );
    assert!(
        matches!(stop, Stop::GivenLimit | Stop::Saturated),
        "{stop:?}"
    );
}
