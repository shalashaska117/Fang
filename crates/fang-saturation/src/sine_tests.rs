// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The two optional SInE refinements, each on its own: top-level seeds (`sine_top_level`) and the symbols of the
//! original formulas (`sine_original_symbols`). Both default off; both leave the satisfiability claim refused
//! whenever premises are selected.

use crate::options::Options;
use crate::producer::{Refutation, refute_prepared};
use crate::sine::{Group, Groups, Variant, levels_variant, select, select_variant};
use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause, Literal};
use fang_tptp_coverage_candidate::Root;
use fang_tptp_signed_roles::{Limits, Selection};

fn constant(id: u32) -> Term {
    Term::Fun(id, vec![])
}

fn var(id: u32) -> Term {
    Term::Var(id)
}

fn pred(positive: bool, predicate: u32, arguments: Vec<Term>) -> Literal {
    Literal {
        positive,
        atom: Atom::Predicate(predicate, arguments),
    }
}

/// One group per clause, the first a goal unless `goal` is false; `top` marks the top-level groups.
fn singletons(count: usize, goal: bool, top: &[usize]) -> Vec<Group> {
    (0..count)
        .map(|index| Group {
            clauses: index..index + 1,
            goal: goal && index == 0,
            top_level: top.contains(&index),
        })
        .collect()
}

fn complete() -> Options {
    let mut options = Options::preset("step5").unwrap();
    options.index = true;
    options.equality_factoring = true;
    options.demod_check = true;
    options
}

fn bundle(files: &[(&str, &str)]) -> fang_tptp_coverage_candidate::Bundle {
    fang_tptp_signed_bundle::sealed(
        files
            .iter()
            .map(|(path, text)| (Root::Base, path.to_string(), text.as_bytes().to_vec()))
            .collect(),
    )
}

fn prepared_bundle(files: &[(&str, &str)]) -> fang_tptp_signed_roles::Prepared {
    fang_tptp_signed_bundle::prepare_bundle_task_named(
        &bundle(files),
        Selection::Goal(0),
        &Limits::default(),
        8,
    )
    .unwrap()
    .1
}

#[test]
fn ranked_filter_keeps_whole_declarations_and_rescores_symbols() {
    // The bridge introduces q. Its naming predicate and Skolem witness
    // contribute no penalty and both clauses survive. Clause 6 has no group.
    let clauses = vec![
        vec![pred(false, 0, vec![constant(0)])],
        vec![pred(true, 0, vec![constant(1)])],
        vec![
            pred(true, 0, vec![constant(0)]),
            pred(false, 3, vec![constant(2)]),
        ],
        vec![
            pred(true, 3, vec![constant(2)]),
            pred(false, 1, vec![var(0)]),
        ],
        vec![pred(true, 1, vec![var(0)])],
        vec![pred(true, 2, vec![constant(1)])],
        vec![pred(true, 0, vec![])],
    ];
    let mut groups = singletons(6, true, &[]);
    groups[2].clauses.end = 4;
    groups.remove(3);
    let groups = Groups {
        groups,
        introduced: (2, 3),
    };
    let mut options = complete();
    options.premise_rank = Some(2);
    assert_eq!(
        groups.selected(&clauses, &options).unwrap(),
        [true, false, true, true, true, false, true]
    );
}

#[test]
fn ranked_filter_uses_original_order_for_ties_and_respects_seeds() {
    let clauses = vec![vec![pred(true, 0, vec![])]; 4];
    let groups = Groups {
        groups: singletons(4, false, &[2]),
        introduced: (0, 1),
    };
    let mut options = complete();
    options.premise_rank = Some(1);
    assert_eq!(groups.selected(&clauses, &options).unwrap(), [true; 4]);
    options.sine_top_level = true;
    assert_eq!(
        groups.selected(&clauses, &options).unwrap(),
        [true, false, true, false]
    );
    options.premise_rank = Some(usize::MAX);
    assert_eq!(groups.selected(&clauses, &options).unwrap(), [true; 4]);
}

#[test]
fn ranked_filter_does_not_claim_saturation_of_an_inconsistent_input() {
    let prepared = prepared_bundle(&[(
        "top.p",
        "fof(a,axiom,p(b)).fof(b,axiom,q).fof(c,axiom,~q).fof(g,conjecture,p(a)).",
    )]);
    let mut options = complete();
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Candidate { .. }
    ));
    options.premise_rank = Some(1);
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Unknown { .. }
    ));
    assert_eq!(
        crate::search::saturation_claim::complete_configuration(&options),
        Err("premise selection")
    );
}

#[test]
fn ranked_filter_is_an_opt_in_alternative_to_sine() {
    assert_eq!(complete().premise_rank, None);
    let settings = |text: &str| Options::from_settings(&[("portfolio".into(), text.into())]);
    let options = settings("1/step5,premise_rank:32;2/step5,premise_rank:off").unwrap();
    assert_eq!(options.portfolio[0].1.premise_rank, Some(32));
    assert_eq!(options.portfolio[1].1.premise_rank, None);
    assert!(settings("1/step5,premise_rank:0").is_err());
    assert!(settings("1/step5,premise_rank:32,sine:2.0").is_err());
    assert!(settings("1/step5,premise_rank:32,sine_layer:on").is_err());
}

#[test]
fn top_level_premises_seed_the_selection() {
    // Predicates p, q, r, s, t; constants a, c, d. Goal ~p(a) and premise q(c) in the top-level file; included
    // ~q(x) | r(x), p(x) | s(x), t(d). Premise occurrences: q 2, every other symbol 1; tolerance 2.
    let clauses: Vec<Clause> = vec![
        vec![pred(false, 0, vec![constant(0)])],
        vec![pred(true, 1, vec![constant(1)])],
        vec![pred(false, 1, vec![var(0)]), pred(true, 2, vec![var(0)])],
        vec![pred(true, 0, vec![var(0)]), pred(true, 3, vec![var(0)])],
        vec![pred(true, 4, vec![constant(2)])],
    ];
    let groups = singletons(5, true, &[0, 1]);
    let top = Variant {
        top_level_seeds: true,
        introduced: None,
    };
    // From the goal only p is reached: q(c) and the rule it triggers stay out.
    let original = vec![true, false, false, true, false];
    assert_eq!(select(&clauses, &groups, 2.0, None), original);
    assert_eq!(
        select_variant(&clauses, &groups, 2.0, None, 0, Variant::default()),
        original
    );
    // q(c) is a seed: q reaches ~q(x) | r(x) in the first round; t(d) is never reached.
    let seeded = vec![true, true, true, true, false];
    assert_eq!(select_variant(&clauses, &groups, 2.0, None, 0, top), seeded);
    assert_eq!(
        select_variant(&clauses, &groups, 2.0, Some(1), 0, top),
        seeded
    );
    assert_eq!(
        levels_variant(&clauses, &groups, 2.0, 0, top),
        vec![0, 0, 1, 1, u32::MAX]
    );
    // Without a top-level premise the refinement changes nothing.
    let included = singletons(5, true, &[0]);
    assert_eq!(
        select_variant(&clauses, &included, 2.0, None, 0, top),
        original
    );
    // Without a goal the top-level premises still seed; the original selection keeps everything.
    let no_goal = singletons(5, false, &[0, 1]);
    assert_eq!(select(&clauses, &no_goal, 2.0, None), vec![true; 5]);
    assert_eq!(
        select_variant(&clauses, &no_goal, 2.0, None, 0, top),
        seeded
    );
    // No seed at all keeps everything.
    let nothing = singletons(5, false, &[]);
    assert_eq!(
        select_variant(&clauses, &nothing, 2.0, None, 0, top),
        vec![true; 5]
    );
}

#[test]
fn introduced_symbols_are_left_out() {
    let introduced = |functions, predicates| Variant {
        top_level_seeds: false,
        introduced: Some((functions, predicates)),
    };
    // A Skolem constant. Functions a 0, b 1, the Skolem constant 2; predicates q 0, t 1. Goal ~q(a); premises
    // {q(a), t(sk)}, ~q(x) | t(x), t(a) | q(b). Occurrences: q 3, t 3, a 2, b 1, sk 1; tolerance 1.
    let clauses: Vec<Clause> = vec![
        vec![pred(false, 0, vec![constant(0)])],
        vec![pred(true, 0, vec![constant(0)])],
        vec![pred(true, 1, vec![constant(2)])],
        vec![pred(false, 0, vec![var(0)]), pred(true, 1, vec![var(0)])],
        vec![
            pred(true, 1, vec![constant(0)]),
            pred(true, 0, vec![constant(1)]),
        ],
    ];
    let groups = vec![
        Group {
            clauses: 0..1,
            goal: true,
            top_level: false,
        },
        Group {
            clauses: 1..3,
            goal: false,
            top_level: false,
        },
        Group {
            clauses: 3..4,
            goal: false,
            top_level: false,
        },
        Group {
            clauses: 4..5,
            goal: false,
            top_level: false,
        },
    ];
    // The Skolem constant is the first premise's rarest symbol, so only it triggers that premise.
    assert_eq!(
        select(&clauses, &groups, 1.0, None),
        vec![true, false, false, true, false]
    );
    // On the original symbols its rarest is a, which the goal reaches.
    assert_eq!(
        select_variant(&clauses, &groups, 1.0, None, 0, introduced(2, 2)),
        vec![true, true, true, true, false]
    );
    // A boundary above every symbol is the original selection.
    assert_eq!(
        select_variant(&clauses, &groups, 1.0, None, 0, introduced(3, 2)),
        select(&clauses, &groups, 1.0, None)
    );
    // A naming predicate. Predicates q 0, t 1, the named predicate 2; functions a 0, b 1. Goal ~q(a); premises
    // {n(a), ~n(x) | q(x)}, ~q(x) | t(x), t(a) | q(b). Occurrences: q 3, a 2, t 2, n 1, b 1; tolerance 1.
    let clauses: Vec<Clause> = vec![
        vec![pred(false, 0, vec![constant(0)])],
        vec![pred(true, 2, vec![constant(0)])],
        vec![pred(false, 2, vec![var(0)]), pred(true, 0, vec![var(0)])],
        vec![pred(false, 0, vec![var(0)]), pred(true, 1, vec![var(0)])],
        vec![
            pred(true, 1, vec![constant(0)]),
            pred(true, 0, vec![constant(1)]),
        ],
    ];
    assert_eq!(
        select(&clauses, &groups, 1.0, None),
        vec![true, false, false, false, false]
    );
    assert_eq!(
        select_variant(&clauses, &groups, 1.0, None, 0, introduced(2, 2)),
        vec![true, true, true, false, false]
    );
}

#[test]
fn groups_of_a_bundle_mark_top_level_declarations_and_introduced_symbols() {
    let prepared = prepared_bundle(&[
        (
            "top.p",
            "include('ax.ax').fof(premise,axiom,?[X]:link(c,X)).fof(goal,conjecture,target(c)).",
        ),
        ("ax.ax", "fof(rule,axiom,![X,Y]:(link(X,Y)=>target(X)))."),
    ]);
    let groups = Groups::of(&prepared);
    let marks: Vec<(bool, bool)> = groups
        .groups
        .iter()
        .map(|group| (group.goal, group.top_level))
        .collect();
    assert_eq!(marks, vec![(false, false), (false, true), (true, true)]);
    // c is the one original function; the premise's Skolem constant follows it.
    assert_eq!(prepared.original_functions, 1);
    assert_eq!(prepared.function_arities.len(), 2);
    assert_eq!(
        groups.introduced,
        (1, u32::try_from(prepared.original_predicates).unwrap())
    );
    let mut options = complete();
    assert_eq!(groups.variant(&options), Variant::default());
    options.sine_top_level = true;
    options.sine_original_symbols = true;
    assert_eq!(
        groups.variant(&options),
        Variant {
            top_level_seeds: true,
            introduced: Some(groups.introduced),
        }
    );
    // Without an included declaration none is top-level: outside a bundle, and in a bundle of one file (here with a
    // generated disequality between its distinct objects).
    let single = fang_tptp_signed_roles::prepare_task(
        b"fof(premise,axiom,link(c,d)).fof(goal,conjecture,target(c)).",
        Selection::Goal(0),
        &Limits::default(),
    )
    .unwrap();
    let one_file = prepared_bundle(&[(
        "top.p",
        "fof(premise,axiom,link(\"c\",\"d\")).fof(goal,conjecture,target(\"c\")).",
    )]);
    assert!(one_file.origins.iter().any(|origin| origin.file == Some(0)));
    for prepared in [single, one_file] {
        assert!(
            Groups::of(&prepared)
                .groups
                .iter()
                .all(|group| !group.top_level)
        );
    }
}

/// The rule is reached only through the top-level premise's symbol `link`: `target` occurs in four included
/// premises, so at tolerance 1 it triggers none of them.
const TOP_LEVEL_BUNDLE: [(&str, &str); 2] = [
    (
        "top.p",
        "include('ax.ax').fof(premise,axiom,link(c,d)).fof(goal,conjecture,target(c)).",
    ),
    (
        "ax.ax",
        "fof(rule,axiom,![X,Y]:(link(X,Y)=>target(X))).\
         fof(n1,axiom,![X]:(target(X)=>o1(X))).\
         fof(n2,axiom,![X]:(target(X)=>o2(X))).\
         fof(n3,axiom,![X]:(target(X)=>o3(X))).",
    ),
];

#[test]
fn top_level_seeds_find_a_refutation_one_round_from_the_premises() {
    let prepared = prepared_bundle(&TOP_LEVEL_BUNDLE);
    let mut options = complete();
    options.sine = Some(1.0);
    options.sine_depth = Some(1);
    // One round from the goal reaches the premise but not the rule: the selected clauses saturate, unclaimed.
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Unknown { .. }
    ));
    options.sine_original_symbols = true;
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Unknown { .. }
    ));
    options.sine_original_symbols = false;
    options.sine_top_level = true;
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Candidate { .. }
    ));
}

#[test]
fn original_symbols_find_a_refutation_the_skolem_constant_hides() {
    // key clausifies to q(a) and t(sk): with the Skolem constant its rarest symbol occurs once.
    let prepared = fang_tptp_signed_roles::prepare_task(
        b"fof(key,axiom,q(a) & ?[Y]:t(Y)).fof(f1,axiom,![X]:(q(X)=>t(X))).fof(f2,axiom,t(a)|q(b)).\
          fof(goal,conjecture,q(a)).",
        Selection::Goal(0),
        &Limits::default(),
    )
    .unwrap();
    assert_eq!(prepared.original_functions, 2);
    assert_eq!(prepared.function_arities.len(), 3);
    let mut options = complete();
    options.sine = Some(1.0);
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Unknown { .. }
    ));
    // Top-level seeds change nothing outside a bundle.
    options.sine_top_level = true;
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Unknown { .. }
    ));
    options.sine_top_level = false;
    options.sine_original_symbols = true;
    assert!(matches!(
        refute_prepared(&prepared, &options, None, None),
        Refutation::Candidate { .. }
    ));
}

#[test]
fn refined_selection_never_claims_satisfiability() {
    // target(d) does not follow: the task is satisfiable and saturates under every selection.
    let prepared = prepared_bundle(&[
        (
            "top.p",
            "include('ax.ax').fof(premise,axiom,link(c,d)).fof(goal,conjecture,target(d)).",
        ),
        (
            "ax.ax",
            "fof(rule,axiom,![X,Y]:(link(X,Y)=>target(X))).fof(n1,axiom,?[X]:o1(X)).",
        ),
    ]);
    assert!(matches!(
        refute_prepared(&prepared, &complete(), None, None),
        Refutation::Saturated { .. }
    ));
    for (top, original) in [(true, false), (false, true), (true, true)] {
        let mut options = complete();
        options.sine = Some(1.0);
        options.sine_top_level = top;
        options.sine_original_symbols = original;
        assert!(matches!(
            refute_prepared(&prepared, &options, None, None),
            Refutation::Unknown { .. }
        ));
        assert_eq!(
            crate::search::saturation_claim::complete_configuration(&options),
            Err("premise selection")
        );
        // Layering by SInE level keeps every clause; the refinements only move levels.
        options.sine_layer = true;
        assert_eq!(
            crate::search::saturation_claim::complete_configuration(&options),
            Ok(())
        );
    }
}

#[test]
fn refinements_are_options_off_by_default() {
    let settings = |pairs: &[(&str, &str)]| -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(key, value)| (key.to_string(), value.to_string()))
            .collect()
    };
    let default = Options::from_settings(&settings(&[("preset", "step5")])).unwrap();
    assert!(!default.sine_top_level && !default.sine_original_symbols);
    let set = Options::from_settings(&settings(&[
        ("preset", "step5"),
        ("sine", "2.0"),
        ("sine_top_level", "on"),
        ("sine_original_symbols", "on"),
    ]))
    .unwrap();
    assert!(set.sine_top_level && set.sine_original_symbols);
    assert!(Options::from_settings(&settings(&[("sine_top_level", "yes")])).is_err());
    let portfolio = Options::from_settings(&settings(&[(
        "portfolio",
        "1/step5,sine:2.0,sine_top_level:on;1/step5,sine:2.0,sine_original_symbols:on",
    )]))
    .unwrap();
    let flags: Vec<(bool, bool)> = portfolio
        .portfolio
        .iter()
        .map(|(_, slice)| (slice.sine_top_level, slice.sine_original_symbols))
        .collect();
    assert_eq!(flags, vec![(true, false), (false, true)]);
}
