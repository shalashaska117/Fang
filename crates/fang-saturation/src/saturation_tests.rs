// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
use super::saturation_claim::complete_configuration;
use super::*;
use fang::syntax::Term;
use fang_equality_inference_core::{Atom as InputAtom, Literal};

fn constant(id: u32) -> Term {
    Term::Fun(id, vec![])
}

fn app(id: u32, arguments: Vec<Term>) -> Term {
    Term::Fun(id, arguments)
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

/// One change to an option set.
type Change = fn(&mut Options);

fn complete() -> Options {
    let mut options = Options::preset("step5").unwrap();
    options.index = true;
    options.equality_factoring = true;
    options.demod_check = true;
    options
}

fn saturate(
    clauses: &[Vec<Literal>],
    functions: &[usize],
    predicates: &[usize],
    options: &Options,
) -> (Stop, Result<(), &'static str>, Stats) {
    let mut search =
        Search::new(clauses, functions, predicates, options, Limits::default()).unwrap();
    let stop = search.run();
    search.finish_stats();
    let claim = search.saturation_claim();
    (stop, claim, search.stats.clone())
}

#[test]
fn every_incomplete_option_refuses_the_configuration() {
    assert_eq!(complete_configuration(&complete()), Ok(()));
    for selection in [
        Selection::None,
        Selection::LightestNegative,
        Selection::Lookahead,
        Selection::HeaviestBalanced,
        Selection::LookaheadBalanced,
    ] {
        let mut options = complete();
        options.selection = selection;
        assert_eq!(complete_configuration(&options), Ok(()));
    }
    let refusals: [(Change, &str); 13] = [
        (|options| options.ordering = false, "ordering off"),
        (
            |options| options.from_variables = false,
            "superposition from variables off",
        ),
        (
            |options| options.unrestricted_rules = true,
            "unrestricted rules",
        ),
        (
            |options| options.forward_subsumption = false,
            "forward subsumption off",
        ),
        (
            |options| options.preset = "step4".into(),
            "preset other than step5",
        ),
        (
            |options| options.der = true,
            "destructive equality resolution",
        ),
        (|options| options.avatar = true, "splitting"),
        (
            |options| options.goal_transform = true,
            "goal transformation",
        ),
        (|options| options.connectedness = true, "connectedness"),
        (
            |options| options.unit_ground_joinability = true,
            "unit ground joinability",
        ),
        (|options| options.orphan_deletion = true, "orphan deletion"),
        (|options| options.sine = Some(2.0), "premise selection"),
        (|options| options.max_weight = Some(40), "weight limit"),
    ];
    for (change, reason) in refusals {
        let mut options = complete();
        change(&mut options);
        assert_eq!(complete_configuration(&options), Err(reason));
    }
    // Every earlier preset is refused, whatever it sets.
    for preset in ["step1", "step2", "step3", "step4"] {
        let options = Options::preset(preset).unwrap();
        assert_eq!(
            complete_configuration(&options),
            Err("preset other than step5")
        );
    }
    // The shipped complete slice passes.
    let mut settings = vec![("preset".to_string(), "step5".to_string())];
    for (key, value) in [
        ("index", "on"),
        ("prune_passive", "on"),
        ("equality_factoring", "on"),
        ("demod_check", "on"),
    ] {
        settings.push((key.into(), value.into()));
    }
    assert_eq!(
        complete_configuration(&Options::from_settings(&settings).unwrap()),
        Ok(())
    );
    // Layered selection reads SInE levels but keeps every input.
    let mut options = complete();
    options.sine = Some(2.0);
    options.sine_layer = true;
    assert_eq!(complete_configuration(&options), Ok(()));
}

#[test]
fn incomplete_selection_and_reversed_polarity_cannot_claim_satisfiability() {
    let clauses = vec![vec![pred(true, 0, vec![constant(0)])]];
    for selection in [
        Selection::HeaviestAny,
        Selection::NegativeEqualityAny,
        Selection::LookaheadAny,
    ] {
        let mut options = complete();
        options.selection = selection;
        assert_eq!(
            complete_configuration(&options),
            Err("incomplete literal selection")
        );
        let (stop, claim, _) = saturate(&clauses, &[0], &[1], &options);
        assert_eq!(stop, Stop::Saturated);
        assert!(claim.is_err());
    }
    let mut options = complete();
    options.selection_reverse = true;
    assert_eq!(
        complete_configuration(&options),
        Err("reversed selection polarity")
    );
    let (_, claim, _) = saturate(&clauses, &[0], &[1], &options);
    assert!(claim.is_err());
}

#[test]
fn a_satisfiable_horn_set_is_claimed_and_an_unsatisfiable_one_never() {
    // p(a), p(X) => q(X), ~q(b): satisfiable.
    let a = constant(0);
    let b = constant(1);
    let satisfiable = vec![
        vec![pred(true, 0, vec![a.clone()])],
        vec![
            pred(false, 0, vec![Term::Var(0)]),
            pred(true, 1, vec![Term::Var(0)]),
        ],
        vec![pred(false, 1, vec![b])],
    ];
    let (stop, claim, _) = saturate(&satisfiable, &[0, 0], &[1, 1], &complete());
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Ok(()));
    let mut unsatisfiable = satisfiable.clone();
    unsatisfiable[2] = vec![pred(false, 1, vec![a])];
    // A claim is only read at an empty passive set; a refutation stops before.
    let (stop, _, _) = saturate(&unsatisfiable, &[0, 0], &[1, 1], &complete());
    assert!(matches!(stop, Stop::Proof(_)));
}

#[test]
fn a_dropped_clause_refuses_the_claim() {
    // p(a), p(X) => p(f(X)) under a depth bound: the search drops p(f(f(a))) and its passive set empties.
    let clauses = vec![
        vec![pred(true, 0, vec![constant(0)])],
        vec![
            pred(false, 0, vec![Term::Var(0)]),
            pred(true, 0, vec![app(1, vec![Term::Var(0)])]),
        ],
    ];
    let mut options = complete();
    options.max_depth = 3;
    let (stop, claim, stats) = saturate(&clauses, &[0, 1], &[1], &options);
    assert_eq!(stop, Stop::Saturated);
    assert!(stats.dropped_depth > 0);
    assert_eq!(claim, Err("clauses dropped on depth"));
    // The same set under an incomplete option set: the configuration is refused first.
    options.der = true;
    let (_, claim, _) = saturate(&clauses, &[0, 1], &[1], &options);
    assert_eq!(claim, Err("destructive equality resolution"));
}

#[test]
fn equality_factoring_in_an_unperformed_orientation_refuses_the_claim() {
    // f(X) = a | b = f(Y): equality factoring on f(X) and the right side of the second equation, which the search's
    // left-to-left rule does not perform.
    let (f, a, b) = (2, constant(0), constant(1));
    let swapped = vec![vec![
        eq(true, app(f, vec![Term::Var(0)]), a.clone()),
        eq(true, b.clone(), app(f, vec![Term::Var(1)])),
    ]];
    let (stop, claim, _) = saturate(&swapped, &[0, 0, 1], &[], &complete());
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Err("equality factoring"));
    // With the rule off even the stored orientation counts as missed.
    let stored = vec![vec![
        eq(true, app(f, vec![Term::Var(0)]), a),
        eq(true, app(f, vec![Term::Var(1)]), b),
    ]];
    let mut options = complete();
    options.equality_factoring = false;
    let (stop, claim, _) = saturate(&stored, &[0, 0, 1], &[], &options);
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Err("equality factoring"));
}

#[test]
fn root_demodulation_is_counted_or_skipped() {
    // f(b) = c and f(X) = d, in both namings of c and d: rewriting f(b) at the root of the larger side by f(X) = d is
    // justified only when d is below c.
    let mut counted = 0;
    for (c, d) in [(2, 3), (3, 2)] {
        let clauses = vec![
            vec![eq(true, app(0, vec![constant(1)]), constant(c))],
            vec![eq(true, app(0, vec![Term::Var(0)]), constant(d))],
        ];
        let mut options = complete();
        options.demod_check = false;
        let (stop, claim, stats) = saturate(&clauses, &[1, 0, 0, 0], &[], &options);
        assert_eq!(stop, Stop::Saturated);
        if stats.demod_unjustified > 0 {
            counted += 1;
            assert_eq!(claim, Err("demodulation at the root of a maximal side"));
        } else {
            assert_eq!(claim, Ok(()));
        }
        let (stop, claim, stats) = saturate(&clauses, &[1, 0, 0, 0], &[], &complete());
        assert_eq!(stop, Stop::Saturated);
        assert_eq!(stats.demod_unjustified, 0);
        assert_eq!(claim, Ok(()));
    }
    assert!(counted >= 1);
}

#[test]
fn h01_superposition_from_a_variable_side_is_needed() {
    // X = a, b != c is unsatisfiable (every element equals a). Without superposition from the variable side the search
    // empties its passive set: under step4, or step5 with from_variables off, that set must not be a claim.
    let (a, b, c) = (constant(0), constant(1), constant(2));
    let clauses = vec![vec![eq(true, Term::Var(0), a)], vec![eq(false, b, c)]];
    let mut step4 = Options::preset("step4").unwrap();
    step4.index = true;
    let mut no_variables = complete();
    no_variables.from_variables = false;
    for (options, reason) in [
        (step4, "preset other than step5"),
        (no_variables, "superposition from variables off"),
    ] {
        let (stop, claim, _) = saturate(&clauses, &[0, 0, 0], &[], &options);
        assert_eq!(stop, Stop::Saturated);
        assert_eq!(claim, Err(reason));
    }
    let (stop, _, _) = saturate(&clauses, &[0, 0, 0], &[], &complete());
    assert!(matches!(stop, Stop::Proof(_)));
}

#[test]
fn h02_premise_selection_never_claims() {
    // The contradiction r(d), ~r(d) lies outside the conjecture's SInE neighbourhood.
    use crate::producer::{Refutation, refute_prepared};
    let prepared = fang_tptp_signed_roles::prepare_task(
        b"fof(a1,axiom,![X]:(p(X)=>q(X))). fof(a2,axiom,r(d)). fof(a3,axiom,~r(d)). fof(c,conjecture,q(c)).",
        fang_tptp_signed_roles::Selection::Goal(0),
        &fang_tptp_signed_roles::Limits::default(),
    )
    .unwrap();
    let mut selecting = complete();
    selecting.sine = Some(2.0);
    assert!(!matches!(
        refute_prepared(&prepared, &selecting, None, None),
        Refutation::Saturated { .. }
    ));
    assert!(matches!(
        refute_prepared(&prepared, &complete(), None, None),
        Refutation::Candidate { .. }
    ));
}

#[test]
fn h12_an_infinite_derivation_is_refused_and_a_finite_saturation_claimed() {
    // p(a), p(X) => p(f(X)), ~q(a): satisfiable. With the negative literal selected the search derives p(f^n(a)) until
    // the depth bound drops a clause; with no selection, ordered resolution saturates at once.
    let clauses = vec![
        vec![pred(true, 0, vec![constant(0)])],
        vec![
            pred(false, 0, vec![Term::Var(0)]),
            pred(true, 0, vec![app(1, vec![Term::Var(0)])]),
        ],
        vec![pred(false, 1, vec![constant(0)])],
    ];
    let (stop, claim, stats) = saturate(&clauses, &[0, 1], &[1, 1], &complete());
    assert_eq!(stop, Stop::Saturated);
    assert!(stats.dropped_depth > 0);
    assert_eq!(claim, Err("clauses dropped on depth"));
    let mut options = complete();
    options.selection = Selection::None;
    let (stop, claim, _) = saturate(&clauses, &[0, 1], &[1, 1], &options);
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Ok(()));
}

#[test]
fn a_deleted_active_clause_does_not_refuse_the_claim() {
    // f(X) = a | b = f(Y) has an equality-factoring inference in an orientation the search does not perform, but the
    // unit f(X) = a subsumes it. Once deleted, its stale entry in `active` must not refuse the claim on the live set
    // {f(X) = a}, which is saturated and satisfiable.
    let (f, a, b) = (2, constant(0), constant(1));
    let clauses = vec![
        vec![
            eq(true, app(f, vec![Term::Var(0)]), a.clone()),
            eq(true, b, app(f, vec![Term::Var(1)])),
        ],
        vec![eq(true, app(f, vec![Term::Var(0)]), a)],
    ];
    let options = complete();
    let mut search = Search::new(&clauses, &[0, 0, 1], &[], &options, Limits::default()).unwrap();
    assert_eq!(search.run(), Stop::Saturated);
    search.finish_stats();
    let live = search.live_active();
    assert_eq!(live.len(), 1);
    assert!(
        search
            .active
            .iter()
            .any(|&id| search.clauses[id as usize].state != State::Active),
        "the subsumed clause must have been active and left a stale entry"
    );
    assert_eq!(search.saturation_claim(), Ok(()));
}
