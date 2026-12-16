// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The set-of-support restriction, extra passive queues, the guiding interpretation and the passive audit.

use super::saturation_claim::complete_configuration;
use super::*;
use fang::syntax::Term;
use fang_equality_inference_core::{Atom as InputAtom, Clause, Literal};

fn constant(id: u32) -> Term {
    Term::Fun(id, vec![])
}

fn pred(positive: bool, predicate: u32, arguments: Vec<Term>) -> Literal {
    Literal {
        positive,
        atom: InputAtom::Predicate(predicate, arguments),
    }
}

fn settings(pairs: &[(&str, &str)]) -> Result<Options, String> {
    let pairs: Vec<(String, String)> = pairs
        .iter()
        .map(|(key, value)| (key.to_string(), value.to_string()))
        .collect();
    Options::from_settings(&pairs)
}

fn complete() -> Vec<(&'static str, &'static str)> {
    vec![
        ("preset", "step5"),
        ("index", "on"),
        ("equality_factoring", "on"),
        ("demod_check", "on"),
    ]
}

/// Axioms p(X) => q(X), r(X) => s(X) and r(a), and the goal clauses p(a) and ~q(a) of the conjecture p(a) => q(a)
/// (a 0; p 0, q 1, r 2, s 3). `goal` false makes every clause an axiom.
fn chain(goal: bool) -> (Vec<Clause>, Vec<bool>) {
    let x = || Term::Var(0);
    let a = constant(0);
    let clauses = vec![
        vec![pred(false, 0, vec![x()]), pred(true, 1, vec![x()])],
        vec![pred(false, 2, vec![x()]), pred(true, 3, vec![x()])],
        vec![pred(true, 2, vec![a.clone()])],
        vec![pred(true, 0, vec![a.clone()])],
        vec![pred(false, 1, vec![a])],
    ];
    (clauses, vec![false, false, false, goal, goal])
}

fn run(
    clauses: &[Clause],
    goals: &[bool],
    options: &Options,
) -> (Stop, Result<(), &'static str>, Stats) {
    let mut search = Search::with_inputs(
        clauses,
        &[0],
        &[1, 1, 1, 1],
        options,
        Limits::default(),
        None,
        Some(goals),
    )
    .expect("valid");
    let stop = search.run();
    search.finish_stats();
    let claim = search.saturation_claim();
    (stop, claim, search.stats.clone())
}

#[test]
fn the_set_of_support_refuses_the_saturation_claim() {
    let mut pairs = complete();
    let options = settings(&pairs).unwrap();
    assert_eq!(complete_configuration(&options), Ok(()));
    for value in ["on", "top"] {
        pairs.push(("sos", value));
        let options = settings(&pairs).unwrap();
        assert_eq!(complete_configuration(&options), Err("set of support"));
        pairs.pop();
    }
    // Satisfiable without ~q(a). The axiom pair r(a), r(X) => s(X) is kept apart, the passive set empties, and the
    // run makes no claim; the same run without the restriction claims.
    let (clauses, goals) = chain(true);
    let (satisfiable, goals) = (&clauses[..4], &goals[..4]);
    pairs.push(("sos", "on"));
    let (stop, claim, stats) = run(satisfiable, goals, &settings(&pairs).unwrap());
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Err("set of support"));
    assert!(stats.sos_skipped > 0);
    pairs.pop();
    let (stop, claim, stats) = run(satisfiable, goals, &settings(&pairs).unwrap());
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Ok(()));
    assert_eq!(stats.sos_skipped, 0);
}

#[test]
fn the_set_of_support_keeps_axiom_pairs_apart_and_still_refutes() {
    let (clauses, goals) = chain(true);
    let options = settings(&[("preset", "step5"), ("index", "on"), ("sos", "on")]).unwrap();
    let (stop, _, restricted) = run(&clauses, &goals, &options);
    assert!(matches!(stop, Stop::Proof(_)));
    assert!(restricted.sos_skipped > 0);
    let plain = settings(&[("preset", "step5"), ("index", "on")]).unwrap();
    let (stop, _, unrestricted) = run(&clauses, &goals, &plain);
    assert!(matches!(stop, Stop::Proof(_)));
    assert_eq!(unrestricted.sos_skipped, 0);
    // Without a goal input the restriction is not in force and the search is the unrestricted one.
    let (_, none) = chain(false);
    let (stop, _, without_goal) = run(&clauses, &none, &options);
    let (plain_stop, _, plain_stats) = run(&clauses, &none, &plain);
    assert_eq!(stop, plain_stop);
    assert_eq!(without_goal.sos_skipped, 0);
    assert_eq!(without_goal.generated, plain_stats.generated);
}

#[test]
fn with_literal_selection_the_set_of_support_can_miss_a_refutation() {
    // p(a), p(X) => q(X) and the goal ~q(a). The negative literal of p(X) => q(X) is selected, so the only
    // refutation starts with the axiom pair p(a), p(X) => q(X), which the restriction leaves out: the passive set
    // empties although the clauses are unsatisfiable. This is why the restriction never claims.
    let x = || Term::Var(0);
    let a = constant(0);
    let clauses = vec![
        vec![pred(true, 0, vec![a.clone()])],
        vec![pred(false, 0, vec![x()]), pred(true, 1, vec![x()])],
        vec![pred(false, 1, vec![a])],
    ];
    let goals = [false, false, true];
    let options = settings(&[("preset", "step5"), ("index", "on"), ("sos", "on")]).unwrap();
    let (stop, claim, _) = run(&clauses, &goals, &options);
    assert_eq!(stop, Stop::Saturated);
    assert_eq!(claim, Err("set of support"));
    let plain = settings(&[("preset", "step5"), ("index", "on")]).unwrap();
    assert!(matches!(run(&clauses, &goals, &plain).0, Stop::Proof(_)));
}

#[test]
fn queue_settings_are_checked() {
    let options = settings(&[
        ("preset", "step5"),
        ("queues", "2goal+1false+3gweight+1nongoal"),
    ])
    .unwrap();
    assert_eq!(
        options.queues,
        vec![
            (2, QueueKind::Goal),
            (1, QueueKind::False),
            (3, QueueKind::GoalWeight),
            (1, QueueKind::NonGoal)
        ]
    );
    for bad in ["0goal", "goal", "2foo", "2goal+", "1001goal"] {
        assert!(settings(&[("queues", bad)]).is_err(), "{bad}");
    }
    for exclusive in ["lrs", "horn_layer", "sine_layer"] {
        assert!(settings(&[("queues", "1goal"), (exclusive, "on")]).is_err());
    }
    assert!(settings(&[("semantic", "5")]).is_err());
    assert!(settings(&[("sos", "maybe")]).is_err());
    assert_eq!(settings(&[("queues", "none")]).unwrap().queues, vec![]);
}

/// Four unrelated positive units: three light axioms and one heavy goal (a 0, f 1; p0..p3).
fn units() -> (Vec<Clause>, Vec<bool>) {
    let a = constant(0);
    let heavy = Term::Fun(1, vec![Term::Fun(1, vec![a.clone()])]);
    let clauses = vec![
        vec![pred(true, 0, vec![a.clone()])],
        vec![pred(true, 1, vec![a.clone()])],
        vec![pred(true, 2, vec![a])],
        vec![pred(true, 3, vec![heavy])],
    ];
    (clauses, vec![false, false, false, true])
}

fn given_order(pairs: &[(&str, &str)]) -> Vec<usize> {
    let (clauses, goals) = units();
    let options = settings(pairs).unwrap();
    let mut search = Search::with_inputs(
        &clauses,
        &[0, 1],
        &[1, 1, 1, 1],
        &options,
        Limits::default(),
        None,
        Some(&goals),
    )
    .expect("valid");
    assert_eq!(search.run(), Stop::Saturated);
    search
        .given_trace
        .iter()
        .map(|&id| match search.clauses[id as usize].rule {
            Rule::Input { index, .. } => index,
            _ => usize::MAX,
        })
        .collect()
}

#[test]
fn an_extra_queue_takes_its_picks_after_age_and_weight() {
    let base = [
        ("preset", "step5"),
        ("trace_given", "10"),
        ("age_weight", "0:1"),
    ];
    // By weight alone the heavy goal comes last.
    assert_eq!(given_order(&base), vec![0, 1, 2, 3]);
    // Weight, then the goal queue: the goal is the second pick.
    let mut pairs = base.to_vec();
    pairs.push(("queues", "1goal"));
    assert_eq!(given_order(&pairs), vec![0, 3, 1, 2]);
    // The non-goal queue picks as the weight queue does here.
    pairs.pop();
    pairs.push(("queues", "1nongoal"));
    assert_eq!(given_order(&pairs), vec![0, 1, 2, 3]);
    // Under the set of support the axioms come first whatever the queues.
    pairs.pop();
    pairs.push(("queues", "1goal"));
    pairs.push(("sos", "on"));
    assert_eq!(given_order(&pairs), vec![0, 1, 2, 3]);
}

#[test]
fn the_interpretation_is_a_model_of_the_axioms_and_classifies_clauses() {
    // Axioms p(a) and ~p(b) need two elements; the goal p(b) is false in every model of them.
    let (a, b) = (constant(0), constant(1));
    let clauses = vec![
        vec![pred(true, 0, vec![a.clone()])],
        vec![pred(false, 0, vec![b.clone()])],
        vec![pred(true, 0, vec![b])],
    ];
    let goals = [false, false, true];
    let options =
        settings(&[("preset", "step5"), ("queues", "1false"), ("semantic", "2")]).unwrap();
    let mut search = Search::with_inputs(
        &clauses,
        &[0, 0],
        &[1],
        &options,
        Limits::default(),
        None,
        Some(&goals),
    )
    .expect("valid");
    let size = search.interpretation.as_ref().map(|model| model.size);
    assert_eq!(size, Some(2));
    assert!(search.stats.guide_steps > 0);
    let (pa, pb) = {
        let a = search.bank.app(0, &[]);
        let b = search.bank.app(1, &[]);
        (search.bank.app(2, &[a]), search.bank.app(2, &[b]))
    };
    let x = search.bank.var(0);
    let px = search.bank.app(2, &[x]);
    let literal = |positive: bool, atom: TermId| Lit {
        positive,
        atom: Atom::Pred(atom),
    };
    let model = search.interpretation.as_deref().unwrap();
    let mut variables = Vec::new();
    let mut verdict = |lits: &[Lit]| model.falsified(&search.bank, lits, &mut variables).0;
    assert_eq!(verdict(&[literal(true, pa)]), Some(false));
    assert_eq!(verdict(&[literal(true, pb)]), Some(true));
    assert_eq!(verdict(&[literal(true, px)]), Some(true));
    assert_eq!(
        verdict(&[literal(true, px), literal(false, px)]),
        Some(false)
    );
    assert_eq!(verdict(&[literal(false, pb)]), Some(false));
    // The refutation is found with the queue, and the false goal was counted.
    assert!(matches!(search.run(), Stop::Proof(_)));
    assert!(search.stats.guide_false > 0);
}

#[test]
fn without_a_model_the_false_queue_orders_by_weight() {
    // p(a) and ~p(a) as axioms have no model; every clause lands in the second class.
    let a = constant(0);
    let clauses = vec![
        vec![pred(true, 0, vec![a.clone()])],
        vec![pred(false, 0, vec![a.clone()])],
        vec![pred(true, 1, vec![a])],
    ];
    let goals = [false, false, true];
    let options =
        settings(&[("preset", "step5"), ("queues", "1false"), ("semantic", "3")]).unwrap();
    let mut search = Search::with_inputs(
        &clauses,
        &[0],
        &[1, 1],
        &options,
        Limits::default(),
        None,
        Some(&goals),
    )
    .expect("valid");
    assert!(search.interpretation.is_none());
    assert!(search.stats.guide_steps > 0);
    assert_eq!(search.stats.guide_size, 0);
    assert!(matches!(search.run(), Stop::Proof(_)));
}

#[test]
fn only_a_guided_search_keeps_its_counters_for_the_slice_report() {
    use crate::producer::{Refutation, refute_prepared, take_guidance};
    let prepared = fang_tptp_signed_roles::prepare_task(
        b"fof(a1,axiom,![X]:(p(X)=>p(f(X)))). fof(a2,axiom,p(a)). fof(c,conjecture,q(a)).",
        fang_tptp_signed_roles::Selection::Goal(0),
        &fang_tptp_signed_roles::Limits::default(),
    )
    .unwrap();
    let mut options =
        settings(&[("preset", "step5"), ("index", "on"), ("given_limit", "3")]).unwrap();
    assert!(!options.guided());
    take_guidance();
    let plain = refute_prepared(&prepared, &options, None, None);
    assert!(matches!(plain, Refutation::Stopped("given clause limit")));
    assert_eq!(take_guidance(), "");
    options.audit_passive = true;
    assert!(options.guided());
    let audited = refute_prepared(&prepared, &options, None, None);
    assert!(matches!(audited, Refutation::Stopped("given clause limit")));
    let counts = take_guidance();
    assert!(counts.contains("\"audit_sampled\":"), "{counts}");
    assert_eq!(take_guidance(), "");
}

#[test]
fn the_passive_audit_skips_hard_stops_even_when_the_condition_clears() {
    use std::sync::{Arc, atomic::AtomicBool};
    let (clauses, _) = chain(true);
    let options = settings(&[("preset", "step5"), ("audit_passive", "on")]).unwrap();
    for stop in [Stop::Memory, Stop::Time, Stop::Cancelled] {
        let mut search = Search::new(&clauses, &[0], &[1; 4], &options, Limits::default()).unwrap();
        assert!(search.passive > 0);
        search.limits.storage_bytes = (stop == Stop::Memory).then_some(0);
        search.limits.deadline = (stop == Stop::Time).then(Instant::now);
        let flag = Arc::new(AtomicBool::new(stop == Stop::Cancelled));
        assert_eq!(fang_models::cli_io::with_stop(flag, || search.run()), stop);
        search.limits = Limits::default();
        search.finish_stats();
        assert_eq!(search.stats.audit_sampled, 0);
    }
}

#[test]
fn a_work_stop_still_allows_the_audit_until_a_hard_limit_intervenes() {
    use std::sync::{Arc, atomic::AtomicBool};
    let (clauses, _) = chain(true);
    let options = settings(&[("preset", "step5"), ("audit_passive", "on")]).unwrap();
    for stop in [Stop::Work, Stop::Memory, Stop::Time, Stop::Cancelled] {
        let limits = Limits {
            work: Some(0),
            ..Limits::default()
        };
        let mut search = Search::new(&clauses, &[0], &[1; 4], &options, limits).unwrap();
        assert_eq!(search.run(), Stop::Work);
        let work = search.work();
        let passive = search.passive;
        assert!(passive > 0);
        search.limits.storage_bytes = (stop == Stop::Memory).then_some(0);
        search.limits.deadline = (stop == Stop::Time).then(Instant::now);
        let flag = Arc::new(AtomicBool::new(stop == Stop::Cancelled));
        fang_models::cli_io::with_stop(flag, || search.finish_stats());
        assert_eq!(
            search.stats.audit_sampled,
            if stop == Stop::Work { passive } else { 0 }
        );
        assert_eq!(search.stats.work, work);
        assert_eq!(search.passive, passive);
    }
}

#[test]
fn the_passive_audit_keeps_its_sampling_stride() {
    let options = settings(&[("preset", "step5"), ("audit_passive", "on")]).unwrap();
    let clauses: Vec<_> = (0..2001).map(|p| vec![pred(true, p, vec![])]).collect();
    let limits = Limits {
        work: Some(0),
        ..Limits::default()
    };
    let mut search = Search::new(&clauses, &[], &[0; 2001], &options, limits).unwrap();
    assert_eq!(search.run(), Stop::Work);
    search.finish_stats();
    assert_eq!(search.stats.audit_passive, 2001);
    assert_eq!(search.stats.audit_sampled, 1001);
}

#[test]
fn the_passive_audit_changes_no_count_of_the_search() {
    let (clauses, goals) = chain(true);
    let mut pairs = vec![("preset", "step5"), ("index", "on"), ("given_limit", "1")];
    let (_, _, plain) = run(&clauses, &goals, &settings(&pairs).unwrap());
    pairs.push(("audit_passive", "on"));
    let (_, _, audited) = run(&clauses, &goals, &settings(&pairs).unwrap());
    assert_eq!(plain.audit_sampled, 0);
    assert!(audited.audit_sampled > 0);
    assert_eq!(audited.audit_passive, audited.audit_sampled);
    assert_eq!(
        (
            audited.work,
            audited.subsumption_tests,
            audited.terms_stored
        ),
        (plain.work, plain.subsumption_tests, plain.terms_stored)
    );
}
