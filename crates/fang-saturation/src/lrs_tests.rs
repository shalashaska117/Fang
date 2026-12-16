// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
use super::saturation_claim::complete_configuration;
use super::*;
use fang::syntax::Term;
use fang_equality_inference_core::{Atom as InputAtom, Literal};

fn fun(id: u32, arguments: Vec<Term>) -> Term {
    Term::Fun(id, arguments)
}

fn eq(positive: bool, left: Term, right: Term) -> Literal {
    Literal {
        positive,
        atom: InputAtom::Equal(left, right),
    }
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

/// A group of exponent three with a commutator goal: e 0, mult 1, inv 2, a 3, b 4. The search grows without
/// finding the proof within the budgets used here.
fn group() -> (Vec<Vec<Literal>>, Vec<usize>) {
    let x = || Term::Var(0);
    let y = || Term::Var(1);
    let z = || Term::Var(2);
    let e = || fun(0, vec![]);
    let mult = |l: Term, r: Term| fun(1, vec![l, r]);
    let inv = |t: Term| fun(2, vec![t]);
    let (a, b) = (|| fun(3, vec![]), || fun(4, vec![]));
    let commutator = mult(mult(mult(inv(a()), inv(b())), a()), b());
    let goal = mult(
        mult(mult(inv(commutator.clone()), inv(b())), commutator),
        b(),
    );
    let clauses = vec![
        vec![eq(true, mult(e(), x()), x())],
        vec![eq(true, mult(inv(x()), x()), e())],
        vec![eq(
            true,
            mult(mult(x(), y()), z()),
            mult(x(), mult(y(), z())),
        )],
        vec![eq(true, mult(x(), mult(x(), x())), e())],
        vec![eq(false, goal, e())],
    ];
    (clauses, vec![0, 2, 1, 0, 0])
}

/// Boolean rings are commutative: add 0, zero 1, neg 2, mult 3, a 4, b 5.
fn ring() -> (Vec<Vec<Literal>>, Vec<usize>) {
    let x = || Term::Var(0);
    let y = || Term::Var(1);
    let z = || Term::Var(2);
    let add = |l: Term, r: Term| fun(0, vec![l, r]);
    let zero = || fun(1, vec![]);
    let neg = |t: Term| fun(2, vec![t]);
    let mult = |l: Term, r: Term| fun(3, vec![l, r]);
    let (a, b) = (|| fun(4, vec![]), || fun(5, vec![]));
    let clauses = vec![
        vec![eq(true, add(x(), y()), add(y(), x()))],
        vec![eq(true, add(add(x(), y()), z()), add(x(), add(y(), z())))],
        vec![eq(true, add(zero(), x()), x())],
        vec![eq(true, add(neg(x()), x()), zero())],
        vec![eq(
            true,
            mult(mult(x(), y()), z()),
            mult(x(), mult(y(), z())),
        )],
        vec![eq(
            true,
            mult(x(), add(y(), z())),
            add(mult(x(), y()), mult(x(), z())),
        )],
        vec![eq(
            true,
            mult(add(x(), y()), z()),
            add(mult(x(), z()), mult(y(), z())),
        )],
        vec![eq(true, mult(x(), x()), x())],
        vec![eq(false, mult(a(), b()), mult(b(), a()))],
    ];
    (clauses, vec![2, 0, 1, 2, 0, 0])
}

/// The number of clauses in passive, counted from their states.
fn passive_by_state(search: &Search) -> u64 {
    search
        .clauses
        .iter()
        .filter(|record| record.state == State::Passive)
        .count() as u64
}

#[test]
fn options_parse_and_validate() {
    let options = settings(&[("preset", "step5")]).unwrap();
    assert_eq!(options.lrs, crate::options::LimitedResource::default());
    assert!(!options.lrs.on && !options.uses_lrs());
    let options = settings(&[
        ("preset", "step5"),
        ("lrs", "on"),
        ("lrs_first", "10"),
        ("lrs_coef", "80"),
        ("lrs_period", "200"),
        ("lrs_discard", "off"),
        ("lrs_early", "on"),
    ])
    .unwrap();
    assert_eq!(
        options.lrs,
        crate::options::LimitedResource {
            on: true,
            first: 10,
            coef: 80,
            period: 200,
            discard: false,
            early: true,
        }
    );
    for (key, value) in [
        ("lrs", "maybe"),
        ("lrs_first", "100"),
        ("lrs_coef", "0"),
        ("lrs_coef", "1001"),
        ("lrs_period", "0"),
    ] {
        assert!(
            settings(&[("preset", "step5"), (key, value)]).is_err(),
            "{key}={value}"
        );
    }
    // Slices enable it on their own; the replay of the cited route turns it off everywhere.
    let options = settings(&[(
        "portfolio",
        "1/step5,index:on;2/step5,index:on,lrs:on,lrs_coef:50",
    )])
    .unwrap();
    assert!(!options.portfolio[0].1.lrs.on);
    assert!(options.portfolio[1].1.lrs.on);
    assert_eq!(options.portfolio[1].1.lrs.coef, 50);
    assert!(options.uses_lrs());
    let off = options.without_lrs();
    assert!(!off.uses_lrs());
    assert_eq!(off.portfolio[1].1.lrs.coef, 50);
}

#[test]
fn the_strategy_never_claims_satisfiability() {
    let mut options = Options::preset("step5").unwrap();
    options.index = true;
    options.equality_factoring = true;
    options.demod_check = true;
    assert_eq!(complete_configuration(&options), Ok(()));
    let mut limited = options.clone();
    limited.lrs.on = true;
    assert_eq!(
        complete_configuration(&limited),
        Err("limited resource strategy")
    );
    // A satisfiable Horn set saturates with the strategy on, and is not claimed.
    let a = fun(0, vec![]);
    let b = fun(1, vec![]);
    let satisfiable = vec![
        vec![pred(true, 0, vec![a])],
        vec![
            pred(false, 0, vec![Term::Var(0)]),
            pred(true, 1, vec![Term::Var(0)]),
        ],
        vec![pred(false, 1, vec![b])],
    ];
    let mut search =
        Search::new(&satisfiable, &[0, 0], &[1, 1], &limited, Limits::default()).unwrap();
    assert_eq!(search.run(), Stop::Saturated);
    assert_eq!(search.saturation_claim(), Err("limited resource strategy"));
    // The counters refuse the claim on their own, even for a configuration that would be complete.
    for refused in [true, false] {
        let mut search =
            Search::new(&satisfiable, &[0, 0], &[1, 1], &options, Limits::default()).unwrap();
        assert_eq!(search.run(), Stop::Saturated);
        assert_eq!(search.saturation_claim(), Ok(()));
        if refused {
            search.stats.lrs_refused = 1;
        } else {
            search.stats.lrs_discarded = 1;
        }
        assert!(search.saturation_claim().is_err());
    }
}

#[test]
fn bounds_admit_by_weight() {
    use lrs_search::Bound;
    assert!(Bound::Open.admits(u32::MAX));
    assert!(Bound::AtMost(7).admits(7));
    assert!(!Bound::AtMost(7).admits(8));
    assert!(!Bound::Closed.admits(0));
}

/// Ground positive clauses never interact, so selection takes them in exactly the order the replay predicts.
fn inert_inputs(count: u32, two_literals_every: u32) -> Vec<Vec<Literal>> {
    let a = || fun(0, vec![]);
    let mut clauses = Vec::new();
    for index in 0..count {
        // Weights vary with the index, so the age and weight orders differ.
        let mut term = a();
        for _ in 0..(index * 7) % 11 {
            term = fun(1, vec![term]);
        }
        let mut clause = vec![pred(true, 0, vec![term])];
        if two_literals_every > 0 && index % two_literals_every == 0 {
            clause.push(pred(true, 1, vec![fun(2 + index % 5, vec![])]));
        }
        clauses.push(clause);
    }
    clauses
}

#[test]
fn the_replay_reaches_exactly_the_clauses_selection_takes() {
    for (layered, ratio) in [
        (false, (1, 4)),
        (false, (2, 3)),
        (false, (1, 0)),
        (false, (0, 1)),
        (true, (1, 4)),
        (true, (1, 1)),
    ] {
        let mut options = Options::preset("step5").unwrap();
        options.age_ratio = ratio.0;
        options.weight_ratio = ratio.1;
        options.horn_layer = layered;
        options.lrs.on = true;
        let clauses = inert_inputs(60, if layered { 3 } else { 0 });
        for horizon in [1u64, 7, 25, 59] {
            let mut search = Search::new(
                &clauses,
                &[0, 1, 0, 0, 0, 0, 0],
                &[1, 1],
                &options,
                Limits::default(),
            )
            .unwrap();
            // Take a few first, so that the queues hold stale entries and the pick counters have moved.
            for _ in 0..5 {
                search.select().unwrap();
            }
            let (bounds, reached) = search.lrs_replay(horizon);
            let mut taken = Vec::new();
            for _ in 0..horizon.min(search.passive) {
                taken.push(search.select().unwrap());
            }
            let mut predicted: Vec<Id> = (0..search.clauses.len() as Id)
                .filter(|&id| reached.contains(id))
                .collect();
            taken.sort_unstable();
            predicted.sort_unstable();
            assert_eq!(
                predicted, taken,
                "layered {layered}, ratio {ratio:?}, horizon {horizon}"
            );
            assert_eq!(bounds.is_none(), horizon >= 55, "{bounds:?}");
        }
    }
}

#[test]
fn limits_discard_and_refuse_under_a_given_budget() {
    let (clauses, functions) = group();
    let run = |lrs: bool| {
        let mut options = Options::preset("step5").unwrap();
        options.index = true;
        options.given_limit = Some(100);
        options.lrs.on = lrs;
        options.lrs.period = 10;
        let mut search =
            Search::new(&clauses, &functions, &[], &options, Limits::default()).unwrap();
        let stop = search.run();
        search.finish_stats();
        assert_eq!(passive_by_state(&search), search.passive);
        (stop, search.stats.clone(), search.stats.json())
    };
    let (stop, stats, json) = run(true);
    assert_eq!(stop, Stop::GivenLimit);
    assert!(stats.lrs_estimates > 0 && stats.lrs_limited > 0, "{json}");
    assert!(stats.lrs_discarded > 0 && stats.lrs_refused > 0, "{json}");
    assert!(json.contains("\"lrs_discarded\":"));
    // The same search again gives the same counters: the estimate reads no clock.
    let (_, _, again) = run(true);
    let strip = |text: &str| {
        text.split(',')
            .filter(|field| !field.contains("_ms\""))
            .collect::<Vec<_>>()
            .join(",")
    };
    assert_eq!(strip(&again), strip(&json));
    // Off, nothing is discarded or refused and no counter is written.
    let (stop, stats, json) = run(false);
    assert_eq!(stop, Stop::GivenLimit);
    assert_eq!(
        stats.lrs_estimates + stats.lrs_discarded + stats.lrs_refused,
        0
    );
    assert!(!json.contains("lrs_"));
    // The maintenance is part of the work.
    let (_, limited, _) = run(true);
    assert!(limited.lrs_steps > 0);
    assert!(limited.work >= limited.lrs_steps * crate::work::LRS_STEP);
}

#[test]
fn a_refutation_under_the_strategy_uses_no_discarded_clause() {
    let (clauses, functions) = ring();
    let mut options = Options::preset("step5").unwrap();
    options.index = true;
    options.given_limit = Some(GIVEN_BUDGET);
    options.lrs.on = true;
    options.lrs.period = 10;
    let mut search = Search::new(&clauses, &functions, &[], &options, Limits::default()).unwrap();
    let Stop::Proof(empty) = search.run() else {
        panic!("no refutation: {}", search.stats.json());
    };
    assert!(
        search.stats.lrs_discarded + search.stats.lrs_refused > 0,
        "{}",
        search.stats.json()
    );
    // No discarded or refused clause is an ancestor of the empty clause.
    let dropped = &search.lrs.as_ref().unwrap().dropped;
    assert_eq!(
        dropped.len() as u64,
        search.stats.lrs_discarded + search.stats.lrs_refused
    );
    let mut dropped_set = vec![false; search.clauses.len()];
    for &id in dropped {
        dropped_set[id as usize] = true;
    }
    let mut pending = vec![empty];
    let mut seen = vec![false; search.clauses.len()];
    while let Some(id) = pending.pop() {
        if std::mem::replace(&mut seen[id as usize], true) {
            continue;
        }
        assert!(!dropped_set[id as usize], "clause {id} was dropped");
        pending.extend(search.clauses[id as usize].rule.parents());
    }
    // The estimates hold here, so the selections are those of the search without the strategy.
    assert_eq!(search.stats.given, 97);
    let certificate = search.certificate(empty, 1 << 22).expect("certificate");
    assert_eq!(certificate.unchecked, 0);
}

/// The given-clause budget of the refutation test: the plain search proves the ring goal at 97 given clauses; with
/// the strategy on, it discards and refuses thousands of clauses on the way and makes the same selections.
const GIVEN_BUDGET: u64 = 175;

#[test]
fn a_budget_that_reaches_every_passive_clause_changes_nothing() {
    // The ring goal needs 97 given clauses; with 800 every estimate covers the whole passive set, so the search,
    // its proof and its work are those of the search without the strategy.
    let (clauses, functions) = ring();
    let run = |lrs: bool| {
        let mut options = Options::preset("step5").unwrap();
        options.index = true;
        options.given_limit = Some(800);
        options.lrs.on = lrs;
        options.lrs.period = 10;
        let mut search =
            Search::new(&clauses, &functions, &[], &options, Limits::default()).unwrap();
        let Stop::Proof(empty) = search.run() else {
            panic!("no refutation");
        };
        search.finish_stats();
        let text = search.certificate(empty, 1 << 22).unwrap().text;
        (text, search.stats.clone())
    };
    let (off, off_stats) = run(false);
    let (on, on_stats) = run(true);
    assert_eq!(on, off);
    assert!(on_stats.lrs_estimates > 0);
    assert_eq!(on_stats.lrs_limited + on_stats.lrs_steps, 0);
    assert_eq!(on_stats.work, off_stats.work);
    assert_eq!(on_stats.given, off_stats.given);
}

#[test]
fn the_replay_matches_selection_on_a_grown_search() {
    // After 60 given clauses the queues hold thousands of stale entries; selection from the frozen passive set
    // takes exactly the clauses the replay reaches.
    let (clauses, functions) = group();
    for ratio in [(1, 4), (1, 1), (3, 1)] {
        let mut options = Options::preset("step5").unwrap();
        options.index = true;
        options.given_limit = Some(60);
        options.age_ratio = ratio.0;
        options.weight_ratio = ratio.1;
        options.lrs.on = true;
        let mut search =
            Search::new(&clauses, &functions, &[], &options, Limits::default()).unwrap();
        assert_eq!(search.run(), Stop::GivenLimit);
        let horizon = search.passive / 3;
        assert!(horizon > 100);
        let (bounds, reached) = search.lrs_replay(horizon);
        assert!(bounds.is_some());
        let mut taken: Vec<Id> = (0..horizon).map(|_| search.select().unwrap()).collect();
        let mut predicted: Vec<Id> = (0..search.clauses.len() as Id)
            .filter(|&id| reached.contains(id))
            .collect();
        taken.sort_unstable();
        predicted.sort_unstable();
        assert_eq!(predicted, taken, "ratio {ratio:?}");
    }
}

#[test]
fn limits_that_hold_keep_the_selections_and_early_refusal_saves_work() {
    // With the budget of the refutation test the estimates hold: the search discards and refuses clauses, yet
    // selects exactly the given clauses of the search without the strategy, and proves the goal the same way.
    let (clauses, functions) = ring();
    let run = |lrs: bool, early: bool| {
        let mut options = Options::preset("step5").unwrap();
        options.index = true;
        options.simplify_new = true;
        options.given_limit = Some(GIVEN_BUDGET);
        options.trace_given = 1000;
        options.lrs.on = lrs;
        options.lrs.early = early;
        options.lrs.period = 10;
        let mut search =
            Search::new(&clauses, &functions, &[], &options, Limits::default()).unwrap();
        let stop = search.run();
        search.finish_stats();
        assert!(matches!(stop, Stop::Proof(_)), "{}", search.stats.json());
        (search.given_trace.clone(), search.stats.clone())
    };
    let (plain, plain_stats) = run(false, false);
    let (late, late_stats) = run(true, false);
    assert_eq!(late, plain);
    assert!(late_stats.lrs_discarded + late_stats.lrs_refused > 0);
    // Every clause of this search is a unit, and units are never refused before simplification.
    let (early, early_stats) = run(true, true);
    assert_eq!(early, plain);
    assert_eq!(early_stats.lrs_refused, late_stats.lrs_refused);
    assert_eq!(early_stats.work, late_stats.work);
    assert!(plain_stats.lrs_estimates == 0);
}
