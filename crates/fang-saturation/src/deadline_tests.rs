// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The per-clause loops of the search stop within 16 steps once the time limit has passed: forward demodulation of
//! a selected or a new clause, backward demodulation, and forward and backward subsumption. Each test starts with
//! the limit already passed and a loop that would otherwise take 64 or more steps.

use super::*;
use std::time::Instant;

/// Constant `a` is function 0 and `s` function 1; `p` and `q` are unary predicates.
const FUNCTIONS: [usize; 2] = [0, 1];
const PREDICATES: [usize; 2] = [1, 1];
const LONG: u32 = 64;

fn expired(options: &Options) -> Search<'_> {
    let limits = Limits {
        deadline: Some(Instant::now()),
        ..Limits::default()
    };
    Search::new(&[], &FUNCTIONS, &PREDICATES, options, limits).expect("valid signature")
}

fn options(index: bool, settings: &[(&str, &str)]) -> Options {
    let mut pairs = vec![("preset".to_owned(), "step5".to_owned())];
    pairs.extend(settings.iter().map(|&(k, v)| (k.to_owned(), v.to_owned())));
    let mut options = Options::from_settings(&pairs).expect("options");
    options.index = index;
    options
}

fn s_power(search: &mut Search<'_>, count: u32) -> TermId {
    let mut term = search.bank.app(0, &[]);
    for _ in 0..count {
        term = search.bank.app(1, &[term]);
    }
    term
}

fn predicate(search: &mut Search<'_>, which: u32, argument: TermId) -> Lit {
    Lit {
        positive: true,
        atom: Atom::Pred(search.bank.app(FUNCTIONS.len() as u32 + which, &[argument])),
    }
}

fn push(search: &mut Search<'_>, literals: Vec<Lit>) -> Id {
    let (_, _, vars) = measure(&search.bank, &literals);
    let id = search.push(
        literals,
        Rule::Input {
            index: 0,
            original: vec![],
        },
    );
    search.clauses[id as usize].vars = vars;
    id
}

/// What the loop does to a clause it activates: eligibility, filter, lists and the index.
fn activate(search: &mut Search<'_>, id: Id) {
    search.eligibility(id);
    search.prepare_filter(id);
    search.clauses[id as usize].state = State::Active;
    search.activations += 1;
    search.clauses[id as usize].activation = search.activations;
    search.active.push(id);
    if search.is_unit_equation(id) {
        search.units.push(id);
    }
    if search.options.index {
        search.index_insert(id);
    }
}

/// The unit equation s(X) = X, oriented left to right.
fn shrink(search: &mut Search<'_>) -> Id {
    let x = search.bank.var(0);
    let sx = search.bank.app(1, &[x]);
    push(
        search,
        vec![Lit {
            positive: true,
            atom: Atom::Eq(sx, x),
        }],
    )
}

#[test]
fn demodulation_of_a_selected_clause_stops_within_16_steps() {
    for index in [false, true] {
        let options = options(index, &[]);
        let mut search = expired(&options);
        let unit = shrink(&mut search);
        activate(&mut search, unit);
        let term = s_power(&mut search, LONG);
        let literal = predicate(&mut search, 0, term);
        let target = push(&mut search, vec![literal]);
        assert!(search.simplify_given(target).is_none());
        assert_eq!(search.interrupted, Some(Stop::Time));
        assert!(
            (1..=16).contains(&search.stats.forward_rewrites),
            "{}",
            search.stats.forward_rewrites
        );
    }
}

#[test]
fn demodulation_of_a_new_clause_stops_within_16_steps() {
    for settings in [[("demodulate_new", "on")], [("simplify_new", "on")]] {
        let options = options(true, &settings);
        let mut search = expired(&options);
        let unit = shrink(&mut search);
        activate(&mut search, unit);
        let term = s_power(&mut search, LONG);
        let literal = predicate(&mut search, 0, term);
        let target = push(&mut search, vec![literal]);
        assert!(!search.admit(target));
        assert_eq!(search.interrupted, Some(Stop::Time));
        assert!(
            (1..=16).contains(&search.stats.forward_rewrites),
            "{settings:?} {}",
            search.stats.forward_rewrites
        );
    }
}

#[test]
fn backward_demodulation_stops_within_16_candidates() {
    for index in [false, true] {
        let options = options(index, &[("backward_subsumption", "off")]);
        let mut search = expired(&options);
        for count in 1..=LONG {
            let term = s_power(&mut search, count);
            let literal = predicate(&mut search, 0, term);
            let id = push(&mut search, vec![literal]);
            activate(&mut search, id);
        }
        let given = shrink(&mut search);
        search.eligibility(given);
        search.prepare_filter(given);
        assert!(!search.simplify_active(given));
        assert_eq!(search.interrupted, Some(Stop::Time));
        assert!(
            (1..=16).contains(&search.stats.backward_rewrites),
            "{}",
            search.stats.backward_rewrites
        );
    }
}

#[test]
fn backward_subsumption_stops_within_16_candidates() {
    for index in [false, true] {
        let options = options(index, &[]);
        let mut search = expired(&options);
        for count in 1..=LONG {
            let term = s_power(&mut search, count);
            let first = predicate(&mut search, 0, term);
            let second = predicate(&mut search, 1, term);
            let id = push(&mut search, vec![first, second]);
            activate(&mut search, id);
        }
        let x = search.bank.var(0);
        let general = predicate(&mut search, 0, x);
        let given = push(&mut search, vec![general]);
        search.eligibility(given);
        search.prepare_filter(given);
        assert!(!search.simplify_active(given));
        assert_eq!(search.interrupted, Some(Stop::Time));
        assert!(
            (1..=16).contains(&search.stats.backward_subsumed),
            "{}",
            search.stats.backward_subsumed
        );
    }
}

/// Copies of p(X) | p(Y), none of which subsumes p(a) | q(a) (two literals cannot map to one), and that target.
/// Each copy passes every candidate filter, the literal index and the summaries included, and fails `subsumes`.
fn subsumption_candidates(search: &mut Search<'_>) -> Id {
    for _ in 1..=LONG {
        let x = search.bank.var(0);
        let y = search.bank.var(1);
        let first = predicate(search, 0, x);
        let second = predicate(search, 0, y);
        let id = push(search, vec![first, second]);
        activate(search, id);
    }
    let a = search.bank.app(0, &[]);
    let first = predicate(search, 0, a);
    let second = predicate(search, 1, a);
    push(search, vec![first, second])
}

#[test]
fn forward_subsumption_of_a_selected_clause_stops_within_16_candidates() {
    for index in [false, true] {
        let options = options(index, &[]);
        let mut search = expired(&options);
        let target = subsumption_candidates(&mut search);
        assert!(search.simplify_given(target).is_none());
        assert_eq!(search.interrupted, Some(Stop::Time));
        assert_eq!(search.stats.forward_subsumed, 0);
    }
}

#[test]
fn forward_subsumption_of_a_new_clause_stops_within_16_candidates() {
    for index in [false, true] {
        let options = options(index, &[("simplify_new", "on")]);
        let mut search = expired(&options);
        let target = subsumption_candidates(&mut search);
        assert!(!search.admit(target));
        assert_eq!(search.interrupted, Some(Stop::Time));
        assert_ne!(search.clauses[target as usize].state, State::Passive);
        assert_eq!(search.stats.forward_subsumed, 0);
    }
}
