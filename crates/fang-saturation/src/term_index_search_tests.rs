// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The term indexes against linear scans inside the search: the same rewrite, subsumption resolution and
//! subsumers for random clauses, and the same stored clauses for whole random searches with the index on and off.

use super::*;
use crate::term_index::tests::Rng;
use fang::syntax::Term as InputTerm;
use fang_equality_inference_core::{Atom as InputAtom, Clause as InputClause, Literal};

/// Symbols 0 to 2 are constants, 3 and 4 unary, 5 and 6 binary, 7 ternary; predicates are unary and binary.
const FUNCTIONS: [usize; 8] = [0, 0, 0, 1, 1, 2, 2, 3];
const PREDICATES: [usize; 2] = [1, 2];

fn input_term(rng: &mut Rng, depth: u32) -> InputTerm {
    if depth == 0 || rng.below(3) == 0 {
        return if rng.below(2) == 0 {
            InputTerm::Var(rng.below(3) as u32)
        } else {
            InputTerm::Fun(rng.below(3) as u32, Vec::new())
        };
    }
    let symbol = 3 + rng.below(5) as usize;
    let args = (0..FUNCTIONS[symbol])
        .map(|_| input_term(rng, depth - 1))
        .collect();
    InputTerm::Fun(symbol as u32, args)
}

fn input_clause(rng: &mut Rng, equations: u64) -> InputClause {
    (0..1 + rng.below(3))
        .map(|_| {
            let positive = rng.below(2) == 0;
            let atom = if rng.below(4) < equations {
                InputAtom::Equal(input_term(rng, 2), input_term(rng, 2))
            } else {
                let predicate = rng.below(2) as usize;
                let args = (0..PREDICATES[predicate])
                    .map(|_| input_term(rng, 2))
                    .collect();
                InputAtom::Predicate(predicate as u32, args)
            };
            Literal { positive, atom }
        })
        .collect()
}

fn settings(pairs: &[(&str, &str)]) -> Options {
    let pairs: Vec<(String, String)> = pairs
        .iter()
        .map(|&(key, value)| (key.to_owned(), value.to_owned()))
        .collect();
    Options::from_settings(&pairs).expect("options")
}

/// Everything a search leaves behind except the attempt count: stop, counters, every stored clause with its rule
/// and state, and the certificate of a proof.
fn trace(problem: &[InputClause], extra: &[(&str, &str)], index: bool) -> String {
    let mut pairs = vec![
        ("preset", "step5"),
        ("given_limit", "40"),
        ("index", if index { "on" } else { "off" }),
    ];
    pairs.extend_from_slice(extra);
    let options = settings(&pairs);
    let mut search = Search::new(
        problem,
        &FUNCTIONS,
        &PREDICATES,
        &options,
        Limits::default(),
    )
    .expect("valid input");
    let stop = search.run();
    search.finish_stats();
    let mut stats = search.stats.clone();
    stats.attempts = 0;
    // The work unit counts the engine's operations (`crate::work`), which the index and its rewrite cache save by
    // design.
    stats.work = 0;
    stats.subsumption_tests = 0;
    stats.subsumption_steps = 0;
    stats.rewrite_tries = 0;
    stats.rewrite_skips = 0;
    stats.order_steps = 0;
    let mut text = format!("{stop:?}\n{stats:?}\n");
    for record in &search.clauses {
        text.push_str(&format!(
            "{:?} {:?} {:?}\n",
            &search.store[record.lits], record.rule, record.state
        ));
    }
    if let Stop::Proof(empty) = stop {
        let certificate = search.certificate(empty, 1 << 22).expect("certificate");
        text.push_str(&certificate.text);
    }
    text
}

#[test]
fn random_searches_store_the_same_clauses_with_the_index_on_and_off() {
    let configurations: [&[(&str, &str)]; 3] = [
        &[],
        &[("simplify_new", "on")],
        &[("demodulate_new", "on"), ("unrestricted_rules", "on")],
    ];
    let mut proofs = 0;
    let mut stored = 0;
    for seed in 1..=60 {
        let mut rng = Rng::new(seed * 7919);
        let equations = 1 + seed % 4;
        let problem: Vec<InputClause> = (0..6 + rng.below(6))
            .map(|_| input_clause(&mut rng, equations))
            .collect();
        for extra in configurations {
            let on = trace(&problem, extra, true);
            let off = trace(&problem, extra, false);
            assert_eq!(on, off, "seed {seed}, settings {extra:?}");
            proofs += usize::from(on.starts_with("Proof"));
            stored += on.lines().count();
        }
    }
    assert!(proofs > 10 && stored > 50_000, "{proofs} {stored}");
}

fn push(search: &mut Search<'_>, literals: Vec<Lit>) -> Id {
    search.push(
        literals,
        Rule::Input {
            index: 0,
            original: vec![],
        },
    )
}

fn activate(search: &mut Search<'_>, id: Id) {
    search.clauses[id as usize].state = State::Active;
    search.activations += 1;
    search.clauses[id as usize].activation = search.activations;
    search.active.push(id);
    if search.is_unit_equation(id) {
        search.units.push(id);
    }
    search.eligibility(id);
    search.prepare_filter(id);
    if search.options.index {
        search.index_insert(id);
    }
}

fn literal(search: &mut Search<'_>, rng: &mut Rng, variables: u64, equations: u64) -> Lit {
    let positive = rng.below(2) == 0;
    let term = |search: &mut Search<'_>, rng: &mut Rng| {
        crate::term_index::tests::random_term(&mut search.bank, rng, 3, variables)
    };
    let atom = if rng.below(4) < equations {
        let left = term(search, rng);
        let right = term(search, rng);
        Atom::Eq(left, right)
    } else {
        let predicate = rng.below(2) as usize;
        let args: Vec<TermId> = (0..PREDICATES[predicate])
            .map(|_| term(search, rng))
            .collect();
        Atom::Pred(search.bank.app((FUNCTIONS.len() + predicate) as u32, &args))
    };
    Lit { positive, atom }
}

/// The same random active set in a search with the index on and in one with it off, with some clauses deleted;
/// then `check` on random new clauses in both.
fn compare(seed: u64, units: bool, check: &mut dyn FnMut(&mut Search<'_>, Id) -> String) -> usize {
    let mut options = [
        settings(&[("preset", "step5")]),
        settings(&[("preset", "step5")]),
    ];
    options[0].index = true;
    options[1].index = false;
    let mut differing = 0;
    let mut outputs: [Vec<String>; 2] = [Vec::new(), Vec::new()];
    for (side, options) in options.iter().enumerate() {
        let mut rng = Rng::new(seed);
        let mut search =
            Search::new(&[], &FUNCTIONS, &PREDICATES, options, Limits::default()).expect("valid");
        let mut ids = Vec::new();
        for _ in 0..60 {
            let size = if units { 1 } else { 1 + rng.below(3) };
            let lits: Vec<Lit> = (0..size)
                .map(|_| literal(&mut search, &mut rng, 3, 3))
                .collect();
            let (_, _, vars) = measure(&search.bank, &lits);
            let id = push(&mut search, lits);
            search.clauses[id as usize].vars = vars;
            activate(&mut search, id);
            ids.push(id);
        }
        for &id in ids.iter().skip(3).step_by(7) {
            search.delete(id);
        }
        for _ in 0..150 {
            let lits: Vec<Lit> = (0..1 + rng.below(3))
                .map(|_| literal(&mut search, &mut rng, 4, 2))
                .collect();
            let id = push(&mut search, lits);
            outputs[side].push(check(&mut search, id));
        }
    }
    for (on, off) in outputs[0].iter().zip(&outputs[1]) {
        assert_eq!(on, off, "seed {seed}");
        differing += usize::from(!on.is_empty());
    }
    differing
}

#[test]
fn indexed_demodulation_rewrites_as_the_linear_scan() {
    let mut rewritten = 0;
    for seed in 1..=40 {
        rewritten += compare(
            seed,
            true,
            &mut |search, id| match search.rewrite_once(id, None) {
                Some((lits, rule)) => format!("{lits:?} {rule:?}"),
                None => String::new(),
            },
        );
    }
    assert!(rewritten > 300, "{rewritten}");
}

/// D = ~p(Y) | q(Y, b) and C = p(a) | q(X, b) | q(a, b): the match sends q(Y, b) to q(a, b), so the factor step
/// pairs the resolvent's q(a, b) with it. Pairing it with the first unifiable literal, q(X, b), would bind X and
/// lose the result.
#[test]
fn subsumption_resolution_factors_onto_the_matched_literal() {
    for index in [false, true] {
        let mut options = settings(&[("preset", "step5")]);
        options.index = index;
        let mut search =
            Search::new(&[], &FUNCTIONS, &PREDICATES, &options, Limits::default()).expect("valid");
        let p = FUNCTIONS.len() as u32;
        let q = p + 1;
        let a = search.bank.app(0, &[]);
        let b = search.bank.app(1, &[]);
        let variable = search.bank.var(0);
        let atom = |search: &mut Search<'_>, symbol: u32, args: &[TermId]| {
            Atom::Pred(search.bank.app(symbol, args))
        };
        let d = vec![
            Lit {
                positive: false,
                atom: atom(&mut search, p, &[variable]),
            },
            Lit {
                positive: true,
                atom: atom(&mut search, q, &[variable, b]),
            },
        ];
        let r = vec![
            Lit {
                positive: true,
                atom: atom(&mut search, q, &[variable, b]),
            },
            Lit {
                positive: true,
                atom: atom(&mut search, q, &[a, b]),
            },
        ];
        let mut c = vec![Lit {
            positive: true,
            atom: atom(&mut search, p, &[a]),
        }];
        c.extend_from_slice(&r);
        let mut ids = [0; 2];
        for (index, lits) in [&d, &c].into_iter().enumerate() {
            let (_, _, vars) = measure(&search.bank, lits);
            let rule = Rule::Input {
                index,
                original: vec![0],
            };
            ids[index] = search.push(lits.clone(), rule);
            search.clauses[ids[index] as usize].vars = vars;
        }
        activate(&mut search, ids[0]);
        let target = ids[1];
        let made = search
            .subsumption_resolution(target)
            .expect("subsumption resolution");
        assert_eq!(
            &search.store[search.clauses[made as usize].lits],
            r.as_slice()
        );
        let certificate = search.certificate(made, 1 << 20).expect("certificate");
        assert_eq!(certificate.unchecked, 0);
        assert!(
            certificate.text.contains("(factor "),
            "{}",
            certificate.text
        );
    }
}

#[test]
fn indexed_subsumption_resolution_resolves_as_the_linear_scan() {
    let mut resolved = 0;
    for seed in 1..=40 {
        for units in [true, false] {
            resolved += compare(seed, units, &mut |search, id| match search
                .subsumption_resolution(id)
            {
                Some(made) => {
                    let record = &search.clauses[made as usize];
                    format!("{:?} {:?}", &search.store[record.lits], record.rule)
                }
                None => String::new(),
            });
        }
    }
    assert!(resolved > 100, "{resolved}");
}

#[test]
fn indexed_subsumption_candidates_keep_every_subsumer_and_subsumed_clause() {
    let mut found = 0;
    for seed in 1..=40 {
        for units in [true, false] {
            found += compare(seed, units, &mut |search, id| {
                // Forward: the subsumers among the candidates, in order.
                let subsumers: Vec<Id> = search
                    .subsumer_candidates(id)
                    .into_iter()
                    .filter(|&other| search.subsumes(other, id))
                    .collect();
                // Backward: the new clause activated, then the clauses it subsumes.
                activate(search, id);
                let subsumed: Vec<Id> = search
                    .subsumed_candidates(id)
                    .into_iter()
                    .filter(|&other| other != id && search.subsumes(id, other))
                    .collect();
                search.delete(id);
                if subsumers.is_empty() && subsumed.is_empty() {
                    String::new()
                } else {
                    format!("{subsumers:?} {subsumed:?}")
                }
            });
        }
    }
    assert!(found > 100, "{found}");
}
