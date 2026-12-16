// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Storage collection: the term bank keeps kept terms and their order, a search that collects takes the same steps
//! as one that does not, and refutations found after collections still reconstruct.

use super::*;
use fang::syntax::Term;
use fang_equality_inference_core::{Atom as InputAtom, Clause, Literal};

#[test]
fn literal_compaction_handles_overlap_released_and_empty_spans() {
    let options = Options::preset("step1").unwrap();
    let mut search = Search::new(&[], &[], &[0], &options, Limits::default()).unwrap();
    let p = Lit {
        positive: true,
        atom: Atom::Pred(search.bank.app(0, &[])),
    };
    let n = Lit {
        positive: false,
        ..p
    };
    let rule = Rule::Input {
        index: 0,
        original: Vec::new(),
    };
    let first = search.push(vec![p], rule.clone());
    search.push(vec![p, n, p, n], rule.clone());
    let last = search.push(vec![n; 32], rule.clone());
    search.push(Vec::new(), rule.clone());
    search.release_literals(first);
    search.release_literals(last);
    assert_eq!(search.store.len(), 37);
    assert_eq!(search.store.live_len(), 4);
    search.store.compact(&mut search.clauses);
    assert_eq!(search.store.len(), 4);
    search.push(vec![n, p], rule);
    search.store.compact(&mut search.clauses);
    assert_eq!(search.store.len(), 6);
    assert_eq!(search.store.live_len(), 6);
    assert!(search.lits(first).is_empty());
    assert_eq!(search.lits(1), vec![p, n, p, n]);
    assert!(search.lits(last).is_empty());
    assert!(search.lits(3).is_empty());
    assert_eq!(search.lits(4), vec![n, p]);
}

#[test]
fn proof_paths_survive_released_literals_and_overlapping_compaction() {
    use crate::clause::{Pos, Root};

    let options = Options::preset("step1").unwrap();
    let mut search = Search::new(&[], &[], &[0], &options, Limits::default()).unwrap();
    let p = Lit {
        positive: true,
        atom: Atom::Pred(search.bank.app(0, &[])),
    };
    let input = search.push(
        vec![p],
        Rule::Input {
            index: 99,
            original: vec![4, 7],
        },
    );
    let para = |path| Rule::Para {
        source: input,
        target: input,
        pivot: 7,
        reverse: true,
        pos: Pos {
            literal: 3,
            root: Root::Argument(u16::MAX),
            path,
        },
    };
    let demod = |path| Rule::Demod {
        source: input,
        target: input,
        pivot: 0,
        reverse: false,
        pos: Pos {
            literal: 1,
            root: Root::Right,
            path,
        },
    };
    search.push(vec![p], demod(vec![1]));
    let path = vec![3, 0, u16::MAX, 4];
    let ancestor = search.push(vec![p], para(path.clone()));
    search.release_literals(ancestor);
    search.push(vec![p], demod(vec![]));
    search.clauses.remove(1);
    search.store.compact(&mut search.clauses);
    search.push(vec![p], demod(vec![6, 9]));
    search.store.compact(&mut search.clauses);
    assert!(search.lits(1).is_empty());
    assert!(matches!(search.materialized_rule(input),
        Rule::Input { index: 99, original } if original == [4, 7]));
    assert!(matches!(search.materialized_rule(1),
        Rule::Para { source: 0, target: 0, pivot: 7, reverse: true, pos }
        if pos.literal == 3 && pos.root == Root::Argument(u16::MAX) && pos.path == path));
    assert!(matches!(search.materialized_rule(2),
        Rule::Demod { pos, .. } if pos.root == Root::Right && pos.path.is_empty()));
    assert!(matches!(search.materialized_rule(3),
        Rule::Demod { pos, reverse: false, .. } if pos.literal == 1 && pos.path == [6, 9]));
}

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

fn settings(pairs: &[(&str, &str)]) -> Options {
    let pairs: Vec<(String, String)> = pairs
        .iter()
        .map(|(key, value)| (key.to_string(), value.to_string()))
        .collect();
    Options::from_settings(&pairs).expect("options")
}

/// A group of exponent three with a commutator goal (e 0, mult 1, inv 2, a 3, b 4) and a split clause over a
/// unary predicate p: the search grows, rewrites, subsumes and splits.
fn group() -> (Vec<Clause>, Vec<usize>, Vec<usize>) {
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
        vec![
            pred(true, 0, vec![mult(x(), a())]),
            pred(true, 0, vec![mult(b(), y())]),
            pred(false, 0, vec![inv(z())]),
        ],
    ];
    (clauses, vec![0, 2, 1, 0, 0], vec![1])
}

/// A group in which every element is its own inverse is commutative: e 0, mult 1, inv 2, a 3, b 4.
fn exponent_two() -> (Vec<Clause>, Vec<usize>, Vec<usize>) {
    let x = || Term::Var(0);
    let y = || Term::Var(1);
    let z = || Term::Var(2);
    let e = || fun(0, vec![]);
    let mult = |l: Term, r: Term| fun(1, vec![l, r]);
    let inv = |t: Term| fun(2, vec![t]);
    let (a, b) = (|| fun(3, vec![]), || fun(4, vec![]));
    let clauses = vec![
        vec![eq(true, mult(e(), x()), x())],
        vec![eq(true, mult(inv(x()), x()), e())],
        vec![eq(
            true,
            mult(mult(x(), y()), z()),
            mult(x(), mult(y(), z())),
        )],
        vec![eq(true, mult(x(), x()), e())],
        vec![eq(false, mult(a(), b()), mult(b(), a()))],
    ];
    (clauses, vec![0, 2, 1, 0, 0], vec![])
}

/// What a run did: its stop, its counters, the given clauses as terms, and the certificate of a refutation. The work
/// count and the rewrite tries are left out: a term a collection dropped and the search builds again counts again,
/// and is tried again by forward demodulation (`rewrite_cache`).
#[derive(Debug, PartialEq)]
struct Outcome {
    stop: String,
    counters: Vec<u64>,
    given: Vec<String>,
    certificate: Option<String>,
}

fn outcome(
    problem: &(Vec<Clause>, Vec<usize>, Vec<usize>),
    pairs: &[(&str, &str)],
    every: u64,
) -> (Outcome, Stats) {
    let mut all = vec![("trace_given", "100000")];
    all.extend_from_slice(pairs);
    let options = settings(&all);
    let (clauses, functions, predicates) = problem;
    let mut search =
        Search::new(clauses, functions, predicates, &options, Limits::default()).expect("valid");
    search.collect_every = (every, 0);
    let stop = search.run();
    let given = search
        .given_trace
        .iter()
        .map(|&id| {
            let lits = &search.store[search.clauses[id as usize].lits];
            let terms: Vec<String> = lits
                .iter()
                .map(|literal| {
                    let (left, right) = crate::clause::atom_terms(literal.atom);
                    let export =
                        |term| format!("{:?}", search.bank.export(term, &|variable| variable));
                    format!(
                        "{} {} {}",
                        literal.positive,
                        export(left),
                        right.map_or(String::new(), export)
                    )
                })
                .collect();
            terms.join(" | ")
        })
        .collect();
    let certificate = match stop {
        Stop::Proof(empty) => {
            let certificate = search.certificate(empty, 1 << 24).expect("certificate");
            assert_eq!(certificate.unchecked, 0, "every step replayed");
            Some(certificate.text)
        }
        Stop::SplitRefutation => {
            let certificate = search.split_certificate().expect("split certificate");
            assert_eq!(certificate.unchecked, 0, "every ordinary step replayed");
            Some(certificate.text)
        }
        _ => None,
    };
    let stats = &search.stats;
    let counters = vec![
        stats.given,
        stats.attempts,
        stats.generated,
        stats.passive_added,
        stats.duplicates,
        stats.forward_subsumed,
        stats.backward_subsumed,
        stats.forward_rewrites,
        stats.backward_rewrites,
        stats.subsumption_tests,
        stats.clauses_stored,
        stats.pruned,
        search.passive,
    ];
    let stop = match stop {
        Stop::Proof(_) => "proof".to_string(),
        other => format!("{other:?}"),
    };
    let mut stats = search.stats.clone();
    stats.work = search.work();
    (
        Outcome {
            stop,
            counters,
            given,
            certificate,
        },
        stats,
    )
}

#[test]
fn compaction_keeps_the_kept_terms_in_order() {
    let mut bank = Bank::new();
    let a = bank.app(0, &[]);
    let junk = bank.app(5, &[a]);
    let b = bank.app(1, &[]);
    let x = bank.var(0);
    let fa = bank.app(2, &[a]);
    let gxb = bank.app(3, &[x, b]);
    let hfa = bank.app(4, &[fa]);
    let dropped = bank.app(6, &[b, b]);
    let created = bank.created();
    assert_eq!(created, bank.len() as u64);
    let mut live = vec![false; bank.len()];
    live[gxb as usize] = true;
    live[hfa as usize] = true;
    let map = bank.compact(&mut live);
    assert_eq!(map[junk as usize], u32::MAX);
    assert_eq!(map[dropped as usize], u32::MAX);
    let kept: Vec<TermId> = [a, b, x, fa, gxb, hfa]
        .iter()
        .map(|&old| map[old as usize])
        .collect();
    assert_eq!(kept, vec![0, 1, 2, 3, 4, 5]);
    assert_eq!(bank.len(), 6);
    assert_eq!(bank.created(), created);
    assert_eq!(bank.args(kept[4]), &[kept[2], kept[1]]);
    assert_eq!(bank.head(kept[5]), Head::Sym(4));
    assert_eq!((bank.weight(kept[5]), bank.depth(kept[5])), (3, 3));
    assert_eq!(bank.var_bound(kept[4]), 1);
    // Interning finds the kept terms under their new identifiers, and a new term comes after them.
    assert_eq!(bank.app(3, &[kept[2], kept[1]]), kept[4]);
    assert_eq!(bank.var(0), kept[2]);
    assert_eq!(bank.app(4, &[kept[3]]), kept[5]);
    let again = bank.app(6, &[kept[1], kept[1]]);
    assert_eq!(again, 6);
    assert_eq!(bank.created(), created + 1);
    // The table grows again from its compacted size and still finds every term.
    let mut last = again;
    for _ in 0..3000 {
        last = bank.app(7, &[last]);
    }
    assert_eq!(bank.app(4, &[kept[3]]), kept[5]);
    assert_eq!(bank.app(6, &[kept[1], kept[1]]), again);
    assert_eq!(bank.created(), created + 3001);
}

#[test]
fn a_collection_changes_no_step() {
    let problem = group();
    // Without splitting, the duplicate map forgets collected clauses, so these runs leave duplicates off.
    let cases: [&[(&str, &str)]; 7] = [
        &[
            ("preset", "step5"),
            ("index", "on"),
            ("prune_passive", "on"),
            ("queues", "2gweight+1nongoal"),
            ("duplicates", "off"),
            ("given_limit", "60"),
        ],
        &[
            ("preset", "step5"),
            ("duplicates", "off"),
            ("given_limit", "60"),
        ],
        &[
            ("preset", "step5"),
            ("index", "on"),
            ("simplify_new", "on"),
            ("duplicates", "off"),
            ("given_limit", "60"),
        ],
        &[
            ("preset", "step5"),
            ("index", "on"),
            ("horn_layer", "on"),
            ("prune_passive", "on"),
            ("duplicates", "off"),
            ("given_limit", "60"),
        ],
        &[
            ("preset", "step3"),
            ("orphan_deletion", "on"),
            ("duplicates", "off"),
            ("max_stored", "1500"),
        ],
        &[
            ("preset", "step5"),
            ("index", "on"),
            ("der", "on"),
            ("selection", "lookahead"),
            ("age_weight", "1:1"),
            ("avatar", "on"),
            ("given_limit", "60"),
        ],
        &[
            ("preset", "step3"),
            ("index", "on"),
            ("simplify_new", "on"),
            ("avatar", "on"),
            ("given_limit", "60"),
        ],
    ];
    for pairs in cases {
        let (plain, untouched) = outcome(&problem, pairs, 0);
        assert_eq!(untouched.collections, 0);
        for every in [1, 5] {
            let (collected, stats) = outcome(&problem, pairs, every);
            assert!(stats.collections > 0, "{pairs:?}");
            assert!(stats.collected_clauses > 0, "{pairs:?}");
            assert_eq!(collected, plain, "{pairs:?} every {every}");
            // Every collection is charged as work, and the charge repeats exactly.
            assert!(stats.relief_steps > 0, "{pairs:?}");
            assert!(
                stats.work >= untouched.work + stats.relief_steps * crate::work::RELIEF_STEP,
                "{pairs:?} every {every}"
            );
            let (_, again) = outcome(&problem, pairs, every);
            assert_eq!(
                (again.relief_steps, again.work),
                (stats.relief_steps, stats.work)
            );
        }
    }
}

#[test]
fn refutations_reconstruct_after_collections() {
    let problem = exponent_two();
    for preset in ["step4", "step5"] {
        for index in ["off", "on"] {
            let pairs = [("preset", preset), ("index", index), ("given_limit", "400")];
            let (plain, _) = outcome(&problem, &pairs, 0);
            assert_eq!(plain.stop, "proof", "{pairs:?}");
            let (collected, stats) = outcome(&problem, &pairs, 2);
            assert_eq!(collected.stop, "proof", "{pairs:?}");
            assert!(collected.certificate.is_some());
            assert!(stats.collections > 0, "{pairs:?}");
        }
    }
    // The ring goal needs about a hundred given clauses under step5 with the index. With duplicates on the steps
    // may differ after a collection, but the proof is found and replayed; with them off the certificate is the same.
    let problem = ring();
    for duplicates in ["on", "off"] {
        let pairs = [
            ("preset", "step5"),
            ("index", "on"),
            ("duplicates", duplicates),
            ("given_limit", "800"),
        ];
        let (plain, _) = outcome(&problem, &pairs, 0);
        assert_eq!(plain.stop, "proof", "{pairs:?}");
        let (collected, stats) = outcome(&problem, &pairs, 3);
        assert_eq!(collected.stop, "proof", "{pairs:?}");
        assert!(stats.collected_clauses > 0, "{pairs:?}");
        if duplicates == "off" {
            assert_eq!(collected, plain);
        }
    }
}

/// Boolean rings are commutative: add 0, zero 1, neg 2, mult 3, a 4, b 5.
fn ring() -> (Vec<Clause>, Vec<usize>, Vec<usize>) {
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
    (clauses, vec![2, 0, 1, 2, 0, 0], vec![])
}

/// The storage estimate of the records a collection may drop (deleted and never active), and of all records with
/// their literals.
fn droppable(search: &Search<'_>) -> (u64, u64) {
    let store =
        crate::work::storage_bytes(0, search.clauses.len() as u64, search.store.len() as u64);
    (search.candidate_bytes(), store)
}

#[test]
fn relief_collects_when_enough_can_be_dropped_and_prunes_only_with_prune_passive() {
    let problem = group();
    for prune in ["off", "on"] {
        let options = settings(&[
            ("preset", "step5"),
            ("index", "on"),
            ("prune_passive", prune),
            ("given_limit", "60"),
        ]);
        let (clauses, functions, predicates) = &problem;
        let mut search =
            Search::new(clauses, functions, predicates, &options, Limits::default()).unwrap();
        assert_eq!(search.run(), Stop::GivenLimit);
        // Records holding more than a quarter of the storage can go, so the relief collects, and the collection
        // gives back enough that it does not prune.
        let (candidates, store) = droppable(&search);
        assert!(candidates * 4 >= store, "{prune}: {candidates} of {store}");
        let passive = search.passive;
        let before = search.storage_bytes();
        search.relieve();
        let collected = search.storage_bytes();
        assert_eq!(search.stats.collections, 1, "{prune}");
        assert!(
            collected <= before / 4 * 3,
            "{prune}: {before} -> {collected}"
        );
        assert_eq!(search.passive, passive);
        assert_eq!(search.pruned_at_bytes, collected);
        // Every candidate left is one the collection kept, so nothing new can go: without `prune_passive` the
        // relief only scans, charged as work; with it the relief prunes and collects once.
        let (candidates, _) = droppable(&search);
        assert_eq!(candidates, search.kept_candidates, "{prune}");
        let records = search.clauses.len();
        let steps = search.stats.relief_steps;
        search.relieve();
        let after = search.storage_bytes();
        assert_eq!(search.pruned_at_bytes, after);
        assert!(search.stats.relief_steps > steps);
        if prune == "on" {
            assert_eq!(search.stats.collections, 2);
            assert_eq!(search.passive, passive / 2);
            assert_eq!(search.stats.pruned, passive - passive / 2);
            assert!(after < collected / 4 * 3, "{collected} -> {after}");
            assert!(search.saturation_claim().is_err());
        } else {
            assert_eq!(search.stats.collections, 1);
            assert_eq!(search.passive, passive);
            assert_eq!(search.stats.pruned, 0);
            assert_eq!(after, collected);
            assert_eq!(search.stats.relief_steps, steps + records as u64 / 2);
        }
        // The stored-clause count of `max_stored` and the work count go on from where they were.
        assert_eq!(
            search.clauses.len() as u64 + search.stats.collected_clauses,
            search.stats.clauses_stored
        );
        assert!(search.bank.created() >= search.bank.len() as u64);
    }
}

#[test]
fn a_single_lane_search_relieves_near_the_callers_bound() {
    use crate::portfolio::{External, with_external};
    use std::sync::Arc;
    use std::sync::atomic::Ordering;
    let problem = group();
    let options = settings(&[("preset", "step5"), ("index", "on"), ("given_limit", "20")]);
    let (clauses, functions, predicates) = &problem;
    // The search's own limits are far away; only the caller's bound is near.
    let limits = Limits {
        memory_kib: Some(1 << 40),
        storage_bytes: Some(1 << 50),
        ..Limits::default()
    };
    let run = |external: Arc<External>| {
        with_external(external, || {
            let mut search = Search::new(clauses, functions, predicates, &options, limits).unwrap();
            let stop = search.run();
            (stop, search.stats.relief_steps)
        })
    };
    // Without a bound the search never relieves.
    assert_eq!(run(Arc::new(External::default())), (Stop::GivenLimit, 0));
    // With the resident size at about 95 percent of the bound it relieves. Other tests in this process move the
    // resident size, so a try that starts outside the band is measured again.
    let relieved = (0..50).any(|_| {
        let used = resident_kib().unwrap();
        let external = Arc::new(External::default());
        external
            .memory_kib
            .store(used * 100 / 95, Ordering::Release);
        let (stop, steps) = run(external);
        stop == Stop::GivenLimit && steps > 0
    });
    assert!(relieved);
}
