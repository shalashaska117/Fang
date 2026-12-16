// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Property tests of the term bank's interning table and cached variable bound, of instance construction with its
//! shortcuts, of the term order's lazy variable condition, of the clause key and of the merge by activation, each
//! against the simpler form it replaces, on random terms from a fixed seed.

use crate::clause::{Atom, Lit, measure};
use crate::kbo::{Cmp, Order, Precedence};
use crate::subst::{Bindings, Renamer};
use crate::term::{Bank, Head, TermId};
use std::collections::HashMap;

/// A small deterministic generator (xorshift64*).
struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % bound
    }
}

/// Symbols 0 to 2 are constants, 3 and 4 unary, 5 and 6 binary, 7 ternary.
const ARITY: [usize; 8] = [0, 0, 0, 1, 1, 2, 2, 3];

fn random_term(bank: &mut Bank, rng: &mut Rng, depth: u32, variables: u64) -> TermId {
    if depth == 0 || rng.below(4) == 0 {
        return if rng.below(3) == 0 {
            bank.app(rng.below(3) as u32, &[])
        } else {
            bank.var(rng.below(variables) as u32)
        };
    }
    let symbol = rng.below(ARITY.len() as u64) as usize;
    let mut args = Vec::new();
    for _ in 0..ARITY[symbol] {
        args.push(random_term(bank, rng, depth - 1, variables));
    }
    bank.app(symbol as u32, &args)
}

/// A term whose tree doubles at each level: shared subterms far above the size the renamer remembers.
fn doubled(bank: &mut Bank, mut term: TermId, levels: u32) -> TermId {
    for level in 0..levels {
        let other = bank.var(level % 3);
        term = bank.app(5 + level % 2, &[term, term]);
        term = bank.app(6, &[term, other]);
    }
    term
}

fn largest_var(bank: &Bank, term: TermId) -> Option<u32> {
    match bank.head(term) {
        Head::Var(variable) => Some(variable),
        Head::Sym(_) => bank
            .args(term)
            .iter()
            .filter_map(|&child| largest_var(bank, child))
            .max(),
    }
}

#[test]
fn interning_gives_one_identifier_per_term_across_table_growth() {
    let mut bank = Bank::new();
    let mut rng = Rng(7);
    let mut terms = Vec::new();
    for _ in 0..20_000 {
        terms.push(random_term(&mut bank, &mut rng, 6, 12));
    }
    let size = bank.len();
    let mut seen = HashMap::new();
    for &term in &terms {
        let args = bank.args(term).to_vec();
        let again = match bank.head(term) {
            Head::Var(variable) => bank.var(variable),
            Head::Sym(symbol) => bank.app(symbol, &args),
        };
        assert_eq!(again, term);
        let bound = largest_var(&bank, term).map_or(0, |largest| largest + 1);
        assert_eq!(bank.var_bound(term), bound);
        assert_eq!(bank.ground(term), bound == 0);
        // Equal structure, equal identifier.
        let key = format!("{:?}", bank.export(term, &|variable| variable));
        assert_eq!(*seen.entry(key).or_insert(term), term);
    }
    assert_eq!(bank.len(), size);
    // Identifiers are given in creation order.
    let mut fresh = Bank::new();
    let first = fresh.var(3);
    let second = fresh.app(1, &[]);
    let third = fresh.app(5, &[first, second]);
    assert_eq!((first, second, third), (0, 1, 2));
}

#[test]
fn measure_counts_variables_from_the_cached_bound() {
    let mut bank = Bank::new();
    let mut rng = Rng(11);
    for _ in 0..2_000 {
        let left = random_term(&mut bank, &mut rng, 4, 9);
        let right = random_term(&mut bank, &mut rng, 4, 9);
        let predicate = random_term(&mut bank, &mut rng, 3, 9);
        let lits = [
            Lit {
                positive: rng.below(2) == 0,
                atom: Atom::Eq(left, right),
            },
            Lit {
                positive: true,
                atom: Atom::Pred(bank.app(8, &[predicate])),
            },
        ];
        let largest = [left, right, predicate]
            .iter()
            .filter_map(|&term| largest_var(&bank, term))
            .max();
        assert_eq!(
            measure(&bank, &lits).2,
            largest.map_or(0, |value| value + 1)
        );
    }
}

/// The renamer and instance construction before the shortcuts: one walk of the whole tree, interning every node.
#[derive(Default)]
struct PlainRenamer {
    map: [Vec<u32>; 2],
    next: u32,
}

fn plain_apply(
    binds: &Bindings,
    bank: &mut Bank,
    term: TermId,
    side: u8,
    renamer: &mut PlainRenamer,
) -> TermId {
    if bank.ground(term) {
        return term;
    }
    match bank.head(term) {
        Head::Var(variable) => match binds.get(side, variable) {
            Some((next, next_side)) => plain_apply(binds, bank, next, next_side, renamer),
            None => {
                let slots = &mut renamer.map[side as usize];
                if variable as usize >= slots.len() {
                    slots.resize(variable as usize + 1, u32::MAX);
                }
                if slots[variable as usize] == u32::MAX {
                    slots[variable as usize] = renamer.next;
                    renamer.next += 1;
                }
                bank.var(slots[variable as usize])
            }
        },
        Head::Sym(symbol) => {
            let children = bank.args(term).to_vec();
            let applied: Vec<TermId> = children
                .into_iter()
                .map(|child| plain_apply(binds, bank, child, side, renamer))
                .collect();
            bank.app(symbol, &applied)
        }
    }
}

/// Interns `term` of `fast` in `plain` and checks that it gets the same identifier.
fn mirror(fast: &Bank, plain: &mut Bank, term: TermId) {
    let exported = fast.export(term, &|variable| variable);
    assert_eq!(plain.import(&exported, &mut |variable| variable), term);
}

#[test]
fn instances_and_interned_terms_match_the_plain_walk() {
    // Two banks built by the same steps keep the same identifiers as long as both intern the same terms in the
    // same order; the plain walk does so by construction. Variables and constants exist from the start, so that
    // mirroring a term creates its nodes in the order the generator did.
    let (mut fast, mut plain) = (Bank::new(), Bank::new());
    for bank in [&mut fast, &mut plain] {
        for variable in 0..12 {
            bank.var(variable);
        }
        for constant in 0..3 {
            bank.app(constant, &[]);
        }
    }
    let mut rng = Rng(23);
    let mut binds = Bindings::new();
    let mut unified = 0;
    for round in 0..3_000 {
        let base = random_term(&mut fast, &mut rng, 4, 6);
        mirror(&fast, &mut plain, base);
        let deep = doubled(&mut fast, base, 3 + round % 6);
        mirror(&fast, &mut plain, deep);
        let other = random_term(&mut fast, &mut rng, 4, 6);
        mirror(&fast, &mut plain, other);
        let extra = random_term(&mut fast, &mut rng, 3, 6);
        mirror(&fast, &mut plain, extra);
        assert_eq!(fast.len(), plain.len());
        binds.clear();
        let left = if round % 2 == 0 { base } else { deep };
        if !binds.unify(&fast, left, 0, other, 1) {
            continue;
        }
        unified += 1;
        let mut renamer = Renamer::new();
        let mut reference = PlainRenamer::default();
        for (term, side) in [
            (deep, 0),
            (extra, 1),
            (base, 1),
            (deep, 1),
            (other, 0),
            (deep, 0),
        ] {
            let got = binds.apply(&mut fast, term, side, &mut renamer);
            let expected = plain_apply(&binds, &mut plain, term, side, &mut reference);
            assert_eq!(got, expected);
            assert_eq!(fast.len(), plain.len());
        }
        assert_eq!(renamer.next, reference.next);
    }
    assert!(unified > 100, "{unified} unifiable pairs");
}

#[test]
fn a_renamer_forgets_instances_when_the_bindings_change() {
    let mut bank = Bank::new();
    let x = bank.var(0);
    let a = bank.app(0, &[]);
    let b = bank.app(1, &[]);
    let big = doubled(&mut bank, x, 7);
    assert!(bank.weight(big) >= 64);
    let mut binds = Bindings::new();
    let mut renamer = Renamer::new();
    assert!(binds.matches(&bank, x, a));
    let with_a = binds.apply(&mut bank, big, 0, &mut renamer);
    binds.clear();
    assert!(binds.matches(&bank, x, b));
    let with_b = binds.apply(&mut bank, big, 0, &mut renamer);
    assert_ne!(with_a, with_b);
    let mut fresh = Renamer::new();
    assert_eq!(binds.apply(&mut bank, big, 0, &mut fresh), with_b);
}

#[test]
fn binding_and_renaming_shortcuts_cover_inline_and_bitset_boundaries() {
    for variable in [31, 32, 63, 64, 127] {
        let mut bank = Bank::new();
        let x = bank.var(variable);
        let a = bank.app(0, &[]);
        let fx = bank.app(3, &[x]);
        let mut binds = Bindings::new();
        assert!(binds.unbound_in(&bank, fx, 0));
        assert!(!binds.unify(&bank, x, 0, fx, 0));
        assert!(binds.unbound_in(&bank, fx, 0));
        assert!(binds.matches(&bank, x, a));
        assert!(!binds.unbound_in(&bank, fx, 0));
        assert!(binds.unbound_in(&bank, fx, 1));
        let mut renamer = Renamer::new();
        let mut plain = PlainRenamer::default();
        let got = binds.apply(&mut bank, fx, 0, &mut renamer);
        let expected = plain_apply(&binds, &mut bank, fx, 0, &mut plain);
        assert_eq!(got, expected);
        binds.clear();
        assert!(binds.unbound_in(&bank, fx, 0));
        let got = binds.apply(&mut bank, fx, 1, &mut renamer);
        let expected = plain_apply(&binds, &mut bank, fx, 1, &mut plain);
        assert_eq!(got, expected);
        assert_eq!(renamer.next, plain.next);
    }
}

/// The term order before the lazy variable condition: the condition in both directions first, then the decision.
fn eager_compare(ranks: &[u32], bank: &Bank, s: TermId, t: TermId) -> Cmp {
    if s == t {
        return Cmp::Equal;
    }
    match (bank.head(s), bank.head(t)) {
        (Head::Var(_), Head::Var(_)) => Cmp::Incomparable,
        (Head::Var(x), _) => {
            if bank.contains_var(t, x) {
                Cmp::Less
            } else {
                Cmp::Incomparable
            }
        }
        (_, Head::Var(y)) => {
            if bank.contains_var(s, y) {
                Cmp::Greater
            } else {
                Cmp::Incomparable
            }
        }
        (Head::Sym(f), Head::Sym(g)) => {
            let (ws, wt) = (bank.weight(s), bank.weight(t));
            let Some((s_covers, t_covers)) = crate::variable_balance::balance(bank, s, t) else {
                return Cmp::Incomparable;
            };
            let greater = if s_covers {
                Cmp::Greater
            } else {
                Cmp::Incomparable
            };
            let less = if t_covers {
                Cmp::Less
            } else {
                Cmp::Incomparable
            };
            if ws != wt {
                return if ws > wt { greater } else { less };
            }
            let (rf, rg) = (ranks[f as usize], ranks[g as usize]);
            if rf != rg {
                return if rf > rg { greater } else { less };
            }
            let (xs, ys) = (bank.args(s), bank.args(t));
            for index in 0..xs.len().min(ys.len()) {
                if xs[index] == ys[index] {
                    continue;
                }
                return match eager_compare(ranks, bank, xs[index], ys[index]) {
                    Cmp::Greater => greater,
                    Cmp::Less => less,
                    _ => Cmp::Incomparable,
                };
            }
            Cmp::Incomparable
        }
    }
}

#[test]
fn the_lazy_variable_condition_gives_the_eager_order() {
    let mut bank = Bank::new();
    let mut rng = Rng(31);
    let arities: Vec<usize> = ARITY.to_vec();
    let order = Order::new(&arities, &[1; 8], 8, Precedence::Arity);
    let ranks = order.symbol_ranks().to_vec();
    let mut terms = Vec::new();
    for _ in 0..600 {
        terms.push(random_term(&mut bank, &mut rng, 5, 5));
    }
    // Pairs that share most of their structure, and pairs above the small path's size.
    for index in 0..200 {
        let base = terms[index];
        let other = terms[index + 1];
        terms.push(bank.app(6, &[base, other]));
        terms.push(bank.app(6, &[base, terms[index + 2]]));
        let large = doubled(&mut bank, base, 4);
        terms.push(large);
        terms.push(bank.app(5, &[large, other]));
    }
    let mut decided = 0;
    for &s in &terms {
        for _ in 0..40 {
            let t = terms[rng.below(terms.len() as u64) as usize];
            let expected = eager_compare(&ranks, &bank, s, t);
            assert_eq!(order.compare(&bank, s, t), expected, "{s} {t}");
            decided += matches!(expected, Cmp::Greater | Cmp::Less) as usize;
        }
    }
    assert!(decided > 1_000, "{decided} decided pairs");
}

#[test]
fn clause_keys_separate_distinct_clauses() {
    let mut bank = Bank::new();
    let mut rng = Rng(43);
    let mut keys: HashMap<[u8; 16], Vec<Lit>> = HashMap::new();
    for _ in 0..100_000 {
        let count = 1 + rng.below(3) as usize;
        let lits: Vec<Lit> = (0..count)
            .map(|_| {
                let left = random_term(&mut bank, &mut rng, 2, 4);
                let right = random_term(&mut bank, &mut rng, 2, 4);
                Lit {
                    positive: rng.below(2) == 0,
                    atom: if rng.below(3) == 0 {
                        Atom::Pred(bank.app(8 + rng.below(2) as u32, &[left]))
                    } else {
                        Atom::Eq(left, right)
                    },
                }
            })
            .collect();
        let key = crate::search::clause_hash(&lits);
        assert_eq!(crate::search::clause_hash(&lits.clone()), key);
        let stored = keys.entry(key).or_insert_with(|| lits.clone());
        assert_eq!(*stored, lits, "two clauses with one key");
    }
}
