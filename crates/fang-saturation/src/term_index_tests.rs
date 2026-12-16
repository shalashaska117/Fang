// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Property tests of the term indexes against the exact operations, on random terms from a fixed seed.

use super::*;
use crate::subst::Bindings;

/// A small deterministic generator (xorshift64*).
pub(crate) struct Rng(u64);

impl Rng {
    pub(crate) fn new(seed: u64) -> Self {
        Self(seed.max(1))
    }

    pub(crate) fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) % bound
    }
}

/// Symbols 0 to 2 are constants, 3 and 4 unary, 5 and 6 binary, 7 ternary.
const ARITY: [usize; 8] = [0, 0, 0, 1, 1, 2, 2, 3];

pub(crate) fn random_term(bank: &mut Bank, rng: &mut Rng, depth: u32, variables: u64) -> TermId {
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

fn flat(bank: &Bank, term: TermId) -> Flat {
    let mut flat = Flat::default();
    flat.push_term(bank, term);
    flat
}

/// Every subterm of `term`, variables included.
fn subterms(bank: &Bank, term: TermId, out: &mut Vec<TermId>) {
    out.push(term);
    for &child in bank.args(term) {
        subterms(bank, child, out);
    }
}

#[test]
fn flat_ranges_are_the_subterms() {
    let mut bank = Bank::new();
    let mut rng = Rng::new(7);
    for _ in 0..200 {
        let term = random_term(&mut bank, &mut rng, 5, 3);
        let items = flat(&bank, term).items;
        let mut all = Vec::new();
        subterms(&bank, term, &mut all);
        assert_eq!(items.len(), all.len());
        for (at, &sub) in all.iter().enumerate() {
            assert_eq!(items[at].1 as usize - at, bank.weight(sub) as usize);
            match bank.head(sub) {
                Head::Var(_) => assert_eq!(items[at].0, VARIABLE),
                Head::Sym(symbol) => assert_eq!(items[at].0, symbol),
            }
        }
    }
}

#[test]
fn generalization_retrieval_finds_every_match() {
    let mut bank = Bank::new();
    let mut rng = Rng::new(11);
    let mut binds = Bindings::new();
    let mut tree: DiscTree<usize> = DiscTree::default();
    let mut patterns = Vec::new();
    for index in 0..400 {
        // Few variables, so that some patterns are non-linear.
        let pattern = random_term(&mut bank, &mut rng, 3, 2);
        let Head::Sym(symbol) = bank.head(pattern) else {
            continue;
        };
        let items = flat(&bank, pattern).items;
        tree.insert(symbol as usize, &items[1..], index);
        patterns.push((index, pattern));
    }
    let mut checked = 0;
    let mut matched = 0;
    for _ in 0..300 {
        let query = random_term(&mut bank, &mut rng, 5, 4);
        let items = flat(&bank, query).items;
        let mut all = Vec::new();
        subterms(&bank, query, &mut all);
        for (at, &sub) in all.iter().enumerate() {
            let Head::Sym(symbol) = bank.head(sub) else {
                continue;
            };
            let mut found = Vec::new();
            tree.generalizations(
                symbol as usize,
                &items,
                at + 1,
                items[at].1 as usize,
                &mut found,
            );
            found.sort_unstable();
            for &(index, pattern) in &patterns {
                binds.clear();
                let matches = binds.matches(&bank, pattern, sub);
                binds.clear();
                let mut linear = true;
                let mut seen = Vec::new();
                bank.collect_vars(pattern, &mut seen);
                seen.sort_unstable();
                for pair in seen.windows(2) {
                    linear &= pair[0] != pair[1];
                }
                let retrieved = found.binary_search(&index).is_ok();
                // A match is always retrieved; a linear pattern is retrieved only when it matches.
                assert!(!matches || retrieved, "pattern {index} misses a match");
                if linear {
                    assert_eq!(matches, retrieved, "linear pattern {index}");
                }
                checked += 1;
                matched += usize::from(matches);
            }
        }
    }
    assert!(checked > 100_000 && matched > 1_000, "{checked} {matched}");
}

#[test]
fn retain_removes_entries() {
    let mut bank = Bank::new();
    let x = bank.var(0);
    let a = bank.app(0, &[]);
    let fx = bank.app(3, &[x]);
    let fa = bank.app(3, &[a]);
    let mut tree: DiscTree<u32> = DiscTree::default();
    let leaf = tree.insert(3, &flat(&bank, fx).items[1..], 1);
    tree.insert(3, &flat(&bank, fx).items[1..], 2);
    assert_eq!(tree.len(), 2);
    tree.retain(leaf, |&entry| entry != 1);
    let items = flat(&bank, fa).items;
    let mut found = Vec::new();
    tree.generalizations(3, &items, 1, items.len(), &mut found);
    assert_eq!(found, vec![2]);
    assert_eq!(tree.len(), 1);
}

#[test]
fn fingerprints_never_refuse_a_unifiable_pair() {
    let mut bank = Bank::new();
    let mut rng = Rng::new(23);
    let mut binds = Bindings::new();
    let terms: Vec<TermId> = (0..400)
        .map(|_| random_term(&mut bank, &mut rng, 4, 3))
        .collect();
    let (mut unified, mut refused) = (0, 0);
    for &left in &terms {
        for &right in &terms {
            for (side_a, side_b) in [(0, 1), (0, 0)] {
                binds.clear();
                let unifies = binds.unify(&bank, left, side_a, right, side_b);
                binds.clear();
                let may = unifiable(&fingerprint(&bank, left), &fingerprint(&bank, right));
                assert!(!unifies || may, "{left} {right}");
                unified += usize::from(unifies);
                refused += usize::from(!may);
            }
        }
    }
    assert!(unified > 1_000 && refused > 100_000, "{unified} {refused}");
}

fn literal(bank: &mut Bank, rng: &mut Rng, variables: u64) -> Lit {
    let positive = rng.below(2) == 0;
    let atom = if rng.below(2) == 0 {
        let left = random_term(bank, rng, 3, variables);
        let right = random_term(bank, rng, 3, variables);
        Atom::Eq(left, right)
    } else {
        let argument = random_term(bank, rng, 3, variables);
        Atom::Pred(bank.app(20 + rng.below(2) as u32, &[argument]))
    };
    Lit { positive, atom }
}

/// The instance of `term` under the variable images `images`.
fn instance(bank: &mut Bank, term: TermId, images: &[TermId]) -> TermId {
    match bank.head(term) {
        Head::Var(variable) => images[variable as usize],
        Head::Sym(symbol) => {
            let args: Vec<TermId> = bank.args(term).to_vec();
            let args: Vec<TermId> = args
                .into_iter()
                .map(|child| instance(bank, child, images))
                .collect();
            bank.app(symbol, &args)
        }
    }
}

#[test]
fn summaries_admit_every_instance_inside_a_larger_clause() {
    let mut bank = Bank::new();
    let mut rng = Rng::new(31);
    let mut refused = 0;
    for _ in 0..3_000 {
        let general: Vec<Lit> = (0..1 + rng.below(3))
            .map(|_| literal(&mut bank, &mut rng, 3))
            .collect();
        let images: Vec<TermId> = (0..3)
            .map(|_| random_term(&mut bank, &mut rng, 2, 4))
            .collect();
        let mut special: Vec<Lit> = general
            .iter()
            .map(|lit| {
                let atom = match lit.atom {
                    Atom::Pred(term) => Atom::Pred(instance(&mut bank, term, &images)),
                    Atom::Eq(left, right) => {
                        let (left, right) = (
                            instance(&mut bank, left, &images),
                            instance(&mut bank, right, &images),
                        );
                        if rng.below(2) == 0 {
                            Atom::Eq(right, left)
                        } else {
                            Atom::Eq(left, right)
                        }
                    }
                };
                Lit {
                    positive: lit.positive,
                    atom,
                }
            })
            .collect();
        for _ in 0..rng.below(3) {
            special.push(literal(&mut bank, &mut rng, 4));
        }
        let at = rng.below(special.len() as u64) as usize;
        special.rotate_left(at);
        let (small, large) = (Summary::of(&bank, &general), Summary::of(&bank, &special));
        assert!(small.may_subsume(&large));
        assert_eq!(small.all_bits() & !large.all_bits(), 0);
        let other: Vec<Lit> = (0..1 + rng.below(3))
            .map(|_| literal(&mut bank, &mut rng, 3))
            .collect();
        refused += usize::from(!small.may_subsume(&Summary::of(&bank, &other)));
    }
    assert!(refused > 1_000, "{refused}");
}

#[test]
fn flat_literals_give_the_positions_and_summaries_of_the_clause_code() {
    let mut bank = Bank::new();
    let mut rng = Rng::new(43);
    let mut buffer = crate::clause::PositionBuffer::default();
    let mut checked = 0;
    for _ in 0..2_000 {
        let lits: Vec<Lit> = (0..1 + rng.below(3))
            .map(|_| literal(&mut bank, &mut rng, 3))
            .collect();
        let mut summary = Summary::default();
        for (index, &lit) in lits.iter().enumerate() {
            let mut flat = Flat::default();
            flat.push_atom_args(&bank, lit.atom, false);
            // The iterative flattening agrees with the counted one.
            let mut counted = Flat::default();
            match lit.atom {
                Atom::Pred(term) => {
                    for &child in bank.args(term) {
                        counted.push_counted(&bank, child);
                    }
                }
                Atom::Eq(left, right) => {
                    counted.push_counted(&bank, left);
                    counted.push_counted(&bank, right);
                }
            }
            assert_eq!(flat.items, counted.items);
            assert_eq!(flat.terms, counted.terms);
            summary.add_literal(&bank, lit, &flat.items);
            buffer.fill(&bank, lit);
            let starts: Vec<usize> = (0..flat.items.len())
                .filter(|&at| flat.items[at].0 != VARIABLE)
                .collect();
            assert_eq!(starts.len(), buffer.entries.len());
            for (entry, &start) in starts.iter().enumerate() {
                assert_eq!(flat.terms[start], buffer.entries[entry].0);
                assert_eq!(
                    flat.pos(lit.atom, index as u16, start),
                    buffer.pos(entry, index as u16)
                );
                checked += 1;
            }
        }
        assert_eq!(summary, Summary::of(&bank, &lits));
    }
    assert!(checked > 10_000, "{checked}");
}

#[test]
fn atom_fingerprints_never_refuse_unifiable_atoms() {
    let mut bank = Bank::new();
    let mut rng = Rng::new(47);
    let mut binds = Bindings::new();
    let atoms: Vec<Atom> = (0..300)
        .map(|_| literal(&mut bank, &mut rng, 3).atom)
        .collect();
    let mut unified = 0;
    for &a in &atoms {
        for &b in &atoms {
            binds.clear();
            let unifies = match (a, b) {
                (Atom::Pred(x), Atom::Pred(y)) => binds.unify(&bank, x, 0, y, 1),
                (Atom::Eq(s, t), Atom::Eq(u, v)) => {
                    binds.unify(&bank, s, 0, u, 1) && binds.unify(&bank, t, 0, v, 1)
                }
                _ => false,
            };
            binds.clear();
            let may = prints_unifiable(a, &atom_prints(&bank, a), b, &atom_prints(&bank, b));
            assert!(!unifies || may);
            unified += usize::from(unifies);
        }
    }
    assert!(unified > 500, "{unified}");
}
