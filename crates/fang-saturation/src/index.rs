// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Candidate indexes over the active set. Each list holds active clauses in activation order, and each query
//! returns a superset of the clauses a linear scan would act on, so the search makes the same inferences in the
//! same order with the indexes on or off. Deleted clauses stay in the lists and are skipped when read. The two
//! discrimination trees return the same supersets more narrowly; the search puts their results in list order.

use crate::clause::Id;
use crate::clause::{Atom, Lit};
use crate::term_index::{DiscTree, Flat};
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// A literal's predicate symbol (u32::MAX for an equation) and sign.
pub type Key = (u32, bool);

/// A multiply-rotate hasher for the search's own maps. Their keys are integers, literals or hashes already
/// computed, a map's contents and lookups do not depend on its hasher, and no such map is iterated.
#[derive(Clone, Copy, Default)]
pub struct FastHasher(u64);

impl FastHasher {
    #[inline]
    fn add(&mut self, word: u64) {
        self.0 = (self.0.rotate_left(5) ^ word).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut chunks = bytes.chunks_exact(8);
        for chunk in &mut chunks {
            let mut word = [0u8; 8];
            word.copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
        let rest = chunks.remainder();
        if !rest.is_empty() {
            let mut word = [0u8; 8];
            word[..rest.len()].copy_from_slice(rest);
            self.add(u64::from_le_bytes(word));
        }
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.add(u64::from(value));
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.add(u64::from(value));
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        // Spread the high bits into the low ones, which the table uses to pick a group.
        self.0 ^ (self.0 >> 29)
    }
}

pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;

/// Lists by a dense number (a bank symbol, or a key slot). A list never written reads as empty.
#[derive(Debug)]
pub struct Lists<T> {
    lists: Vec<Vec<T>>,
}

impl<T> Default for Lists<T> {
    fn default() -> Self {
        Self { lists: Vec::new() }
    }
}

impl<T> Lists<T> {
    pub fn get(&self, slot: usize) -> &[T] {
        self.lists.get(slot).map_or(&[], Vec::as_slice)
    }

    pub fn push(&mut self, slot: usize, value: T) {
        if slot >= self.lists.len() {
            self.lists.resize_with(slot + 1, Vec::new);
        }
        self.lists[slot].push(value);
    }

    pub fn len_of(&self, slot: usize) -> usize {
        self.get(slot).len()
    }

    /// No list holds an entry.
    pub fn is_empty(&self) -> bool {
        self.lists.iter().all(Vec::is_empty)
    }

    /// Replace every entry by its image under `map`, in place; the order of each list is kept.
    pub fn remap(&mut self, mut map: impl FnMut(&T) -> T) {
        for list in &mut self.lists {
            for entry in list.iter_mut() {
                *entry = map(entry);
            }
        }
    }
}

/// The list number of a key: the two special symbols first, then every bank symbol, each with both signs.
pub fn key_slot((symbol, positive): Key) -> usize {
    let base = match symbol {
        u32::MAX => 0,
        s if s == u32::MAX - 1 => 1,
        s => s as usize + 2,
    };
    base * 2 + usize::from(positive)
}

#[derive(Default)]
pub struct Index {
    /// Symbol to the clauses with a subterm of that top symbol that superposition may rewrite.
    pub into: Lists<Id>,
    /// Symbol to the clauses with an equation side of that top symbol that superposition may rewrite with.
    pub from: Lists<Id>,
    /// Clauses with an equation side that is a variable and may rewrite.
    pub from_variable: Vec<Id>,
    /// Resolution key (by `key_slot`) to the clauses with a literal of that key that resolution may use.
    pub resolution: Lists<Id>,
    /// For forward subsumption and subsumption resolution, rooted by `key_slot`: each clause under one of its
    /// literals whose key has the shortest `subsume_all` list when the clause is activated.
    pub literals: DiscTree<Id>,
    /// Ground units match only an identical atom, up to equation symmetry.
    /// They are omitted from `literals`, including its unit-deletion queries.
    pub ground_units: FastMap<Lit, Vec<Id>>,
    /// Non-unit clauses containing this ground literal, for backward subsumption
    /// by a ground unit. Unit occurrences are already in ground_units.
    pub ground_in_nonunits: FastMap<Lit, Vec<Id>>,
    /// For backward subsumption, by `key_slot`: each clause under every key of its literals.
    pub subsume_all: Lists<Id>,
    /// The sides of active unit equations that may rewrite (not a variable, not smaller than the other side),
    /// rooted by their top symbol, as (sequence number, unit, whether the side is the right one). Sequence numbers
    /// follow the order in which sides are listed, so sorting by them gives the order of a list by top symbol.
    pub demodulators: DiscTree<(u32, Id, bool)>,
    pub demodulator_sequence: u32,
    /// Without splitting no clause is activated twice, so the entries of a deleted clause are removed: its leaves.
    pub demodulator_leaves: FastMap<Id, [u32; 2]>,
    pub literal_leaves: FastMap<Id, u32>,
    /// Top symbol to the clauses with a subterm of that symbol, for backward demodulation.
    pub symbols: Lists<Id>,
    /// Buffers reused between queries.
    pub query: Flat,
    pub found_demodulators: Vec<(u32, Id, bool)>,
    /// Terms in which no demodulator above rewrites, for forward demodulation (`rewrite_cache`).
    pub irreducible: Irreducible,
}

/// Terms in which no listed demodulator rewrites any position, one bit per term id, with the scan state that fills
/// it. Matching, side order and orientation of an instance do not depend on the clause rewritten, so a term
/// stays irreducible until a demodulator is added (`clear`); deleting one cannot make a term reducible. Without
/// splitting no deleted clause comes back, so the set holds only while splitting is off.
#[derive(Default)]
pub struct Irreducible {
    words: Vec<u64>,
    touched: Vec<u32>,
    /// Set by a rewrite try that failed for a reason that depends on the clause rewritten.
    pub dependent: bool,
    /// Scan buffer: entry i counts the positions before i whose tries failed for such a reason.
    pub marks: Vec<u32>,
}

impl Irreducible {
    pub fn contains(&self, term: u32) -> bool {
        let term = term as usize;
        self.words
            .get(term / 64)
            .is_some_and(|word| word >> (term % 64) & 1 == 1)
    }

    pub fn insert(&mut self, term: u32) {
        let (word, bit) = (term as usize / 64, term % 64);
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        if self.words[word] == 0 {
            self.touched.push(word as u32);
        }
        self.words[word] |= 1 << bit;
    }

    /// Renumber after a compaction of the term bank: `term` maps each kept term and holds `u32::MAX` for a dropped one.
    /// A dropped term that the search builds again gets a new id and is tried again.
    pub fn remap(&mut self, term: &[u32]) {
        let old = std::mem::take(&mut self.words);
        self.touched.clear();
        for (word, &bits) in old.iter().enumerate() {
            let mut bits = bits;
            while bits != 0 {
                let id = word * 64 + bits.trailing_zeros() as usize;
                bits &= bits - 1;
                if let Some(&new) = term.get(id)
                    && new != u32::MAX
                {
                    self.insert(new);
                }
            }
        }
    }

    /// Forget every term, in time proportional to the words set since the last call.
    pub fn clear(&mut self) {
        for &word in &self.touched {
            self.words[word as usize] = 0;
        }
        self.touched.clear();
    }
}

impl Index {
    /// Renumber after a compaction of the clause store and the term bank: `clause` maps every listed clause, which
    /// the compaction keeps, and `term` maps every term of a kept clause. Both keep relative order, so every list
    /// keeps its order and a ground key stays in the orientation `ground_unit_key` gives.
    pub fn remap(&mut self, clause: &[Id], term: &[u32]) {
        let id = |old: &Id| clause[*old as usize];
        for lists in [
            &mut self.into,
            &mut self.from,
            &mut self.resolution,
            &mut self.subsume_all,
            &mut self.symbols,
        ] {
            lists.remap(id);
        }
        for entry in &mut self.from_variable {
            *entry = id(entry);
        }
        self.literals.remap(|old| id(&old));
        self.demodulators
            .remap(|(sequence, old, right)| (sequence, id(&old), right));
        let literal = |old: Lit| crate::clause::remap_lit(old, term);
        for map in [&mut self.ground_units, &mut self.ground_in_nonunits] {
            *map = std::mem::take(map)
                .into_iter()
                .map(|(key, list)| (literal(key), list.iter().map(id).collect()))
                .collect();
        }
        self.demodulator_leaves = std::mem::take(&mut self.demodulator_leaves)
            .into_iter()
            .map(|(old, leaves)| (id(&old), leaves))
            .collect();
        self.literal_leaves = std::mem::take(&mut self.literal_leaves)
            .into_iter()
            .map(|(old, leaf)| (id(&old), leaf))
            .collect();
        self.query.clear();
        self.found_demodulators.clear();
        self.irreducible.remap(term);
    }
}

pub fn ground_unit_key(mut literal: Lit) -> Lit {
    if let Atom::Eq(left, right) = literal.atom {
        literal.atom = Atom::Eq(left.min(right), left.max(right));
    }
    literal
}

/// The list of `key` in `map`, empty when there is none.
pub fn ground_list(map: &FastMap<Lit, Vec<Id>>, key: Lit) -> &[Id] {
    map.get(&key).map_or(&[], Vec::as_slice)
}

#[cfg(test)]
mod rewrite_cache_tests {
    use crate::options::Options;
    use crate::search::{Limits, Search, Stop};
    use fang::syntax::Term;
    use fang_equality_inference_core::{Atom, Literal};

    fn v(x: u32) -> Term {
        Term::Var(x)
    }
    fn e() -> Term {
        Term::Fun(0, vec![])
    }
    fn i(a: Term) -> Term {
        Term::Fun(1, vec![a])
    }
    fn m(a: Term, b: Term) -> Term {
        Term::Fun(2, vec![a, b])
    }
    fn eq(positive: bool, a: Term, b: Term) -> Vec<Literal> {
        vec![Literal {
            positive,
            atom: Atom::Equal(a, b),
        }]
    }

    #[test]
    fn cached_irreducible_terms_leave_the_search_and_its_proof_unchanged() {
        // Group axioms; the goal a * i(a) = e needs many demodulation steps.
        let a = Term::Fun(3, vec![]);
        let input = vec![
            eq(true, m(e(), v(0)), v(0)),
            eq(true, m(i(v(0)), v(0)), e()),
            eq(true, m(m(v(0), v(1)), v(2)), m(v(0), m(v(1), v(2)))),
            eq(false, m(a.clone(), i(a)), e()),
        ];
        let mut runs = vec![];
        for (simplify_new, demod_check) in [(false, false), (true, true)] {
            for rewrite_cache in [false, true] {
                let mut options = Options::preset("step5").unwrap();
                options.index = true;
                options.simplify_new = simplify_new;
                options.demod_check = demod_check;
                options.rewrite_cache = rewrite_cache;
                let mut search =
                    Search::new(&input, &[0, 1, 2, 0], &[], &options, Limits::default()).unwrap();
                let Stop::Proof(empty) = search.run() else {
                    panic!("no refutation with rewrite_cache {rewrite_cache}");
                };
                let text = search.certificate(empty, 1 << 20).unwrap().text;
                runs.push((search.stats.clone(), text));
            }
        }
        for pair in runs.chunks(2) {
            let [(off, without), (on, with)] = pair else {
                unreachable!("two runs per configuration");
            };
            assert_eq!(without, with, "the certificate changed");
            assert_eq!((off.given, off.generated), (on.given, on.generated));
            assert_eq!(off.rewrite_skips, 0);
            assert!(on.rewrite_skips > 0, "{on:?}");
            assert!(on.rewrite_tries <= off.rewrite_tries, "{on:?}");
        }
    }
}
