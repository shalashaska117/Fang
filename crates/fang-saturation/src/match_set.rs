// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Match sets for subsumption and subsumption resolution. Each one-sided match of a literal of the general clause
//! (its variables are the ones bound) onto a literal of the special clause is computed once, with its bindings; the
//! search then combines these matches by comparing bindings and never matches terms again. Subsumption takes an
//! injective choice of one same-sign match per general literal, equations in either orientation, trying the general
//! literal with the fewest matches first. Subsumption resolution takes one opposite-sign match (j, i) and, for every
//! other general literal, a same-sign match onto a literal other than i, not necessarily distinct; both as stated,
//! since the checker's `resolve` and `factor` steps unify atoms as stated.

use crate::clause::{Atom, Lit};
use crate::term::{Bank, Head, TermId};

const UNSET: TermId = TermId::MAX;

/// One literal match onto special literal `special`, with the bindings `bindings[start..end]`; the general literal
/// is the one whose range holds the entry.
#[derive(Clone, Copy)]
struct Entry {
    special: u16,
    start: u32,
    end: u32,
}

/// The buffers of the searches, reused between calls.
#[derive(Default)]
pub(crate) struct MatchSet {
    entries: Vec<Entry>,
    bindings: Vec<(u32, TermId)>,
    /// Per variable of the general clause: its binding inside the match being computed.
    slot: Vec<TermId>,
    stack: Vec<(TermId, TermId)>,
    /// Per variable of the general clause: its binding in the combination being searched.
    assign: Vec<TermId>,
    trail: Vec<u32>,
    /// Per general literal: its range of `entries` (same-sign matches).
    ranges: Vec<(u32, u32)>,
    /// Per general literal: its range of `entries` (opposite-sign matches, subsumption resolution only).
    pivots: Vec<(u32, u32)>,
    order: Vec<u16>,
    used: Vec<bool>,
    /// After a successful search: the special literal each general literal was matched onto.
    pub chosen: Vec<u16>,
    /// The work of the last call: one step per literal match attempted and per entry tried by the search.
    pub steps: u64,
}

fn compatible(bank: &Bank, a: Atom, b: Atom) -> bool {
    match (a, b) {
        (Atom::Pred(p), Atom::Pred(q)) => match (bank.head(p), bank.head(q)) {
            (Head::Sym(f), Head::Sym(g)) => f == g,
            _ => false,
        },
        (Atom::Eq(..), Atom::Eq(..)) => true,
        _ => false,
    }
}

impl MatchSet {
    /// Match `pattern` onto `target`, adding bindings; on failure the bindings from `from` on are dropped.
    fn one_sided(&mut self, bank: &Bank, pattern: TermId, target: TermId, from: usize) -> bool {
        self.stack.clear();
        self.stack.push((pattern, target));
        while let Some((p, t)) = self.stack.pop() {
            if p == t && bank.ground(p) {
                continue;
            }
            match bank.head(p) {
                Head::Var(variable) => {
                    let index = variable as usize;
                    if index >= self.slot.len() {
                        self.slot.resize(index + 1, UNSET);
                    }
                    let bound = self.slot[index];
                    if bound == UNSET {
                        self.slot[index] = t;
                        self.bindings.push((variable, t));
                    } else if bound != t {
                        self.release(from);
                        return false;
                    }
                }
                Head::Sym(symbol) => {
                    if bank.head(t) != Head::Sym(symbol) {
                        self.release(from);
                        return false;
                    }
                    let (pa, ta) = (bank.args(p), bank.args(t));
                    for index in (0..pa.len()).rev() {
                        self.stack.push((pa[index], ta[index]));
                    }
                }
            }
        }
        true
    }

    fn release(&mut self, from: usize) {
        for &(variable, _) in &self.bindings[from..] {
            self.slot[variable as usize] = UNSET;
        }
        self.bindings.truncate(from);
    }

    /// Match the term pairs of one literal under one set of bindings and record the entry on success.
    fn add(&mut self, bank: &Bank, m: usize, pairs: &[(TermId, TermId)]) {
        self.steps += 1;
        let start = self.bindings.len();
        for &(p, t) in pairs {
            if !self.one_sided(bank, p, t, start) {
                return;
            }
        }
        for &(variable, _) in &self.bindings[start..] {
            self.slot[variable as usize] = UNSET;
        }
        self.entries.push(Entry {
            special: m as u16,
            start: start as u32,
            end: self.bindings.len() as u32,
        });
    }

    /// The matches of general literal `lg` onto the literals of `special` with the given sign relation: as stated,
    /// and with `both_ways` equations also swapped.
    fn add_all(&mut self, bank: &Bank, lg: Lit, special: &[Lit], same_sign: bool, both_ways: bool) {
        for (m, ls) in special.iter().enumerate() {
            if (lg.positive == ls.positive) != same_sign || !compatible(bank, lg.atom, ls.atom) {
                continue;
            }
            match (lg.atom, ls.atom) {
                (Atom::Pred(a), Atom::Pred(b)) => self.add(bank, m, &[(a, b)]),
                (Atom::Eq(s, t), Atom::Eq(u, v)) => {
                    self.add(bank, m, &[(s, u), (t, v)]);
                    if both_ways {
                        self.add(bank, m, &[(s, v), (t, u)]);
                    }
                }
                _ => {}
            }
        }
    }

    fn clear(&mut self, general: usize) {
        self.entries.clear();
        self.bindings.clear();
        self.ranges.clear();
        self.ranges.resize(general, (0, 0));
        self.steps = 0;
    }

    fn consistent(&self, entry: &Entry) -> bool {
        self.bindings[entry.start as usize..entry.end as usize]
            .iter()
            .all(|&(variable, term)| {
                let bound = self.assign.get(variable as usize).copied().unwrap_or(UNSET);
                bound == UNSET || bound == term
            })
    }

    fn apply(&mut self, entry: Entry) {
        for index in entry.start as usize..entry.end as usize {
            let (variable, term) = self.bindings[index];
            let slot = variable as usize;
            if slot >= self.assign.len() {
                self.assign.resize(slot + 1, UNSET);
            }
            if self.assign[slot] == UNSET {
                self.assign[slot] = term;
                self.trail.push(variable);
            }
        }
    }

    fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let variable = self.trail.pop().expect("trail entry");
            self.assign[variable as usize] = UNSET;
        }
    }

    /// Multiset subsumption: some instance of `general` maps its literals to distinct literals of `special`. None
    /// when the search took more than `budget` steps.
    pub fn subsumes(
        &mut self,
        bank: &Bank,
        general: &[Lit],
        special: &[Lit],
        budget: u64,
    ) -> Option<bool> {
        self.clear(general.len());
        if general.len() > special.len() {
            return Some(false);
        }
        for (k, &lg) in general.iter().enumerate() {
            let first = self.entries.len() as u32;
            self.add_all(bank, lg, special, true, true);
            let last = self.entries.len() as u32;
            if first == last {
                return Some(false);
            }
            self.ranges[k] = (first, last);
        }
        self.order.clear();
        self.order.extend(0..general.len() as u16);
        let ranges = &self.ranges;
        self.order.sort_by_key(|&k| {
            let (first, last) = ranges[k as usize];
            (last - first, k)
        });
        self.used.clear();
        self.used.resize(special.len(), false);
        self.chosen.clear();
        self.chosen.resize(general.len(), u16::MAX);
        self.undo(0);
        let found = self.injective(0, budget);
        self.undo(0);
        found
    }

    fn injective(&mut self, depth: usize, budget: u64) -> Option<bool> {
        let Some(&k) = self.order.get(depth) else {
            return Some(true);
        };
        let (first, last) = self.ranges[k as usize];
        for index in first..last {
            let entry = self.entries[index as usize];
            if self.used[entry.special as usize] {
                continue;
            }
            self.steps += 1;
            if self.steps > budget {
                return None;
            }
            if !self.consistent(&entry) {
                continue;
            }
            let mark = self.trail.len();
            self.apply(entry);
            self.used[entry.special as usize] = true;
            self.chosen[k as usize] = entry.special;
            match self.injective(depth + 1, budget) {
                Some(false) => {}
                found => return found,
            }
            self.used[entry.special as usize] = false;
            self.undo(mark);
        }
        Some(false)
    }

    /// Subsumption resolution of `special` by `general`: the first pair (j, i), in the order of general literal j
    /// then special literal i, such that literal j matches the complement of literal i and every other general
    /// literal matches, under the same bindings, a literal of `special` other than i with its sign, all as stated.
    /// On success `chosen` holds the special literal of each general literal (i for j). None when the search took
    /// more than `budget` steps.
    pub fn resolves(
        &mut self,
        bank: &Bank,
        general: &[Lit],
        special: &[Lit],
        budget: u64,
    ) -> Option<Option<(usize, usize)>> {
        self.clear(general.len());
        if general.len() > special.len() {
            return Some(None);
        }
        // The opposite-sign matches first: without one there is nothing to resolve.
        self.pivots.clear();
        for &lg in general {
            let first = self.entries.len() as u32;
            self.add_all(bank, lg, special, false, false);
            self.pivots.push((first, self.entries.len() as u32));
        }
        if self.entries.is_empty() {
            return Some(None);
        }
        // A general literal without a same-sign match can only be the resolved one.
        let mut only = None;
        for (k, &lg) in general.iter().enumerate() {
            let first = self.entries.len() as u32;
            self.add_all(bank, lg, special, true, false);
            let last = self.entries.len() as u32;
            if first == last {
                let (pivot_first, pivot_last) = self.pivots[k];
                if only.is_some() || pivot_first == pivot_last {
                    return Some(None);
                }
                only = Some(k);
            }
            self.ranges[k] = (first, last);
        }
        self.chosen.clear();
        self.chosen.resize(general.len(), u16::MAX);
        for j in 0..general.len() {
            if only.is_some_and(|k| k != j) {
                continue;
            }
            let (first, last) = self.pivots[j];
            for index in first..last {
                let pivot = self.entries[index as usize];
                self.steps += 1;
                if self.steps > budget {
                    return None;
                }
                self.undo(0);
                self.apply(pivot);
                self.chosen[j] = pivot.special;
                let found = self.covering(0, j, pivot.special, budget);
                self.undo(0);
                match found {
                    Some(false) => {}
                    Some(true) => return Some(Some((j, pivot.special as usize))),
                    None => return None,
                }
            }
        }
        Some(None)
    }

    /// Every general literal from `k` on but `skip` takes a same-sign match onto a literal other than `away`.
    fn covering(&mut self, k: usize, skip: usize, away: u16, budget: u64) -> Option<bool> {
        let k = if k == skip { k + 1 } else { k };
        let Some(&(first, last)) = self.ranges.get(k) else {
            return Some(true);
        };
        for index in first..last {
            let entry = self.entries[index as usize];
            if entry.special == away {
                continue;
            }
            self.steps += 1;
            if self.steps > budget {
                return None;
            }
            if !self.consistent(&entry) {
                continue;
            }
            let mark = self.trail.len();
            self.apply(entry);
            self.chosen[k] = entry.special;
            match self.covering(k + 1, skip, away, budget) {
                Some(false) => {}
                found => return found,
            }
            self.undo(mark);
        }
        Some(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Constants a, b, c are symbols 0 to 2; unary p is 3, binary q is 4, unary r is 5.
    fn atom(bank: &mut Bank, symbol: u32, args: &[TermId]) -> Atom {
        Atom::Pred(bank.app(symbol, args))
    }

    fn lit(positive: bool, atom: Atom) -> Lit {
        Lit { positive, atom }
    }

    #[test]
    fn subsumption_is_injective_and_takes_equations_both_ways() {
        let mut bank = Bank::new();
        let (x, y) = (bank.var(0), bank.var(1));
        let (a, b) = (bank.app(0, &[]), bank.app(1, &[]));
        let mut set = MatchSet::default();
        let general = [
            lit(true, atom(&mut bank, 3, &[x])),
            lit(true, atom(&mut bank, 3, &[y])),
        ];
        let special = [
            lit(true, atom(&mut bank, 3, &[a])),
            lit(true, atom(&mut bank, 3, &[b])),
        ];
        assert_eq!(set.subsumes(&bank, &general, &special, 1000), Some(true));
        // p(X) | p(X) onto p(a) | q(a, a): both literals would need p(a).
        let twice = [
            lit(true, atom(&mut bank, 3, &[x])),
            lit(true, atom(&mut bank, 3, &[x])),
        ];
        let one = [
            lit(true, atom(&mut bank, 3, &[a])),
            lit(true, atom(&mut bank, 4, &[a, a])),
        ];
        assert_eq!(set.subsumes(&bank, &twice, &one, 1000), Some(false));
        // X = a onto a = b only swapped; the signs must agree.
        let equation = [lit(true, Atom::Eq(x, a))];
        assert_eq!(
            set.subsumes(&bank, &equation, &[lit(true, Atom::Eq(b, a))], 1000),
            Some(true)
        );
        assert_eq!(
            set.subsumes(&bank, &equation, &[lit(true, Atom::Eq(a, b))], 1000),
            Some(true)
        );
        assert_eq!(
            set.subsumes(&bank, &equation, &[lit(false, Atom::Eq(b, a))], 1000),
            Some(false)
        );
        assert_eq!(set.subsumes(&bank, &general, &special, 1), None);
    }

    #[test]
    fn resolution_matches_as_stated_under_one_substitution() {
        let mut bank = Bank::new();
        let (x, y) = (bank.var(0), bank.var(1));
        let (a, b, c) = (bank.app(0, &[]), bank.app(1, &[]), bank.app(2, &[]));
        let mut set = MatchSet::default();
        // ~(X = a) | p(X) against (b = a) | p(b), and against (a = b) | p(b), where only the swap would match.
        let general = [
            lit(false, Atom::Eq(x, a)),
            lit(true, atom(&mut bank, 3, &[x])),
        ];
        let stated = [
            lit(true, Atom::Eq(b, a)),
            lit(true, atom(&mut bank, 3, &[b])),
        ];
        assert_eq!(
            set.resolves(&bank, &general, &stated, 1000),
            Some(Some((0, 0)))
        );
        assert_eq!(set.chosen, [0, 1]);
        let swapped = [
            lit(true, Atom::Eq(a, b)),
            lit(true, atom(&mut bank, 3, &[b])),
        ];
        assert_eq!(set.resolves(&bank, &general, &swapped, 1000), Some(None));
        // ~p(X) | q(X, Y) | r(Y): Y is bound by q(a, b), so r(c) does not do and r(b) does.
        let general = [
            lit(false, atom(&mut bank, 3, &[x])),
            lit(true, atom(&mut bank, 4, &[x, y])),
            lit(true, atom(&mut bank, 5, &[y])),
        ];
        let mut special = vec![
            lit(true, atom(&mut bank, 3, &[a])),
            lit(true, atom(&mut bank, 4, &[a, b])),
            lit(true, atom(&mut bank, 5, &[c])),
        ];
        assert_eq!(set.resolves(&bank, &general, &special, 1000), Some(None));
        special.push(lit(true, atom(&mut bank, 5, &[b])));
        assert_eq!(
            set.resolves(&bank, &general, &special, 1000),
            Some(Some((0, 0)))
        );
        assert_eq!(set.chosen, [0, 1, 3]);
        // Two literals of the other clause may take the same literal: q(X, X) | q(X, Y) onto q(a, a) beside ~p.
        let general = [
            lit(false, atom(&mut bank, 3, &[x])),
            lit(true, atom(&mut bank, 4, &[x, x])),
            lit(true, atom(&mut bank, 4, &[x, y])),
        ];
        let special = [
            lit(true, atom(&mut bank, 3, &[a])),
            lit(true, atom(&mut bank, 4, &[a, a])),
            lit(true, atom(&mut bank, 5, &[a])),
        ];
        assert_eq!(
            set.resolves(&bank, &general, &special, 1000),
            Some(Some((0, 0)))
        );
        assert_eq!(set.chosen, [0, 1, 1]);
    }
}
