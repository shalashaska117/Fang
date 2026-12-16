// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Bindings over two variable banks, side 0 and side 1, which keep two parents apart without renaming them.
//! Unification binds either side; matching binds side 0 only and never looks through side 1.

use crate::index::FastMap;
use crate::term::{Bank, Head, TermId};

const UNBOUND: (TermId, u8) = (u32::MAX, 0);

#[derive(Default)]
pub struct Bindings {
    slots: [Vec<(TermId, u8)>; 2],
    trail: Vec<(u8, u32)>,
    /// Work stacks of `unify`, its occurs check and `matches`, kept between calls so that they allocate nothing
    /// once grown.
    unify_stack: Vec<(TermId, u8, TermId, u8)>,
    occurs_stack: Vec<(TermId, u8)>,
    match_stack: Vec<(TermId, TermId)>,
    /// Counts every change of a binding, so that instances remembered by a renamer are used only under the bindings
    /// they were built with.
    epoch: u64,
    /// For each side, the bound variables below 64 as bits and the number of bound variables from 64 on.
    bound_low: [u64; 2],
    bound_high: [u32; 2],
}

/// Variables below this number are renamed through an array kept inline.
const INLINE_VARIABLES: usize = 32;

/// Numbers the variables of a conclusion 0, 1, 2, ... in the order they are first written. A renamer also remembers
/// the instances of large subterms built through it (`Bindings::apply`), as long as the bindings stay unchanged.
#[derive(Default)]
pub struct Renamer {
    /// For each side, one more than the number given to each variable below `INLINE_VARIABLES`, 0 when none yet.
    small: [[u32; INLINE_VARIABLES]; 2],
    /// The same for the variables from `INLINE_VARIABLES` on.
    map: [Vec<u32>; 2],
    pub next: u32,
    shared: Option<Box<Shared>>,
}

/// Instances of large subterms, by term and side, built under the bindings of epoch `epoch`.
#[derive(Default)]
struct Shared {
    epoch: u64,
    built: FastMap<u64, TermId>,
}

impl Renamer {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn assign(&mut self, side: u8, variable: u32) -> u32 {
        let index = variable as usize;
        let slot = if index < INLINE_VARIABLES {
            &mut self.small[side as usize][index]
        } else {
            let slots = &mut self.map[side as usize];
            let index = index - INLINE_VARIABLES;
            if index >= slots.len() {
                slots.resize(index + 1, 0);
            }
            &mut slots[index]
        };
        if *slot == 0 {
            self.next += 1;
            *slot = self.next;
        }
        *slot - 1
    }

    /// The instance of `term` on `side` built earlier through this renamer under the bindings of `epoch`.
    fn recall(&mut self, epoch: u64, term: TermId, side: u8) -> Option<TermId> {
        let shared = self.shared.get_or_insert_with(Box::default);
        if shared.epoch != epoch {
            shared.epoch = epoch;
            shared.built.clear();
            return None;
        }
        shared
            .built
            .get(&(u64::from(term) << 1 | u64::from(side)))
            .copied()
    }

    fn remember(&mut self, term: TermId, side: u8, instance: TermId) {
        if let Some(shared) = self.shared.as_mut() {
            shared
                .built
                .insert(u64::from(term) << 1 | u64::from(side), instance);
        }
    }
}

impl Bindings {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn mark(&self) -> usize {
        self.trail.len()
    }

    pub fn undo(&mut self, mark: usize) {
        while self.trail.len() > mark {
            let (side, variable) = self.trail.pop().expect("trail entry");
            self.slots[side as usize][variable as usize] = UNBOUND;
            self.epoch += 1;
            if variable < 64 {
                self.bound_low[side as usize] &= !(1 << variable);
            } else {
                self.bound_high[side as usize] -= 1;
            }
        }
    }

    pub fn clear(&mut self) {
        self.undo(0);
    }

    /// Whether no variable of `term` is bound on `side`, so that the term is its own instance there. It may answer
    /// false for a term with variables from 64 on while some such variable is bound.
    pub fn unbound_in(&self, bank: &Bank, term: TermId, side: u8) -> bool {
        let limit = bank.var_bound(term);
        if limit == 0 {
            return true;
        }
        if limit > 64 && self.bound_high[side as usize] != 0 {
            return false;
        }
        let bits = if limit >= 64 {
            u64::MAX
        } else {
            (1 << limit) - 1
        };
        self.bound_low[side as usize] & bits == 0
    }

    pub fn get(&self, side: u8, variable: u32) -> Option<(TermId, u8)> {
        let value = *self.slots[side as usize].get(variable as usize)?;
        (value != UNBOUND).then_some(value)
    }

    #[inline]
    fn bind(&mut self, side: u8, variable: u32, term: TermId, term_side: u8) {
        let slots = &mut self.slots[side as usize];
        let index = variable as usize;
        if index >= slots.len() {
            slots.resize(index + 1, UNBOUND);
        }
        slots[index] = (term, term_side);
        self.trail.push((side, variable));
        self.epoch += 1;
        if variable < 64 {
            self.bound_low[side as usize] |= 1 << variable;
        } else {
            self.bound_high[side as usize] += 1;
        }
    }

    pub fn deref(&self, bank: &Bank, mut term: TermId, mut side: u8) -> (TermId, u8) {
        while let Head::Var(variable) = bank.head(term) {
            match self.get(side, variable) {
                Some((next, next_side)) => {
                    term = next;
                    side = next_side;
                }
                None => break,
            }
        }
        (term, side)
    }

    fn occurs(
        &self,
        bank: &Bank,
        (variable, side): (u32, u8),
        (term, term_side): (TermId, u8),
        stack: &mut Vec<(TermId, u8)>,
    ) -> bool {
        // A term none of whose variables is bound is its own instance, so only its own variables can occur.
        if self.unbound_in(bank, term, term_side) {
            return term_side == side && bank.contains_var(term, variable);
        }
        stack.clear();
        stack.push((term, term_side));
        while let Some((current, current_side)) = stack.pop() {
            if bank.ground(current) {
                continue;
            }
            let (current, current_side) = self.deref(bank, current, current_side);
            match bank.head(current) {
                Head::Var(other) => {
                    if other == variable && current_side == side {
                        return true;
                    }
                }
                Head::Sym(_) => {
                    for &child in bank.args(current) {
                        stack.push((child, current_side));
                    }
                }
            }
        }
        false
    }

    /// Most general unifier with occurs check. On failure every binding made by this call is undone.
    pub fn unify(
        &mut self,
        bank: &Bank,
        left: TermId,
        left_side: u8,
        right: TermId,
        right_side: u8,
    ) -> bool {
        let mut stack = std::mem::take(&mut self.unify_stack);
        let mut occurs = std::mem::take(&mut self.occurs_stack);
        stack.clear();
        stack.push((left, left_side, right, right_side));
        let unified = self.unify_with(bank, &mut stack, &mut occurs);
        self.unify_stack = stack;
        self.occurs_stack = occurs;
        unified
    }

    fn unify_with(
        &mut self,
        bank: &Bank,
        stack: &mut Vec<(TermId, u8, TermId, u8)>,
        occurs: &mut Vec<(TermId, u8)>,
    ) -> bool {
        let mark = self.mark();
        while let Some((a, side_a, b, side_b)) = stack.pop() {
            let (a, side_a) = self.deref(bank, a, side_a);
            let (b, side_b) = self.deref(bank, b, side_b);
            if a == b && (side_a == side_b || bank.ground(a)) {
                continue;
            }
            match (bank.head(a), bank.head(b)) {
                (Head::Var(variable), _) => {
                    if self.occurs(bank, (variable, side_a), (b, side_b), occurs) {
                        self.undo(mark);
                        return false;
                    }
                    self.bind(side_a, variable, b, side_b);
                }
                (_, Head::Var(variable)) => {
                    if self.occurs(bank, (variable, side_b), (a, side_a), occurs) {
                        self.undo(mark);
                        return false;
                    }
                    self.bind(side_b, variable, a, side_a);
                }
                (Head::Sym(f), Head::Sym(g)) => {
                    if f != g {
                        self.undo(mark);
                        return false;
                    }
                    let left_args = bank.args(a);
                    let right_args = bank.args(b);
                    for index in (0..left_args.len()).rev() {
                        stack.push((left_args[index], side_a, right_args[index], side_b));
                    }
                }
            }
        }
        true
    }

    /// One-sided matching: binds variables of `pattern` (side 0) so that it equals `target` (side 1, never bound).
    /// On failure every binding made by this call is undone.
    pub fn matches(&mut self, bank: &Bank, pattern: TermId, target: TermId) -> bool {
        let mut stack = std::mem::take(&mut self.match_stack);
        stack.clear();
        stack.push((pattern, target));
        let matched = self.matches_with(bank, &mut stack);
        self.match_stack = stack;
        matched
    }

    fn matches_with(&mut self, bank: &Bank, stack: &mut Vec<(TermId, TermId)>) -> bool {
        let mark = self.mark();
        while let Some((p, t)) = stack.pop() {
            if p == t && bank.ground(p) {
                continue;
            }
            match bank.head(p) {
                Head::Var(variable) => match self.get(0, variable) {
                    Some((bound, side)) => {
                        if side != 1 || bound != t {
                            self.undo(mark);
                            return false;
                        }
                    }
                    None => self.bind(0, variable, t, 1),
                },
                Head::Sym(f) => {
                    if bank.head(t) != Head::Sym(f) {
                        self.undo(mark);
                        return false;
                    }
                    let pattern_args = bank.args(p);
                    let target_args = bank.args(t);
                    for index in (0..pattern_args.len()).rev() {
                        stack.push((pattern_args[index], target_args[index]));
                    }
                }
            }
        }
        true
    }

    /// The instance of `term` (read on `side`), with unbound variables renamed by `renamer`.
    pub fn apply(&self, bank: &mut Bank, term: TermId, side: u8, renamer: &mut Renamer) -> TermId {
        /// Arities up to this build their children on the stack.
        const SMALL: usize = 8;
        /// Subterms of at least this many nodes are remembered by the renamer: a subterm shared many times in a term
        /// is then built once, as a walk of the whole tree would build it, with the same result and the same terms
        /// interned in the same order (its later occurrences would only find terms already there).
        const SHARED: u32 = 64;
        if bank.ground(term) {
            return term;
        }
        match bank.head(term) {
            Head::Var(variable) => match self.get(side, variable) {
                Some((next, next_side)) => self.apply(bank, next, next_side, renamer),
                None => {
                    let number = renamer.assign(side, variable);
                    bank.var(number)
                }
            },
            Head::Sym(symbol) => {
                let large = bank.weight(term) >= SHARED;
                if large && let Some(instance) = renamer.recall(self.epoch, term, side) {
                    return instance;
                }
                let arity = bank.args(term).len();
                // A term whose children all stay the same is its own instance: interning it again would find it.
                let instance = if arity <= SMALL {
                    let mut children = [0; SMALL];
                    children[..arity].copy_from_slice(bank.args(term));
                    let mut same = true;
                    for child in &mut children[..arity] {
                        let applied = self.apply(bank, *child, side, renamer);
                        same &= applied == *child;
                        *child = applied;
                    }
                    if same {
                        term
                    } else {
                        bank.app(symbol, &children[..arity])
                    }
                } else {
                    let children: Vec<TermId> = bank.args(term).to_vec();
                    let mut applied = Vec::with_capacity(children.len());
                    for &child in &children {
                        applied.push(self.apply(bank, child, side, renamer));
                    }
                    if applied == children {
                        term
                    } else {
                        bank.app(symbol, &applied)
                    }
                };
                if large {
                    renamer.remember(term, side, instance);
                }
                instance
            }
        }
    }

    /// Whether every variable of `term` on side 0 is bound (used by demodulation's variable condition).
    pub fn side0_bound(&self, bank: &Bank, term: TermId) -> bool {
        if bank.ground(term) {
            return true;
        }
        match bank.head(term) {
            Head::Var(variable) => self.get(0, variable).is_some(),
            Head::Sym(_) => bank
                .args(term)
                .iter()
                .all(|&child| self.side0_bound(bank, child)),
        }
    }
}
