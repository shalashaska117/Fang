// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Variable multiplicity differences without expanding shared subterms.

use crate::term::{Bank, Head, TermId};
use std::collections::BTreeMap;

pub(crate) fn balance(bank: &Bank, left: TermId, right: TermId) -> Option<(bool, bool)> {
    if is_small(bank, left, right) {
        return Some(small_balance(bank, left, right));
    }
    let mut work = 16_384;
    let result = bounded(bank, left, right, &mut work);
    // The bounded traversal is work of the ordering comparison (`crate::work`).
    crate::work::count_order_steps((16_384 - work) as u64);
    result
}

/// Whether `balance` takes its small path, which counts no work and cannot fail.
pub(crate) fn is_small(bank: &Bank, left: TermId, right: TermId) -> bool {
    bank.weight(left).saturating_add(bank.weight(right)) <= 128
}

/// On the small path, the first (with `left_side`) or the second component of `balance`: whether every variable
/// occurs in `left` at least as often as in `right`, or the converse. Arguments that two terms with the same head
/// have in common at the same place add as much to both sides, so they are skipped.
pub(crate) fn small_covers(bank: &Bank, left: TermId, right: TermId, left_side: bool) -> bool {
    let bound = bank.var_bound(left).max(bank.var_bound(right));
    if bound > COUNTED {
        let (left_covers, right_covers) = small_balance(bank, left, right);
        return if left_side { left_covers } else { right_covers };
    }
    let mut counts = [0i16; COUNTED as usize];
    count_difference(bank, left, right, &mut counts);
    let counts = &counts[..bound as usize];
    if left_side {
        counts.iter().all(|&count| count >= 0)
    } else {
        counts.iter().all(|&count| count <= 0)
    }
}

/// Adds the variable occurrences of `left` and subtracts those of `right`, descending in step through equal heads.
fn count_difference(
    bank: &Bank,
    left: TermId,
    right: TermId,
    counts: &mut [i16; COUNTED as usize],
) {
    if left == right {
        return;
    }
    if let (Head::Sym(f), Head::Sym(g)) = (bank.head(left), bank.head(right)) {
        let (xs, ys) = (bank.args(left), bank.args(right));
        if f == g && xs.len() == ys.len() {
            for index in 0..xs.len() {
                count_difference(bank, xs[index], ys[index], counts);
            }
            return;
        }
    }
    count_small(bank, left, 1, counts);
    count_small(bank, right, -1, counts);
}

/// Bank parents have larger identifiers than their children. Descending traversal
/// collects all incoming multiplicities before visiting a node. A common subterm
/// can cancel before its children are visited. Overflow or excess work is unknown.
fn bounded(bank: &Bank, left: TermId, right: TermId, work: &mut usize) -> Option<(bool, bool)> {
    if left == right || (bank.ground(left) && bank.ground(right)) {
        return Some((true, true));
    }
    // One canonical traversal also makes refusal symmetric at signed overflow.
    if left > right {
        return bounded(bank, right, left, work).map(|(left, right)| (right, left));
    }
    let mut pending = BTreeMap::<TermId, i128>::new();
    pending.insert(left, 1);
    pending.insert(right, -1);
    let (mut left_covers, mut right_covers) = (true, true);
    while let Some((term, difference)) = pending.pop_last() {
        *work = work.checked_sub(1)?;
        if difference == 0 || bank.ground(term) {
            continue;
        }
        match bank.head(term) {
            Head::Var(_) => {
                // Bank interns each variable once, so no other node can add to it.
                left_covers &= difference >= 0;
                right_covers &= difference <= 0;
            }
            Head::Sym(_) => {
                for &child in bank.args(term) {
                    *work = work.checked_sub(1)?;
                    if !bank.ground(child) {
                        let entry = pending.entry(child).or_default();
                        *entry = entry.checked_add(difference)?;
                    }
                }
            }
        }
    }
    Some((left_covers, right_covers))
}

/// The caller's bound: the two trees have at most this many nodes together, so at most this many variable
/// occurrences each.
const SMALL_NODES: usize = 128;

/// Appends the variable occurrences of `term` in left-to-right order, as `Bank::collect_vars` does.
fn collect_small(bank: &Bank, term: TermId, out: &mut [u32; SMALL_NODES], count: &mut usize) {
    if bank.ground(term) {
        return;
    }
    match bank.head(term) {
        Head::Var(variable) => {
            out[*count] = variable;
            *count += 1;
        }
        Head::Sym(_) => {
            for &child in bank.args(term) {
                collect_small(bank, child, out, count);
            }
        }
    }
}

/// Variables below this number are counted in an array instead of sorted.
const COUNTED: u32 = 64;

/// Adds `step` to the count of each variable occurrence of `term`; every variable is below `COUNTED`.
fn count_small(bank: &Bank, term: TermId, step: i16, counts: &mut [i16; COUNTED as usize]) {
    if bank.ground(term) {
        return;
    }
    match bank.head(term) {
        Head::Var(variable) => counts[variable as usize] += step,
        Head::Sym(_) => {
            for &child in bank.args(term) {
                count_small(bank, child, step, counts);
            }
        }
    }
}

// Small terms whose variables are all below `COUNTED` count occurrences per variable, the multiset comparison the
// sorting path below makes; the others keep that path, on stack arrays instead of vectors.
fn small_balance(bank: &Bank, left: TermId, right: TermId) -> (bool, bool) {
    let bound = bank.var_bound(left).max(bank.var_bound(right));
    if bound <= COUNTED {
        // At most `SMALL_NODES` occurrences in all, so the counts fit.
        let mut counts = [0i16; COUNTED as usize];
        count_small(bank, left, 1, &mut counts);
        count_small(bank, right, -1, &mut counts);
        let (mut left_covers, mut right_covers) = (true, true);
        for &count in &counts[..bound as usize] {
            left_covers &= count >= 0;
            right_covers &= count <= 0;
        }
        return (left_covers, right_covers);
    }
    let (mut left_vars, mut right_vars) = ([0u32; SMALL_NODES], [0u32; SMALL_NODES]);
    let (mut left_count, mut right_count) = (0, 0);
    collect_small(bank, left, &mut left_vars, &mut left_count);
    collect_small(bank, right, &mut right_vars, &mut right_count);
    let xs = &mut left_vars[..left_count];
    let ys = &mut right_vars[..right_count];
    xs.sort_unstable();
    ys.sort_unstable();
    let (mut left_covers, mut right_covers) = (true, true);
    let (mut i, mut j) = (0, 0);
    while i < xs.len() || j < ys.len() {
        let x = xs.get(i).copied().unwrap_or(u32::MAX);
        let y = ys.get(j).copied().unwrap_or(u32::MAX);
        let variable = x.min(y);
        let mut in_left = 0;
        while i < xs.len() && xs[i] == variable {
            in_left += 1;
            i += 1;
        }
        let mut in_right = 0;
        while j < ys.len() && ys[j] == variable {
            in_right += 1;
            j += 1;
        }
        left_covers &= in_left >= in_right;
        right_covers &= in_right >= in_left;
    }
    (left_covers, right_covers)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kbo::{Cmp, Order, Precedence};

    #[test]
    fn dag_counts_match_expanded_occurrences() {
        let mut bank = Bank::new();
        let mut terms = vec![bank.var(0), bank.var(1), bank.var(2), bank.app(0, &[])];
        // Repeated children, shared subgraphs, mixed variables and ground leaves.
        for _ in 0..2 {
            let available = terms.clone();
            for &a in &available {
                for &b in &available {
                    terms.push(bank.app(1, &[a, b]));
                }
            }
            terms.sort_unstable();
            terms.dedup();
        }
        assert_eq!(terms.len(), 404);
        for &left in &terms {
            for &right in &terms {
                let reference = small_balance(&bank, left, right);
                assert_eq!(bounded(&bank, left, right, &mut 16_384), Some(reference));
                assert_eq!(balance(&bank, left, right), Some(reference));
            }
        }
    }

    #[test]
    fn repeated_occurrences_keep_their_multiplicity() {
        let mut bank = Bank::new();
        let x = bank.var(0);
        let y = bank.var(1);
        let mut many = x;
        for _ in 0..100 {
            many = bank.app(0, &[many, many]);
        }
        let with_y = bank.app(0, &[many, y]);
        assert_eq!(bounded(&bank, many, x, &mut 16_384), Some((true, false)));
        assert_eq!(bounded(&bank, x, many, &mut 16_384), Some((false, true)));
        assert_eq!(bounded(&bank, many, y, &mut 16_384), Some((false, false)));
        assert_eq!(
            bounded(&bank, with_y, many, &mut 16_384),
            Some((true, false))
        );
    }

    #[test]
    fn common_subterms_cancel_before_expansion_or_overflow() {
        let mut bank = Bank::new();
        let x = bank.var(0);
        let y = bank.var(1);
        let mut common = x;
        for _ in 0..256 {
            common = bank.app(0, &[common, common]);
        }
        let left = bank.app(0, &[common, x]);
        let right = bank.app(0, &[common, y]);
        assert_eq!(bounded(&bank, left, right, &mut 20), Some((false, false)));
        assert_eq!(bounded(&bank, common, common, &mut 0), Some((true, true)));
    }

    #[test]
    fn work_and_arithmetic_limits_refuse_symmetrically() {
        let mut bank = Bank::new();
        let mut left = bank.var(0);
        let mut right = bank.var(1);
        for _ in 0..128 {
            left = bank.app(0, &[left, left]);
            right = bank.app(0, &[right, right]);
        }
        for limit in [4, 16_384] {
            assert_eq!(bounded(&bank, left, right, &mut { limit }), None);
            assert_eq!(bounded(&bank, right, left, &mut { limit }), None);
        }
        let order = Order::new(&[2], &[1], 1, Precedence::Arity);
        assert_eq!(order.compare(&bank, left, right), Cmp::Incomparable);
        assert_eq!(order.compare(&bank, right, left), Cmp::Incomparable);
        let a = bank.app(1, &[]);
        let b = bank.app(2, &[]);
        assert_eq!(bounded(&bank, a, b, &mut 0), Some((true, true)));
    }
}
