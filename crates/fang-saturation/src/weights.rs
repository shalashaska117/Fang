// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Positive symbol weights for optional KBO strategies. Variables weigh one.
//! Overflow or a comparison-work limit leaves terms incomparable.

use crate::term::{Bank, Head, TermId};
use std::collections::HashMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    Uniform,
    ConstantHeavy,
    InverseFrequency,
    Arity,
    InverseArity,
    AritySquared,
    InverseAritySquared,
    Precedence,
    InversePrecedence,
}

pub struct Weights {
    symbols: Vec<u64>,
}

impl Weights {
    pub fn for_functions(
        arities: &[usize],
        counts: &[u64],
        scheme: Scheme,
        ranks: &[u32],
        functions: usize,
    ) -> Option<Self> {
        let mut weights = Self::new(
            &arities[..functions],
            &counts[..functions],
            scheme,
            &ranks[..functions],
        )?;
        weights.symbols.resize(arities.len(), 1);
        Some(weights)
    }
    /// Every constant weighs at least the variable weight, and every symbol
    /// has positive weight. Uniform keeps the existing cached bank weights.
    pub fn new(arities: &[usize], counts: &[u64], scheme: Scheme, ranks: &[u32]) -> Option<Self> {
        if scheme == Scheme::Uniform {
            return None;
        }
        let maximum = counts
            .iter()
            .copied()
            .max()
            .unwrap_or(0)
            .saturating_add(1)
            .ilog2();
        let max_arity = arities.iter().copied().max().unwrap_or(0) as u64;
        let max_rank = ranks.iter().copied().max().unwrap_or(0);
        let symbols = arities
            .iter()
            .enumerate()
            .map(|(symbol, &arity)| match scheme {
                Scheme::Uniform => 1,
                Scheme::ConstantHeavy => {
                    if arity == 0 {
                        2
                    } else {
                        1
                    }
                }
                Scheme::InverseFrequency => {
                    u64::from(maximum - counts[symbol].saturating_add(1).ilog2()) + 1
                }
                Scheme::Arity => (arity as u64).saturating_add(1),
                Scheme::InverseArity => max_arity.saturating_sub(arity as u64).saturating_add(1),
                Scheme::AritySquared => (arity as u64)
                    .saturating_mul(arity as u64)
                    .saturating_add(1),
                Scheme::InverseAritySquared => max_arity
                    .saturating_mul(max_arity)
                    .saturating_sub((arity as u64).saturating_mul(arity as u64))
                    .saturating_add(1),
                Scheme::Precedence => u64::from(ranks[symbol]) + 1,
                Scheme::InversePrecedence => u64::from(max_rank - ranks[symbol]) + 1,
            })
            .collect();
        Some(Self { symbols })
    }

    pub fn pair(&self, bank: &Bank, left: TermId, right: TermId) -> Option<(u64, u64)> {
        self.pair_bounded(bank, left, right, 16_384)
    }

    fn pair_bounded(
        &self,
        bank: &Bank,
        left: TermId,
        right: TermId,
        limit: usize,
    ) -> Option<(u64, u64)> {
        let mut remaining = limit;
        let mut memo = HashMap::new();
        let left = self.weight(bank, left, &mut remaining, &mut memo)?;
        let right = self.weight(bank, right, &mut remaining, &mut memo)?;
        Some((left, right))
    }

    fn weight(
        &self,
        bank: &Bank,
        term: TermId,
        remaining: &mut usize,
        memo: &mut HashMap<TermId, u64>,
    ) -> Option<u64> {
        if let Some(&weight) = memo.get(&term) {
            return Some(weight);
        }
        *remaining = remaining.checked_sub(1)?;
        let mut weight = match bank.head(term) {
            Head::Var(_) => 1,
            Head::Sym(symbol) => self.symbols[symbol as usize],
        };
        for &argument in bank.args(term) {
            weight = weight.checked_add(self.weight(bank, argument, remaining, memo)?)?;
        }
        memo.insert(term, weight);
        Some(weight)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clause::{Atom, Lit};
    use crate::kbo::{Cmp, Order, Precedence};
    use crate::options::Options;

    #[test]
    fn constant_weight_can_change_the_orientation() {
        let mut bank = Bank::new();
        let a = bank.app(0, &[]);
        let ga = bank.app(1, &[a]);
        let gga = bank.app(1, &[ga]);
        let left = bank.app(1, &[gga]);
        let right = bank.app(2, &[a, a]);
        let arities = [0, 1, 2];
        let counts = [1, 1, 1];
        let order = Order::new(&arities, &counts, 3, Precedence::Arity);
        assert_eq!(order.compare(&bank, left, right), Cmp::Greater);
        let weights = Weights::new(
            &arities,
            &counts,
            Scheme::ConstantHeavy,
            order.symbol_ranks(),
        );
        let order = order.with_weights(weights);
        assert_eq!(order.compare(&bank, left, right), Cmp::Less);
    }

    #[test]
    fn inverse_frequency_weights_are_positive_and_can_change_orientation() {
        let mut bank = Bank::new();
        let a = bank.app(0, &[]);
        let left = bank.app(1, &[a]);
        let right = bank.app(2, &[a]);
        let arities = [0, 1, 1];
        let counts = [100, 10, 1];
        let weights =
            Weights::new(&arities, &counts, Scheme::InverseFrequency, &[0, 1, 2]).unwrap();
        assert!(weights.symbols.iter().all(|&weight| weight >= 1));
        let order = Order::new(&arities, &counts, 3, Precedence::Arity);
        assert_eq!(order.compare(&bank, left, right), Cmp::Greater);
        assert_eq!(
            order
                .with_weights(Some(weights))
                .compare(&bank, left, right),
            Cmp::Less
        );
        let edge = Weights::new(
            &arities,
            &[0, 1, u64::MAX],
            Scheme::InverseFrequency,
            &[0, 1, 2],
        )
        .unwrap();
        assert!(
            edge.symbols
                .iter()
                .all(|&weight| (1..=64).contains(&weight))
        );
    }

    #[test]
    fn memoized_weights_preserve_repeated_occurrences_and_refuse_overflow() {
        let mut bank = Bank::new();
        let x = bank.var(0);
        let twice = bank.app(0, &[x, x]);
        let four = bank.app(0, &[twice, twice]);
        let weights = Weights::new(&[2], &[1], Scheme::ConstantHeavy, &[0]).unwrap();
        assert_eq!(weights.pair(&bank, twice, four), Some((3, 7)));
        assert_eq!(weights.pair_bounded(&bank, twice, four, 2), None);
        let mut huge = x;
        for _ in 0..65 {
            huge = bank.app(0, &[huge, huge]);
        }
        assert_eq!(weights.pair(&bank, huge, x), None);
        let order = Order::new(&[2], &[1], 1, Precedence::Arity).with_weights(Some(weights));
        assert_eq!(order.compare(&bank, huge, twice), Cmp::Incomparable);
    }

    #[test]
    fn variable_balance_still_restricts_weighted_comparisons() {
        let mut bank = Bank::new();
        let x = bank.var(0);
        let y = bank.var(1);
        let fx = bank.app(0, &[x]);
        let fy = bank.app(0, &[y]);
        for scheme in [Scheme::ConstantHeavy, Scheme::InverseFrequency] {
            let order = Order::new(&[1], &[10], 1, Precedence::Arity).with_weights(Weights::new(
                &[1],
                &[10],
                scheme,
                &[0],
            ));
            assert_eq!(order.compare(&bank, fx, fy), Cmp::Incomparable);
            assert_eq!(order.compare(&bank, fx, x), Cmp::Greater);
            assert_eq!(order.compare(&bank, fx, y), Cmp::Incomparable);
        }
    }

    #[test]
    fn finite_ground_census_checks_totality_transitivity_and_context_closure() {
        let mut bank = Bank::new();
        let a = bank.app(0, &[]);
        let b = bank.app(1, &[]);
        let mut terms = vec![a, b];
        for leaf in [a, b] {
            terms.push(bank.app(2, &[leaf]));
            for other in [a, b] {
                terms.push(bank.app(3, &[leaf, other]));
            }
        }
        for term in terms.clone() {
            terms.push(bank.app(2, &[term]));
        }
        terms.sort_unstable();
        terms.dedup();
        for scheme in [
            Scheme::Uniform,
            Scheme::ConstantHeavy,
            Scheme::InverseFrequency,
            Scheme::Arity,
            Scheme::InverseArity,
            Scheme::AritySquared,
            Scheme::InverseAritySquared,
            Scheme::Precedence,
            Scheme::InversePrecedence,
        ] {
            let arities = [0, 0, 1, 2];
            let counts = [100, 1, 30, 8];
            let order = Order::new(&arities, &counts, 4, Precedence::Arity);
            let weights = Weights::new(&arities, &counts, scheme, order.symbol_ranks());
            let order = order.with_weights(weights);
            let matrix: Vec<Vec<_>> = terms
                .iter()
                .map(|&left| {
                    terms
                        .iter()
                        .map(|&right| order.compare(&bank, left, right))
                        .collect()
                })
                .collect();
            for (i, &left) in terms.iter().enumerate() {
                assert_eq!(matrix[i][i], Cmp::Equal);
                for (j, &right) in terms.iter().enumerate() {
                    assert_ne!(matrix[i][j], Cmp::Incomparable);
                    assert_eq!(matrix[i][j], matrix[j][i].reverse());
                    if matrix[i][j] != Cmp::Greater {
                        continue;
                    }
                    let fl = bank.app(2, &[left]);
                    let fr = bank.app(2, &[right]);
                    assert_eq!(order.compare(&bank, fl, fr), Cmp::Greater);
                    for k in 0..terms.len() {
                        if matrix[j][k] == Cmp::Greater {
                            assert_eq!(matrix[i][k], Cmp::Greater);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn schemes_are_explicit_and_the_default_is_uniform() {
        assert_eq!(
            Options::preset("step5").unwrap().kbo_weights,
            Scheme::Uniform
        );
        for (name, scheme) in [
            ("uniform", Scheme::Uniform),
            ("constant-heavy", Scheme::ConstantHeavy),
            ("invfreq", Scheme::InverseFrequency),
        ] {
            let options = Options::from_settings(&[("kbo_weights".into(), name.into())]).unwrap();
            assert_eq!(options.kbo_weights, scheme);
        }
        assert!(Options::from_settings(&[("kbo_weights".into(), "negative".into())]).is_err());
    }

    /// A small deterministic generator for the census (xorshift64).
    struct Draw(u64);

    impl Draw {
        fn next(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    /// Functions a, b (constants), g (unary), h (binary); variables 0 to 2.
    const ARITIES: [usize; 6] = [0, 0, 1, 2, 1, 2];

    fn random_term(bank: &mut Bank, draw: &mut Draw, depth: u32, ground: bool) -> TermId {
        let pick = draw.next(if depth == 0 { 5 } else { 9 });
        match pick {
            0..=2 if !ground => bank.var(pick as u32),
            0..=4 => bank.app((pick % 2) as u32, &[]),
            5 | 6 => {
                let argument = random_term(bank, draw, depth - 1, ground);
                bank.app(2, &[argument])
            }
            _ => {
                let left = random_term(bank, draw, depth - 1, ground);
                let right = random_term(bank, draw, depth - 1, ground);
                bank.app(3, &[left, right])
            }
        }
    }

    fn substitute(bank: &mut Bank, term: TermId, sigma: &[TermId]) -> TermId {
        match bank.head(term) {
            crate::term::Head::Var(variable) => sigma[variable as usize],
            crate::term::Head::Sym(symbol) => {
                let arguments: Vec<TermId> = bank.args(term).to_vec();
                let applied: Vec<TermId> = arguments
                    .into_iter()
                    .map(|argument| substitute(bank, argument, sigma))
                    .collect();
                bank.app(symbol, &applied)
            }
        }
    }

    fn random_literal(bank: &mut Bank, draw: &mut Draw, sigma: Option<&[TermId]>) -> (Lit, Lit) {
        let positive = draw.next(2) == 0;
        let side = |bank: &mut Bank, draw: &mut Draw| {
            let term = random_term(bank, draw, 3, false);
            let applied = sigma.map_or(term, |sigma| substitute(bank, term, sigma));
            (term, applied)
        };
        let (atom, applied) = if draw.next(2) == 0 {
            let (l, ls) = side(bank, draw);
            let (r, rs) = side(bank, draw);
            (Atom::Eq(l, r), Atom::Eq(ls, rs))
        } else {
            let (u, us) = side(bank, draw);
            (
                Atom::Pred(bank.app(4, &[u])),
                Atom::Pred(bank.app(4, &[us])),
            )
        };
        (
            Lit { positive, atom },
            Lit {
                positive,
                atom: applied,
            },
        )
    }

    /// The census the saturation claim relies on (DESIGN.md Part 1): for KBO under every weight scheme and LPO, both
    /// all precedences, on random terms with variables and random substitutions, Greater and Less survive substitution,
    /// Equal means identical terms, comparison is antisymmetric, ground terms are always comparable, and a greater
    /// literal stays greater after substitution. A wrong Greater would suppress a required inference and, under
    /// --casc, turn into a wrong satisfiability claim.
    #[test]
    fn random_census_checks_stability_under_substitution_and_ground_totality() {
        let counts = [40, 3, 12, 7, 5, 2];
        let mut orders = Vec::new();
        for precedence in [
            Precedence::Arity,
            Precedence::InverseFrequency,
            Precedence::Frequency,
            Precedence::ReverseArity,
            Precedence::UnaryFirst,
            Precedence::UnaryFrequency,
            Precedence::ConstantMax,
            Precedence::ConstantMin,
            Precedence::ConstantFrequency,
        ] {
            for scheme in [
                Scheme::Uniform,
                Scheme::ConstantHeavy,
                Scheme::InverseFrequency,
                Scheme::Arity,
                Scheme::InverseArity,
                Scheme::AritySquared,
                Scheme::InverseAritySquared,
                Scheme::Precedence,
                Scheme::InversePrecedence,
            ] {
                let order = Order::new(&ARITIES, &counts, 4, precedence);
                let weights = Weights::new(&ARITIES, &counts, scheme, order.symbol_ranks());
                orders.push(order.with_weights(weights));
                let order = Order::new(&ARITIES, &counts, 4, precedence);
                let weights =
                    Weights::for_functions(&ARITIES, &counts, scheme, order.symbol_ranks(), 4);
                orders.push(order.with_weights(weights));
            }
            orders.push(
                Order::new(&ARITIES, &counts, 4, precedence).with_kind(crate::kbo::OrderKind::Lpo),
            );
        }
        let mut bank = Bank::new();
        let mut draw = Draw(0x9e37_79b9_7f4a_7c15);
        let mut greater = 0;
        for order in &orders {
            for _ in 0..3000 {
                let s = random_term(&mut bank, &mut draw, 3, false);
                let t = random_term(&mut bank, &mut draw, 3, false);
                let sigma: Vec<TermId> = (0..3)
                    .map(|_| {
                        let ground = draw.next(2) == 0;
                        random_term(&mut bank, &mut draw, 2, ground)
                    })
                    .collect();
                let (s_sigma, t_sigma) = (
                    substitute(&mut bank, s, &sigma),
                    substitute(&mut bank, t, &sigma),
                );
                let before = order.compare(&bank, s, t);
                let after = order.compare(&bank, s_sigma, t_sigma);
                assert_eq!(order.compare(&bank, t, s), before.reverse());
                match before {
                    Cmp::Greater | Cmp::Less => {
                        greater += 1;
                        assert_eq!(after, before, "{s:?} {t:?} under {sigma:?}");
                    }
                    Cmp::Equal => assert_eq!(s, t),
                    Cmp::Incomparable => {}
                }
                if after == Cmp::Equal {
                    assert_eq!(s_sigma, t_sigma);
                }
                // Ground instances are always comparable.
                let ground: Vec<TermId> = (0..3)
                    .map(|_| random_term(&mut bank, &mut draw, 2, true))
                    .collect();
                let (s_ground, t_ground) = (
                    substitute(&mut bank, s, &ground),
                    substitute(&mut bank, t, &ground),
                );
                assert_ne!(order.compare(&bank, s_ground, t_ground), Cmp::Incomparable);
                // Literals: a greater literal stays greater after the same substitution.
                let (first, first_sigma) = random_literal(&mut bank, &mut draw, Some(&sigma));
                let (second, second_sigma) = random_literal(&mut bank, &mut draw, Some(&sigma));
                let literal = order.compare_literals(&bank, first, second);
                assert_eq!(
                    order.compare_literals(&bank, second, first),
                    literal.reverse()
                );
                if matches!(literal, Cmp::Greater | Cmp::Less) {
                    assert_eq!(
                        order.compare_literals(&bank, first_sigma, second_sigma),
                        literal
                    );
                }
            }
        }
        // The census exercises the strict cases, not only incomparable pairs.
        assert!(greater > 1000, "{greater} strict comparisons");
    }
}
