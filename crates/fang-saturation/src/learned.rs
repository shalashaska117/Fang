// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Bounded integer clause ranking. Training labels are proof ancestry, not semantic truth.
//! A rank changes only the weight queue; age picks and certificate checking keep their contracts.

use crate::clause::{Atom, ClauseRec, Id, Rule};
use crate::search::Search;
use std::fmt;
use std::str::FromStr;

pub const FEATURES: usize = 8;
pub const FEATURE_LIMIT: u8 = 31;
pub const WEIGHT_LIMIT: i32 = 4096;
pub const SCORE_LIMIT: i32 = FEATURES as i32 * FEATURE_LIMIT as i32 * WEIGHT_LIMIT;
pub const FEATURE_NAMES: [&str; FEATURES] = [
    "log2_weight_plus_one",
    "depth",
    "literals",
    "negative_literals",
    "equalities",
    "variables",
    "goal_ancestor",
    "input_clause",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Features([u8; FEATURES]);

impl Features {
    pub fn from_values(values: [u8; FEATURES]) -> Result<Self, &'static str> {
        if values.iter().any(|value| *value > FEATURE_LIMIT) || values[6] > 1 || values[7] > 1 {
            return Err("clause feature outside its recorded range");
        }
        Ok(Self(values))
    }

    pub fn values(self) -> [u8; FEATURES] {
        self.0
    }

    pub(crate) fn of_clause(record: &ClauseRec, lits: &[crate::clause::Lit]) -> Self {
        let count = |value: usize| value.min(FEATURE_LIMIT as usize) as u8;
        Self([
            ((u64::from(record.weight) + 1).ilog2()).min(u32::from(FEATURE_LIMIT)) as u8,
            record.depth.min(u32::from(FEATURE_LIMIT)) as u8,
            count(lits.len()),
            count(lits.iter().filter(|literal| !literal.positive).count()),
            count(
                lits.iter()
                    .filter(|literal| matches!(literal.atom, Atom::Eq(..)))
                    .count(),
            ),
            record.vars.min(u32::from(FEATURE_LIMIT)) as u8,
            u8::from(record.goal),
            u8::from(matches!(record.rule, Rule::Input { .. })),
        ])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Model([i32; FEATURES]);

impl Model {
    pub fn new(weights: [i32; FEATURES]) -> Result<Self, &'static str> {
        if weights
            .iter()
            .any(|weight| !(-WEIGHT_LIMIT..=WEIGHT_LIMIT).contains(weight))
        {
            return Err("learned coefficient outside -4096..4096");
        }
        Ok(Self(weights))
    }

    pub fn weights(self) -> [i32; FEATURES] {
        self.0
    }

    /// Larger utility means earlier selection on weight turns. The exact sum fits i32.
    pub fn utility(self, features: Features) -> i32 {
        self.0
            .iter()
            .zip(features.0)
            .map(|(weight, feature)| weight * i32::from(feature))
            .sum()
    }

    /// The existing min-heap uses this nonnegative rank and the clause ID to break ties.
    pub fn priority(self, features: Features) -> u32 {
        (SCORE_LIMIT - self.utility(features)) as u32
    }
}

impl FromStr for Model {
    type Err = String;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        if value.len() > 64 {
            return Err("learned model exceeds 64 bytes".into());
        }
        let mut weights = [0; FEATURES];
        let mut fields = value.split(':');
        for weight in &mut weights {
            *weight = fields
                .next()
                .ok_or("learned needs eight integer coefficients")?
                .parse()
                .map_err(|_| "learned needs eight integer coefficients")?;
        }
        if fields.next().is_some() {
            return Err("learned needs eight integer coefficients".into());
        }
        Self::new(weights).map_err(str::to_owned)
    }
}

impl fmt::Display for Model {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, weight) in self.0.iter().enumerate() {
            if index > 0 {
                f.write_str(":")?;
            }
            write!(f, "{weight}")?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Example {
    pub clause: Id,
    pub selection: u32,
    pub in_proof: bool,
    pub features: Features,
}

#[derive(Default)]
pub(crate) struct Trace {
    rows: Vec<(Id, Features)>,
    overflow: bool,
}

impl Trace {
    pub(crate) fn record(&mut self, id: Id, features: Features) {
        if self.rows.len() == 100_000 {
            self.overflow = true;
        } else {
            self.rows.push((id, features));
        }
    }
}

impl Search<'_> {
    /// Selected clauses of a completed version-8 refutation, in selection order.
    /// Features are captured before forward simplification. The original selected ID
    /// remains an ancestor when its simplification contributes to the final proof.
    /// A caller must independently check the certificate before using these labels.
    /// At most 100,000 stored clauses are inspected; oversize data is refused, not truncated.
    pub fn learned_examples(&self, empty: Id) -> Result<Vec<Example>, &'static str> {
        let trace = self
            .learning_trace
            .as_ref()
            .ok_or("learning trace was not enabled")?;
        if trace.overflow {
            return Err("learning selection limit");
        }
        if self.clauses.len() > 100_000 {
            return Err("learning clause limit");
        }
        if !self
            .clauses
            .get(empty as usize)
            .is_some_and(|record| record.lits.is_empty())
        {
            return Err("learning root is not an empty clause");
        }
        let mut used = vec![false; self.clauses.len()];
        let mut stack = vec![empty];
        while let Some(id) = stack.pop() {
            if used[id as usize] {
                continue;
            }
            used[id as usize] = true;
            let record = &self.clauses[id as usize];
            if matches!(record.rule, Rule::Component { .. }) {
                return Err("learning from split proofs is unsupported");
            }
            for parent in record.rule.parents() {
                if parent >= id {
                    return Err("learning proof is not a backward DAG");
                }
                stack.push(parent);
            }
        }
        Ok(trace
            .rows
            .iter()
            .enumerate()
            .map(|(index, &(id, features))| Example {
                clause: id,
                selection: index as u32 + 1,
                in_proof: used[id as usize],
                features,
            })
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::options::Options;
    use crate::search::{Limits, Stop};
    use fang_equality_inference_core::{Atom as InputAtom, Literal};

    #[test]
    fn rejects_malformed_and_out_of_range_models() {
        for text in [
            "",
            "1:2",
            "1:2:3:4:5:6:7:8:9",
            "1:2:3:4:5:6:7:x",
            "4097:0:0:0:0:0:0:0",
            "-4097:0:0:0:0:0:0:0",
            "2147483648:0:0:0:0:0:0:0",
        ] {
            assert!(text.parse::<Model>().is_err(), "{text}");
        }
        assert!("0".repeat(65).parse::<Model>().is_err());
        let model: Model = "-4096:4096:0:1:-1:17:0:0".parse().unwrap();
        assert_eq!(model.to_string(), "-4096:4096:0:1:-1:17:0:0");
        assert_eq!(model.to_string().parse::<Model>().unwrap(), model);
    }

    #[test]
    fn scores_have_exact_bounded_signed_arithmetic() {
        let features = Features::from_values([31, 31, 31, 31, 31, 31, 1, 1]).unwrap();
        let positive = Model::new([WEIGHT_LIMIT; FEATURES]).unwrap();
        let negative = Model::new([-WEIGHT_LIMIT; FEATURES]).unwrap();
        assert_eq!(positive.utility(features), 188 * 4096);
        assert_eq!(negative.utility(features), -188 * 4096);
        assert!(positive.priority(features) < negative.priority(features));
        assert!(negative.priority(features) <= 2 * SCORE_LIMIT as u32);
        assert!(Features::from_values([255; FEATURES]).is_err());
        assert!(Features::from_values([0, 0, 0, 0, 0, 0, 2, 0]).is_err());
    }

    #[test]
    fn model_is_optional_and_cannot_disable_age_picks() {
        assert!(Options::preset("step5").unwrap().learned.is_none());
        for ratio in ["1:4294967295", "4294967295:1", "0:0"] {
            assert!(Options::from_settings(&[("age_weight".into(), ratio.into())]).is_err());
        }
        assert!(
            Options::from_settings(&[
                ("learned".into(), "0:0:0:0:0:0:0:0".into()),
                ("age_weight".into(), "0:1".into())
            ])
            .is_err()
        );
        let options = Options::from_settings(&[
            ("learned".into(), "0:0:0:0:0:0:0:0".into()),
            ("learned".into(), "off".into()),
        ])
        .unwrap();
        assert!(options.learned.is_none());
    }

    fn pred(sign: bool, symbol: u32) -> Literal {
        Literal {
            positive: sign,
            atom: InputAtom::Predicate(symbol, vec![]),
        }
    }

    #[test]
    fn selected_features_survive_forward_demodulation_and_keep_proof_ancestry() {
        use fang::syntax::Term;
        let a = Term::Fun(0, vec![]);
        let fa = Term::Fun(1, vec![a.clone()]);
        let clauses = vec![
            vec![Literal {
                positive: true,
                atom: InputAtom::Equal(fa.clone(), a.clone()),
            }],
            vec![Literal {
                positive: true,
                atom: InputAtom::Predicate(0, vec![fa]),
            }],
            vec![Literal {
                positive: false,
                atom: InputAtom::Predicate(0, vec![a]),
            }],
        ];
        let mut options = Options::preset("step4").unwrap();
        options.age_ratio = 1;
        options.weight_ratio = 0;
        let mut plain = Search::new(&clauses, &[0, 1], &[1], &options, Limits::default()).unwrap();
        let Stop::Proof(plain_empty) = plain.run() else {
            panic!("plain proof");
        };
        let plain_certificate = plain.certificate(plain_empty, 1 << 20).unwrap().text;
        let mut search = Search::new(&clauses, &[0, 1], &[1], &options, Limits::default()).unwrap();
        let before = Features::of_clause(&search.clauses[1], &search.store[search.clauses[1].lits]);
        search.enable_learning_trace().unwrap();
        let Stop::Proof(empty) = search.run() else {
            panic!("traced proof");
        };
        assert!(search.stats.forward_rewrites > 0);
        assert_eq!(
            search.clauses[1].activation, 0,
            "selected clause is replaced before activation"
        );
        assert!(search.clauses.iter().any(|record| record.activation > 0
            && record.rule.parents().contains(&1)
            && Features::of_clause(record, &search.store[record.lits]) != before));
        let certificate = search.certificate(empty, 1 << 20).unwrap().text;
        assert_eq!(certificate, plain_certificate);
        let rows = search.learned_examples(empty).unwrap();
        let row = rows.iter().find(|row| row.clause == 1).unwrap();
        assert!(row.in_proof);
        assert_eq!(row.features, before);
    }

    #[test]
    fn trace_overflow_and_unsupported_transformations_are_explicit_refusals() {
        let mut trace = Trace::default();
        let zero = Features::from_values([0; FEATURES]).unwrap();
        for id in 0..=100_000 {
            trace.record(id, zero);
        }
        assert_eq!(trace.rows.len(), 100_000);
        assert!(trace.overflow);
        let mut options = Options::preset("step1").unwrap();
        options.avatar = true;
        let mut search = Search::new(&[], &[], &[], &options, Limits::default()).unwrap();
        assert!(search.enable_learning_trace().is_err());
        options.avatar = false;
        options.goal_transform = true;
        let mut search = Search::new(&[], &[], &[], &options, Limits::default()).unwrap();
        assert!(search.enable_learning_trace().is_err());
    }

    #[test]
    fn learned_weight_turn_prefers_the_model_but_age_turn_still_takes_the_oldest() {
        let clauses = vec![
            vec![pred(true, 0)],
            vec![pred(true, 1)],
            vec![pred(true, 2)],
        ];
        let mut options = Options::preset("step1").unwrap();
        options.age_ratio = 1;
        options.weight_ratio = 1;
        options.given_limit = Some(2);
        options.trace_given = 3;
        let run = |options: &Options| {
            let mut search = Search::with_inputs(
                &clauses,
                &[],
                &[0, 0, 0],
                options,
                Limits::default(),
                None,
                Some(&[false, false, true]),
            )
            .unwrap();
            assert_eq!(search.run(), Stop::GivenLimit);
            search.given_trace
        };
        assert_eq!(run(&options), vec![0, 1]);
        options.learned = Some(Model::new([0, 0, 0, 0, 0, 0, 100, 0]).unwrap());
        assert_eq!(run(&options), vec![0, 2]);
        assert_eq!(run(&options), vec![0, 2]);
    }

    #[test]
    fn proof_labels_follow_parents_and_model_changes_only_search_order() {
        let clauses = vec![
            vec![pred(true, 0)],
            vec![pred(false, 0), pred(true, 1)],
            vec![pred(false, 1)],
            vec![pred(true, 2)],
        ];
        for model in [
            None,
            Some(Model::new([1, -1, 1, -1, 1, -1, 1, -1]).unwrap()),
        ] {
            let mut options = Options::preset("step1").unwrap();
            options.learned = model;
            let mut search =
                Search::new(&clauses, &[], &[0, 0, 0], &options, Limits::default()).unwrap();
            search.enable_learning_trace().unwrap();
            assert!(search.learned_examples(u32::MAX).is_err());
            let Stop::Proof(empty) = search.run() else {
                panic!("expected proof");
            };
            let proof = search.certificate(empty, 1 << 20).unwrap();
            assert!(proof.text.starts_with(crate::proof::HEADER));
            let rows = search.learned_examples(empty).unwrap();
            assert!(rows.iter().any(|row| row.in_proof));
            assert!(
                rows.windows(2)
                    .all(|pair| pair[0].selection + 1 == pair[1].selection)
            );
            assert!(
                rows.iter()
                    .filter(|row| row.clause == 3)
                    .all(|row| !row.in_proof)
            );
            for row in rows {
                assert!(row.features.values().iter().all(|value| *value <= 31));
            }
        }
    }
}
