// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! A syntactic classification of the captured input that picks the search schedule. It reads the top-level
//! statements of every captured file once, with included files counted whole (an include's selection list is
//! not applied), and decides nothing about satisfiability: a wrong class only changes the order and length of
//! the search slices.

use fang_json::{Object, Value};

use super::signed::{BundleFile, Statement, statements};

/// FOF input with a conjecture and at least this many `cnf` and `fof` formulas is `fof-large`.
pub const LARGE_FORMULAS: u64 = 128;

/// What the classification reads from the input.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Features {
    /// `cnf` formulas.
    pub cnf: u64,
    /// `fof` formulas.
    pub fof: u64,
    /// Annotated formulas in any other language (`tff`, `thf`, `tcf`).
    pub other: u64,
    /// A formula with the role conjecture or negated_conjecture.
    pub conjecture: bool,
    /// Every `cnf` and `fof` formula is one equation or disequation, under quantifiers and negation only.
    pub unit_equality: bool,
    /// Every `cnf` clause has at most one positive literal.
    pub horn: bool,
    /// Some formula contains `=` or `!=`.
    pub equality: bool,
}

impl Features {
    /// The `cnf` and `fof` formulas.
    pub fn formulas(&self) -> u64 {
        self.cnf + self.fof
    }
}

/// The input classes, each with its own search schedule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// Unit equality, in CNF or FOF.
    Ueq,
    /// FOF with a conjecture and at least `LARGE_FORMULAS` formulas.
    FofLarge,
    /// Other FOF input, and CNF mixed with FOF.
    Fof,
    /// CNF input that is not unit equality.
    Cnf,
    /// Other languages, or no formula: the default schedule.
    Other,
}

impl Class {
    pub fn name(self) -> &'static str {
        match self {
            Class::Ueq => "ueq",
            Class::FofLarge => "fof-large",
            Class::Fof => "fof",
            Class::Cnf => "cnf",
            Class::Other => "other",
        }
    }
}

/// The class of input with these features.
pub fn class(features: &Features) -> Class {
    if features.other > 0 || features.formulas() == 0 {
        Class::Other
    } else if features.unit_equality {
        Class::Ueq
    } else if features.fof > 0 {
        if features.conjecture && features.formulas() >= LARGE_FORMULAS {
            Class::FofLarge
        } else {
            Class::Fof
        }
    } else {
        Class::Cnf
    }
}

/// The class schedules, by class and number of search lanes (`parallel_workers`), selected on the V4 training
/// list from single-strategy proof times (benchmarks/v4-schedule, class schedules). Slice i runs on lane i % lanes.
/// At four lanes each lane's shares sum to 50, and the lanes were chosen for pass 2 with three lanes of 52 s and a
/// last lane of 38 s that starts after the model window; at one lane the shares sum to 200 over 38 s. Slice 0, first
/// in lane 0, is `step5,index:on,prune_passive:on,equality_factoring:on` with 5 shares (the whole lane when it is
/// alone there): the slice a `--casc` saturation claim can come from. Its text must stay byte-exact.
const SCHEDULES: &[(Class, u64, &str)] = &[
    (
        Class::Ueq,
        4,
        concat!(
            "50/step5,index:on,prune_passive:on,equality_factoring:on;",
            "50/step5,index:on,prune_passive:on,horn_layer:on;",
            "50/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "50/step5,index:on,prune_passive:on,selection:lookahead",
        ),
    ),
    (
        Class::Ueq,
        1,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "4/step5,index:on,prune_passive:on,horn_layer:on;",
            "74/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "117/step5,index:on,prune_passive:on,selection:lookahead",
        ),
    ),
    (
        Class::FofLarge,
        4,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,ground_joinability:on,unit_ground_joinability:on,connectedness:on,goal_transform:on,critical_pair_score:max-side;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "2/step5,index:on,prune_passive:on,ordering:lpo;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:3;",
            "2/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,goal_constants:on,nongoal_weight:5;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
            "7/step5,index:on,prune_passive:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
            "12/step5,index:on,prune_passive:on,selection:lightest-negative;",
            "7/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0;",
            "4/step5,index:on,prune_passive:on,selection:none;",
            "7/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "8/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "13/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "8/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq;",
            "5/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "26/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "21/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "27/step5,index:on,prune_passive:on,selection:lookahead;",
            "34/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10",
        ),
    ),
    (
        Class::FofLarge,
        1,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,ground_joinability:on,unit_ground_joinability:on,connectedness:on,goal_transform:on,critical_pair_score:max-side;",
            "3/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0;",
            "1/step5,index:on,prune_passive:on,ordering:lpo;",
            "2/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:3;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "1/step5,index:on,prune_passive:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,goal_constants:on,nongoal_weight:5;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "3/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "6/step5,index:on,prune_passive:on,selection:none;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
            "9/step5,index:on,prune_passive:on,avatar:on;",
            "4/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
            "14/step5,index:on,prune_passive:on,selection:lightest-negative;",
            "10/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0;",
            "17/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "9/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "20/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "11/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq;",
            "12/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "31/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "32/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1",
        ),
    ),
    (
        Class::Fof,
        4,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "1/step5,index:on,prune_passive:on;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,avatar:on;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,avatar:on;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:3;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
            "1/step5,index:on,prune_passive:on,ordering:lpo;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "1/step5,index:on,prune_passive:on,ground_joinability:on,unit_ground_joinability:on,connectedness:on,goal_transform:on,critical_pair_score:max-side;",
            "2/step5,index:on,prune_passive:on,selection:none;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,goal_constants:on,nongoal_weight:5;",
            "2/step5,index:on,prune_passive:on,avatar:on;",
            "18/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "8/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "16/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "2/step5,index:on,prune_passive:on,selection:none;",
            "14/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,avatar:on;",
            "10/step5,index:on,prune_passive:on,selection:lightest-negative;",
            "10/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "4/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq;",
            "13/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "26/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "18/step5,index:on,prune_passive:on,selection:lookahead;",
            "32/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10",
        ),
    ),
    (
        Class::Fof,
        1,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "1/step5,index:on,prune_passive:on;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,avatar:on;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,avatar:on;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:3;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "3/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
            "1/step5,index:on,prune_passive:on,ordering:lpo;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "4/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
            "5/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "1/step5,index:on,prune_passive:on,ground_joinability:on,unit_ground_joinability:on,connectedness:on,goal_transform:on,critical_pair_score:max-side;",
            "1/step5,index:on,prune_passive:on,selection:none;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,goal_constants:on,nongoal_weight:5;",
            "6/step5,index:on,prune_passive:on,avatar:on;",
            "17/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "9/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "31/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "6/step5,index:on,prune_passive:on,selection:none;",
            "12/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,avatar:on;",
            "13/step5,index:on,prune_passive:on,selection:lightest-negative;",
            "20/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "11/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq;",
            "11/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "31/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1",
        ),
    ),
    (
        Class::Cnf,
        4,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "2/step5,index:on,prune_passive:on,selection:none;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,ground_joinability:on,unit_ground_joinability:on,connectedness:on,goal_transform:on,critical_pair_score:max-side;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,ordering:lpo;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "3/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:3;",
            "7/step5,index:on,prune_passive:on,selection:lightest-negative;",
            "14/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,avatar:on;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
            "10/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "6/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq;",
            "13/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "3/step5,index:on,prune_passive:on,selection:none;",
            "7/step5,index:on,prune_passive:on,avatar:on;",
            "9/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "17/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "5/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "11/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "34/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "16/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "21/step5,index:on,prune_passive:on,selection:lookahead",
        ),
    ),
    (
        Class::Cnf,
        1,
        concat!(
            "5/step5,index:on,prune_passive:on,equality_factoring:on;",
            "1/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,ground_joinability:on,unit_ground_joinability:on,connectedness:on,goal_transform:on,critical_pair_score:max-side;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,ordering:lpo;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2;",
            "2/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:3;",
            "2/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,goal_constants:on,nongoal_weight:5;",
            "1/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "3/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "2/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
            "9/step5,index:on,prune_passive:on,avatar:on;",
            "4/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
            "14/step5,index:on,prune_passive:on,selection:lightest-negative;",
            "10/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0;",
            "6/step5,index:on,prune_passive:on,selection:none;",
            "17/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1;",
            "10/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:10;",
            "20/step5,index:on,prune_passive:on,horn_layer:on,precedence:invfreq;",
            "11/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq;",
            "12/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1;",
            "31/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on;",
            "32/step5,index:on,prune_passive:on,horn_layer:on,age_weight:1:1",
        ),
    ),
];

/// The schedule selected for `class` on `lanes` search lanes, when one was selected for that lane count.
pub fn portfolio(class: Class, lanes: u64) -> Option<&'static str> {
    SCHEDULES
        .iter()
        .find(|(c, l, _)| *c == class && *l == lanes)
        .map(|(_, _, schedule)| *schedule)
}

/// The four-lane schedule selected for marginal coverage. Single strategies ran alone on 593 training problems
/// (development problems with a refutation answer, split from a validation pool by TPTP domain) at fixed work
/// budgets; slices were added greedily by problems newly proved per work unit, first keeping every pass-1 proof of
/// the earlier schedules, under the launcher's work plan at 60 s. Inside each lane the slices are ordered for replayed
/// time to the proof, with regression-200 problems weighted ten times. The complete slice is first in lane 0; the
/// lookahead LPO, lookahead-any, no-selection and lightest-negative slices, which earlier schedules needed for answers
/// outside the training problems, start within 5.5e9 units of their lane. Slice i runs on lane i % 4 and each lane's
/// shares sum to 1000.
pub const COVERAGE_SCHEDULE: &str = concat!(
    "143/step5,index:on,prune_passive:on,equality_factoring:on;",
    "53/step5,index:on,prune_passive:on,horn_layer:on,sine:2.0;",
    "22/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,lrs:on,lrs_early:on;",
    "81/step5,index:on,prune_passive:on,selection:none;",
    "7/step5,index:on,prune_passive:on,simplify_new:on,selection:lookahead-any,age_weight:1:1,sine:5,sine_depth:1,lrs:on,lrs_early:on;",
    "38/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,ordering:lpo,lrs:on,lrs_early:on;",
    "30/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:2,lrs:on,lrs_early:on;",
    "192/step5,index:on,prune_passive:on,avatar:on;",
    "195/step5,index:on,prune_passive:on,selection:lightest-negative;",
    "107/step5,index:on,prune_passive:on,horn_layer:on,avatar:on;",
    "491/step5,index:on,prune_passive:on,simplify_new:on,selection:lookahead-any,age_weight:1:1,lrs:on,lrs_early:on;",
    "204/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_generality:20,lrs:on,lrs_early:on;",
    "87/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq,kbo_weights:precedence,kbo_functions_only:on,lrs:on,lrs_early:on;",
    "16/step5,index:on,prune_passive:on,horn_layer:on,simplify_new:on,selection:lookahead-any,lrs:on,lrs_early:on;",
    "327/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine_layer:on,lrs:on,lrs_early:on;",
    "327/step5,index:on,prune_passive:on,selection:none,der:on,simplify_new:on,avatar:on,lrs:on,lrs_early:on;",
    "144/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:heaviest-any,age_weight:1:1,lrs:on,lrs_early:on;",
    "143/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead-balanced,age_weight:1:1,lrs:on,lrs_early:on;",
    "23/step5,index:on,prune_passive:on,simplify_new:on,selection:lookahead-any,age_weight:1:1,sine:1.5,lrs:on,lrs_early:on;",
    "50/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,selection_reverse:on,age_weight:1:1,lrs:on,lrs_early:on;",
    "46/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:heaviest-balanced,age_weight:1:1,precedence:invfreq,kbo_weights:precedence,kbo_functions_only:on,lrs:on,lrs_early:on;",
    "45/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,avatar:on,lrs:on,lrs_early:on;",
    "20/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:5,sine_depth:1,lrs:on,lrs_early:on;",
    "90/step5,index:on,prune_passive:on,horn_layer:on,sine:3;",
    "371/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:10,lrs:on,lrs_early:on;",
    "598/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,precedence:invfreq,lrs:on,lrs_early:on;",
    "87/step5,index:on,prune_passive:on,selection:none,ordering:lpo;",
    "56/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,sine:2.0,sine_depth:1,lrs:on,lrs_early:on;",
    "7/step5,index:on,prune_passive:on,simplify_new:on,selection:lookahead-any,age_weight:1:1,avatar:on,lrs:on,lrs_early:on",
);

/// Move whole slices within their original lanes. The first slice and the
/// shares assigned to each strategy stay fixed.
fn reordered(swaps: &[(usize, usize)]) -> String {
    let mut slices: Vec<_> = COVERAGE_SCHEDULE.split(';').collect();
    for &(i, j) in swaps {
        assert!(i > 0 && j > 0 && i % 4 == j % 4);
        slices.swap(i, j);
    }
    slices.join(";")
}

/// The order used for a full search. The short FOF probe has a different
/// order because its slices have much less work.
pub fn selected(class: Class, lanes: u64) -> Option<&'static str> {
    use std::sync::LazyLock;
    static CNF_UEQ: LazyLock<String> =
        LazyLock::new(|| reordered(&[(2, 14), (1, 13), (20, 24), (13, 17)]));
    static FOF: LazyLock<String> =
        LazyLock::new(|| reordered(&[(7, 19), (13, 17), (9, 21), (3, 27)]));
    match (class, lanes) {
        (Class::Cnf | Class::Ueq, 4) => Some(CNF_UEQ.as_str()),
        (Class::Fof | Class::FofLarge, 4) => Some(FOF.as_str()),
        _ => None,
    }
}

/// Keep the same strategies and work shares on each lane in both passes.
pub fn for_pass(class: Option<Class>, lanes: u64, probe: bool, unchecked: bool) -> String {
    use std::sync::LazyLock;
    static PROBE: LazyLock<String> =
        LazyLock::new(|| reordered(&[(2, 22), (3, 7), (5, 17), (7, 23)]));
    let order = if probe && lanes == 4 && matches!(class, Some(Class::Fof | Class::FofLarge)) {
        Some(PROBE.as_str())
    } else {
        class.and_then(|c| selected(c, lanes))
    };
    if unchecked {
        super::strategy_schedule(&super::casc_schedule(
            order.unwrap_or(super::CASC_SEARCH_SCHEDULE),
        ))
    } else {
        super::strategy_schedule(order.unwrap_or(super::SEARCH_SCHEDULE))
    }
}

/// For larger inputs give the ranked filter part of the balanced strategy's
/// share on lane 1. Its probe and the complete strategy stay unchanged. The
/// new slice precedes the last strategy of lane 1, which moves from 25 to 29.
pub fn for_input(
    class: Option<Class>,
    formulas: u64,
    lanes: u64,
    probe: bool,
    unchecked: bool,
) -> String {
    let order = for_pass(class, lanes, probe, unchecked);
    if formulas < 32
        || probe
        || !matches!(
            class,
            Some(Class::Cnf | Class::Ueq | Class::Fof | Class::FofLarge)
        )
        || lanes != 4
    {
        return order;
    }
    let mut parts: Vec<_> = order.split(';').collect();
    let Some((share, settings)) = parts.get(13).and_then(|part| part.split_once('/')) else {
        return order;
    };
    if parts.len() != 29 || share != "143" || !settings.contains("selection:lookahead-balanced,") {
        return order;
    }
    let balanced = format!("107/{settings}");
    parts[13] = &balanced;
    parts.push(parts[25]);
    parts[25] = "36/step5,index:on,prune_passive:on,der:on,simplify_new:on,selection:lookahead,age_weight:1:1,premise_rank:32,lrs:on,lrs_early:on";
    parts.join(";")
}

/// The selected class portfolio, or the original checked-mode schedule.
pub fn schedule(class: Option<Class>, lanes: u64) -> &'static str {
    class
        .and_then(|class| selected(class, lanes))
        .unwrap_or(super::SEARCH_SCHEDULE)
}

/// The run record's `search_schedule`: the class, its features and the portfolio for `lanes` lanes.
pub fn record(features: &Features, class: Class, lanes: u64) -> Object {
    let mut found = Object::new();
    found.set("cnf", features.cnf);
    found.set("fof", features.fof);
    found.set("other", features.other);
    found.set("conjecture", features.conjecture);
    found.set("unit_equality", features.unit_equality);
    found.set("horn", features.horn);
    found.set("equality", features.equality);
    // The launcher searches with `strategy_schedule` of the schedule (`run::routed`): the strategy slice and LRS.
    let mut record = Object::new();
    record.set(
        "name",
        match (class, lanes) {
            (Class::Fof | Class::FofLarge, 4) => "v14-two-pass-coverage-strategy-lrs".to_string(),
            (Class::Cnf | Class::Ueq, 4) => "v13-ordered-coverage-strategy-lrs".to_string(),
            _ => "v4-default-strategy-lrs".to_string(),
        },
    );
    record.set("class", class.name());
    record.set("features", Value::Object(found));
    record.set("lanes", lanes);
    record.set("portfolio", schedule(Some(class), lanes));
    record
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Token {
    Word,
    Open,
    Close,
    Equal,
    NotEqual,
    /// A binary connective: `|`, `&`, `=>`, `<=`, `<=>`, `<~>`, `~|`, `~&`.
    Connective,
    Negation,
    Other,
}

/// The tokens of one formula. Quoted atoms are single words; unknown bytes are `Other`.
fn tokens(formula: &[u8]) -> Vec<Token> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < formula.len() {
        let byte = formula[index];
        let rest = &formula[index..];
        let (token, width) = if byte.is_ascii_whitespace() {
            index += 1;
            continue;
        } else if byte == b'\'' || byte == b'"' {
            let mut end = index + 1;
            while end < formula.len() && formula[end] != byte {
                end += if formula[end] == b'\\' { 2 } else { 1 };
            }
            (Token::Word, end + 1 - index)
        } else if byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'$' {
            let width = rest
                .iter()
                .position(|b| !(b.is_ascii_alphanumeric() || *b == b'_' || *b == b'$'))
                .unwrap_or(rest.len());
            (Token::Word, width)
        } else if rest.starts_with(b"<=>") || rest.starts_with(b"<~>") {
            (Token::Connective, 3)
        } else if rest.starts_with(b"=>")
            || rest.starts_with(b"<=")
            || rest.starts_with(b"~|")
            || rest.starts_with(b"~&")
        {
            (Token::Connective, 2)
        } else if rest.starts_with(b"!=") {
            (Token::NotEqual, 2)
        } else {
            let token = match byte {
                b'(' | b'[' => Token::Open,
                b')' | b']' => Token::Close,
                b'=' => Token::Equal,
                b'|' | b'&' => Token::Connective,
                b'~' => Token::Negation,
                _ => Token::Other,
            };
            (token, 1)
        };
        result.push(token);
        index += width;
    }
    result
}

/// Whether a clause has at most one positive literal: literals are the parts between `|`, and a literal is
/// negative when it holds `~` or `!=`.
fn horn_clause(tokens: &[Token]) -> bool {
    tokens
        .split(|token| *token == Token::Connective)
        .filter(|literal| {
            !literal
                .iter()
                .any(|token| matches!(token, Token::Negation | Token::NotEqual))
        })
        .count()
        <= 1
}

fn add(features: &mut Features, statement: &Statement) {
    let cnf = statement.keyword == b"cnf";
    if !cnf && statement.keyword != b"fof" {
        if matches!(
            statement.keyword.as_slice(),
            b"tff" | b"thf" | b"tcf" | b"tpi"
        ) {
            features.other += 1;
        }
        return;
    }
    if cnf {
        features.cnf += 1;
    } else {
        features.fof += 1;
    }
    if matches!(
        statement.role().as_deref(),
        Some("conjecture" | "negated_conjecture")
    ) {
        features.conjecture = true;
    }
    let tokens = tokens(statement.arguments.get(2).map_or(&[][..], Vec::as_slice));
    let equalities = tokens
        .iter()
        .filter(|token| matches!(token, Token::Equal | Token::NotEqual))
        .count();
    let connectives = tokens
        .iter()
        .filter(|token| **token == Token::Connective)
        .count();
    features.equality |= equalities > 0;
    features.unit_equality &= equalities == 1 && connectives == 0;
    if cnf {
        features.horn &= horn_clause(&tokens);
    }
}

/// The features of the captured files.
pub fn features(files: &[BundleFile]) -> Features {
    let mut features = Features {
        unit_equality: true,
        horn: true,
        ..Features::default()
    };
    for file in files {
        for statement in statements(&file.data) {
            add(&mut features, &statement);
        }
    }
    if features.formulas() == 0 {
        features.unit_equality = false;
    }
    features
}

#[cfg(test)]
mod tests {
    use super::*;

    fn files(texts: &[&str]) -> Vec<BundleFile> {
        texts
            .iter()
            .enumerate()
            .map(|(index, text)| BundleFile {
                root: "base".into(),
                path: format!("f{index}.p"),
                location: None,
                data: text.as_bytes().to_vec(),
            })
            .collect()
    }

    fn of(texts: &[&str]) -> (Features, Class) {
        let features = features(&files(texts));
        (features, class(&features))
    }

    #[test]
    fn unit_equality_in_cnf_and_fof() {
        let (features, found) = of(&[concat!(
            "% comment with | and & and =>\n",
            "cnf(a, axiom, f(X, e) = X).\n",
            "cnf(b, axiom, ( f(X, i(X)) = e )).\n",
            "cnf(g, negated_conjecture, f(a, b) != f(b, a)).\n"
        )]);
        assert!(features.unit_equality && features.conjecture && features.horn);
        assert_eq!((features.cnf, found), (3, Class::Ueq));
        let (_, found) = of(&[concat!(
            "fof(a, axiom, ! [X, Y] : m(X, Y) = m(Y, X)).\n",
            "fof(c, conjecture, ~ ( ? [X] : 'a b' != X ))."
        )]);
        assert_eq!(found, Class::Ueq);
    }

    #[test]
    fn a_connective_or_a_predicate_ends_unit_equality() {
        for text in [
            "cnf(a, axiom, X = a | X = b).",
            "cnf(a, axiom, p(X)).",
            "fof(a, axiom, ! [X] : (X = a => X = b)).",
            "fof(a, axiom, a = b & b = c).",
            "fof(a, axiom, (a = b) <=> (b = c)).",
        ] {
            let (features, found) = of(&[text]);
            assert!(!features.unit_equality, "{text}");
            assert_ne!(found, Class::Ueq, "{text}");
        }
    }

    #[test]
    fn horn_counts_positive_literals() {
        let (features, found) =
            of(&["cnf(a, axiom, ~ p(X) | q(X)).\ncnf(b, axiom, X != a | r(X))."]);
        assert!(features.horn);
        assert_eq!(found, Class::Cnf);
        let (features, _) = of(&["cnf(a, axiom, p(X) | q(X) | ~ r(X))."]);
        assert!(!features.horn);
    }

    #[test]
    fn large_fof_needs_a_conjecture_and_the_threshold() {
        let axioms: String = (0..LARGE_FORMULAS - 1)
            .map(|i| format!("fof(a{i}, axiom, p{i}(X) => q(X)).\n"))
            .collect();
        let (features, found) = of(&[&axioms, "fof(c, conjecture, q(a))."]);
        assert_eq!(features.formulas(), LARGE_FORMULAS);
        assert_eq!(found, Class::FofLarge);
        let (_, found) = of(&[&axioms, "fof(c, axiom, q(a))."]);
        assert_eq!(found, Class::Fof);
        let (_, found) = of(&[&axioms[..axioms.len() / 2], "fof(c, conjecture, q(a))."]);
        assert_eq!(found, Class::Fof);
    }

    #[test]
    fn every_class_schedule_is_laid_out_for_its_lanes() {
        for class in [Class::Ueq, Class::FofLarge, Class::Fof, Class::Cnf] {
            for lanes in [1u64, 4] {
                let schedule =
                    portfolio(class, lanes).expect("a schedule per class and lane count");
                let slices: Vec<(u32, &str)> = schedule
                    .split(';')
                    .map(|slice| {
                        let (share, settings) = slice.split_once('/').unwrap();
                        (share.parse().unwrap(), settings)
                    })
                    .collect();
                assert!(slices.iter().all(|(share, _)| *share >= 1));
                // The slice the --casc saturation claim uses: first in lane 0, once.
                let complete = "step5,index:on,prune_passive:on,equality_factoring:on";
                // Five shares, or the whole lane when the slice is alone in lane 0.
                let alone = slices.len() <= lanes as usize;
                let share = if alone { slices[0].0 } else { 5 };
                assert_eq!(slices[0], (share, complete), "{class:?} {lanes}");
                assert_eq!(slices.iter().filter(|(_, s)| *s == complete).count(), 1);
                let sums: Vec<u32> = (0..lanes as usize)
                    .map(|lane| {
                        slices
                            .iter()
                            .skip(lane)
                            .step_by(lanes as usize)
                            .map(|(share, _)| share)
                            .sum()
                    })
                    .collect();
                assert!(sums.iter().all(|sum| *sum == sums[0]), "{class:?} {lanes}");
                for (_, settings) in slices {
                    // The producer refuses AVATAR together with these options.
                    assert!(
                        !settings.contains("avatar:on")
                            || !["goal_transform:on", "ground_joinability:on"]
                                .iter()
                                .any(|option| settings.contains(option)),
                        "{settings}"
                    );
                }
            }
            for lanes in [2, 3, 5] {
                assert_eq!(schedule(Some(class), lanes), super::super::SEARCH_SCHEDULE);
            }
        }
        assert_eq!(
            schedule(Some(Class::Other), 4),
            super::super::SEARCH_SCHEDULE
        );
        assert_eq!(schedule(None, 1), super::super::SEARCH_SCHEDULE);
    }

    #[test]
    fn only_four_lanes_use_the_coverage_schedule() {
        for class in [
            Class::Ueq,
            Class::FofLarge,
            Class::Fof,
            Class::Cnf,
            Class::Other,
        ] {
            for lanes in [1, 2, 3, 4, 5] {
                if class != Class::Other && lanes == 4 {
                    let actual = selected(class, lanes).unwrap();
                    assert_eq!(schedule(Some(class), lanes), actual);
                    let base: Vec<_> = COVERAGE_SCHEDULE.split(';').collect();
                    let slices: Vec<_> = actual.split(';').collect();
                    assert_eq!(slices.len(), base.len());
                    assert_eq!(slices[0], base[0]);
                    let first = if matches!(class, Class::Cnf | Class::Ueq) {
                        [13, 14, 3]
                    } else {
                        [1, 2, 27]
                    };
                    assert_eq!(slices[1..4], first.map(|i| base[i]));
                    for unchecked in [false, true] {
                        let probe = for_pass(Some(class), lanes, true, unchecked);
                        let full = for_pass(Some(class), lanes, false, unchecked);
                        let sequence = if unchecked {
                            super::super::casc_schedule(COVERAGE_SCHEDULE)
                        } else {
                            COVERAGE_SCHEDULE.to_owned()
                        };
                        let raw = super::super::strategy_schedule(&sequence);
                        let originals: Vec<_> = raw.split(';').collect();
                        assert_eq!(probe.split(';').next(), full.split(';').next());
                        if matches!(class, Class::Fof | Class::FofLarge) {
                            assert_eq!(
                                probe.split(';').take(4).collect::<Vec<_>>(),
                                [0, 1, 22, 7].map(|i| originals[i])
                            );
                        } else {
                            assert_eq!(probe, full);
                        }
                        for lane in 0..4 {
                            let mut a: Vec<_> = full.split(';').skip(lane).step_by(4).collect();
                            let mut b: Vec<_> = probe.split(';').skip(lane).step_by(4).collect();
                            a.sort_unstable();
                            b.sort_unstable();
                            assert_eq!(a, b);
                        }
                    }
                    for lane in 0..4 {
                        let mut expected: Vec<_> = base.iter().skip(lane).step_by(4).collect();
                        let mut used: Vec<_> = slices.iter().skip(lane).step_by(4).collect();
                        expected.sort_unstable();
                        used.sort_unstable();
                        assert_eq!(used, expected);
                    }
                } else {
                    assert_eq!(selected(class, lanes), None);
                    assert_eq!(schedule(Some(class), lanes), super::super::SEARCH_SCHEDULE);
                }
            }
        }
    }

    #[test]
    fn ranking_shares_a_lane_without_replacing_sine() {
        for class in [
            Class::Cnf,
            Class::Ueq,
            Class::Fof,
            Class::FofLarge,
            Class::Other,
        ] {
            for unchecked in [false, true] {
                for lanes in 1..=5 {
                    let original = for_pass(Some(class), lanes, false, unchecked);
                    let full = for_input(Some(class), 32, lanes, false, unchecked);
                    assert_eq!(
                        for_input(Some(class), 31, lanes, false, unchecked),
                        original
                    );
                    assert_eq!(
                        for_input(Some(class), 1000, lanes, true, unchecked),
                        for_pass(Some(class), lanes, true, unchecked)
                    );
                    if lanes != 4 || class == Class::Other {
                        assert_eq!(full, original);
                        continue;
                    }
                    let old: Vec<_> = original.split(';').collect();
                    let new: Vec<_> = full.split(';').collect();
                    assert_eq!(new.len(), 30);
                    assert!(new[25].contains("premise_rank:32,"));
                    assert_eq!(old[25], new[29]);
                    assert_eq!(new[13].strip_prefix("107/"), old[13].strip_prefix("143/"));
                    for i in 0..29 {
                        if i != 13 && i != 25 {
                            assert_eq!(new[i], old[i]);
                        }
                    }
                    for lane in 0..4 {
                        let total: u32 = new
                            .iter()
                            .skip(lane)
                            .step_by(4)
                            .map(|p| p.split_once('/').unwrap().0.parse::<u32>().unwrap())
                            .sum();
                        assert_eq!(total, 1000);
                    }
                }
            }
        }
    }

    #[test]
    fn the_coverage_schedule_is_laid_out_for_four_lanes() {
        use super::super::{
            COMPLETE_BASE_SLICE, COMPLETE_SLICE, casc_schedule, lrs_schedule, strategy_schedule,
        };
        let slices: Vec<(u32, &str)> = COVERAGE_SCHEDULE
            .split(';')
            .map(|slice| {
                let (share, options) = slice.split_once('/').unwrap();
                (share.parse().unwrap(), options)
            })
            .collect();
        // Slice i runs on lane i % 4: every lane gets its turn in each round and each lane's shares sum to 1000.
        let counts: Vec<usize> = (0..4)
            .map(|lane| (lane..slices.len()).step_by(4).count())
            .collect();
        assert!(counts.windows(2).all(|w| w[0] >= w[1] && w[0] - w[1] <= 1));
        for lane in 0..4 {
            let sum: u32 = slices.iter().skip(lane).step_by(4).map(|s| s.0).sum();
            assert_eq!(sum, 1000, "lane {lane}");
        }
        // One complete slice, first in lane 0; no strategy twice; no AVATAR with the equational options.
        let complete: Vec<usize> = (0..slices.len())
            .filter(|i| slices[*i].1 == COMPLETE_BASE_SLICE)
            .collect();
        assert_eq!(complete, [0]);
        for (i, (_, options)) in slices.iter().enumerate() {
            assert!(slices[i + 1..].iter().all(|(_, o)| o != options));
            if options.contains("avatar:on") {
                assert!(
                    !options.contains("goal_transform") && !options.contains("ground_joinability")
                );
            }
            if options.split(',').any(|o| o == "simplify_new:on") {
                assert!(options.split(',').any(|o| o.starts_with("lrs:")));
            }
        }
        // The launcher's transforms change only the complete slice, in --casc.
        assert_eq!(lrs_schedule(COVERAGE_SCHEDULE), COVERAGE_SCHEDULE);
        assert_eq!(strategy_schedule(COVERAGE_SCHEDULE), COVERAGE_SCHEDULE);
        assert_eq!(
            strategy_schedule(&casc_schedule(COVERAGE_SCHEDULE)),
            COVERAGE_SCHEDULE.replacen(COMPLETE_BASE_SLICE, COMPLETE_SLICE, 1)
        );
    }

    #[test]
    fn other_languages_and_empty_input_keep_the_default() {
        assert_eq!(of(&["tff(a, axiom, p)."]).1, Class::Other);
        assert_eq!(of(&["% nothing\n"]).1, Class::Other);
        assert_eq!(
            of(&["cnf(a, axiom, p | q).\nfof(b, conjecture, p)."]).1,
            Class::Fof
        );
    }
}
