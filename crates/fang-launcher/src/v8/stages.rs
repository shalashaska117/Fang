// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The parameters of the step order, kept in one place so that a new measurement changes one value.
//!
//! The order is: refutation pass 1 with a short producer time limit, model slice A, refutation pass 2 from
//! scratch until a share of the wall budget, then model slice B for what is left. The values come from a
//! replay of recorded stage times at the 60 s default, which solved the same problems as the earlier order on
//! every release sample in less than half the time. The shares are not measured at other wall budgets.

/// The step order's parameters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StageOrder {
    /// The producer's time limit in refutation pass 1, in seconds.
    pub pass_one_seconds: f64,
    /// Model slice A's share of the wall budget.
    pub slice_a_share: f64,
    /// Refutation pass 2 runs until this share of the wall budget.
    pub refutation_share: f64,
    /// Time a candidate model needs left for the model checker, and the reserve slice B leaves.
    pub model_reserve_seconds: f64,
    /// The producer's time limit is the stage deadline less this reserve, which its checker keeps.
    pub search_check_reserve_seconds: f64,
    /// Memory the producers leave below the command's limit, in MiB.
    pub memory_margin_mib: u64,
    /// The exporters stop this long before the command deadline, so their time-out cannot cancel a result.
    pub export_reserve_seconds: f64,
}

/// Round one's values, which the Python adapter uses and the equivalence campaign runs with.
pub const ROUND_ONE: StageOrder = StageOrder {
    pass_one_seconds: 1.0,
    slice_a_share: 2.0 / 60.0,
    refutation_share: 0.75,
    model_reserve_seconds: 10.0,
    search_check_reserve_seconds: 5.0,
    memory_margin_mib: 256,
    export_reserve_seconds: 1.0,
};

/// Round two's values: slice A takes 3/60 of the wall budget and refutation pass 2 runs until 80 percent of it;
/// the rest is unchanged. Measured at 60 s on the release samples, they lose no solve, take less total time on
/// solved problems and are faster on models. This is a listed change: it takes force after the equivalence
/// campaign, and the round-two differential measures it.
pub const ROUND_TWO: StageOrder = StageOrder {
    slice_a_share: 3.0 / 60.0,
    refutation_share: 0.80,
    ..ROUND_ONE
};

/// Round three's values: slice A takes 1/60 of the wall budget and refutation pass 2 runs until 46/60 of it, so
/// that when slice A runs its full second, pass 2's producer keeps the 38 s limit the V4 schedule was selected
/// for and slice B gets the two seconds slice A gives up. Replayed on the V4 training inputs at 60 s, they solve
/// the same refutations and models as round two in less total time on solved problems.
pub const ROUND_THREE: StageOrder = StageOrder {
    slice_a_share: 1.0 / 60.0,
    refutation_share: 46.0 / 60.0,
    ..ROUND_TWO
};

/// The order in force.
pub const STAGE_ORDER: StageOrder = ROUND_THREE;

/// The parameters of the EPR step, which runs before the step order on inputs the EPR producer classifies as
/// effectively propositional. They are kept apart from `StageOrder` so that the measured round values stay as
/// they are. At 60 s, on the V4 training list and judged on validation, a larger share decided nothing more and
/// the step lost no input; other budgets were measured only for the one-second producer minimum.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct EprStep {
    /// The step ends at this share of the wall budget, counted from the start of the command.
    pub share: f64,
    /// The producer's time limit is the step's deadline less this reserve, which its checker keeps, and at
    /// least one second; the step's deadline bounds both stages.
    pub check_reserve_seconds: f64,
}

/// The EPR step in force.
pub const EPR_STEP: EprStep = EprStep {
    share: 0.10,
    check_reserve_seconds: 2.0,
};

/// The parameters of the infinite-model step, which runs after model slice A and before refutation pass 2.
/// Measured on install v10 at a 20 s slice over 129 development, training and validation inputs: a failed
/// step took at most 0.067 s and an accepted one at most 0.35 s with its checker, so the slice only bounds a
/// producer that its own template and work bounds already stop.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct InfiniteStep {
    /// The step's slice as a share of the wall budget, capped by what is left; `--infinite-model-seconds`
    /// replaces it.
    pub share: f64,
    /// The least default slice. The step hashes its binaries at first use, after any pinned file still being
    /// hashed in the background (with TSTP output, an exporter of the same size as the checker); below 30 s of
    /// wall budget the share alone left too little for that wait.
    pub minimum_seconds: f64,
}

/// The infinite-model step in force.
pub const INFINITE_STEP: InfiniteStep = InfiniteStep {
    share: 2.0 / 60.0,
    minimum_seconds: 1.0,
};

/// The parameters of the unit-equality completion step, which runs right after the infinite-model step.
/// Measured on the three covered inputs: the producer finishes in at most 2.0 s and the checker in at most 1.0 s.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct UeqStep {
    /// The step's slice as a share of the wall budget, capped by what is left.
    pub share: f64,
    /// The least slice: producer, checker and the first hashing of both binaries.
    pub minimum_seconds: f64,
    /// The time the producer leaves to the checker within the slice.
    pub check_reserve_seconds: f64,
    /// The checker's work cap (`maximumWork` in `UeqCheck.lean`); the producer refuses a certificate whose checker
    /// work it counts above it.
    pub checker_work: u64,
}

/// The completion step in force.
pub const UEQ_STEP: UeqStep = UeqStep {
    share: 5.0 / 60.0,
    minimum_seconds: 3.0,
    check_reserve_seconds: 1.5,
    checker_work: 10_354_878,
};

/// What a --check none run keeps at the end of a step instead of a checker reserve: no checker runs, so only
/// the confirmation of the sealed files and the status output need time.
pub const UNCHECKED_RESERVE_SECONDS: f64 = 1.0;

/// The time a refutation producer leaves before its stage deadline for the checker of its candidate.
pub fn search_check_reserve(check: &str) -> f64 {
    if check == "none" {
        UNCHECKED_RESERVE_SECONDS
    } else {
        STAGE_ORDER.search_check_reserve_seconds
    }
}

/// The producer time limit of a search pass with `left` seconds to its stage deadline: what is left less the checker reserve, in whole seconds, at least one.
pub fn search_seconds(left: f64, check: &str) -> i64 {
    ((left - search_check_reserve(check)).floor() as i64).max(1)
}

/// How far a planned search's pace runs past its producer's deadline (`pace_extra_ms`): to the deadline the same pass gives an unchecked producer, so that a slice ends on time at the same point with and without a checker, while the checked producer still stops its checker reserve earlier. Pass 1's window already holds the mode's reserve, so both modes give its producer the same time limit and it gets none; None also when the two deadlines agree.
pub fn pace_extra_ms(pass: SearchPass, left: f64, check: &str) -> Option<u64> {
    if pass == SearchPass::First || check == "none" {
        return None;
    }
    let search = |seconds: i64| fang_saturation::work::search_seconds(seconds as f64);
    let extra = search(search_seconds(left, "none")) - search(search_seconds(left, check));
    let milliseconds = (extra * 1000.0).round();
    (milliseconds >= 1.0).then_some(milliseconds as u64)
}

/// The time the model slices keep before the command deadline for the model checker of a candidate.
pub fn model_reserve(check: &str) -> f64 {
    if check == "none" {
        UNCHECKED_RESERVE_SECONDS
    } else {
        STAGE_ORDER.model_reserve_seconds
    }
}

/// The model lane (`lane.rs`) in force: with two or more search workers the model producers run on one worker
/// beside the refutation passes. False is the development control, which runs the same two passes on every
/// worker and no model producer.
pub const MODEL_LANE: bool = true;

/// How long a lane model producer may run past its own `--seconds` before the supervisor stops it.
pub const LANE_GRACE_SECONDS: f64 = 2.0;

/// The model window of the model lane (`lane.rs`) as a share of the wall budget: the model finder runs this long
/// beside refutation pass 2 while the last search lane sleeps. At 60 s it is the sequential order's model time
/// under --casc: slice A (1/60) and slice B (from 46/60 to the deadline less the 1 s reserve).
pub const MODEL_WINDOW_SHARE: f64 = 14.0 / 60.0;

/// How the refutation passes are sized in work units (`fang_saturation::work`) instead of time: each search lane
/// gets the units its nominal seconds are worth at `units_per_second`, so which slice finds a proof, and when in its
/// search, does not depend on machine load while every slice ends within its time cap and the memory guard. The
/// nominal seconds come from the step order and the wall budget, never from the time a run has left or from the
/// mode; the time limit stays as the outer cap, and a slice that reaches it ends on timing.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct WorkPlan {
    /// Units a search lane does per second with every worker busy, in the later passes: the median that pass-2
    /// slices which used all their work reached in the set runs of version 1.2 (1.05 to 1.19 units per nanosecond
    /// by set and mode), times the E2 build's median rate against the build before it (0.95, same slices, one
    /// thread), so that the plan fills the window the time-sliced search fills.
    pub units_per_second: f64,
    /// The same for the short slices of refutation pass 1 (medians 1.30 to 1.48 in those runs), so that pass 1
    /// fills its window.
    pub probe_units_per_second: f64,
    /// Where refutation pass 2 nominally starts, in seconds from the command's start.
    pub pass_two_start_seconds: f64,
    /// Where a search without model steps nominally starts.
    pub search_start_seconds: f64,
}

/// The work plan in force.
pub const WORK_PLAN: WorkPlan = WorkPlan {
    units_per_second: 1_100_000_000.0,
    probe_units_per_second: 1_350_000_000.0,
    pass_two_start_seconds: 3.0,
    search_start_seconds: 1.0,
};

/// The work units of `seconds` of nominal lane time in the later passes.
pub fn search_units(seconds: f64) -> u64 {
    (seconds.max(0.0) * WORK_PLAN.units_per_second) as u64
}

/// The work units of each lane of `pass` at `wall` seconds of wall budget: pass 1 at the probe rate, the others at
/// the long-slice rate.
pub fn pass_units(pass: SearchPass, wall: f64, check: &str) -> u64 {
    let seconds = pass_seconds(pass, wall, check);
    match pass {
        SearchPass::First => (seconds * WORK_PLAN.probe_units_per_second) as u64,
        _ => search_units(seconds),
    }
}

/// Nominal lane seconds of each refutation pass at `wall` seconds of wall budget. The plan is the same in every
/// mode: it keeps `UNCHECKED_RESERVE_SECONDS` before the deadline whatever `_check` is, so that a slice gets the same
/// units, and the limited resource strategy the same estimates, with and without a checker. A checked run takes its
/// longer checker reserve out of the producer's time limit (`run::Run::search_options`), which caps the plan.
pub fn pass_seconds(pass: SearchPass, wall: f64, _check: &str) -> f64 {
    let reserve = UNCHECKED_RESERVE_SECONDS;
    match pass {
        SearchPass::First => STAGE_ORDER.pass_one_seconds,
        SearchPass::Only => wall - WORK_PLAN.search_start_seconds - reserve,
        SearchPass::Capped => {
            STAGE_ORDER.refutation_share * wall - WORK_PLAN.pass_two_start_seconds - reserve
        }
        SearchPass::BesideLane => wall - WORK_PLAN.pass_two_start_seconds - reserve,
    }
    .max(STAGE_ORDER.pass_one_seconds)
}

/// The refutation passes, as their nominal work is planned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchPass {
    /// Refutation pass 1, the probe.
    First,
    /// The one search of a run without model steps.
    Only,
    /// Refutation pass 2 of the sequential order, which ends at `refutation_share` of the wall budget.
    Capped,
    /// Refutation pass 2 and later beside the model lane, until the command deadline.
    BesideLane,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_checked_pass_is_paced_to_the_unchecked_deadline() {
        // 55.4 s left: time limits 50 and 54, search spans 49 and 53.
        assert_eq!(search_seconds(55.4, "compiled"), 50);
        assert_eq!(search_seconds(55.4, "none"), 54);
        assert_eq!(
            pace_extra_ms(SearchPass::BesideLane, 55.4, "compiled"),
            Some(4000)
        );
        assert_eq!(
            pace_extra_ms(SearchPass::Capped, 55.4, "compiled"),
            Some(4000)
        );
        // Short limits keep a tenth: 1 and 5 s give 0.9 and 4.5 s.
        assert_eq!(pace_extra_ms(SearchPass::Only, 6.5, "compiled"), Some(3600));
        assert_eq!(pace_extra_ms(SearchPass::BesideLane, 55.4, "none"), None);
        assert_eq!(pace_extra_ms(SearchPass::First, 6.0, "compiled"), None);
        assert_eq!(pace_extra_ms(SearchPass::Only, 2.0, "compiled"), None);
    }
}
