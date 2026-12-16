// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Work units and storage accounting: the measures that bound a search when a work budget is set (`Limits::work`).
//! A slice stops after a fixed amount of work and relieves its storage on its own estimate, the relief charged as
//! work. Its search is independent of machine load while it stays within the outer time and process-memory limits
//! and no relief starts from resident memory. If an outer limit ends a slice first, or resident memory starts a
//! relief (the portfolio guard's requests, or the one-lane backstop), its result and the work left for later slices
//! can depend on timing or other processes.
//!
//! One unit is a weighted sum of engine operations, fitted against thread CPU time on 76 engine problems under
//! eight slice option sets of the schedule; at the median of that sample a unit is about one nanosecond of CPU on
//! the measuring machine (DESIGN.md of the determinism package). Both measures read only the search's own
//! counters, so they work the same in a process of its own and in a thread among others.

use crate::stats::Stats;
use std::cell::Cell;
use std::time::Instant;

/// Units per unification attempt of a generating inference.
pub const ATTEMPT: u64 = 60;
/// Units per conclusion of a generating inference, before any filter.
pub const CONCLUSION: u64 = 1_160;
/// Units per symbol of such a conclusion.
pub const CONCLUSION_SYMBOL: u64 = 21;
/// Units per subsumption test that reaches the match search.
pub const SUBSUMPTION_TEST: u64 = 51;
/// Units per match step of a subsumption test.
pub const SUBSUMPTION_STEP: u64 = 21;
/// Units per demodulation try of one unit equation at one position.
pub const REWRITE_TRY: u64 = 18;
/// Units per subsumption resolution built.
pub const RESOLUTION_BUILT: u64 = 76_700;
/// Units per unit propagation of the splitting solver.
pub const SPLIT_PROPAGATION: u64 = 86;
/// Units per term stored in the search's term bank.
pub const TERM: u64 = 428;
/// Units per step of a term ordering comparison (one per comparison, plus the pairs an LPO comparison visits).
pub const ORDER_STEP: u64 = 74;
/// Units per step of the limited resource strategy's maintenance (a queue entry copied, visited or popped); about 9 ns
/// per step against about one unit per ns, measured on six problems under three slice option sets.
pub const LRS_STEP: u64 = 10;
/// Units per step of a storage relief (`search::collect_search`: a clause record or term visited, a kept one moved and
/// renumbered, three literals, a sixth of a passive clause pruned); about 20 ns per step, fitted on seven
/// collections and three prunes in four slices of three problems.
pub const RELIEF_STEP: u64 = 20;
/// Units per entry pushed into an extra passive queue (`Options::queues`): the key and a heap insertion. An estimate;
/// the queue measurements compare it with CPU time.
pub const QUEUE_PUSH: u64 = 40;
/// Units per step of semantic guidance (`crate::guidance`: a ground literal of the model search, a hundredth of a
/// conflict, a literal evaluated on the interpretation). An estimate, as `QUEUE_PUSH`.
pub const GUIDE_STEP: u64 = 30;

/// The work of a search from its counters, its splitting solver's propagations, its ordering steps and its stored
/// terms.
pub fn units(stats: &Stats, split_propagations: u64, order_steps: u64, terms: u64) -> u64 {
    [
        (stats.attempts, ATTEMPT),
        (stats.generated, CONCLUSION),
        (stats.generated_symbols, CONCLUSION_SYMBOL),
        (stats.subsumption_tests, SUBSUMPTION_TEST),
        (stats.subsumption_steps, SUBSUMPTION_STEP),
        (stats.rewrite_tries, REWRITE_TRY),
        (stats.resolutions_built, RESOLUTION_BUILT),
        (split_propagations, SPLIT_PROPAGATION),
        (order_steps, ORDER_STEP),
        (terms, TERM),
        (stats.lrs_steps, LRS_STEP),
        (stats.relief_steps, RELIEF_STEP),
        (stats.queue_pushes, QUEUE_PUSH),
        (stats.guide_steps, GUIDE_STEP),
    ]
    .iter()
    .fold(0u64, |sum, &(count, weight)| {
        sum.saturating_add(count.saturating_mul(weight))
    })
}

/// Bytes per stored term, per clause record and per literal a clause still holds, for the storage estimate; fitted
/// against resident memory growth on the same sample (median ratio 1.0).
pub const TERM_BYTES: u64 = 72;
pub const CLAUSE_BYTES: u64 = 224;
pub const LITERAL_BYTES: u64 = 16;
/// Bytes per entry of an extra passive queue (`Options::queues`): a 64-bit key and a clause number, padded. The fitted
/// constants above already cover the age and weight queues.
pub const QUEUE_ENTRY_BYTES: u64 = 16;

/// The storage estimate of a search: its stored terms, its clause records and the literals they still hold.
pub fn storage_bytes(terms: u64, clauses: u64, literals: u64) -> u64 {
    terms
        .saturating_mul(TERM_BYTES)
        .saturating_add(clauses.saturating_mul(CLAUSE_BYTES))
        .saturating_add(literals.saturating_mul(LITERAL_BYTES))
}

/// When a search relieves its storage (`search::collect_search`, which with `prune_passive` may also drop the heavier
/// half of passive): above 70 percent of its storage share, and again only after a further 5 percent of growth from
/// what the last relief left. Above the whole share it stops.
pub fn prune_due(used: u64, share: u64, pruned_at: u64) -> bool {
    used > share / 10 * 7 && used > pruned_at.saturating_add(share / 20)
}

/// A slice keeps its nominal time as an outer cap. Work not represented by the counters must not consume the time
/// reserved for later strategies. The work budget itself stays fixed; reaching this cap is a timing-dependent stop.
pub const SLICE_TIME_FACTOR: f64 = 1.0;

/// A lane's planned pace, fixed when the lane starts: its work over the time to its deadline. A slice's nominal time
/// is its units at that pace, so a slow earlier slice does not shorten a later slice's cap.
#[derive(Clone, Copy, Debug)]
pub struct Pace {
    start: Instant,
    /// The end of the span the work is paced over: the deadline, or later with `extended`.
    end: Instant,
    deadline: Instant,
    units: u64,
}

impl Pace {
    pub fn new(start: Instant, deadline: Instant, units: u64) -> Self {
        Self {
            start,
            end: deadline,
            deadline,
            units,
        }
    }

    /// The same work paced over a span `extra` longer (`Options::pace_extra_ms`); the caps stay within the deadline.
    pub fn extended(self, extra: std::time::Duration) -> Self {
        Self {
            end: self.deadline.checked_add(extra).unwrap_or(self.deadline),
            ..self
        }
    }

    /// The outer time cap of a slice of `units` that starts at `begin`: `SLICE_TIME_FACTOR` times its nominal time,
    /// and never after the lane's deadline.
    pub fn cap(&self, begin: Instant, units: u64) -> Instant {
        let nominal = self
            .end
            .saturating_duration_since(self.start)
            .mul_f64(units as f64 / self.units.max(1) as f64);
        begin
            .checked_add(nominal.mul_f64(SLICE_TIME_FACTOR))
            .unwrap_or(self.deadline)
            .min(self.deadline)
    }
}

/// The search time of a producer given `--time-limit seconds`: the limit less a tenth of it, at most one second, which the producer keeps for its output.
pub fn search_seconds(seconds: f64) -> f64 {
    (seconds - (seconds * 0.1).min(1.0)).max(0.0)
}

/// The work of the next slice of a lane: its share of the lane's work that is left.
pub fn slice_units(left: u64, share: u64, shares_left: u64) -> u64 {
    (u128::from(left) * u128::from(share) / u128::from(shares_left.max(1))) as u64
}

thread_local! {
    /// Work of the searches this thread has run, charged as each search ends.
    static USED: Cell<u64> = const { Cell::new(0) };
    /// Ordering comparison steps on this thread; a search counts the difference from its start.
    static ORDER_STEPS: Cell<u64> = const { Cell::new(0) };
}

/// Charge a search's work to this thread.
pub(crate) fn charge(units: u64) {
    USED.with(|used| used.set(used.get().saturating_add(units)));
}

/// Work charged to this thread so far; a portfolio lane reads it around each slice.
pub fn used() -> u64 {
    USED.with(Cell::get)
}

pub(crate) fn count_order_steps(steps: u64) {
    ORDER_STEPS.with(|count| count.set(count.get().wrapping_add(steps)));
}

pub(crate) fn order_steps() -> u64 {
    ORDER_STEPS.with(Cell::get)
}

pub(crate) fn set_order_steps(steps: u64) {
    ORDER_STEPS.with(|count| count.set(steps));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn units_weigh_each_counter_and_saturate() {
        let mut stats = Stats {
            attempts: 2,
            generated: 1,
            ..Stats::default()
        };
        assert_eq!(units(&stats, 0, 0, 0), 2 * ATTEMPT + CONCLUSION);
        assert_eq!(
            units(&stats, 3, 4, 5),
            2 * ATTEMPT + CONCLUSION + 3 * SPLIT_PROPAGATION + 4 * ORDER_STEP + 5 * TERM
        );
        stats.subsumption_steps = u64::MAX;
        assert_eq!(units(&stats, 0, 0, 0), u64::MAX);
    }

    #[test]
    fn a_slice_keeps_its_nominal_time_at_the_lane_pace() {
        use std::time::Duration;
        let start = Instant::now();
        let pace = Pace::new(start, start + Duration::from_secs(10), 1000);
        let near =
            |a: Instant, b: Instant| a.max(b).duration_since(a.min(b)) < Duration::from_millis(1);
        // 100 units are one nominal second at the lane's pace, wherever the slice starts.
        assert!(near(pace.cap(start, 100), start + Duration::from_secs(1)));
        let late = start + Duration::from_secs(5);
        assert!(near(pace.cap(late, 100), late + Duration::from_secs(1)));
        // Never after the lane's deadline.
        assert_eq!(pace.cap(late, 500), start + Duration::from_secs(10));
        // Paced over 2 s more, 100 units are 1.2 nominal seconds, and the deadline still bounds every cap.
        let extended = pace.extended(Duration::from_secs(2));
        assert!(near(
            extended.cap(start, 100),
            start + Duration::from_millis(1200)
        ));
        assert!(near(
            extended.cap(late, 100),
            late + Duration::from_millis(1200)
        ));
        assert_eq!(extended.cap(late, 500), start + Duration::from_secs(10));
        // An unchecked run's producer, with 4 s more of time limit and the same work, gives a slice the same cap.
        let checked = Pace::new(start, start + Duration::from_secs(50), 1000)
            .extended(Duration::from_secs(4));
        let unchecked = Pace::new(start, start + Duration::from_secs(54), 1000);
        assert!(near(checked.cap(late, 100), unchecked.cap(late, 100)));
    }

    #[test]
    fn the_search_time_keeps_a_tenth_of_the_limit_and_at_most_a_second() {
        assert_eq!(search_seconds(54.0), 53.0);
        assert_eq!(search_seconds(5.0), 4.5);
        assert_eq!(search_seconds(0.0), 0.0);
    }

    #[test]
    fn pruning_starts_at_seventy_percent_and_waits_for_growth() {
        assert!(!prune_due(700, 1000, 0));
        assert!(prune_due(701, 1000, 0));
        assert!(!prune_due(740, 1000, 701));
        assert!(prune_due(752, 1000, 701));
    }
}
