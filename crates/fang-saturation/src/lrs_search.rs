// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The limited resource strategy (Riazanov and Voronkov, "Limited resource strategy in resolution theorem proving",
//! J. Symb. Comput. 36(1-2), 2003), with `lrs=on`. Every `lrs_period` selections the search estimates how many more
//! clauses it can select before its budget runs out, from the selections it made per work unit so far. It then
//! replays its own clause selection on the passive set for that many selections. A passive clause the replay does
//! not reach cannot be selected in time even if no other clause arrives, and is discarded (`lrs_discard`); a new
//! clause is refused when every selection layer it would join is limited and it is heavier than the first clause of
//! that layer's weight order the replay left. The estimate reads only the search's counts (work units, selections,
//! given clauses), never a clock, so the same input, options and work budget give the same discards on any machine
//! load while the search stays within its time cap and the memory guard; a search that one of them ends or prunes
//! can discard differently.
//!
//! The strategy only deletes passive clauses and refuses new ones. A passive or refused clause has never been a
//! parent in this search since it last entered passive, and every deleted clause keeps its literals, so a refutation
//! stays a derivation from the input; a deleted clause also still stands for its literals in the duplicate test. An
//! empty passive set is no longer a saturation: `saturation_claim` refuses `lrs=on`, and the counters refuse
//! the claim again.
use super::*;

/// What a new clause entering one selection layer must weigh to be selected in time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Bound {
    /// The replay used the layer up: whatever enters it can still be selected.
    Open,
    /// The layer's weight picks reach clauses up to this weight.
    AtMost(u32),
    /// The layer has no weight picks (`age_weight` with weight part 0), and a new clause queues behind every
    /// clause the replay reached by age.
    Closed,
}

impl Bound {
    pub(super) fn admits(self, weight: u32) -> bool {
        match self {
            Bound::Open => true,
            Bound::AtMost(limit) => weight <= limit,
            Bound::Closed => false,
        }
    }
}

#[derive(Debug, Default)]
pub(crate) struct Lrs {
    /// Work, selections and given clauses at the first selection; the rate is measured from there, so the work of
    /// entering the input does not count.
    start: Option<(u64, u64, u64)>,
    selections: u64,
    /// Selections since the last estimate.
    since: u64,
    /// One bound per selection layer (one for plain selection), while the last estimate limits the search.
    bounds: Option<Vec<Bound>>,
    /// Every clause discarded or refused, for the tests.
    #[cfg(test)]
    pub(super) dropped: Vec<Id>,
}

/// A weight queue: selection weight and clause number, lightest first.
type WeightQueue = BinaryHeap<Reverse<(u32, Id)>>;

/// One selection layer's queues during the replay: the age queue by position, a copy of the weight queue.
struct Cursor<'q> {
    ages: &'q VecDeque<Id>,
    at: usize,
    weights: WeightQueue,
}

/// The clauses the replay reached, one bit per clause.
pub(super) struct Reached(Vec<u64>);

impl Reached {
    fn new(clauses: usize) -> Self {
        Self(vec![0; clauses.div_ceil(64)])
    }

    pub(super) fn contains(&self, id: Id) -> bool {
        self.0[id as usize / 64] >> (id % 64) & 1 == 1
    }

    fn insert(&mut self, id: Id) {
        self.0[id as usize / 64] |= 1 << (id % 64);
    }
}

/// The replay of clause selection over the passive set, as `select` and `select_layered` choose.
struct Replay<'s> {
    clauses: &'s [ClauseRec],
    reached: Reached,
    steps: u64,
}

impl Replay<'_> {
    fn waiting(&self, id: Id) -> bool {
        self.clauses[id as usize].state == State::Passive && !self.reached.contains(id)
    }

    /// The next entry of the age queue: with `skip` the first waiting one (layered selection skips stale entries
    /// within one pick), else exactly one entry, waiting or not (plain selection spends a pick on a stale entry).
    fn age(&mut self, cursor: &mut Cursor, skip: bool) -> Option<Id> {
        while cursor.at < cursor.ages.len() {
            let id = cursor.ages[cursor.at];
            cursor.at += 1;
            self.steps += 1;
            if self.waiting(id) {
                return Some(id);
            }
            if !skip {
                return None;
            }
        }
        None
    }

    fn weight(&mut self, cursor: &mut Cursor, skip: bool) -> Option<Id> {
        while let Some(Reverse((_, id))) = cursor.weights.pop() {
            self.steps += 1;
            if self.waiting(id) {
                return Some(id);
            }
            if !skip {
                return None;
            }
        }
        None
    }

    /// Whether the age queue still holds a waiting clause, and the weight of the first waiting clause of the weight
    /// queue; both skip stale entries for good.
    fn rest(&mut self, cursor: &mut Cursor) -> (bool, Option<u32>) {
        while cursor.at < cursor.ages.len() && !self.waiting(cursor.ages[cursor.at]) {
            cursor.at += 1;
            self.steps += 1;
        }
        while let Some(&Reverse((weight, id))) = cursor.weights.peek() {
            if self.waiting(id) {
                return (cursor.at < cursor.ages.len(), Some(weight));
            }
            cursor.weights.pop();
            self.steps += 1;
        }
        (cursor.at < cursor.ages.len(), None)
    }
}

impl Search<'_> {
    /// Whether the last estimate limits the search, so that new clauses are tested.
    pub(super) fn lrs_limited(&self) -> bool {
        self.lrs.as_ref().is_some_and(|lrs| lrs.bounds.is_some())
    }

    /// Whether the current limits refuse the new clause `id` of selection weight `weight`: it is refused when no
    /// selection layer it joins admits it.
    pub(super) fn lrs_refuses(&self, id: Id, weight: u32) -> bool {
        let Some(bounds) = self.lrs.as_ref().and_then(|lrs| lrs.bounds.as_ref()) else {
            return false;
        };
        if self.layers.is_empty() {
            return !bounds[0].admits(weight);
        }
        let feature = self.layer_feature(id);
        !bounds
            .iter()
            .zip(&self.layer_cutoffs)
            .any(|(bound, &cutoff)| feature <= cutoff && bound.admits(weight))
    }

    /// Refuse the new clause `id`: it leaves the search as a deleted clause that keeps its literals.
    pub(super) fn lrs_refuse(&mut self, id: Id) {
        self.clauses[id as usize].state = State::Deleted;
        self.stats.lrs_refused += 1;
        #[cfg(test)]
        if let Some(lrs) = self.lrs.as_mut() {
            lrs.dropped.push(id);
        }
    }

    /// Count a selection; the first one fixes where the rate is measured from.
    pub(super) fn lrs_selected(&mut self) {
        let given = self.stats.given;
        let work = if self.lrs.as_ref().is_some_and(|lrs| lrs.start.is_none()) {
            self.work()
        } else {
            0
        };
        if let Some(lrs) = self.lrs.as_mut() {
            if lrs.start.is_none() {
                lrs.start = Some((work, lrs.selections, given));
            }
            lrs.selections += 1;
            lrs.since += 1;
        }
    }

    /// The selections the search can still make: the selections per unit of work (per given clause) so far times
    /// the work (given clauses) left, scaled by `lrs_coef`, the least over the budgets the search has. None before
    /// `lrs_first` percent of every budget is used, and without a budget.
    fn lrs_horizon(&self) -> Option<u64> {
        let lrs = self.lrs.as_ref()?;
        let (work_start, selections_start, given_start) = lrs.start?;
        let done = u128::from(lrs.selections - selections_start);
        let parameters = self.options.lrs;
        let early = |used: u64, limit: u64| {
            u128::from(used) * 100 < u128::from(limit) * u128::from(parameters.first)
        };
        let estimate = |left: u64, spent: u64| {
            (done * u128::from(left) * u128::from(parameters.coef)
                / (u128::from(spent).max(1) * 100))
                .min(u128::from(u64::MAX)) as u64
        };
        let mut horizon = None::<u64>;
        if let Some(limit) = self.limits.work {
            let work = self.work();
            if early(work, limit) || work <= work_start {
                return None;
            }
            let left = limit.saturating_sub(work);
            horizon = Some(estimate(left, work - work_start));
        }
        if let Some(limit) = self.options.given_limit {
            let given = self.stats.given;
            if early(given, limit) || given <= given_start {
                return None;
            }
            let left = limit.saturating_sub(given);
            let by_given = estimate(left, given - given_start);
            horizon = Some(horizon.map_or(by_given, |other| other.min(by_given)));
        }
        horizon
    }

    /// Estimate and set the limits when `lrs_period` selections have passed since the last estimate (a tenth of it
    /// while limits hold), and discard the passive clauses beyond them. Maintenance is held back while its steps
    /// exceed a twentieth of the work since the first selection; its count stays, so it runs as soon as it may.
    pub(super) fn lrs_maintain(&mut self) {
        let Some(lrs) = self.lrs.as_ref() else {
            return;
        };
        let period = u64::from(self.options.lrs.period);
        let due = if lrs.bounds.is_some() {
            (period / 10).max(1)
        } else {
            period
        };
        if lrs.since < due {
            return;
        }
        let Some((work_start, _, _)) = lrs.start else {
            return;
        };
        let spent = self.work().saturating_sub(work_start);
        if u128::from(self.stats.lrs_steps) * u128::from(crate::work::LRS_STEP) * 20
            > u128::from(spent)
        {
            return;
        }
        let horizon = self.lrs_horizon();
        let lrs = self.lrs.as_mut().expect("limited resource state");
        lrs.since = 0;
        let Some(horizon) = horizon else {
            return;
        };
        self.stats.lrs_estimates += 1;
        self.stats.lrs_horizon = horizon;
        if horizon >= self.passive {
            lrs.bounds = None;
            return;
        }
        let (bounds, reached) = self.lrs_replay(horizon);
        if let Some(bounds) = &bounds {
            self.stats.lrs_limited += 1;
            if self.options.lrs.discard {
                self.lrs_discard(bounds, reached);
            }
        }
        self.lrs.as_mut().expect("limited resource state").bounds = bounds;
    }

    /// Replay `horizon` selections from the current passive set without changing it. Returns the bounds per layer,
    /// None when the replay reaches every passive clause, and the clauses it reached.
    pub(super) fn lrs_replay(&mut self, horizon: u64) -> (Option<Vec<Bound>>, Reached) {
        let layered = !self.layers.is_empty();
        let queues: Vec<(&VecDeque<Id>, &WeightQueue)> = if layered {
            self.layers
                .iter()
                .map(|(ages, weights)| (ages, weights))
                .collect()
        } else {
            vec![(&self.age_queue, &self.weight_queue)]
        };
        let mut replay = Replay {
            clauses: &self.clauses,
            reached: Reached::new(self.clauses.len()),
            steps: self.clauses.len().div_ceil(64) as u64,
        };
        let mut cursors: Vec<Cursor> = queues
            .into_iter()
            .map(|(ages, weights)| {
                replay.steps += weights.len() as u64;
                Cursor {
                    ages,
                    at: 0,
                    weights: weights.clone(),
                }
            })
            .collect();
        let mut left = horizon;
        let mut taken = 0u64;
        // `inputs_first`: these come before any age or weight pick.
        for &id in &self.input_queue {
            if left == 0 {
                break;
            }
            replay.steps += 1;
            if replay.waiting(id) {
                replay.reached.insert(id);
                taken += 1;
                left -= 1;
            }
        }
        let (age_ratio, weight_ratio) = (
            u64::from(self.options.age_ratio),
            u64::from(self.options.weight_ratio),
        );
        let cycle = age_ratio + weight_ratio;
        let bounds = if layered {
            self.layer_bounds.clone()
        } else {
            vec![1]
        };
        let picks = *bounds.last().expect("one bound per layer");
        let widest = cursors.len() - 1;
        let (mut pick, mut layer_pick) = (self.pick, self.layer_pick);
        // The widest layer holds every passive clause in both queues. Once the queues it picks from are used up the
        // replay has reached everything (`select` would find nothing either); the test also ends the loop should
        // the counts ever disagree with the queues.
        let drained = |cursor: &Cursor| {
            (age_ratio == 0 || cursor.at >= cursor.ages.len())
                && (weight_ratio == 0 || cursor.weights.is_empty())
        };
        let mut exhausted = false;
        while left > 0 {
            if taken >= self.passive || drained(&cursors[widest]) {
                exhausted = true;
                break;
            }
            let slot = layer_pick % picks;
            layer_pick += 1;
            let first = bounds
                .iter()
                .position(|&bound| slot < bound)
                .expect("slot below the last bound");
            let mut found = None;
            for cursor in &mut cursors[first..=widest] {
                let by_age = pick % cycle < age_ratio;
                pick += 1;
                found = if by_age {
                    replay.age(cursor, layered)
                } else {
                    replay.weight(cursor, layered)
                };
                if found.is_some() {
                    break;
                }
            }
            if let Some(id) = found {
                replay.reached.insert(id);
                taken += 1;
                left -= 1;
            }
        }
        let result = if exhausted || taken >= self.passive {
            None
        } else {
            Some(
                cursors
                    .iter_mut()
                    .map(|cursor| match replay.rest(cursor) {
                        (false, _) | (_, None) => Bound::Open,
                        (true, Some(_)) if weight_ratio == 0 => Bound::Closed,
                        (true, Some(weight)) => Bound::AtMost(weight),
                    })
                    .collect(),
            )
        };
        let Replay { reached, steps, .. } = replay;
        self.stats.lrs_steps += steps;
        (result, reached)
    }

    /// Delete every passive clause the replay did not reach and the bounds do not admit.
    fn lrs_discard(&mut self, bounds: &[Bound], mut seen: Reached) {
        let source = match self.layers.last() {
            Some((_, weights)) => weights,
            None => &self.weight_queue,
        };
        let mut steps = source.len() as u64;
        let mut doomed = Vec::new();
        for &Reverse((weight, id)) in source.iter() {
            if self.clauses[id as usize].state != State::Passive || seen.contains(id) {
                continue;
            }
            seen.insert(id);
            let admitted = if self.layers.is_empty() {
                bounds[0].admits(weight)
            } else {
                let feature = self.layer_feature(id);
                bounds
                    .iter()
                    .zip(&self.layer_cutoffs)
                    .any(|(bound, &cutoff)| feature <= cutoff && bound.admits(weight))
            };
            if !admitted {
                doomed.push(id);
            }
        }
        if doomed.is_empty() {
            self.stats.lrs_steps += steps;
            return;
        }
        doomed.sort_unstable();
        // A discarded clause keeps its literals, so that a later copy is dropped as a duplicate before it is stored
        // (as a copy of a passive clause would be) instead of being simplified and refused again.
        for &id in &doomed {
            self.clauses[id as usize].state = State::Deleted;
            self.passive -= 1;
        }
        #[cfg(test)]
        if let Some(lrs) = self.lrs.as_mut() {
            lrs.dropped.extend_from_slice(&doomed);
        }
        self.stats.lrs_discarded += doomed.len() as u64;
        // Remove the queue entries of the discarded clauses and no others. Plain selection spends a pick on each
        // stale entry it meets, so removing the stale entries of clauses already selected would shift the age and
        // weight picks. A discarded clause's entries lie beyond the replay's reach in every queue, so without them
        // every selection within the estimate is still the one the search without the strategy makes.
        let mut gone = Reached::new(self.clauses.len());
        for &id in &doomed {
            gone.insert(id);
        }
        let mut queues = vec![(&mut self.age_queue, &mut self.weight_queue)];
        queues.extend(
            self.layers
                .iter_mut()
                .map(|(ages, weights)| (ages, weights)),
        );
        for (ages, weights) in queues {
            steps += (ages.len() + weights.len()) as u64;
            ages.retain(|&id| !gone.contains(id));
            weights.retain(|&Reverse((_, id))| !gone.contains(id));
        }
        steps += self.input_queue.len() as u64;
        self.input_queue.retain(|&id| !gone.contains(id));
        self.stats.lrs_steps += steps;
    }
}
