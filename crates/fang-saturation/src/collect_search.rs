// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Storage recovery under memory pressure. The search keeps every clause it ever stored and every term it ever
//! interned, so pruning passive alone freed only the pruned clauses' literals: their records, their terms, their
//! duplicate-map entries and the records of discarded conclusions stayed. A collection drops every clause that no
//! later step reads, then every term that only dropped clauses held, and renumbers what is kept in its order.
//!
//! A clause is kept when the search can still read it: passive, active or once active (the indexes list it), new,
//! queued (selection skips a stale queue entry by its state, which a plain pick counts), named by the splitting state
//! or the given-clause trace, the empty clause, or a generating parent or proof ancestor of a kept clause. Both
//! renumberings keep relative order, so queues, index lists, weight ties, ground keys and the certificate read as
//! before, and no step depends on a term's number. The search after a collection therefore makes the same steps as
//! without it, with three exceptions. Without splitting, the duplicate map forgets dropped clauses, so a later copy
//! of one is stored and simplified again instead of being dropped. A dropped term that the search builds again counts
//! again in the work. The limited resource strategy's maintenance counts steps by the number of stored clauses.
//! Collection runs only under memory pressure, where the search would otherwise prune or stop: on its own only when
//! the records it may drop hold a quarter of the records' storage, and always after a prune. Its steps and a
//! prune's count as work (`Stats::relief_steps`), so a slice that relieves often reaches its work limit, not its
//! time cap.

use super::*;

/// The image of a dropped clause or term in a compaction map.
const DROPPED: u32 = u32::MAX;

/// Relief steps per passive clause when passive is pruned (its sort by weight and the queue filters).
const PRUNE_STEPS: u64 = 6;

impl Search<'_> {
    /// Under memory pressure: collect when the records it may drop hold a quarter of their storage
    /// (`Search::worth_collecting`), and with `prune_passive` prune the heavier half of passive (then collect again)
    /// when no collection ran or it gave back less than a quarter of the storage estimate. A collection that can drop
    /// little only costs time and memory of its own, so it is skipped. Once a collection on its own gave back too
    /// little, later reliefs prune first and collect once, which drops the same clauses for one collection's cost;
    /// every fourth relief tries the collection on its own again. The next relief is due after growth from what is
    /// left.
    pub(super) fn relieve(&mut self) {
        self.reliefs += 1;
        let mut weak = true;
        if self.worth_collecting()
            && (!self.options.prune_passive || !self.weak_collection || self.reliefs % 4 == 1)
        {
            let before = self.storage_bytes();
            self.collect();
            self.weak_collection = self.storage_bytes() > before / 4 * 3;
            weak = self.weak_collection;
        }
        if self.options.prune_passive && weak {
            // One more step per passive clause for each extra queue's filter.
            self.stats.relief_steps +=
                (PRUNE_STEPS + self.extra_queues.len() as u64) * self.passive;
            self.prune_passive();
            // A pruned clause also frees the ancestors only it kept, which no estimate sees, so a collection follows.
            self.collect();
        }
        self.pruned_at_bytes = self.storage_bytes();
        if let Some(limit) = self.limits.memory_kib
            && let Some(used) = resident_kib()
        {
            self.relieved_at = crate::portfolio::memory_pressure(used, limit);
        }
    }

    /// Whether new candidates hold at least a quarter of the records' and literals' part of the storage estimate.
    /// Candidates are the records a collection can drop (deleted, never active); new ones are those beyond what the
    /// last collection kept (proof ancestors and generating parents of kept clauses, queued clauses). One scan of
    /// the records, charged as half a step each.
    fn worth_collecting(&mut self) -> bool {
        self.stats.relief_steps += self.clauses.len() as u64 / 2;
        let store =
            crate::work::storage_bytes(0, self.clauses.len() as u64, self.store.len() as u64);
        self.candidate_bytes().saturating_sub(self.kept_candidates) >= store.div_ceil(4)
    }

    /// The storage estimate of the records that are deleted and were never active, with their literals.
    pub(super) fn candidate_bytes(&self) -> u64 {
        self.clauses
            .iter()
            .filter(|record| record.state == State::Deleted && record.activation == 0)
            .map(|record| crate::work::storage_bytes(0, 1, record.lits.len() as u64))
            .sum()
    }

    /// Drop the clauses no later step reads and the terms only they held, and renumber the rest in order.
    pub(super) fn collect(&mut self) {
        // The selection-feature trace names selected clauses by number; a training run keeps them all.
        if self.learning_trace.is_some() {
            return;
        }
        self.binds.clear();
        let visited =
            self.clauses.len() as u64 + self.bank.len() as u64 + self.store.live_len() as u64 / 3;
        let clauses = self.collect_clauses();
        let terms = self.collect_terms();
        self.index.remap(&clauses, &terms);
        if let Some(avatar) = self.avatar.as_mut() {
            avatar.remap(&clauses, &terms);
        }
        self.rebuild_seen(&clauses);
        self.kept_candidates = self.candidate_bytes();
        // A record or term visited is one step and a kept one four more, as it is moved and renumbered; three
        // literals are one step (`crate::work::RELIEF_STEP`).
        self.stats.relief_steps +=
            visited + 4 * (self.clauses.len() as u64 + self.bank.len() as u64);
        self.stats.collections += 1;
        self.stats.collected_clauses += clauses.iter().filter(|&&id| id == DROPPED).count() as u64;
        self.stats.collected_terms += terms.iter().filter(|&&id| id == DROPPED).count() as u64;
        // A conclusion under construction reads these buffers only after filling them.
        for buffer in &mut self.parent_lits {
            buffer.clear();
        }
        self.candidate_lits.clear();
        self.spare_lits.clear();
        self.position_buffer = crate::clause::PositionBuffer::default();
    }

    /// The clause half: mark, compact the store and renumber every clause number the search holds. Returns the map.
    fn collect_clauses(&mut self) -> Vec<Id> {
        let count = self.clauses.len();
        let mut live: Vec<bool> = self
            .clauses
            .iter()
            .map(|record| record.state != State::Deleted || record.activation != 0)
            .collect();
        let mut mark = |id: Id| live[id as usize] = true;
        self.age_queue.iter().for_each(|&id| mark(id));
        self.input_queue.iter().for_each(|&id| mark(id));
        self.weight_queue
            .iter()
            .for_each(|&Reverse((_, id))| mark(id));
        for (ages, weights) in &self.layers {
            ages.iter().for_each(|&id| mark(id));
            weights.iter().for_each(|&Reverse((_, id))| mark(id));
        }
        for queue in &self.extra_queues {
            queue.iter().for_each(|&Reverse((_, id))| mark(id));
        }
        self.given_trace.iter().for_each(|&id| mark(id));
        if let Some(found) = self.found {
            mark(found);
        }
        if let Some(avatar) = &self.avatar {
            avatar.roots(&mut mark);
        }
        // Parents are stored before their conclusions, so one pass from the last clause reaches every ancestor.
        for id in (0..count).rev() {
            if !live[id] {
                continue;
            }
            let (parents, parent_count) = self.clauses[id].rule.parent_array();
            for &parent in &parents[..parent_count] {
                live[parent as usize] = true;
            }
            match self.generating_parents.get(id) {
                Some(GeneratingParents::One(parent)) => live[*parent as usize] = true,
                Some(GeneratingParents::Two(left, right)) => {
                    live[*left as usize] = true;
                    live[*right as usize] = true;
                }
                _ => {}
            }
        }
        let mut map = vec![DROPPED; count];
        let mut kept: Id = 0;
        for (id, &keep) in live.iter().enumerate() {
            if keep {
                map[id] = kept;
                kept += 1;
            }
        }
        let renumber = |id: Id| map[id as usize];
        let mut index = 0;
        self.clauses.retain(|_| {
            index += 1;
            live[index - 1]
        });
        self.clauses.shrink_to_fit();
        for record in &mut self.clauses {
            record.rule.remap_parents(renumber);
        }
        if !self.generating_parents.is_empty() {
            let mut index = 0;
            self.generating_parents.retain(|_| {
                index += 1;
                live[index - 1]
            });
            self.generating_parents.shrink_to_fit();
            for parents in &mut self.generating_parents {
                *parents = match *parents {
                    GeneratingParents::Input => GeneratingParents::Input,
                    GeneratingParents::One(parent) => GeneratingParents::One(renumber(parent)),
                    GeneratingParents::Two(left, right) => {
                        GeneratingParents::Two(renumber(left), renumber(right))
                    }
                };
            }
        }
        self.store.compact(&mut self.clauses);
        let queue = |ages: &mut VecDeque<Id>| {
            for id in ages.iter_mut() {
                *id = renumber(*id);
            }
            ages.shrink_to_fit();
        };
        // The renumbering keeps order, so the heap order is kept and rebuilding it moves nothing.
        let heap = |weights: &mut BinaryHeap<Reverse<(u32, Id)>>| {
            let entries: Vec<Reverse<(u32, Id)>> = std::mem::take(weights)
                .into_vec()
                .into_iter()
                .map(|Reverse((weight, id))| Reverse((weight, renumber(id))))
                .collect();
            *weights = BinaryHeap::from(entries);
        };
        queue(&mut self.age_queue);
        queue(&mut self.input_queue);
        heap(&mut self.weight_queue);
        for (ages, weights) in &mut self.layers {
            queue(ages);
            heap(weights);
        }
        for extra in &mut self.extra_queues {
            let entries: Vec<Reverse<(u64, Id)>> = std::mem::take(extra)
                .into_vec()
                .into_iter()
                .map(|Reverse((key, id))| Reverse((key, renumber(id))))
                .collect();
            *extra = BinaryHeap::from(entries);
        }
        for list in [&mut self.active, &mut self.units, &mut self.given_trace] {
            for id in list.iter_mut() {
                *id = renumber(*id);
            }
        }
        self.found = self.found.map(renumber);
        #[cfg(test)]
        if let Some(lrs) = self.lrs.as_mut() {
            lrs.dropped.retain(|&id| map[id as usize] != DROPPED);
            lrs.dropped
                .iter_mut()
                .for_each(|id| *id = map[*id as usize]);
        }
        map
    }

    /// The term half: mark the terms of every kept clause and of the splitting state, compact the bank and renumber
    /// every term the search holds. Returns the map.
    fn collect_terms(&mut self) -> Vec<TermId> {
        let mut live = vec![false; self.bank.len()];
        let mut mark = |literal: Lit| match literal.atom {
            Atom::Pred(term) => live[term as usize] = true,
            Atom::Eq(left, right) => {
                live[left as usize] = true;
                live[right as usize] = true;
            }
        };
        for record in &self.clauses {
            self.store[record.lits]
                .iter()
                .for_each(|&literal| mark(literal));
        }
        if let Some(avatar) = &self.avatar {
            avatar.terms(&mut mark);
        }
        let map = self.bank.compact(&mut live);
        for record in &mut self.clauses {
            for literal in &mut self.store[record.lits] {
                *literal = crate::clause::remap_lit(*literal, &map);
            }
            if let Some(filter) = record.given.as_mut().and_then(|data| data.filter.as_mut()) {
                for list in &mut filter.positions {
                    for (_, at) in std::rc::Rc::make_mut(list).iter_mut() {
                        *at = map[*at as usize];
                    }
                }
            }
        }
        map
    }

    /// Rebuild the duplicate map from the kept clauses it named. Each key is the hash of its clause's literals,
    /// recomputed under the new term numbers.
    fn rebuild_seen(&mut self, clauses: &[Id]) {
        let mut named: Vec<Id> = self
            .seen
            .values()
            .map(|&id| clauses[id as usize])
            .filter(|&id| id != DROPPED && !self.clauses[id as usize].lits.is_empty())
            .collect();
        // Insert in clause order, so that the rebuilt map does not depend on the old map's layout.
        named.sort_unstable();
        // The old map goes first, so that both are never held at once.
        self.seen = FastMap::default();
        self.seen.reserve(named.len());
        for id in named {
            self.seen
                .insert(clause_hash(&self.store[self.clauses[id as usize].lits]), id);
        }
    }
}
