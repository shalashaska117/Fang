// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Incremental CDCL over the split atoms of AVATAR, adapted from the model finder's solver
//! (crates/fang-models/src/sat.rs): two watched literals, first-UIP learning, VSIDS on a binary heap, phase
//! saving and Luby restarts. Unlike that solver it adds variables and clauses between calls, and it records how
//! every learned clause and every unit fixed at level 0 was resolved, so that an unsatisfiable answer comes with
//! a resolution refutation. Learned clauses are neither minimized nor deleted, so each recorded chain resolves to
//! exactly the clause it names.

use std::time::Instant;

/// A literal: variable `v` is `2v` (positive) or `2v + 1` (negative).
pub type Lit = u32;

pub fn positive(variable: u32) -> Lit {
    variable << 1
}

pub fn negative(variable: u32) -> Lit {
    (variable << 1) | 1
}

pub fn variable(literal: Lit) -> u32 {
    literal >> 1
}

pub fn negate(literal: Lit) -> Lit {
    literal ^ 1
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Satisfiable,
    Unsatisfiable,
    /// The deadline was reached.
    Stopped,
}

/// How a stored clause arose.
#[derive(Clone, Debug)]
pub enum Origin {
    /// Added by the caller with this tag.
    Input(u32),
    /// Resolved from `chain`, in order (each step on its unique clashing variable), then from the level-0 units
    /// of `zeros`.
    Learned { chain: Vec<u32>, zeros: Vec<u32> },
}

/// One antecedent of a resolution chain in a refutation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Antecedent {
    Clause(u32),
    /// The unit clause of a variable fixed at level 0.
    Unit(u32),
}

#[derive(Clone, Copy)]
struct Watch {
    clause: u32,
    blocker: Lit,
}

const UNASSIGNED: i8 = 0;
const NO_REASON: u32 = u32::MAX;

#[derive(Default)]
pub struct Solver {
    clauses: Vec<Vec<Lit>>,
    origins: Vec<Origin>,
    watches: Vec<Vec<Watch>>,
    value: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    phase: Vec<bool>,
    activity: Vec<f64>,
    heap: Vec<u32>,
    position: Vec<u32>,
    trail: Vec<Lit>,
    limits: Vec<usize>,
    head: usize,
    increment: f64,
    seen: Vec<bool>,
    zero_seen: Vec<bool>,
    /// A clause false at level 0, once the clause set is known unsatisfiable.
    final_conflict: Option<u32>,
    /// The last satisfying assignment.
    model: Vec<bool>,
    pub conflicts: u64,
    pub decisions: u64,
    pub propagations: u64,
}

impl Solver {
    pub fn new() -> Self {
        Solver {
            increment: 1.0,
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub fn variables(&self) -> u32 {
        self.value.len() as u32
    }

    pub fn clause_count(&self) -> usize {
        self.clauses.len()
    }

    #[cfg(test)]
    pub fn literals(&self, clause: u32) -> &[Lit] {
        &self.clauses[clause as usize]
    }

    pub fn origin(&self, clause: u32) -> &Origin {
        &self.origins[clause as usize]
    }

    pub fn new_variable(&mut self) -> u32 {
        let index = self.value.len() as u32;
        self.value.push(UNASSIGNED);
        self.level.push(0);
        self.reason.push(NO_REASON);
        self.phase.push(false);
        self.activity.push(0.0);
        self.position.push(u32::MAX);
        self.seen.push(false);
        self.zero_seen.push(false);
        self.model.push(false);
        self.watches.push(Vec::new());
        self.watches.push(Vec::new());
        self.heap_insert(index);
        index
    }

    /// The value of a variable in the last satisfying assignment.
    pub fn model_value(&self, index: u32) -> bool {
        self.model[index as usize]
    }

    fn literal_value(&self, literal: Lit) -> i8 {
        let value = self.value[variable(literal) as usize];
        if literal & 1 == 1 { -value } else { value }
    }

    fn decision_level(&self) -> u32 {
        self.limits.len() as u32
    }

    fn heap_less(&self, left: u32, right: u32) -> bool {
        self.activity[left as usize] > self.activity[right as usize]
    }

    fn heap_up(&mut self, mut index: usize) {
        let item = self.heap[index];
        while index > 0 {
            let parent = (index - 1) / 2;
            if !self.heap_less(item, self.heap[parent]) {
                break;
            }
            self.heap[index] = self.heap[parent];
            self.position[self.heap[index] as usize] = index as u32;
            index = parent;
        }
        self.heap[index] = item;
        self.position[item as usize] = index as u32;
    }

    fn heap_down(&mut self, mut index: usize) {
        let item = self.heap[index];
        loop {
            let left = 2 * index + 1;
            if left >= self.heap.len() {
                break;
            }
            let right = left + 1;
            let child =
                if right < self.heap.len() && self.heap_less(self.heap[right], self.heap[left]) {
                    right
                } else {
                    left
                };
            if !self.heap_less(self.heap[child], item) {
                break;
            }
            self.heap[index] = self.heap[child];
            self.position[self.heap[index] as usize] = index as u32;
            index = child;
        }
        self.heap[index] = item;
        self.position[item as usize] = index as u32;
    }

    fn heap_insert(&mut self, item: u32) {
        if self.position[item as usize] != u32::MAX {
            return;
        }
        self.heap.push(item);
        let index = self.heap.len() - 1;
        self.position[item as usize] = index as u32;
        self.heap_up(index);
    }

    fn heap_pop(&mut self) -> Option<u32> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().expect("nonempty heap");
        self.position[top as usize] = u32::MAX;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.position[last as usize] = 0;
            self.heap_down(0);
        }
        Some(top)
    }

    fn bump(&mut self, index: usize) {
        self.activity[index] += self.increment;
        if self.activity[index] > 1e100 {
            for value in &mut self.activity {
                *value *= 1e-100;
            }
            self.increment *= 1e-100;
        }
        let position = self.position[index];
        if position != u32::MAX {
            self.heap_up(position as usize);
        }
    }

    fn assign(&mut self, literal: Lit, reason: u32) {
        let index = variable(literal) as usize;
        self.value[index] = if literal & 1 == 0 { 1 } else { -1 };
        self.level[index] = self.decision_level();
        self.reason[index] = reason;
        self.trail.push(literal);
    }

    fn push(&mut self, literals: Vec<Lit>, origin: Origin) -> u32 {
        let index = self.clauses.len() as u32;
        self.clauses.push(literals);
        self.origins.push(origin);
        index
    }

    /// Watch the first two literals of a stored clause.
    fn attach(&mut self, clause: u32) {
        let literals = &self.clauses[clause as usize];
        let (first, second) = (literals[0], literals[1]);
        self.watches[negate(first) as usize].push(Watch {
            clause,
            blocker: second,
        });
        self.watches[negate(second) as usize].push(Watch {
            clause,
            blocker: first,
        });
    }

    /// Add a clause between searches; returns its number. Duplicate literals are merged; the caller never adds a
    /// clause with complementary literals.
    pub fn add_clause(&mut self, input: &[Lit], tag: u32) -> u32 {
        self.backtrack(0);
        let mut literals: Vec<Lit> = input.to_vec();
        literals.sort_unstable();
        literals.dedup();
        debug_assert!(literals.windows(2).all(|pair| pair[1] != negate(pair[0])));
        // Literals still open come first, so two of them are watched; literals false at level 0 stay in the
        // clause for the refutation.
        literals.sort_by_key(|&literal| self.literal_value(literal) == -1);
        let open = literals
            .iter()
            .filter(|&&literal| self.literal_value(literal) == UNASSIGNED)
            .count();
        let satisfied = literals
            .iter()
            .any(|&literal| self.literal_value(literal) == 1);
        let clause = self.push(literals, Origin::Input(tag));
        if self.final_conflict.is_some() || satisfied {
            return clause;
        }
        match open {
            0 => self.final_conflict = Some(clause),
            1 => {
                let literal = self.clauses[clause as usize][0];
                self.assign(literal, clause);
                if let Some(conflict) = self.propagate() {
                    self.final_conflict = Some(conflict);
                }
            }
            _ => self.attach(clause),
        }
        clause
    }

    /// Unit propagation; returns a conflicting clause.
    fn propagate(&mut self) -> Option<u32> {
        while self.head < self.trail.len() {
            let literal = self.trail[self.head];
            self.head += 1;
            self.propagations += 1;
            let mut watchers = std::mem::take(&mut self.watches[literal as usize]);
            let false_literal = negate(literal);
            let mut keep = 0;
            let mut conflict = None;
            let mut index = 0;
            while index < watchers.len() {
                let watch = watchers[index];
                index += 1;
                if self.literal_value(watch.blocker) == 1 {
                    watchers[keep] = watch;
                    keep += 1;
                    continue;
                }
                let clause = watch.clause as usize;
                if self.clauses[clause][0] == false_literal {
                    self.clauses[clause].swap(0, 1);
                }
                let first = self.clauses[clause][0];
                if first != watch.blocker && self.literal_value(first) == 1 {
                    watchers[keep] = Watch {
                        clause: watch.clause,
                        blocker: first,
                    };
                    keep += 1;
                    continue;
                }
                let mut moved = false;
                for other in 2..self.clauses[clause].len() {
                    let candidate = self.clauses[clause][other];
                    if self.literal_value(candidate) != -1 {
                        self.clauses[clause].swap(1, other);
                        self.watches[negate(candidate) as usize].push(Watch {
                            clause: watch.clause,
                            blocker: first,
                        });
                        moved = true;
                        break;
                    }
                }
                if moved {
                    continue;
                }
                watchers[keep] = Watch {
                    clause: watch.clause,
                    blocker: first,
                };
                keep += 1;
                if self.literal_value(first) == -1 {
                    conflict = Some(watch.clause);
                    while index < watchers.len() {
                        watchers[keep] = watchers[index];
                        keep += 1;
                        index += 1;
                    }
                    break;
                }
                self.assign(first, watch.clause);
            }
            watchers.truncate(keep);
            self.watches[literal as usize] = watchers;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    /// First-UIP analysis without minimization. Returns the learned clause (asserting literal first), the
    /// backjump level, the resolution chain and the level-0 variables resolved away at its end.
    fn analyze(&mut self, mut conflict: u32) -> (Vec<Lit>, u32, Vec<u32>, Vec<u32>) {
        let mut learnt: Vec<Lit> = vec![0];
        let mut chain = vec![conflict];
        let mut zeros = Vec::new();
        let mut pending = 0;
        let mut index = self.trail.len();
        let mut literal: Option<Lit> = None;
        let current = self.decision_level();
        loop {
            for position in 0..self.clauses[conflict as usize].len() {
                let other = self.clauses[conflict as usize][position];
                if Some(other) == literal {
                    continue;
                }
                let index = variable(other) as usize;
                if self.level[index] == 0 {
                    if !self.zero_seen[index] {
                        self.zero_seen[index] = true;
                        zeros.push(index as u32);
                    }
                } else if !self.seen[index] {
                    self.seen[index] = true;
                    self.bump(index);
                    if self.level[index] >= current {
                        pending += 1;
                    } else {
                        learnt.push(other);
                    }
                }
            }
            loop {
                index -= 1;
                if self.seen[variable(self.trail[index]) as usize] {
                    break;
                }
            }
            let next = self.trail[index];
            self.seen[variable(next) as usize] = false;
            pending -= 1;
            if pending == 0 {
                learnt[0] = negate(next);
                break;
            }
            literal = Some(next);
            conflict = self.reason[variable(next) as usize];
            chain.push(conflict);
        }
        for &other in &learnt[1..] {
            self.seen[variable(other) as usize] = false;
        }
        for &zero in &zeros {
            self.zero_seen[zero as usize] = false;
        }
        let mut level = 0;
        if learnt.len() > 1 {
            let mut best = 1;
            for position in 2..learnt.len() {
                if self.level[variable(learnt[position]) as usize]
                    > self.level[variable(learnt[best]) as usize]
                {
                    best = position;
                }
            }
            learnt.swap(1, best);
            level = self.level[variable(learnt[1]) as usize];
        }
        (learnt, level, chain, zeros)
    }

    fn backtrack(&mut self, level: u32) {
        if self.decision_level() <= level {
            return;
        }
        let limit = self.limits[level as usize];
        for position in (limit..self.trail.len()).rev() {
            let literal = self.trail[position];
            let index = variable(literal) as usize;
            self.phase[index] = literal & 1 == 0;
            self.value[index] = UNASSIGNED;
            self.reason[index] = NO_REASON;
            self.heap_insert(index as u32);
        }
        self.trail.truncate(limit);
        self.head = limit;
        self.limits.truncate(level as usize);
    }

    fn luby(mut index: u64) -> u64 {
        let mut size = 1u64;
        let mut sequence = 0u32;
        while size < index + 1 {
            sequence += 1;
            size = 2 * size + 1;
        }
        while size - 1 != index {
            size = (size - 1) >> 1;
            sequence -= 1;
            index %= size;
        }
        1u64 << sequence
    }

    /// Search for an assignment satisfying every clause added so far.
    pub fn solve(&mut self, deadline: Option<Instant>) -> Answer {
        self.backtrack(0);
        if self.final_conflict.is_some() {
            return Answer::Unsatisfiable;
        }
        if let Some(conflict) = self.propagate() {
            self.final_conflict = Some(conflict);
            return Answer::Unsatisfiable;
        }
        let mut restart = 0u64;
        loop {
            let budget = 100 * Self::luby(restart);
            restart += 1;
            let mut conflicts = 0u64;
            loop {
                if let Some(conflict) = self.propagate() {
                    self.conflicts += 1;
                    conflicts += 1;
                    if self.decision_level() == 0 {
                        self.final_conflict = Some(conflict);
                        return Answer::Unsatisfiable;
                    }
                    let (learnt, level, chain, zeros) = self.analyze(conflict);
                    self.backtrack(level);
                    let asserting = learnt[0];
                    let unit = learnt.len() == 1;
                    let clause = self.push(learnt, Origin::Learned { chain, zeros });
                    if !unit {
                        self.attach(clause);
                    }
                    self.assign(asserting, clause);
                    self.increment /= 0.95;
                    if self.conflicts.is_multiple_of(256)
                        && deadline.is_some_and(|end| Instant::now() >= end)
                    {
                        self.backtrack(0);
                        return Answer::Stopped;
                    }
                } else {
                    if conflicts >= budget {
                        self.backtrack(0);
                        break;
                    }
                    let mut next = None;
                    while let Some(candidate) = self.heap_pop() {
                        if self.value[candidate as usize] == UNASSIGNED {
                            next = Some(candidate);
                            break;
                        }
                    }
                    let Some(index) = next else {
                        for (slot, &value) in self.model.iter_mut().zip(&self.value) {
                            *slot = value > 0;
                        }
                        return Answer::Satisfiable;
                    };
                    self.decisions += 1;
                    if self.decisions.is_multiple_of(4096)
                        && deadline.is_some_and(|end| Instant::now() >= end)
                    {
                        self.backtrack(0);
                        return Answer::Stopped;
                    }
                    self.limits.push(self.trail.len());
                    let literal = if self.phase[index as usize] {
                        positive(index)
                    } else {
                        negative(index)
                    };
                    self.assign(literal, NO_REASON);
                }
            }
        }
    }

    /// The chain that derives `of`: its first clause, then the antecedents resolved with it in order.
    pub fn derivation(&self, of: Antecedent) -> Vec<Antecedent> {
        match of {
            Antecedent::Clause(clause) => match &self.origins[clause as usize] {
                Origin::Input(_) => vec![of],
                Origin::Learned { chain, zeros } => chain
                    .iter()
                    .map(|&clause| Antecedent::Clause(clause))
                    .chain(zeros.iter().map(|&zero| Antecedent::Unit(zero)))
                    .collect(),
            },
            Antecedent::Unit(index) => {
                let reason = self.reason[index as usize];
                debug_assert!(self.level[index as usize] == 0 && reason != NO_REASON);
                let mut out = vec![Antecedent::Clause(reason)];
                for &literal in &self.clauses[reason as usize] {
                    if variable(literal) != index {
                        out.push(Antecedent::Unit(variable(literal)));
                    }
                }
                out
            }
        }
    }

    /// The literal a level-0 unit states.
    #[cfg(test)]
    pub fn unit_literal(&self, index: u32) -> Lit {
        if self.value[index as usize] > 0 {
            positive(index)
        } else {
            negative(index)
        }
    }

    /// The chain closing the refutation: the final conflict, then the units of all its variables.
    pub fn refutation(&self) -> Option<Vec<Antecedent>> {
        let conflict = self.final_conflict?;
        let mut out = vec![Antecedent::Clause(conflict)];
        let mut variables: Vec<u32> = self.clauses[conflict as usize]
            .iter()
            .map(|&literal| variable(literal))
            .collect();
        variables.sort_unstable();
        variables.dedup();
        out.extend(variables.into_iter().map(Antecedent::Unit));
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeSet, HashMap};

    fn brute(variables: u32, clauses: &[Vec<Lit>]) -> bool {
        (0u64..1 << variables).any(|bits| {
            clauses.iter().all(|clause| {
                clause.iter().any(|&literal| {
                    let value = bits >> (literal >> 1) & 1 == 1;
                    if literal & 1 == 0 { value } else { !value }
                })
            })
        })
    }

    fn resolve(left: &BTreeSet<Lit>, right: &BTreeSet<Lit>) -> BTreeSet<Lit> {
        let clashes: Vec<Lit> = left
            .iter()
            .copied()
            .filter(|&literal| right.contains(&negate(literal)))
            .collect();
        assert_eq!(clashes.len(), 1, "{left:?} {right:?}");
        let pivot = clashes[0];
        left.iter()
            .copied()
            .filter(|&literal| literal != pivot)
            .chain(
                right
                    .iter()
                    .copied()
                    .filter(|&literal| literal != negate(pivot)),
            )
            .collect()
    }

    /// Replay a recorded derivation as set resolution; every stored clause must come out as stored.
    fn derived(
        solver: &Solver,
        of: Antecedent,
        memo: &mut HashMap<Antecedent, BTreeSet<Lit>>,
    ) -> BTreeSet<Lit> {
        if let Some(found) = memo.get(&of) {
            return found.clone();
        }
        let chain = solver.derivation(of);
        let result = if chain == [of] {
            solver
                .literals(match of {
                    Antecedent::Clause(clause) => clause,
                    Antecedent::Unit(_) => unreachable!("units are derived"),
                })
                .iter()
                .copied()
                .collect()
        } else {
            let mut current = derived(solver, chain[0], memo);
            for &next in &chain[1..] {
                let other = derived(solver, next, memo);
                current = resolve(&current, &other);
            }
            current
        };
        match of {
            Antecedent::Clause(clause) => {
                let stored: BTreeSet<Lit> = solver.literals(clause).iter().copied().collect();
                assert_eq!(result, stored);
            }
            Antecedent::Unit(index) => {
                assert_eq!(result, BTreeSet::from([solver.unit_literal(index)]));
            }
        }
        memo.insert(of, result.clone());
        result
    }

    #[test]
    fn incremental_answers_and_refutations_agree_with_brute_force() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for round in 0..400 {
            let variables = 3 + (round % 10) as u32;
            let mut solver = Solver::new();
            let mut clauses: Vec<Vec<Lit>> = Vec::new();
            let count = (variables as u64 * (2 + next() % 4)) as usize;
            for step in 0..count {
                // Variables arrive while clauses are added, as split atoms do.
                while solver.variables() < variables.min(2 + step as u32) {
                    solver.new_variable();
                }
                let width = 1 + (next() % 3) as usize;
                let mut clause: Vec<Lit> = (0..width)
                    .map(|_| {
                        ((next() % solver.variables() as u64) as u32) << 1 | (next() & 1) as u32
                    })
                    .collect();
                clause.sort_unstable();
                clause.dedup();
                if clause.windows(2).any(|pair| pair[1] == negate(pair[0])) {
                    continue;
                }
                solver.add_clause(&clause, step as u32);
                clauses.push(clause);
                if step % 3 == 0 {
                    let answer = solver.solve(None);
                    let used = solver.variables();
                    assert_eq!(answer == Answer::Satisfiable, brute(used, &clauses));
                    if answer == Answer::Satisfiable {
                        for clause in &clauses {
                            assert!(clause.iter().any(|&literal| {
                                solver.model_value(literal >> 1) == (literal & 1 == 0)
                            }));
                        }
                    }
                }
            }
            while solver.variables() < variables {
                solver.new_variable();
            }
            let answer = solver.solve(None);
            assert_eq!(answer == Answer::Satisfiable, brute(variables, &clauses));
            if answer == Answer::Unsatisfiable {
                let chain = solver.refutation().expect("refutation");
                let mut memo = HashMap::new();
                let mut current = derived(&solver, chain[0], &mut memo);
                for &next in &chain[1..] {
                    let other = derived(&solver, next, &mut memo);
                    current = resolve(&current, &other);
                }
                assert!(current.is_empty());
            }
        }
    }
}
