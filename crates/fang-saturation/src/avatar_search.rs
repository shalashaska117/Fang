// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The search side of AVATAR splitting: dependency sets of stored clauses, splitting of new clauses, conflict
//! clauses, and following each minimized SAT model by freezing the clauses that depend on a name literal it no
//! longer asserts and reinstating them when all their dependencies are asserted again. Simplifications that
//! delete a clause use only clauses whose dependencies are a subset of its own, so a deletion never outlives its
//! reason.

use super::*;
use crate::avatar::{Source, Split};
use crate::avatar_sat::{self, Answer, Lit as SatLit};

impl Search<'_> {
    /// The dependency set number a conclusion of `rule` gets: the union of its parents' sets, or the name of a
    /// component clause.
    fn rule_dependencies<P, I>(avatar: &mut crate::avatar::Avatar, rule: &Rule<P, I>) -> u32 {
        match rule {
            Rule::Component { name } => avatar.intern(vec![*name]),
            _ => {
                let (parents, count) = rule.parent_array();
                avatar.union_of(&parents[..count])
            }
        }
    }

    /// Record the dependency set of the clause just stored.
    pub(super) fn avatar_register(&mut self, id: Id) {
        let avatar = self.avatar.as_mut().expect("avatar state");
        let set = Self::rule_dependencies(avatar, &self.clauses[id as usize].rule);
        avatar.register(id, set);
    }

    /// Whether `small` may delete or rewrite `large`: always without splitting, else when its dependencies are
    /// a subset of those of `large`.
    pub(super) fn dependencies_within(&self, small: Id, large: Id) -> bool {
        match &self.avatar {
            None => true,
            Some(avatar) => avatar.subset(avatar.deps[small as usize], avatar.deps[large as usize]),
        }
    }

    /// Whether the clause depends on some name literal.
    pub(super) fn is_conditional(&self, id: Id) -> bool {
        self.avatar
            .as_ref()
            .is_some_and(|avatar| avatar.deps[id as usize] != 0)
    }

    fn live(&self, id: Id) -> bool {
        matches!(
            self.clauses[id as usize].state,
            State::Passive | State::Active
        )
    }

    /// The duplicate test with splitting: a live stored clause with the same literals and no more dependencies.
    pub(super) fn avatar_duplicate(
        &mut self,
        lits: &[Lit],
        rule: Option<&Rule>,
        id: Option<Id>,
    ) -> bool {
        let Some(&other) = self.seen.get(&clause_hash(lits)) else {
            return false;
        };
        if Some(other) == id
            || !self.live(other)
            || &self.store[self.clauses[other as usize].lits] != lits
        {
            return false;
        }
        let set = match (rule, id) {
            (_, Some(id)) => self.avatar.as_ref().expect("avatar state").deps[id as usize],
            (Some(rule), None) => {
                Self::rule_dependencies(self.avatar.as_mut().expect("avatar state"), rule)
            }
            (None, None) => 0,
        };
        let avatar = self.avatar.as_ref().expect("avatar state");
        avatar.subset(avatar.deps[other as usize], set)
    }

    /// Remember `id` as the representative of its literals unless a live clause already is.
    pub(super) fn avatar_remember(&mut self, id: Id) {
        let hash = clause_hash(&self.store[self.clauses[id as usize].lits]);
        let keep = self.seen.get(&hash).is_some_and(|&other| self.live(other));
        if !keep {
            self.seen.insert(hash, id);
        }
    }

    /// An empty clause under a nonempty dependency set: the negated set becomes a SAT clause.
    pub(super) fn avatar_conflict(&mut self, id: Id) {
        self.clauses[id as usize].state = State::Deleted;
        let avatar = self.avatar.as_mut().expect("avatar state");
        let set = avatar.deps[id as usize];
        let literals: Vec<SatLit> = avatar.sets[set as usize]
            .iter()
            .map(|&literal| avatar_sat::negate(literal))
            .collect();
        avatar.add(&literals, Source::Conflict(id));
        avatar.counters.conflicts += 1;
    }

    /// Replace a clause with two or more variable-disjoint components by a SAT clause over their names.
    /// Returns false when the clause stays as it is.
    pub(super) fn avatar_split(&mut self, id: Id) -> bool {
        let lits = self.lits(id);
        if lits.len() < 2 {
            return false;
        }
        let mut root: Vec<usize> = (0..lits.len()).collect();
        fn find(root: &mut [usize], mut at: usize) -> usize {
            while root[at] != at {
                root[at] = root[root[at]];
                at = root[at];
            }
            at
        }
        let mut owner: HashMap<u32, usize> = HashMap::new();
        let mut variables = Vec::new();
        for (index, literal) in lits.iter().enumerate() {
            variables.clear();
            let (left, right) = crate::clause::atom_terms(literal.atom);
            self.bank.collect_vars(left, &mut variables);
            if let Some(right) = right {
                self.bank.collect_vars(right, &mut variables);
            }
            for &variable in &variables {
                match owner.get(&variable) {
                    Some(&other) => {
                        let (a, b) = (find(&mut root, index), find(&mut root, other));
                        if a != b {
                            root[a.max(b)] = a.min(b);
                        }
                    }
                    None => {
                        owner.insert(variable, index);
                    }
                }
            }
        }
        let mut parts: Vec<Vec<u16>> = Vec::new();
        let mut group_of: HashMap<usize, usize> = HashMap::new();
        for index in 0..lits.len() {
            let top = find(&mut root, index);
            let group = *group_of.entry(top).or_insert_with(|| {
                parts.push(Vec::new());
                parts.len() - 1
            });
            parts[group].push(index as u16);
        }
        if parts.len() < 2 {
            return false;
        }
        let (goal, level) = {
            let record = &self.clauses[id as usize];
            (record.goal, record.level)
        };
        let mut components = Vec::with_capacity(parts.len());
        for part in &parts {
            self.binds.clear();
            let mut renamer = Renamer::new();
            let component: Vec<Lit> = part
                .iter()
                .map(|&index| self.instance(lits[index as usize], 0, &mut renamer))
                .collect();
            let ground = (component.len() == 1 && renamer.next == 0).then_some(component[0].atom);
            components.push((component.into_boxed_slice(), ground));
        }
        self.binds.clear();
        let avatar = self.avatar.as_mut().expect("avatar state");
        let names: Vec<SatLit> = components
            .into_iter()
            .map(|(component, ground)| avatar.name_of(component, ground, goal, level))
            .collect();
        let mut clause: Vec<SatLit> = names.clone();
        clause.extend(
            avatar.sets[avatar.deps[id as usize] as usize]
                .iter()
                .map(|&literal| avatar_sat::negate(literal)),
        );
        clause.sort_unstable();
        clause.dedup();
        if clause
            .windows(2)
            .any(|pair| pair[1] == avatar_sat::negate(pair[0]))
        {
            avatar.counters.skipped_tautological += 1;
            return false;
        }
        // The same split clause again: its SAT clause already stands for it.
        if avatar.present(&clause) {
            avatar.counters.repeated_splits += 1;
            self.clauses[id as usize].state = State::Deleted;
            return true;
        }
        for &name in &names {
            avatar.mark_seen(name);
        }
        avatar.counters.splits += 1;
        avatar.counters.split_components += parts.len() as u64;
        let guard = avatar.deps[id as usize];
        let index = avatar.push_split(Split {
            clause: id,
            names,
            parts,
            guard,
        });
        avatar.add(&clause, Source::Split(index));
        self.clauses[id as usize].state = State::Deleted;
        true
    }

    /// Solve the split clauses and follow the assignment. Returns a stop when the search must end.
    pub(super) fn avatar_follow(&mut self) -> Option<Stop> {
        let deadline = self.limits.deadline;
        let avatar = self.avatar.as_mut().expect("avatar state");
        avatar.dirty = false;
        match avatar.solve(deadline) {
            Answer::Unsatisfiable => return Some(Stop::SplitRefutation),
            Answer::Stopped => return Some(Stop::Time),
            Answer::Satisfiable => {}
        }
        // Only the minimized model is asserted; a name it leaves open retracts its component.
        let asserted = avatar.minimized();
        let mut now_false = Vec::new();
        let mut now_true = Vec::new();
        for (index, &value) in asserted.iter().enumerate() {
            let old = avatar.model[index];
            if old == value {
                continue;
            }
            let literal = |positive: bool| {
                if positive {
                    avatar_sat::positive(index as u32)
                } else {
                    avatar_sat::negative(index as u32)
                }
            };
            if let Some(old) = old {
                now_false.push(literal(old));
                avatar.counters.flips += 1;
            }
            if let Some(value) = value {
                now_true.push(literal(value));
            }
        }
        avatar.model = asserted;
        for literal in now_false {
            self.freeze_dependents(literal);
        }
        for literal in now_true {
            self.reinstate_dependents(literal);
        }
        // Components first asserted now, including a name side first used while its literal was already true.
        let avatar = self.avatar.as_ref().expect("avatar state");
        let missing: Vec<SatLit> = (0..avatar.names.len() as u32)
            .filter_map(|index| {
                let value = avatar.model[index as usize]?;
                let side = usize::from(!value);
                let name = &avatar.names[index as usize];
                (name.seen[side] && name.component[side].is_none()).then(|| {
                    if value {
                        avatar_sat::positive(index)
                    } else {
                        avatar_sat::negative(index)
                    }
                })
            })
            .collect();
        for literal in missing {
            if let Some(stop) = self.assert_component(literal) {
                return Some(stop);
            }
        }
        None
    }

    fn freeze_dependents(&mut self, literal: SatLit) {
        let avatar = self.avatar.as_mut().expect("avatar state");
        let ids = std::mem::take(&mut avatar.dependents[literal as usize]);
        let mut active_removed = false;
        for &id in &ids {
            if avatar.frozen[id as usize] {
                continue;
            }
            let record = &mut self.clauses[id as usize];
            match record.state {
                State::Passive => self.passive -= 1,
                State::Active => active_removed = true,
                _ => continue,
            }
            record.state = State::Deleted;
            avatar.frozen[id as usize] = true;
            avatar.counters.frozen += 1;
        }
        avatar.dependents[literal as usize] = ids;
        if active_removed {
            let clauses = &self.clauses;
            self.active
                .retain(|&id| clauses[id as usize].state == State::Active);
            self.units
                .retain(|&id| clauses[id as usize].state == State::Active);
            self.active_dead = 0;
        }
    }

    fn reinstate_dependents(&mut self, literal: SatLit) {
        let avatar = self.avatar.as_mut().expect("avatar state");
        let ids = std::mem::take(&mut avatar.dependents[literal as usize]);
        let mut back = Vec::new();
        for &id in &ids {
            if !avatar.frozen[id as usize] {
                continue;
            }
            let set = avatar.deps[id as usize];
            if avatar.sets[set as usize]
                .iter()
                .all(|&other| avatar.literal_true(other))
            {
                avatar.frozen[id as usize] = false;
                avatar.counters.unfrozen += 1;
                back.push(id);
            }
        }
        avatar.dependents[literal as usize] = ids;
        for id in back {
            self.enqueue(id);
        }
    }

    /// Create and admit the component clause of a name literal asserted for the first time.
    fn assert_component(&mut self, literal: SatLit) -> Option<Stop> {
        let avatar = self.avatar.as_mut().expect("avatar state");
        let index = avatar_sat::variable(literal) as usize;
        let side = (literal & 1) as usize;
        let name = &avatar.names[index];
        let (goal, level) = (name.goal, name.level);
        let lits: Vec<Lit> = if side == 0 {
            name.lits.to_vec()
        } else {
            vec![Lit {
                positive: false,
                atom: name.lits[0].atom,
            }]
        };
        avatar.counters.components_created += 1;
        let id = self.try_push(lits, Rule::Component { name: literal })?;
        {
            let record = &mut self.clauses[id as usize];
            record.goal = goal;
            record.level = level;
        }
        self.avatar.as_mut().expect("avatar state").names[index].component[side] = Some(id);
        if self.admit(id) {
            return Some(Stop::Proof(self.found.expect("empty clause")));
        }
        self.interrupted
    }

    pub fn avatar_json(&self) -> Option<String> {
        self.avatar.as_ref().map(|avatar| avatar.json())
    }
}
