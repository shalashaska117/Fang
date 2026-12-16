// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! AVATAR splitting state (`avatar=on`, experimental). A clause whose literals fall into two or more
//! variable-disjoint components is replaced by a propositional clause over component names; a SAT solver picks
//! which components the first-order search asserts. Every clause carries the set of name literals it depends
//! on, and an empty clause with a nonempty set becomes a propositional conflict clause. A refutation found this
//! way is written as a version-9 certificate (see `avatar_proof.rs`).

use crate::avatar_sat::{self, Answer, Lit as SatLit, Solver};
use crate::clause::{Atom, Id, Lit, remap_atom, remap_lit};
use crate::stats::Json;
use std::collections::{HashMap, HashSet, VecDeque};

/// A component name: the definition body and where it was asserted.
pub(crate) struct Name {
    /// The component, variables numbered by first occurrence; for a ground name the positive literal.
    pub lits: Box<[Lit]>,
    pub ground: bool,
    /// Whether the positive and the negative name literal have stood for a component of a split clause.
    pub seen: [bool; 2],
    /// The component clause asserted under the positive and the negative name literal, once created.
    pub component: [Option<Id>; 2],
    pub goal: bool,
    pub level: u32,
}

/// A clause replaced by its components.
pub(crate) struct Split {
    pub clause: Id,
    /// The name literal of each component, in the order of the components' first literals.
    pub names: Vec<SatLit>,
    /// The literal positions of each component in the split clause.
    pub parts: Vec<Vec<u16>>,
    /// The dependency set of the split clause: its components are needed only when all of it is asserted.
    pub guard: u32,
}

/// What a SAT input clause stands for.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Source {
    Split(u32),
    /// An empty first-order clause under a nonempty dependency set.
    Conflict(Id),
}

#[derive(Default)]
pub(crate) struct Counters {
    pub splits: u64,
    pub split_components: u64,
    pub skipped_tautological: u64,
    /// Split clauses whose SAT clause was already present; the clause is dropped without a new SAT clause.
    pub repeated_splits: u64,
    pub conflicts: u64,
    pub sat_calls: u64,
    pub sat_ms: u64,
    pub components_created: u64,
    pub frozen: u64,
    pub unfrozen: u64,
    pub flips: u64,
}

pub(crate) struct Avatar {
    pub sat: Solver,
    /// Interned dependency sets of sorted name literals; set 0 is empty.
    pub sets: Vec<Box<[SatLit]>>,
    set_index: HashMap<Box<[SatLit]>, u32>,
    /// The dependency set of every stored clause, by clause number.
    pub deps: Vec<u32>,
    /// Retracted because a dependency is false; reinstated when all are true again.
    pub frozen: Vec<bool>,
    /// The clauses depending on each name literal.
    pub dependents: Vec<Vec<Id>>,
    pub names: Vec<Name>,
    by_component: HashMap<Box<[Lit]>, u32>,
    by_ground_atom: HashMap<Atom, u32>,
    pub splits: Vec<Split>,
    /// The source of each SAT input clause, by its tag.
    pub sources: Vec<Source>,
    /// Every SAT input clause, sorted, so that a re-derived split clause adds nothing.
    added: HashSet<Box<[SatLit]>>,
    /// The asserted value of each name: the minimized SAT model the search follows. None is "don't care".
    pub model: Vec<Option<bool>>,
    /// The split clauses guarded by each name literal, and those without a guard.
    pub waiting: Vec<Vec<u32>>,
    pub unguarded: Vec<u32>,
    pub dirty: bool,
    pub counters: Counters,
}

impl Avatar {
    pub fn new() -> Self {
        let empty: Box<[SatLit]> = Box::new([]);
        Avatar {
            sat: Solver::new(),
            sets: vec![empty.clone()],
            set_index: HashMap::from([(empty, 0)]),
            deps: Vec::new(),
            frozen: Vec::new(),
            dependents: Vec::new(),
            names: Vec::new(),
            by_component: HashMap::new(),
            by_ground_atom: HashMap::new(),
            splits: Vec::new(),
            sources: Vec::new(),
            added: HashSet::new(),
            model: Vec::new(),
            waiting: Vec::new(),
            unguarded: Vec::new(),
            dirty: false,
            counters: Counters::default(),
        }
    }

    pub fn intern(&mut self, mut set: Vec<SatLit>) -> u32 {
        set.sort_unstable();
        set.dedup();
        if let Some(&index) = self.set_index.get(set.as_slice()) {
            return index;
        }
        let index = self.sets.len() as u32;
        let boxed: Box<[SatLit]> = set.into_boxed_slice();
        self.sets.push(boxed.clone());
        self.set_index.insert(boxed, index);
        index
    }

    /// The union of the dependency sets of `parents`.
    pub fn union_of(&mut self, parents: &[Id]) -> u32 {
        let sets: Vec<u32> = parents
            .iter()
            .map(|&parent| self.deps[parent as usize])
            .collect();
        let Some((&first, rest)) = sets.split_first() else {
            return 0;
        };
        let mut result = first;
        for &other in rest {
            if other == result || other == 0 {
                continue;
            }
            if result == 0 {
                result = other;
                continue;
            }
            let mut joined = self.sets[result as usize].to_vec();
            joined.extend_from_slice(&self.sets[other as usize]);
            result = self.intern(joined);
        }
        result
    }

    pub fn subset(&self, small: u32, large: u32) -> bool {
        if small == 0 || small == large {
            return true;
        }
        let (small, large) = (&self.sets[small as usize], &self.sets[large as usize]);
        small
            .iter()
            .all(|literal| large.binary_search(literal).is_ok())
    }

    /// Record the dependency set of a newly stored clause.
    pub fn register(&mut self, id: Id, set: u32) {
        debug_assert_eq!(self.deps.len(), id as usize);
        self.deps.push(set);
        self.frozen.push(false);
        for &literal in self.sets[set as usize].iter() {
            self.dependents[literal as usize].push(id);
        }
    }

    pub fn literal_true(&self, literal: SatLit) -> bool {
        self.model[avatar_sat::variable(literal) as usize]
            .is_some_and(|value| value == (literal & 1 == 0))
    }

    /// The name literal of a component, with a new name when needed. A ground single-literal component and its
    /// complement share one name with opposite signs.
    pub fn name_of(
        &mut self,
        component: Box<[Lit]>,
        ground: Option<Atom>,
        goal: bool,
        level: u32,
    ) -> SatLit {
        let (index, literal) = match ground {
            Some(atom) => match self.by_ground_atom.get(&atom) {
                Some(&index) => (index, component[0].positive),
                None => {
                    let index = self.fresh(
                        Box::new([Lit {
                            positive: true,
                            atom,
                        }]),
                        true,
                        goal,
                        level,
                    );
                    self.by_ground_atom.insert(atom, index);
                    (index, component[0].positive)
                }
            },
            None => match self.by_component.get(&component) {
                Some(&index) => (index, true),
                None => {
                    let index = self.fresh(component.clone(), false, goal, level);
                    self.by_component.insert(component, index);
                    (index, true)
                }
            },
        };
        if literal {
            avatar_sat::positive(index)
        } else {
            avatar_sat::negative(index)
        }
    }

    /// Note that a name literal stands for a component of some split clause.
    pub fn mark_seen(&mut self, literal: SatLit) {
        let index = avatar_sat::variable(literal) as usize;
        self.names[index].seen[(literal & 1) as usize] = true;
    }

    fn fresh(&mut self, lits: Box<[Lit]>, ground: bool, goal: bool, level: u32) -> u32 {
        let index = self.sat.new_variable();
        debug_assert_eq!(index as usize, self.names.len());
        self.names.push(Name {
            lits,
            ground,
            seen: [false, false],
            component: [None, None],
            goal,
            level,
        });
        self.model.push(None);
        self.dependents.push(Vec::new());
        self.dependents.push(Vec::new());
        self.waiting.push(Vec::new());
        self.waiting.push(Vec::new());
        index
    }

    /// Record a split clause under the name literals that guard it.
    pub fn push_split(&mut self, split: Split) -> u32 {
        let index = self.splits.len() as u32;
        let guard = self.sets[split.guard as usize].clone();
        if guard.is_empty() {
            self.unguarded.push(index);
        }
        for &literal in guard.iter() {
            self.waiting[literal as usize].push(index);
        }
        self.splits.push(split);
        index
    }

    /// The minimized model of the last satisfying assignment. A name literal is asserted only when a split
    /// clause whose guard is entirely asserted needs it, preferring a literal asserted before. Every split
    /// clause stays satisfied: one whose guard is not asserted has a guard literal that is false or not
    /// needed, and a conflict clause holds because the full model satisfies it with a false literal.
    pub fn minimized(&self) -> Vec<Option<bool>> {
        let variable = |literal: SatLit| avatar_sat::variable(literal) as usize;
        let sign = |literal: SatLit| literal & 1 == 0;
        let mut asserted: Vec<Option<bool>> = vec![None; self.names.len()];
        let mut remaining: Vec<u32> = self
            .splits
            .iter()
            .map(|split| self.sets[split.guard as usize].len() as u32)
            .collect();
        let mut queue: VecDeque<u32> = self.unguarded.iter().copied().collect();
        while let Some(index) = queue.pop_front() {
            let split = &self.splits[index as usize];
            if split
                .names
                .iter()
                .any(|&literal| asserted[variable(literal)] == Some(sign(literal)))
            {
                continue;
            }
            let true_now =
                |literal: SatLit| self.sat.model_value(variable(literal) as u32) == sign(literal);
            let choice = split
                .names
                .iter()
                .copied()
                .find(|&literal| {
                    true_now(literal) && self.model[variable(literal)] == Some(sign(literal))
                })
                .or_else(|| {
                    split
                        .names
                        .iter()
                        .copied()
                        .find(|&literal| true_now(literal))
                });
            let Some(literal) = choice else {
                continue;
            };
            asserted[variable(literal)] = Some(sign(literal));
            for &next in &self.waiting[literal as usize] {
                remaining[next as usize] -= 1;
                if remaining[next as usize] == 0 {
                    queue.push_back(next);
                }
            }
        }
        asserted
    }

    /// Whether this SAT clause (sorted, without repeats) is already present.
    pub fn present(&self, literals: &[SatLit]) -> bool {
        self.added.contains(literals)
    }

    /// Add a SAT clause, sorted and without repeats, unless it is already present.
    pub fn add(&mut self, literals: &[SatLit], source: Source) {
        let mut sorted = literals.to_vec();
        sorted.sort_unstable();
        sorted.dedup();
        if !self.added.insert(sorted.into_boxed_slice()) {
            return;
        }
        let tag = self.sources.len() as u32;
        self.sources.push(source);
        self.sat.add_clause(literals, tag);
        self.dirty = true;
    }

    pub fn solve(&mut self, deadline: Option<std::time::Instant>) -> Answer {
        let started = std::time::Instant::now();
        self.counters.sat_calls += 1;
        let answer = self.sat.solve(deadline);
        self.counters.sat_ms += started.elapsed().as_millis() as u64;
        answer
    }

    /// The clauses this state reads again: frozen clauses, which a model change reinstates, component clauses, split
    /// clauses and conflict clauses, which the splitting certificate states.
    pub fn roots(&self, mut mark: impl FnMut(Id)) {
        for (id, &frozen) in self.frozen.iter().enumerate() {
            if frozen {
                mark(id as Id);
            }
        }
        for name in &self.names {
            name.component.iter().flatten().for_each(|&id| mark(id));
        }
        for split in &self.splits {
            mark(split.clause);
        }
        for source in &self.sources {
            if let Source::Conflict(id) = *source {
                mark(id);
            }
        }
    }

    /// The terms of the name definitions and of the keys that find them.
    pub fn terms(&self, mut mark: impl FnMut(Lit)) {
        for name in &self.names {
            name.lits.iter().for_each(|&literal| mark(literal));
        }
    }

    /// Renumber after a compaction of the clause store (`clause`, `u32::MAX` for a dropped clause) and the term bank
    /// (`term`). Every clause `roots` names is kept. A dropped clause leaves the dependency lists; it was neither
    /// frozen nor live, so freezing and reinstating skipped it anyway.
    pub fn remap(&mut self, clause: &[Id], term: &[u32]) {
        let kept = |id: Id| clause[id as usize] != u32::MAX;
        let mut index = 0;
        self.deps.retain(|_| {
            index += 1;
            kept(index as Id - 1)
        });
        let mut index = 0;
        self.frozen.retain(|_| {
            index += 1;
            kept(index as Id - 1)
        });
        for list in &mut self.dependents {
            list.retain(|&id| kept(id));
            for id in list.iter_mut() {
                *id = clause[*id as usize];
            }
        }
        let literal = |old: Lit| remap_lit(old, term);
        for name in &mut self.names {
            for slot in name.lits.iter_mut() {
                *slot = literal(*slot);
            }
            for id in name.component.iter_mut().flatten() {
                *id = clause[*id as usize];
            }
        }
        for split in &mut self.splits {
            split.clause = clause[split.clause as usize];
        }
        for source in &mut self.sources {
            if let Source::Conflict(id) = source {
                *id = clause[*id as usize];
            }
        }
        self.by_component = std::mem::take(&mut self.by_component)
            .into_iter()
            .map(|(key, index)| (key.iter().map(|&old| literal(old)).collect(), index))
            .collect();
        self.by_ground_atom = std::mem::take(&mut self.by_ground_atom)
            .into_iter()
            .map(|(key, index)| (remap_atom(key, term), index))
            .collect();
    }

    pub fn json(&self) -> String {
        let mut json = Json::new();
        let counters = &self.counters;
        json.number("names", self.names.len() as u64)
            .number(
                "ground_names",
                self.names.iter().filter(|name| name.ground).count() as u64,
            )
            .number("splits", counters.splits)
            .number("split_components", counters.split_components)
            .number("skipped_tautological", counters.skipped_tautological)
            .number("repeated_splits", counters.repeated_splits)
            .number("conflicts", counters.conflicts)
            .number("sat_clauses", self.sat.clause_count() as u64)
            .number("sat_calls", counters.sat_calls)
            .number("sat_ms", counters.sat_ms)
            .number("sat_conflicts", self.sat.conflicts)
            .number("sat_decisions", self.sat.decisions)
            .number("components_created", counters.components_created)
            .number("frozen", counters.frozen)
            .number("unfrozen", counters.unfrozen)
            .number("flips", counters.flips)
            .number("dependency_sets", self.sets.len() as u64);
        json.finish()
    }
}

impl Default for Avatar {
    fn default() -> Self {
        Self::new()
    }
}
