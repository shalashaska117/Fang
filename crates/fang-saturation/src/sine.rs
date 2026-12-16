// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! SInE premise selection (Hoder and Voronkov, 2011) over declarations: starting from the goal's symbols, a
//! premise is selected when one of its trigger symbols is reached, and its symbols are reached in turn. A
//! symbol triggers a premise when it occurs in at most `tolerance` times as many premises as the premise's
//! rarest symbol. Selection only decides which input clauses enter the search; a certificate still names
//! inputs by their index, so nothing here needs the checker.
//!
//! Two optional refinements (`Variant`) follow Vampire's selection more closely, each on its own. With
//! `top_level_seeds` the premises read from the top-level problem file seed the selection together with the goals,
//! and selection runs over the included and generated premises only (Vampire's `sine_affinity_threshold=axiom`).
//! With `introduced` the symbols that task preparation added (Skolem functions and naming predicates, numbered
//! after the original symbols) are left out of every group, so occurrences and triggers are counted on the symbols
//! of the original formulas, as Vampire counts them before clausification.

use fang::syntax::Term;
use fang_equality_inference_core::{Atom, Clause};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

/// A declaration's clauses and whether it is a goal (the negated conjecture or a negated_conjecture item).
pub struct Group {
    pub clauses: Range<usize>,
    pub goal: bool,
    /// The declaration was read from the top-level file of a bundle: a seed under `Variant::top_level_seeds`.
    pub top_level: bool,
}

/// The optional refinements of a selection; the default is the original selection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Variant {
    /// Top-level premises are seeds as the goals are (option `sine_top_level`).
    pub top_level_seeds: bool,
    /// The first function and the first predicate symbol that preparation introduced; symbols numbered from
    /// these on are left out (option `sine_original_symbols`). None keeps every symbol.
    pub introduced: Option<(u32, u32)>,
}

impl Variant {
    fn seed(&self, group: &Group) -> bool {
        group.goal || (self.top_level_seeds && group.top_level)
    }
}

/// The selection input of a prepared signed task: one group per declaration, and where the symbols that preparation
/// introduced start.
pub struct Groups {
    pub groups: Vec<Group>,
    /// The first Skolem function and the first naming predicate.
    pub introduced: (u32, u32),
}

impl Groups {
    /// A goal is the selected conjecture, entered negated, or a negated_conjecture item. A declaration is top-level
    /// when the bundle preparation recorded the top-level file as its file and the task also has declarations from
    /// an included file. A task without included declarations has none, bundled or not, so `sine_top_level` changes
    /// nothing there.
    pub fn of(prepared: &fang_tptp_signed_roles::Prepared) -> Self {
        let included = prepared
            .origins
            .iter()
            .any(|origin| origin.file.is_some_and(|file| file > 0));
        let groups = prepared
            .origins
            .iter()
            .map(|origin| Group {
                clauses: origin.clauses.clone(),
                goal: !origin.positive
                    || origin.role == fang_tptp_full_frontend_candidate::Role::NegatedConjecture,
                top_level: included && origin.file == Some(0),
            })
            .collect();
        let number = |count: usize| u32::try_from(count).unwrap_or(u32::MAX);
        Self {
            groups,
            introduced: (
                number(prepared.original_functions),
                number(prepared.original_predicates),
            ),
        }
    }

    /// The refinements that `options` turns on.
    pub fn variant(&self, options: &crate::options::Options) -> Variant {
        Variant {
            top_level_seeds: options.sine_top_level,
            introduced: options.sine_original_symbols.then_some(self.introduced),
        }
    }

    /// Input clauses kept by the chosen premise filter. None disables filtering.
    pub fn selected(
        &self,
        clauses: &[Clause],
        options: &crate::options::Options,
    ) -> Option<Vec<bool>> {
        if let Some(count) = options.premise_rank {
            return Some(self.ranked(clauses, count, options.sine_top_level));
        }
        options
            .sine
            .filter(|_| !options.sine_layer)
            .map(|tolerance| {
                select_variant(
                    clauses,
                    &self.groups,
                    tolerance,
                    options.sine_depth,
                    options.sine_generality,
                    self.variant(options),
                )
            })
    }

    /// Select declarations in rounds of increasing vocabulary, following the relevance
    /// filter of Meng and Paulson. Scoring uses original symbols only. Each selected
    /// declaration keeps *all* its clauses, including any naming definitions.
    fn ranked(&self, clauses: &[Clause], count: usize, top_level: bool) -> Vec<bool> {
        let seed = |g: &Group| g.goal || (top_level && g.top_level);
        let mut selected: Vec<_> = self.groups.iter().map(seed).collect();
        let n = selected.iter().filter(|s| !**s).count();
        let mut keep = vec![true; clauses.len()];
        if n == self.groups.len() || n <= count {
            return keep;
        }
        let mut facts = Vec::with_capacity(self.groups.len());
        let mut frequency = BTreeMap::new();
        let mut known = BTreeSet::new();
        for (i, group) in self.groups.iter().enumerate() {
            if crate::portfolio::cancelled() {
                return keep;
            }
            let found = symbols(clauses, group.clauses.clone(), Some(self.introduced));
            if selected[i] {
                known.extend(found.iter().copied());
            } else {
                for &s in &found {
                    *frequency.entry(s).or_insert(0usize) += 1;
                }
            }
            facts.push(found);
        }
        if known.is_empty() {
            return keep;
        }
        let mut left = count;
        for _ in 0..4 {
            let mut candidates = Vec::new();
            for (i, fact) in facts.iter().enumerate() {
                if crate::portfolio::cancelled() {
                    return keep;
                }
                if selected[i] {
                    continue;
                }
                // A rare hit counts more. Two points of smoothing distinguish facts
                // that contain only familiar but ubiquitous symbols from rarer hits.
                let mut hits = 0u64;
                let mut cost = 2u64;
                for symbol in fact {
                    if known.contains(symbol) {
                        hits += u64::from(1 + (n / frequency[symbol]).ilog2());
                    } else {
                        cost += 4;
                    }
                }
                if hits > 0 {
                    candidates.push((hits, cost, i));
                }
            }
            // Descending hits / (hits + cost). Break ties by declaration order.
            candidates.sort_unstable_by(|&(ha, ca, ia), &(hb, cb, ib)| {
                (u128::from(hb) * u128::from(ca))
                    .cmp(&(u128::from(ha) * u128::from(cb)))
                    .then(ia.cmp(&ib))
            });
            let batch = count.div_ceil(4).min(left);
            if candidates.is_empty() || batch == 0 {
                break;
            }
            for (_, _, i) in candidates.into_iter().take(batch) {
                selected[i] = true;
                known.extend(facts[i].iter().copied());
                left -= 1;
            }
        }
        for (group, selected) in self.groups.iter().zip(selected) {
            if !selected {
                keep[group.clauses.clone()].fill(false);
            }
        }
        keep
    }

    /// The SInE levels that `sine_layer` orders by; None without it.
    pub fn levels(
        &self,
        clauses: &[Clause],
        options: &crate::options::Options,
    ) -> Option<Vec<u32>> {
        options.sine_layer.then(|| {
            levels_variant(
                clauses,
                &self.groups,
                options.sine.unwrap_or(2.0),
                options.sine_generality,
                self.variant(options),
            )
        })
    }
}

/// Symbols as (is predicate, number); equality is not a symbol. Symbols numbered from `introduced` on are left out.
fn symbols(
    clauses: &[Clause],
    range: Range<usize>,
    introduced: Option<(u32, u32)>,
) -> BTreeSet<(bool, u32)> {
    let (first_function, first_predicate) = introduced.unwrap_or((u32::MAX, u32::MAX));
    fn term(value: &Term, first: u32, found: &mut BTreeSet<(bool, u32)>) {
        if let Term::Fun(symbol, arguments) = value {
            if *symbol < first {
                found.insert((false, *symbol));
            }
            for argument in arguments {
                term(argument, first, found);
            }
        }
    }
    let mut found = BTreeSet::new();
    for clause in &clauses[range] {
        for literal in clause {
            match &literal.atom {
                Atom::Predicate(symbol, arguments) => {
                    if *symbol < first_predicate {
                        found.insert((true, *symbol));
                    }
                    for argument in arguments {
                        term(argument, first_function, &mut found);
                    }
                }
                Atom::Equal(left, right) => {
                    term(left, first_function, &mut found);
                    term(right, first_function, &mut found);
                }
            }
        }
    }
    found
}

/// Which input clauses to keep: the goals' clauses and those of every premise reached within `depth` rounds
/// (all rounds when None). Without a goal every clause is kept.
pub fn select(
    clauses: &[Clause],
    groups: &[Group],
    tolerance: f64,
    depth: Option<u32>,
) -> Vec<bool> {
    select_with_generality(clauses, groups, tolerance, depth, 0)
}

/// As `select`, also allowing symbols occurring in fewer than `generality`
/// premise groups to trigger a premise. Zero preserves the original selection.
pub fn select_with_generality(
    clauses: &[Clause],
    groups: &[Group],
    tolerance: f64,
    depth: Option<u32>,
    generality: u64,
) -> Vec<bool> {
    select_variant(
        clauses,
        groups,
        tolerance,
        depth,
        generality,
        Variant::default(),
    )
}

/// As `select_with_generality`, with the refinements of `variant`: the seeds' clauses (goals, and top-level
/// premises under `top_level_seeds`) and those of every premise reached from them. Without a seed every clause is
/// kept.
pub fn select_variant(
    clauses: &[Clause],
    groups: &[Group],
    tolerance: f64,
    depth: Option<u32>,
    generality: u64,
    variant: Variant,
) -> Vec<bool> {
    run(clauses, groups, tolerance, depth, generality, variant, None)
}

/// The SInE level of every input clause: 0 for a goal, the round in which its premise is reached, u32::MAX when it
/// is never reached; all 0 without a goal.
pub fn levels(clauses: &[Clause], groups: &[Group], tolerance: f64) -> Vec<u32> {
    levels_with_generality(clauses, groups, tolerance, 0)
}

pub fn levels_with_generality(
    clauses: &[Clause],
    groups: &[Group],
    tolerance: f64,
    generality: u64,
) -> Vec<u32> {
    levels_variant(clauses, groups, tolerance, generality, Variant::default())
}

/// As `levels_with_generality`, with the refinements of `variant`: level 0 for every seed, all 0 without a seed.
pub fn levels_variant(
    clauses: &[Clause],
    groups: &[Group],
    tolerance: f64,
    generality: u64,
    variant: Variant,
) -> Vec<u32> {
    let mut levels = vec![u32::MAX; clauses.len()];
    run(
        clauses,
        groups,
        tolerance,
        None,
        generality,
        variant,
        Some(&mut levels),
    );
    if !groups.iter().any(|group| variant.seed(group)) {
        levels.iter_mut().for_each(|level| *level = 0);
    }
    levels
}

fn run(
    clauses: &[Clause],
    groups: &[Group],
    tolerance: f64,
    depth: Option<u32>,
    generality: u64,
    variant: Variant,
    mut levels: Option<&mut Vec<u32>>,
) -> Vec<bool> {
    let mut keep = vec![false; clauses.len()];
    if crate::portfolio::cancelled() {
        return keep;
    }
    if !groups.iter().any(|group| variant.seed(group)) {
        return vec![true; clauses.len()];
    }
    let group_symbols: Vec<BTreeSet<(bool, u32)>> = groups
        .iter()
        .map(|group| {
            if crate::portfolio::cancelled() {
                BTreeSet::new()
            } else {
                symbols(clauses, group.clauses.clone(), variant.introduced)
            }
        })
        .collect();
    let mut occurrences: BTreeMap<(bool, u32), usize> = BTreeMap::new();
    for (group, found) in groups.iter().zip(&group_symbols) {
        if crate::portfolio::cancelled() {
            return keep;
        }
        if !group.goal {
            for symbol in found {
                *occurrences.entry(*symbol).or_default() += 1;
            }
        }
    }
    // Trigger symbols of each premise that is not a seed. Occurrences still count every premise group.
    let mut triggered_by: BTreeMap<(bool, u32), Vec<usize>> = BTreeMap::new();
    for (index, (group, found)) in groups.iter().zip(&group_symbols).enumerate() {
        if variant.seed(group) {
            continue;
        }
        let rarest = found
            .iter()
            .map(|symbol| occurrences[symbol])
            .min()
            .unwrap_or(0) as f64;
        for symbol in found {
            if (occurrences[symbol] as u64) < generality
                || (occurrences[symbol] as f64) <= tolerance * rarest
            {
                triggered_by.entry(*symbol).or_default().push(index);
            }
        }
    }
    let mut reached: BTreeSet<(bool, u32)> = BTreeSet::new();
    let mut frontier: Vec<(bool, u32)> = Vec::new();
    let mut selected = vec![false; groups.len()];
    for (index, (group, found)) in groups.iter().zip(&group_symbols).enumerate() {
        if variant.seed(group) {
            selected[index] = true;
            for symbol in found {
                if reached.insert(*symbol) {
                    frontier.push(*symbol);
                }
            }
        }
    }
    let mut round = 0;
    let mut reached_in = vec![u32::MAX; groups.len()];
    for (index, group) in groups.iter().enumerate() {
        if variant.seed(group) {
            reached_in[index] = 0;
        }
    }
    while !frontier.is_empty() && depth.is_none_or(|limit| round < limit) {
        if crate::portfolio::cancelled() {
            return keep;
        }
        round += 1;
        let mut next = Vec::new();
        for symbol in frontier {
            for &index in triggered_by.get(&symbol).map_or(&[][..], Vec::as_slice) {
                if selected[index] {
                    continue;
                }
                selected[index] = true;
                reached_in[index] = round;
                for found in &group_symbols[index] {
                    if reached.insert(*found) {
                        next.push(*found);
                    }
                }
            }
        }
        frontier = next;
    }
    // Clauses outside every group (there should be none) stay in.
    let mut covered = vec![false; clauses.len()];
    for (index, group) in groups.iter().enumerate() {
        for clause in group.clauses.clone() {
            covered[clause] = true;
            keep[clause] = selected[index];
            if let Some(levels) = levels.as_deref_mut() {
                levels[clause] = reached_in[index];
            }
        }
    }
    for (clause, is_covered) in covered.into_iter().enumerate() {
        if !is_covered {
            keep[clause] = true;
        }
    }
    keep
}
