// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Given-clause saturation (DISCOUNT loop): only active clauses simplify others, and a passive clause is
//! simplified when it is selected. Every derived clause is computed exactly as the checker computes the claimed
//! clause of its step; the search itself is untrusted and only decides which steps are tried.

use crate::clause::{
    Atom, ClauseRec, Eligibility, Filter, Id, Lit, LitStore, Pos, Root, Rule, State, measure,
    positions, predicate_head, same_atom_symmetric, subterm,
};
use crate::index::{FastMap, Index, Key, ground_list, ground_unit_key, key_slot};
use crate::kbo::{Cmp, Order};
use crate::options::{Options, QueueKind, Selection};
use crate::stats::{Stats, quote};
use crate::subst::{Bindings, Renamer};
use crate::term::{Bank, Head, TermId};
use crate::term_index::{
    Fingerprint, Flat, Summary, VARIABLE, atom_prints, fingerprint, prints_unifiable, unifiable,
};
use fang_equality_search::InvalidPrepared;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, VecDeque};
use std::time::Instant;

#[path = "avatar_search.rs"]
mod avatar_search;
#[path = "collect_search.rs"]
mod collect_search;
#[path = "connected_search.rs"]
mod connected_search;
#[path = "ground_join_search.rs"]
mod ground_join_search;
#[path = "lrs_search.rs"]
mod lrs_search;
#[path = "saturation_claim.rs"]
pub mod saturation_claim;
#[path = "unit_join_search.rs"]
mod unit_join_search;

#[cfg(test)]
#[path = "avatar_tests.rs"]
mod avatar_tests;
#[cfg(test)]
#[path = "collect_tests.rs"]
mod collect_tests;
#[cfg(test)]
#[path = "count_limit_tests.rs"]
mod count_limit_tests;
#[cfg(test)]
#[path = "deadline_tests.rs"]
mod deadline_tests;
#[cfg(test)]
#[path = "ground_unit_index_tests.rs"]
mod ground_unit_index_tests;
#[cfg(test)]
#[path = "guidance_tests.rs"]
mod guidance_tests;
#[cfg(test)]
#[path = "lrs_tests.rs"]
mod lrs_tests;
#[cfg(test)]
#[path = "orphan_tests.rs"]
mod orphan_tests;
#[cfg(test)]
#[path = "saturation_tests.rs"]
mod saturation_tests;
#[cfg(test)]
#[path = "selection_tests.rs"]
mod selection_tests;
#[cfg(test)]
#[path = "storage_profile.rs"]
mod storage_profile;
#[cfg(test)]
#[path = "term_index_search_tests.rs"]
mod term_index_search_tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Proof(Id),
    Saturated,
    Time,
    Memory,
    GivenLimit,
    StoredLimit,
    GeneratedLimit,
    Cancelled,
    /// The split clauses and conflict clauses are propositionally unsatisfiable (`avatar=on` only).
    SplitRefutation,
    /// The search used its work units (`Limits::work`).
    Work,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Limits {
    pub deadline: Option<Instant>,
    pub memory_kib: Option<u64>,
    /// Work units (`crate::work::units`) this search may use. With it the search prunes and stops on its storage
    /// estimate against `storage_bytes`. The deadline (the slice's time cap) and, in a portfolio, the process memory
    /// guard's prune requests still apply; a search that one of them stops or prunes depends on timing.
    pub work: Option<u64>,
    /// This search's share of the memory limit, against its storage estimate (`crate::work::storage_bytes`).
    pub storage_bytes: Option<u64>,
}

/// A substitution for a certificate step: certificate variable numbers with their images.
pub type Sigma = Vec<(u32, TermId)>;

/// The age and weight queues of passive clauses.
type Queues = (VecDeque<Id>, BinaryHeap<Reverse<(u32, Id)>>);

/// Generating parents survive simplification of the conclusion. Proof parents
/// remain in Rule and must not be used to classify a replacement as an orphan.
#[derive(Clone, Copy, Debug)]
enum GeneratingParents {
    Input,
    One(Id),
    Two(Id, Id),
}

impl GeneratingParents {
    fn of_rule<P, I>(rule: &Rule<P, I>) -> Self {
        match *rule {
            Rule::Input { .. } | Rule::Component { .. } => Self::Input,
            Rule::Factor { parent, .. }
            | Rule::EqRes { parent, .. }
            | Rule::EqFactor { parent, .. } => Self::One(parent),
            Rule::Resolve { left, right, .. } => Self::Two(left, right),
            Rule::Para { source, target, .. } | Rule::Demod { source, target, .. } => {
                Self::Two(source, target)
            }
        }
    }
}

/// Scratch space of `Search::merged`.
#[derive(Default)]
struct MergeScratch {
    bits: Vec<u64>,
    ids: Vec<Id>,
}

/// A pattern and target for subsumption matching, and for equations the second pair.
type MatchPair = (TermId, TermId, Option<(TermId, TermId)>);

pub struct Search<'a> {
    pub(crate) bank: Bank,
    pub(crate) clauses: Vec<ClauseRec>,
    /// The literals of every stored clause (`ClauseRec::lits`).
    pub(crate) store: LitStore,
    pub(crate) functions: usize,
    pub(crate) function_arities: Vec<usize>,
    pub(crate) predicate_arities: Vec<usize>,
    pub(crate) binds: Bindings,
    pub stats: Stats,
    /// The first `trace_given` given clauses, in order.
    pub given_trace: Vec<Id>,
    pub(crate) learning_trace: Option<crate::learned::Trace>,
    /// Sampled given clauses and search state (`Options::trace_sample`); None while off.
    samples: Option<Box<Samples>>,
    order: Order,
    options: &'a Options,
    /// Keep the usual derived-clause cutoff unless an input itself needs more literals.
    literal_limit: usize,
    active: Vec<Id>,
    units: Vec<Id>,
    age_queue: VecDeque<Id>,
    weight_queue: BinaryHeap<Reverse<(u32, Id)>>,
    passive: u64,
    /// Allocated only when orphan deletion is enabled; one entry per stored clause.
    generating_parents: Vec<GeneratingParents>,
    pick: u64,
    /// One clause per key of its literals (`clause_hash`); a collision only lets a duplicate through.
    seen: FastMap<[u8; 16], Id>,
    limits: Limits,
    found: Option<Id>,
    interrupted: Option<Stop>,
    /// A count or work limit left clauses for the optional passive audit.
    audit_pending: bool,
    ground_join_tried: bool,
    unit_equality_problem: bool,
    /// Set by the memory check; the loop relieves its storage before the next selection (`Search::relieve`).
    pruning: bool,
    /// Memory pressure after the last relief (`portfolio::memory_pressure`, thousandths), under `Limits::memory_kib`.
    relieved_at: u64,
    /// The storage estimate after the last relief, under `Limits::storage_bytes`.
    pruned_at_bytes: u64,
    /// Reliefs so far, and whether the last collection on its own gave back less than a quarter of the estimate.
    reliefs: u64,
    weak_collection: bool,
    /// The storage estimate of the deleted, never active records the last collection kept (`Search::worth_collecting`).
    kept_candidates: u64,
    /// This thread's ordering steps when the search started (`crate::work::order_steps`).
    order_base: u64,
    /// Work already charged to this thread (`crate::work::charge`).
    charged: u64,
    /// Goal flag of each input clause, by index.
    goal_inputs: Vec<bool>,
    /// SInE level of each input clause, by index.
    input_levels: Vec<u32>,
    /// Age and weight queues of the selection layers, narrowest first (`Options::layer_cutoffs`).
    layers: Vec<Queues>,
    layer_cutoffs: Vec<u32>,
    /// Running sums of the picks per layer; a pick number modulo the last sum chooses the first layer tried.
    layer_bounds: Vec<u64>,
    layer_pick: u64,
    /// Clauses admitted before the first given clause, for `inputs_first`.
    input_queue: VecDeque<Id>,
    /// Bank symbols that occur in a goal input.
    goal_symbol_set: Vec<bool>,
    index: Index,
    activations: u32,
    /// Splitting state, with `avatar=on`.
    pub(crate) avatar: Option<Box<crate::avatar::Avatar>>,
    /// Entries of `active` whose clause has left the active set since the last compaction; they are skipped when
    /// read and removed in batches, which keeps the order `Vec::retain` at each deletion would give.
    active_dead: usize,
    /// Reused copies of the two parents' literals in `resolve` and `superpose`, and of a candidate's in
    /// `subsumption_resolution`.
    parent_lits: [Vec<Lit>; 2],
    candidate_lits: Vec<Lit>,
    /// Reused buffers of the subsumption and subsumption resolution searches.
    match_set: crate::match_set::MatchSet,
    /// Spare literal buffers of `lits_in` and `give_lits`, so that copying a clause's literals allocates nothing once
    /// they have grown.
    spare_lits: Vec<Vec<Lit>>,
    /// Reused position lists of `rewrite_once`.
    position_buffer: crate::clause::PositionBuffer,
    /// Some clause has been activated a second time (splitting reinstates clauses); from then on index lists can
    /// hold entries out of activation order, and `merged` sorts.
    reactivated: bool,
    /// Limited resource strategy state, with `lrs=on`.
    lrs: Option<Box<lrs_search::Lrs>>,
    /// Bit set and identifiers by activation number for `merged`, kept clear between calls.
    merge_scratch: std::cell::RefCell<MergeScratch>,
    /// The set-of-support restriction is in force (`Options::sos` and some goal input entered the search).
    sos_active: bool,
    /// Extra passive queues (`Options::queues`): priority key and clause number, lowest key first.
    extra_queues: Vec<BinaryHeap<Reverse<(u64, Id)>>>,
    /// The guiding interpretation of `false` queues (`crate::guidance`), when one was found.
    interpretation: Option<Box<crate::guidance::Interpretation>>,
    /// Reused variable list of `Interpretation::falsified`.
    guide_variables: Vec<u32>,
    /// Tests only: collect before every `collect_every.0`-th given clause; `.1` is the count of the last one.
    #[cfg(test)]
    collect_every: (u64, u64),
}

fn resident_kib() -> Option<u64> {
    let text = std::fs::read_to_string("/proc/self/statm").ok()?;
    let pages: u64 = text.split_whitespace().nth(1)?.parse().ok()?;
    Some(pages * 4)
}

/// The 128-bit key of a clause's literals in the duplicate map: two independent multiply-xorshift lanes over the
/// signs, atom kinds and term identifiers. The map keeps one clause per key, so a collision of the whole key can
/// only let a duplicate through; it never drops a new clause, since `is_duplicate` compares the literals.
/// Keeping the bytes instead of a 16-byte-aligned u128 makes a (key, Id) bucket 20 bytes on x86-64.
pub(crate) fn clause_hash(lits: &[Lit]) -> [u8; 16] {
    const FIRST: u64 = 0x9e37_79b9_7f4a_7c15;
    const SECOND: u64 = 0xc2b2_ae3d_27d4_eb4f;
    fn finish(mut hash: u64) -> u64 {
        hash ^= hash >> 33;
        hash = hash.wrapping_mul(0xff51_afd7_ed55_8ccd);
        hash ^= hash >> 33;
        hash = hash.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
        hash ^ (hash >> 33)
    }
    let (mut first, mut second) = (lits.len() as u64, !(lits.len() as u64));
    for literal in lits {
        let (kind, a, b) = match literal.atom {
            Atom::Pred(term) => (0u64, term, 0),
            Atom::Eq(left, right) => (2, left, right),
        };
        let tag = kind | u64::from(literal.positive);
        let word = u64::from(a) | (u64::from(b) << 32);
        first = (first ^ word).wrapping_mul(FIRST).rotate_left(29) ^ tag;
        first = first.wrapping_mul(FIRST);
        second = (second ^ word.rotate_left(17))
            .wrapping_mul(SECOND)
            .rotate_left(31)
            ^ (tag << 7);
        second = second.wrapping_mul(SECOND);
    }
    ((u128::from(finish(first)) << 64) | u128::from(finish(second))).to_ne_bytes()
}

/// Whether `a` and `b` can match or unify at all: both equations, or predicate atoms with the same head.
fn compatible_atoms(bank: &Bank, a: Atom, b: Atom) -> bool {
    match (a, b) {
        (Atom::Pred(_), Atom::Pred(_)) => predicate_head(bank, a) == predicate_head(bank, b),
        (Atom::Eq(..), Atom::Eq(..)) => true,
        _ => false,
    }
}

/// The search for an injective literal match of `small` (side 0) into `large`, from literal `index` on, with
/// `used` marking the literals of `large` taken so far; every match attempt costs one unit of `budget`.
fn subsume_from(
    binds: &mut Bindings,
    bank: &Bank,
    (small, large): (&[Lit], &[Lit]),
    index: usize,
    used: &mut [bool],
    budget: &mut u32,
) -> bool {
    if index == small.len() {
        return true;
    }
    let literal = small[index];
    for (position, other) in large.iter().enumerate() {
        if used[position] || other.positive != literal.positive {
            continue;
        }
        let (pairs, count): ([MatchPair; 2], usize) = match (literal.atom, other.atom) {
            (Atom::Pred(a), Atom::Pred(b)) => ([(a, b, None), (a, b, None)], 1),
            (Atom::Eq(s, t), Atom::Eq(u, v)) => ([(s, u, Some((t, v))), (s, v, Some((t, u)))], 2),
            _ => continue,
        };
        for &(pattern, target, second) in &pairs[..count] {
            if *budget == 0 {
                return false;
            }
            *budget -= 1;
            let mark = binds.mark();
            let matched = binds.matches(bank, pattern, target)
                && second.is_none_or(|(p, t)| binds.matches(bank, p, t));
            if matched {
                used[position] = true;
                if subsume_from(binds, bank, (small, large), index + 1, used, budget) {
                    return true;
                }
                used[position] = false;
            }
            binds.undo(mark);
        }
    }
    false
}

/// Positional one-sided match of `pattern` (side 0) onto `target` (side 1).
fn match_atom(binds: &mut Bindings, bank: &Bank, pattern: Atom, target: Atom) -> bool {
    match (pattern, target) {
        (Atom::Pred(p), Atom::Pred(t)) => binds.matches(bank, p, t),
        (Atom::Eq(s, t), Atom::Eq(u, v)) => {
            let mark = binds.mark();
            if binds.matches(bank, s, u) && binds.matches(bank, t, v) {
                true
            } else {
                binds.undo(mark);
                false
            }
        }
        _ => false,
    }
}

/// Whether every literal of `rest` but the one at `skip_rest`, from `from` on (side 0), matches, positionally,
/// some literal of `target` but the one at `skip_target` with the same sign, under one substitution that extends
/// the current bindings. The literals are tried in order, as on copies without the skipped ones.
fn match_into(
    binds: &mut Bindings,
    bank: &Bank,
    (rest, skip_rest): (&[Lit], usize),
    from: usize,
    (target, skip_target): (&[Lit], usize),
    budget: &mut u32,
) -> bool {
    let next = if from == skip_rest { from + 1 } else { from };
    let Some(&first) = rest.get(next) else {
        return true;
    };
    for (position, literal) in target.iter().enumerate() {
        if position == skip_target || literal.positive != first.positive {
            continue;
        }
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let mark = binds.mark();
        if match_atom(binds, bank, first.atom, literal.atom)
            && match_into(
                binds,
                bank,
                (rest, skip_rest),
                next + 1,
                (target, skip_target),
                budget,
            )
        {
            return true;
        }
        binds.undo(mark);
    }
    false
}

fn is_tautology(lits: &[Lit]) -> bool {
    for (index, literal) in lits.iter().enumerate() {
        if let Atom::Eq(left, right) = literal.atom
            && literal.positive
            && left == right
        {
            return true;
        }
        for other in &lits[index + 1..] {
            if literal.positive != other.positive && same_atom_symmetric(literal.atom, other.atom) {
                return true;
            }
        }
    }
    false
}

/// Validate the prepared clauses against the arity tables in the order the second release's entry checks them.
pub(crate) fn validate(
    clauses: &[fang_equality_inference_core::Clause],
    functions: &[usize],
    predicates: &[usize],
) -> Result<(), InvalidPrepared> {
    fn term(value: &fang::syntax::Term, functions: &[usize]) -> Result<(), InvalidPrepared> {
        if crate::portfolio::cancelled() {
            // The parallel caller checks cancellation before interpreting this error.
            return Err(InvalidPrepared::UnknownFunction);
        }
        if let fang::syntax::Term::Fun(symbol, arguments) = value {
            let arity = functions
                .get(*symbol as usize)
                .ok_or(InvalidPrepared::UnknownFunction)?;
            if *arity != arguments.len() {
                return Err(InvalidPrepared::FunctionArity);
            }
            for argument in arguments {
                term(argument, functions)?;
            }
        }
        Ok(())
    }
    for clause in clauses {
        for literal in clause {
            match &literal.atom {
                fang_equality_inference_core::Atom::Predicate(symbol, arguments) => {
                    let arity = predicates
                        .get(*symbol as usize)
                        .ok_or(InvalidPrepared::UnknownPredicate)?;
                    if *arity != arguments.len() {
                        return Err(InvalidPrepared::PredicateArity);
                    }
                    for argument in arguments {
                        term(argument, functions)?;
                    }
                }
                fang_equality_inference_core::Atom::Equal(left, right) => {
                    term(left, functions)?;
                    term(right, functions)?;
                }
            }
        }
    }
    Ok(())
}

fn mark_symbols(value: &fang::syntax::Term, set: &mut [bool]) {
    if let fang::syntax::Term::Fun(symbol, arguments) = value {
        set[*symbol as usize] = true;
        for argument in arguments {
            mark_symbols(argument, set);
        }
    }
}

fn count_symbols(value: &fang::syntax::Term, counts: &mut [u64]) {
    if let fang::syntax::Term::Fun(symbol, arguments) = value {
        counts[*symbol as usize] += 1;
        for argument in arguments {
            count_symbols(argument, counts);
        }
    }
}

impl<'a> Search<'a> {
    /// Collect bounded selection-time features for offline learning. Call before `run`.
    /// Split and goal-transformed proofs require a separate ancestry contract.
    pub fn enable_learning_trace(&mut self) -> Result<(), &'static str> {
        if self.options.avatar || self.options.goal_transform {
            return Err("learning trace excludes splitting and goal transformation");
        }
        if self.stats.given != 0 || self.learning_trace.is_some() {
            return Err("learning trace must start before search");
        }
        self.learning_trace = Some(crate::learned::Trace::default());
        Ok(())
    }

    /// Search constructors require validated options, as returned by `Options::from_settings`.
    /// Direct callers must keep age/weight totals nonzero and within u32, and a positive
    /// age share when a learned model is enabled. Prepared-input errors cover signature validation.
    pub fn new(
        input: &[fang_equality_inference_core::Clause],
        functions: &[usize],
        predicates: &[usize],
        options: &'a Options,
        limits: Limits,
    ) -> Result<Self, InvalidPrepared> {
        Self::with_selection(input, functions, predicates, options, limits, None)
    }

    /// As `new`, entering only the inputs marked in `selected` (premise selection); certificates still name
    /// inputs by their index in `input`.
    pub fn with_selection(
        input: &[fang_equality_inference_core::Clause],
        functions: &[usize],
        predicates: &[usize],
        options: &'a Options,
        limits: Limits,
        selected: Option<&[bool]>,
    ) -> Result<Self, InvalidPrepared> {
        Self::with_inputs(
            input, functions, predicates, options, limits, selected, None,
        )
    }

    /// As `with_selection`, with the inputs that are goals (the negated conjecture), which goal-directed clause
    /// selection prefers; every input still enters unless `selected` leaves it out.
    pub fn with_inputs(
        input: &[fang_equality_inference_core::Clause],
        functions: &[usize],
        predicates: &[usize],
        options: &'a Options,
        limits: Limits,
        selected: Option<&[bool]>,
        goals: Option<&[bool]>,
    ) -> Result<Self, InvalidPrepared> {
        Self::with_levels(
            input, functions, predicates, options, limits, selected, goals, None,
        )
    }

    /// As `with_inputs`, with the SInE level of every input for layered clause selection.
    /// The validated-options precondition of `new` applies here too.
    #[allow(clippy::too_many_arguments)]
    pub fn with_levels(
        input: &[fang_equality_inference_core::Clause],
        functions: &[usize],
        predicates: &[usize],
        options: &'a Options,
        limits: Limits,
        selected: Option<&[bool]>,
        goals: Option<&[bool]>,
        levels: Option<&[u32]>,
    ) -> Result<Self, InvalidPrepared> {
        validate(input, functions, predicates)?;
        let symbols = functions.len() + predicates.len();
        let mut counts = vec![0u64; symbols];
        let mut width = 256;
        for clause in input {
            width = width.max(clause.len());
            if crate::portfolio::cancelled() {
                return Err(InvalidPrepared::UnknownFunction);
            }
            for literal in clause {
                match &literal.atom {
                    fang_equality_inference_core::Atom::Predicate(symbol, arguments) => {
                        counts[functions.len() + *symbol as usize] += 1;
                        for argument in arguments {
                            count_symbols(argument, &mut counts);
                        }
                    }
                    fang_equality_inference_core::Atom::Equal(left, right) => {
                        count_symbols(left, &mut counts);
                        count_symbols(right, &mut counts);
                    }
                }
            }
        }
        let arities: Vec<usize> = functions.iter().chain(predicates).copied().collect();
        let order = Order::new(&arities, &counts, functions.len(), options.precedence)
            .with_kind(options.term_order);
        let weights = if options.kbo_functions_only {
            crate::weights::Weights::for_functions(
                &arities,
                &counts,
                options.kbo_weights,
                order.symbol_ranks(),
                functions.len(),
            )
        } else {
            crate::weights::Weights::new(
                &arities,
                &counts,
                options.kbo_weights,
                order.symbol_ranks(),
            )
        };
        let order = order.with_weights(weights);
        let mut search = Search {
            bank: Bank::new(),
            clauses: Vec::new(),
            store: LitStore::default(),
            functions: functions.len(),
            function_arities: functions.to_vec(),
            predicate_arities: predicates.to_vec(),
            binds: Bindings::new(),
            stats: Stats::default(),
            given_trace: Vec::new(),
            learning_trace: None,
            samples: None,
            order,
            options,
            literal_limit: width.min(options.max_literals),
            active: Vec::new(),
            units: Vec::new(),
            age_queue: VecDeque::new(),
            weight_queue: BinaryHeap::new(),
            passive: 0,
            generating_parents: Vec::new(),
            pick: 0,
            seen: FastMap::default(),
            limits,
            found: None,
            interrupted: None,
            audit_pending: false,
            ground_join_tried: false,
            unit_equality_problem: input.iter().all(|clause| {
                clause.len() == 1
                    && matches!(
                        clause[0].atom,
                        fang_equality_inference_core::Atom::Equal(..)
                    )
            }),
            pruning: false,
            relieved_at: 0,
            pruned_at_bytes: 0,
            reliefs: 0,
            weak_collection: false,
            kept_candidates: 0,
            order_base: crate::work::order_steps(),
            charged: 0,
            goal_inputs: goals.map(<[bool]>::to_vec).unwrap_or_default(),
            input_levels: levels.map(<[u32]>::to_vec).unwrap_or_default(),
            layers: options
                .layer_cutoffs()
                .iter()
                .map(|_| Queues::default())
                .collect(),
            layer_cutoffs: options.layer_cutoffs(),
            layer_bounds: options
                .layer_picks()
                .iter()
                .scan(0u64, |sum, &picks| {
                    *sum += picks as u64;
                    Some(*sum)
                })
                .collect(),
            layer_pick: 0,
            input_queue: VecDeque::new(),
            goal_symbol_set: Vec::new(),
            index: Index::default(),
            activations: 0,
            avatar: options.avatar.then(Box::default),
            active_dead: 0,
            parent_lits: [Vec::new(), Vec::new()],
            candidate_lits: Vec::new(),
            match_set: crate::match_set::MatchSet::default(),
            spare_lits: Vec::new(),
            position_buffer: crate::clause::PositionBuffer::default(),
            reactivated: false,
            lrs: options.lrs.on.then(Box::default),
            merge_scratch: Default::default(),
            sos_active: options.sos != crate::options::Support::Off
                && goals.is_some_and(|goals| {
                    goals
                        .iter()
                        .enumerate()
                        .any(|(index, &goal)| goal && selected.is_none_or(|keep| keep[index]))
                }),
            extra_queues: options.queues.iter().map(|_| BinaryHeap::new()).collect(),
            interpretation: None,
            guide_variables: Vec::new(),
            #[cfg(test)]
            collect_every: (0, 0),
        };
        // The guiding interpretation is a model of the entered inputs outside the goal set; without goals none is
        // sought, since every input would have to hold in it.
        if options.semantic > 0
            && options
                .queues
                .iter()
                .any(|(_, kind)| *kind == crate::options::QueueKind::False)
            && let Some(goals) = goals
        {
            let axioms: Vec<&fang_equality_inference_core::Clause> = input
                .iter()
                .enumerate()
                .filter(|(index, _)| !goals[*index] && selected.is_none_or(|keep| keep[*index]))
                .map(|(_, clause)| clause)
                .collect();
            let found = crate::guidance::find(
                &axioms,
                functions,
                predicates,
                options.semantic,
                limits.deadline,
            );
            search.stats.guide_steps += found.steps;
            search.stats.guide_size = found.interpretation.as_ref().map_or(0, |model| model.size);
            search.interpretation = found.interpretation.map(Box::new);
        }
        if let Some(goals) = goals {
            let mut set = vec![false; functions.len() + predicates.len()];
            for (clause, _) in input.iter().zip(goals).filter(|(_, goal)| **goal) {
                for literal in clause {
                    match &literal.atom {
                        fang_equality_inference_core::Atom::Predicate(symbol, arguments) => {
                            set[functions.len() + *symbol as usize] = true;
                            for argument in arguments {
                                mark_symbols(argument, &mut set);
                            }
                        }
                        fang_equality_inference_core::Atom::Equal(left, right) => {
                            mark_symbols(left, &mut set);
                            mark_symbols(right, &mut set);
                        }
                    }
                }
            }
            search.goal_symbol_set = set;
        }
        for (index, clause) in input.iter().enumerate() {
            if crate::portfolio::cancelled() {
                search.interrupted = Some(Stop::Cancelled);
                return Ok(search);
            }
            search.stats.input_clauses += 1;
            if selected.is_some_and(|keep| !keep[index]) {
                search.stats.inputs_unselected += 1;
                continue;
            }
            let mut original: Vec<u32> = Vec::new();
            let mut lits = Vec::with_capacity(clause.len());
            for literal in clause {
                let mut rename =
                    |variable: u32| match original.iter().position(|&seen| seen == variable) {
                        Some(position) => position as u32,
                        None => {
                            original.push(variable);
                            (original.len() - 1) as u32
                        }
                    };
                let atom = match &literal.atom {
                    fang_equality_inference_core::Atom::Predicate(symbol, arguments) => {
                        let mut children = Vec::with_capacity(arguments.len());
                        for argument in arguments {
                            children.push(search.bank.import(argument, &mut rename));
                        }
                        Atom::Pred(
                            search
                                .bank
                                .app((functions.len() + *symbol as usize) as u32, &children),
                        )
                    }
                    fang_equality_inference_core::Atom::Equal(left, right) => {
                        let left = search.bank.import(left, &mut rename);
                        let right = search.bank.import(right, &mut rename);
                        Atom::Eq(left, right)
                    }
                };
                lits.push(Lit {
                    positive: literal.positive,
                    atom,
                });
            }
            let (_, depth, _) = measure(&search.bank, &lits);
            // Binary steps rename input variable x to 2x or 2x+1, which must stay a u32 in the reconstruction.
            if depth > options.max_depth
                || lits.len() > options.max_literals
                || original.iter().any(|&v| v >= 1 << 30)
            {
                search.stats.inputs_dropped += 1;
                continue;
            }
            if options.tautologies && is_tautology(&lits) {
                search.stats.tautologies += 1;
                continue;
            }
            let Some(id) = search.try_push(lits, Rule::Input { index, original }) else {
                break;
            };
            if search.admit(id) {
                break;
            }
            if search.interrupted.is_some() {
                break;
            }
        }
        Ok(search)
    }

    fn try_push(&mut self, lits: Vec<Lit>, rule: Rule) -> Option<Id> {
        if self.interrupted.is_some() {
            return None;
        }
        if self
            .options
            .max_stored
            .is_some_and(|limit| self.clauses.len() as u64 + self.stats.collected_clauses >= limit)
        {
            self.interrupted = Some(Stop::StoredLimit);
            return None;
        }
        let (weight, depth, vars) = measure(&self.bank, &lits);
        let (parents, parent_count) = rule.parent_array();
        let parents = &parents[..parent_count];
        let goal = match &rule {
            Rule::Input { index, .. } => self.goal_inputs.get(*index).copied().unwrap_or(false),
            _ => parents
                .iter()
                .any(|&parent| self.clauses[parent as usize].goal),
        };
        let level = if goal {
            0
        } else {
            match &rule {
                Rule::Input { index, .. } => self.input_levels.get(*index).copied().unwrap_or(0),
                _ => parents
                    .iter()
                    .map(|&parent| self.clauses[parent as usize].level)
                    .min()
                    .unwrap_or(0),
            }
        };
        let id = self.clauses.len() as Id;
        // Literal and path indices must both fit in their respective buffers.
        let Some((span, rule)) = self.store.push(&lits, rule) else {
            self.interrupted = Some(Stop::Memory);
            return None;
        };
        if self.options.orphan_deletion {
            self.generating_parents
                .push(GeneratingParents::of_rule(&rule));
        }
        self.clauses.push(ClauseRec {
            lits: span,
            rule,
            weight,
            depth,
            vars,
            state: State::New,
            given: None,
            activation: 0,
            goal,
            level,
        });
        self.stats.clauses_stored += 1;
        if self.avatar.is_some() {
            self.avatar_register(id);
        }
        Some(id)
    }

    #[cfg(test)]
    fn push(&mut self, lits: Vec<Lit>, rule: Rule) -> Id {
        self.try_push(lits, rule).expect("test fixture storage")
    }

    fn generating_parents(&self, id: Id) -> Option<GeneratingParents> {
        self.options
            .orphan_deletion
            .then(|| self.generating_parents[id as usize])
    }

    fn push_simplified(&mut self, lits: Vec<Lit>, rule: Rule, target: Id) -> Option<Id> {
        let parents = self.generating_parents(target);
        let id = self.try_push(lits, rule)?;
        if let Some(parents) = parents {
            self.generating_parents[id as usize] = parents;
        }
        Some(id)
    }

    /// The key of the weight queue: symbol count (goal symbols at half when `goal_symbols` is on), plus the
    /// literal and depth penalties, times `nongoal_weight` percent for a clause with no goal ancestor.
    fn selection_weight(&self, id: Id) -> u32 {
        let record = &self.clauses[id as usize];
        let options = self.options;
        if let Some(model) = &options.learned {
            return model.priority(crate::learned::Features::of_clause(
                record,
                &self.store[record.lits],
            ));
        }
        let mut weight = crate::critical_score::weight(
            &self.bank,
            &self.store[record.lits],
            record.weight,
            options.critical_pair_score,
        );
        if options.goal_symbols && !self.goal_symbol_set.is_empty() {
            let mut goal_occurrences = 0u64;
            for literal in &self.store[record.lits] {
                let (left, right) = crate::clause::atom_terms(literal.atom);
                for term in std::iter::once(left).chain(right) {
                    goal_occurrences += self.count_goal_symbols(term);
                }
            }
            weight = weight.saturating_mul(2).saturating_sub(goal_occurrences);
        }
        weight += options.literal_weight as u64 * record.lits.len() as u64
            + options.depth_weight as u64 * record.depth as u64;
        if !record.goal && !self.goal_inputs.is_empty() {
            weight = weight.saturating_mul(options.nongoal_weight as u64) / 100;
        }
        weight.min(u32::MAX as u64) as u32
    }

    fn count_goal_symbols(&self, term: TermId) -> u64 {
        match self.bank.head(term) {
            Head::Var(_) => 0,
            Head::Sym(symbol) => {
                let own = self
                    .goal_symbol_set
                    .get(symbol as usize)
                    .copied()
                    .unwrap_or(false) as u64;
                own + self
                    .bank
                    .args(term)
                    .iter()
                    .map(|&child| self.count_goal_symbols(child))
                    .sum::<u64>()
            }
        }
    }

    fn lits(&self, id: Id) -> Vec<Lit> {
        self.store[self.clauses[id as usize].lits].to_vec()
    }

    pub(crate) fn materialized_rule(&self, id: Id) -> Rule {
        self.store.materialize(&self.clauses[id as usize].rule)
    }

    /// A copy of the literals of `id` in a spare buffer; `give_lits` returns the buffer.
    fn lits_in(&mut self, id: Id) -> Vec<Lit> {
        let mut buffer = self.spare_lits.pop().unwrap_or_default();
        buffer.clear();
        buffer.extend_from_slice(&self.store[self.clauses[id as usize].lits]);
        buffer
    }

    fn give_lits(&mut self, buffer: Vec<Lit>) {
        self.spare_lits.push(buffer);
    }

    pub(crate) fn certificate_var(&self, id: Id, variable: u32) -> u32 {
        match &self.clauses[id as usize].rule {
            Rule::Input { original, .. } => original[variable as usize],
            _ => variable,
        }
    }

    // ---- Conclusions: one function for search and for certificate extraction ----

    fn instance(&mut self, literal: Lit, side: u8, renamer: &mut Renamer) -> Lit {
        let atom = match literal.atom {
            Atom::Pred(term) => Atom::Pred(self.binds.apply(&mut self.bank, term, side, renamer)),
            Atom::Eq(left, right) => {
                let left = self.binds.apply(&mut self.bank, left, side, renamer);
                let right = self.binds.apply(&mut self.bank, right, side, renamer);
                Atom::Eq(left, right)
            }
        };
        Lit {
            positive: literal.positive,
            atom,
        }
    }

    /// The side-1 instance of `term` with the subterm at `path` replaced by the side-0 instance of `to`.
    fn replaced(
        &mut self,
        term: TermId,
        path: &[u16],
        to: TermId,
        renamer: &mut Renamer,
    ) -> TermId {
        if path.is_empty() {
            return self.binds.apply(&mut self.bank, to, 0, renamer);
        }
        let Head::Sym(symbol) = self.bank.head(term) else {
            unreachable!("paramodulation positions are non-variable");
        };
        let mut small = [0; 8];
        let mut large: Vec<TermId> = Vec::new();
        let built = Self::children_buffer(&self.bank, term, &mut small, &mut large);
        for (index, slot) in built.iter_mut().enumerate() {
            *slot = if index == path[0] as usize {
                self.replaced(*slot, &path[1..], to, renamer)
            } else {
                self.binds.apply(&mut self.bank, *slot, 1, renamer)
            };
        }
        self.bank.app(symbol, built)
    }

    fn replaced_literal(
        &mut self,
        literal: Lit,
        pos: &Pos,
        to: TermId,
        renamer: &mut Renamer,
    ) -> Lit {
        let atom = match (literal.atom, pos.root) {
            (Atom::Pred(term), Root::Argument(argument)) => {
                let Head::Sym(symbol) = self.bank.head(term) else {
                    unreachable!("predicate atom")
                };
                let mut small = [0; 8];
                let mut large: Vec<TermId> = Vec::new();
                let built = Self::children_buffer(&self.bank, term, &mut small, &mut large);
                for (index, slot) in built.iter_mut().enumerate() {
                    *slot = if index == argument as usize {
                        self.replaced(*slot, &pos.path, to, renamer)
                    } else {
                        self.binds.apply(&mut self.bank, *slot, 1, renamer)
                    };
                }
                Atom::Pred(self.bank.app(symbol, built))
            }
            (Atom::Eq(left, right), Root::Left) => {
                let left = self.replaced(left, &pos.path, to, renamer);
                let right = self.binds.apply(&mut self.bank, right, 1, renamer);
                Atom::Eq(left, right)
            }
            (Atom::Eq(left, right), Root::Right) => {
                let left = self.binds.apply(&mut self.bank, left, 1, renamer);
                let right = self.replaced(right, &pos.path, to, renamer);
                Atom::Eq(left, right)
            }
            _ => unreachable!("position root matches its atom"),
        };
        Lit {
            positive: literal.positive,
            atom,
        }
    }

    /// The arguments of `term`, copied into `small` when they fit, else into `large`.
    fn children_buffer<'b>(
        bank: &Bank,
        term: TermId,
        small: &'b mut [TermId; 8],
        large: &'b mut Vec<TermId>,
    ) -> &'b mut [TermId] {
        let args = bank.args(term);
        if args.len() <= small.len() {
            small[..args.len()].copy_from_slice(args);
            &mut small[..args.len()]
        } else {
            *large = args.to_vec();
            large
        }
    }

    /// Literal `index` of clause `id`.
    fn lit(&self, id: Id, index: usize) -> Lit {
        self.store[self.clauses[id as usize].lits][index]
    }

    fn lit_count(&self, id: Id) -> usize {
        self.clauses[id as usize].lits.len()
    }

    fn equation_sides(&self, source: Id, pivot: u16, reverse: bool) -> (TermId, TermId) {
        let Atom::Eq(left, right) =
            self.store[self.clauses[source as usize].lits][pivot as usize].atom
        else {
            unreachable!("paramodulation source is an equation");
        };
        if reverse {
            (right, left)
        } else {
            (left, right)
        }
    }

    /// The conclusion of `rule` under the current bindings, with variables numbered by first occurrence, and, on
    /// request, the step's certificate substitution over every variable of its parents.
    pub(crate) fn conclude(&mut self, rule: &Rule, want_sigma: bool) -> (Vec<Lit>, Option<Sigma>) {
        let mut renamer = Renamer::new();
        let mut out = Vec::with_capacity(match rule {
            Rule::Input { .. } | Rule::Component { .. } => 0,
            Rule::Factor { parent, .. }
            | Rule::EqRes { parent, .. }
            | Rule::EqFactor { parent, .. } => self.lit_count(*parent),
            Rule::Resolve { left, right, .. } => self.lit_count(*left) + self.lit_count(*right),
            Rule::Para { source, target, .. } | Rule::Demod { source, target, .. } => {
                self.lit_count(*source) + self.lit_count(*target)
            }
        });
        match rule {
            Rule::Input { .. } | Rule::Component { .. } => {
                unreachable!("inputs and components have no conclusion")
            }
            Rule::Factor {
                parent,
                second: skip,
                ..
            }
            | Rule::EqRes {
                parent,
                pivot: skip,
            } => {
                for index in 0..self.lit_count(*parent) {
                    if index != *skip as usize {
                        let literal = self.lit(*parent, index);
                        out.push(self.instance(literal, 0, &mut renamer));
                    }
                }
            }
            Rule::EqFactor {
                parent,
                first,
                second,
            } => {
                let lits = self.lits(*parent);
                let (Atom::Eq(_, right), Atom::Eq(_, other)) =
                    (lits[*first as usize].atom, lits[*second as usize].atom)
                else {
                    unreachable!("equality factoring on equations");
                };
                let right = self.binds.apply(&mut self.bank, right, 0, &mut renamer);
                let other = self.binds.apply(&mut self.bank, other, 0, &mut renamer);
                out.push(Lit {
                    positive: false,
                    atom: Atom::Eq(right, other),
                });
                for (index, literal) in lits.into_iter().enumerate() {
                    if index != *first as usize {
                        out.push(self.instance(literal, 0, &mut renamer));
                    }
                }
            }
            Rule::Resolve {
                left,
                left_lit,
                right,
                right_lit,
            } => {
                for index in 0..self.lit_count(*left) {
                    if index != *left_lit as usize {
                        let literal = self.lit(*left, index);
                        out.push(self.instance(literal, 0, &mut renamer));
                    }
                }
                for index in 0..self.lit_count(*right) {
                    if index != *right_lit as usize {
                        let literal = self.lit(*right, index);
                        out.push(self.instance(literal, 1, &mut renamer));
                    }
                }
            }
            Rule::Para {
                source,
                pivot,
                reverse,
                target,
                pos,
            }
            | Rule::Demod {
                source,
                reverse,
                target,
                pos,
                pivot,
            } => {
                let (_, to) = self.equation_sides(*source, *pivot, *reverse);
                for index in 0..self.lit_count(*source) {
                    if index != *pivot as usize {
                        let literal = self.lit(*source, index);
                        out.push(self.instance(literal, 0, &mut renamer));
                    }
                }
                for index in 0..self.lit_count(*target) {
                    let literal = self.lit(*target, index);
                    if index == pos.literal as usize {
                        out.push(self.replaced_literal(literal, pos, to, &mut renamer));
                    } else {
                        out.push(self.instance(literal, 1, &mut renamer));
                    }
                }
            }
        }
        if !want_sigma {
            return (out, None);
        }
        let mut sigma = Vec::new();
        let parents: Vec<(Id, u8)> = match rule {
            Rule::Factor { parent, .. }
            | Rule::EqRes { parent, .. }
            | Rule::EqFactor { parent, .. } => vec![(*parent, 0)],
            Rule::Resolve { left, right, .. } => vec![(*left, 0), (*right, 1)],
            Rule::Para { source, target, .. } | Rule::Demod { source, target, .. } => {
                vec![(*source, 0), (*target, 1)]
            }
            Rule::Input { .. } | Rule::Component { .. } => vec![],
        };
        let binary = parents.len() == 2;
        for (parent, side) in parents {
            for variable in 0..self.clauses[parent as usize].vars {
                let number = self.certificate_var(parent, variable);
                let key = if binary {
                    2 * number + side as u32
                } else {
                    number
                };
                let term = self.bank.var(variable);
                let image = self.binds.apply(&mut self.bank, term, side, &mut renamer);
                sigma.push((key, image));
            }
        }
        sigma.sort_by_key(|&(key, _)| key);
        (out, Some(sigma))
    }

    /// Redo the unification or match of `rule` from empty bindings, exactly as the search did.
    pub(crate) fn bind_rule(&mut self, rule: &Rule) -> bool {
        self.binds.clear();
        match rule {
            Rule::Input { .. } | Rule::Component { .. } => true,
            Rule::Factor {
                parent,
                first,
                second,
            } => {
                let lits = self.lits(*parent);
                self.unify_atoms(
                    lits[*first as usize].atom,
                    0,
                    lits[*second as usize].atom,
                    0,
                )
            }
            Rule::EqRes { parent, pivot } => {
                let Atom::Eq(left, right) =
                    self.store[self.clauses[*parent as usize].lits][*pivot as usize].atom
                else {
                    return false;
                };
                self.binds.unify(&self.bank, left, 0, right, 0)
            }
            Rule::EqFactor {
                parent,
                first,
                second,
            } => {
                let lits = self.lits(*parent);
                let (Atom::Eq(left, _), Atom::Eq(other, _)) =
                    (lits[*first as usize].atom, lits[*second as usize].atom)
                else {
                    return false;
                };
                self.binds.unify(&self.bank, left, 0, other, 0)
            }
            Rule::Resolve {
                left,
                left_lit,
                right,
                right_lit,
            } => {
                let a = self.store[self.clauses[*left as usize].lits][*left_lit as usize].atom;
                let b = self.store[self.clauses[*right as usize].lits][*right_lit as usize].atom;
                self.unify_atoms(a, 0, b, 1)
            }
            Rule::Para {
                source,
                pivot,
                reverse,
                target,
                pos,
            } => {
                let (from, _) = self.equation_sides(*source, *pivot, *reverse);
                let literal = self.store[self.clauses[*target as usize].lits][pos.literal as usize];
                match subterm(&self.bank, literal, pos.root, &pos.path) {
                    Some(at) => self.binds.unify(&self.bank, from, 0, at, 1),
                    None => false,
                }
            }
            Rule::Demod {
                source,
                pivot,
                reverse,
                target,
                pos,
            } => {
                let (from, _) = self.equation_sides(*source, *pivot, *reverse);
                let literal = self.store[self.clauses[*target as usize].lits][pos.literal as usize];
                match subterm(&self.bank, literal, pos.root, &pos.path) {
                    Some(at) => self.binds.matches(&self.bank, from, at),
                    None => false,
                }
            }
        }
    }

    /// Positional unification of two atoms; equations are not tried the other way round.
    fn unify_atoms(&mut self, a: Atom, side_a: u8, b: Atom, side_b: u8) -> bool {
        match (a, b) {
            (Atom::Pred(x), Atom::Pred(y)) => self.binds.unify(&self.bank, x, side_a, y, side_b),
            (Atom::Eq(s, t), Atom::Eq(u, v)) => {
                let mark = self.binds.mark();
                if self.binds.unify(&self.bank, s, side_a, u, side_b)
                    && self.binds.unify(&self.bank, t, side_a, v, side_b)
                {
                    true
                } else {
                    self.binds.undo(mark);
                    false
                }
            }
            _ => false,
        }
    }

    fn compatible(&self, a: Atom, b: Atom) -> bool {
        compatible_atoms(&self.bank, a, b)
    }

    // ---- Admission of new clauses ----

    /// A new conclusion: bounds, tautology and duplicate tests, then storage and admission to passive.
    /// Returns true when the empty clause is found.
    fn derived(&mut self, lits: Vec<Lit>, rule: Rule) -> bool {
        self.derived_with_parents(lits, rule, None)
    }

    fn derived_with_parents(
        &mut self,
        lits: Vec<Lit>,
        rule: Rule,
        parents: Option<GeneratingParents>,
    ) -> bool {
        if self.interrupted.is_some() {
            return false;
        }
        if self
            .options
            .max_generated
            .is_some_and(|limit| self.stats.generated >= limit)
        {
            self.interrupted = Some(Stop::GeneratedLimit);
            return false;
        }
        self.stats.generated += 1;
        if lits.len() > self.literal_limit {
            self.stats.dropped_literals += 1;
            return false;
        }
        let (weight, depth, _) = measure(&self.bank, &lits);
        self.stats.generated_symbols += u64::from(weight);
        if depth > self.options.max_depth {
            self.stats.dropped_depth += 1;
            return false;
        }
        if self
            .options
            .max_weight
            .is_some_and(|maximum| weight > maximum)
        {
            self.stats.dropped_weight += 1;
            return false;
        }
        if self.options.tautologies && is_tautology(&lits) {
            self.stats.tautologies += 1;
            return false;
        }
        if self.options.duplicates {
            let duplicate = if self.avatar.is_some() {
                self.avatar_duplicate(&lits, Some(&rule), None)
            } else {
                self.is_duplicate(&lits)
            };
            if duplicate {
                self.stats.duplicates += 1;
                return false;
            }
        }
        let Some(id) = self.try_push(lits, rule) else {
            return false;
        };
        if let Some(parents) = parents {
            self.generating_parents[id as usize] = parents;
        }
        self.admit(id)
    }

    fn is_duplicate(&self, lits: &[Lit]) -> bool {
        self.seen
            .get(&clause_hash(lits))
            .is_some_and(|&id| self.store[self.clauses[id as usize].lits].as_ref() == lits)
    }

    fn admit(&mut self, id: Id) -> bool {
        if self.interrupted.is_some() {
            return false;
        }
        if self.connected_redundant(id) {
            self.clauses[id as usize].state = State::Deleted;
            self.stats.connected_redundant += 1;
            return false;
        }
        if self.interrupted.is_some() {
            return false;
        }
        // `lrs_early`: refuse on the unsimplified weight, before simplification spends work on the clause. A unit
        // waits for the test after simplification, where it may become the empty clause. A longer clause can become
        // empty too (by subsumption resolution, for example) and is refused here anyway: LRS gives up completeness and
        // its saturation claim, never soundness.
        if self.options.lrs.early
            && self.lrs_limited()
            && self.clauses[id as usize].lits.len() > 1
            && self.lrs_refuses(id, self.selection_weight(id))
        {
            // It stands for its literals in the duplicate test, as a refused clause does after simplification.
            if self.options.duplicates && self.avatar.is_none() {
                let hash = clause_hash(&self.store[self.clauses[id as usize].lits]);
                self.seen.entry(hash).or_insert(id);
            }
            self.lrs_refuse(id);
            return false;
        }
        let mut current = id;
        if self.options.cleanup {
            while let Some(next) = self.cleanup_step(current) {
                self.clauses[current as usize].state = State::Deleted;
                current = next;
            }
        }
        if self.options.forward_demodulation && self.options.demodulate_new {
            let mut steps = 0;
            while steps < self.options.max_rewrites {
                if steps % 16 == 15 && self.out_of_time() {
                    return false;
                }
                let Some((lits, rule)) = self.rewrite_once(current, None) else {
                    break;
                };
                self.clauses[current as usize].state = State::Deleted;
                let Some(next) = self.push_simplified(lits, rule, current) else {
                    return false;
                };
                current = next;
                self.stats.forward_rewrites += 1;
                steps += 1;
            }
            if self.options.tautologies
                && is_tautology(&self.store[self.clauses[current as usize].lits])
            {
                self.stats.tautologies += 1;
                self.clauses[current as usize].state = State::Deleted;
                return false;
            }
        }
        // Simplify a new clause by the active set before it enters passive, as an Otter loop does.
        if self.options.simplify_new {
            let mut steps = 0;
            while steps < self.options.max_rewrites
                && !self.clauses[current as usize].lits.is_empty()
            {
                steps += 1;
                if steps.is_multiple_of(16) && self.out_of_time() {
                    return false;
                }
                if self.options.cleanup
                    && let Some(next) = self.cleanup_step(current)
                {
                    self.clauses[current as usize].state = State::Deleted;
                    current = next;
                    continue;
                }
                if self.options.forward_demodulation
                    && let Some((lits, rule)) = self.rewrite_once(current, None)
                {
                    self.clauses[current as usize].state = State::Deleted;
                    let Some(next) = self.push_simplified(lits, rule, current) else {
                        return false;
                    };
                    current = next;
                    self.stats.forward_rewrites += 1;
                    continue;
                }
                if self.options.subsumption_resolution
                    && let Some(next) = self.subsumption_resolution(current)
                {
                    self.clauses[current as usize].state = State::Deleted;
                    current = next;
                    self.stats.subsumption_resolutions += 1;
                    continue;
                }
                break;
            }
            let lits = &self.store[self.clauses[current as usize].lits];
            if self.options.tautologies && is_tautology(lits) {
                self.stats.tautologies += 1;
                self.clauses[current as usize].state = State::Deleted;
                return false;
            }
            if self.options.forward_subsumption && !lits.is_empty() {
                for (step, other) in self.subsumer_candidates(current).into_iter().enumerate() {
                    if step % 16 == 15 && self.out_of_time() {
                        return false;
                    }
                    if self.dependencies_within(other, current) && self.subsumes(other, current) {
                        self.stats.forward_subsumed += 1;
                        self.clauses[current as usize].state = State::Deleted;
                        return false;
                    }
                }
            }
        }
        if self.interrupted.is_some() {
            return false;
        }
        if self.unit_join_redundant(id, current) {
            self.clauses[current as usize].state = State::Deleted;
            self.stats.unit_join_redundant += 1;
            return false;
        }
        if self.interrupted.is_some() {
            return false;
        }
        if self.clauses[current as usize].lits.is_empty() {
            if self.is_conditional(current) {
                self.avatar_conflict(current);
                return false;
            }
            self.found = Some(current);
            return true;
        }
        if self.avatar.is_some() && self.avatar_split(current) {
            return false;
        }
        if self
            .options
            .max_passive
            .is_some_and(|limit| self.passive >= limit)
        {
            // This candidate has not been admitted or used as a parent. Keep
            // proof records for its ancestors and release only its literals.
            self.clauses[current as usize].state = State::Deleted;
            self.release_literals(current);
            self.stats.passive_limit_dropped += 1;
            self.stats.pruned += 1;
            return false;
        }
        if self.options.duplicates && self.avatar.is_some() {
            let lits = self.lits(current);
            if self.avatar_duplicate(&lits, None, Some(current)) {
                self.stats.duplicates += 1;
                self.clauses[current as usize].state = State::Deleted;
                return false;
            }
            self.avatar_remember(current);
        } else if self.options.duplicates {
            if current != id && self.is_duplicate(&self.store[self.clauses[current as usize].lits])
            {
                self.stats.duplicates += 1;
                self.clauses[current as usize].state = State::Deleted;
                return false;
            }
            let hash = clause_hash(&self.store[self.clauses[current as usize].lits]);
            self.seen.entry(hash).or_insert(current);
        }
        // The limited resource strategy refuses a clause that it estimates the search cannot select in time. The
        // test comes after the duplicate test and the clause keeps its literals, so a later copy is dropped as a
        // duplicate before it is stored, as a copy of a passive clause would be.
        let weight = self.lrs_limited().then(|| self.selection_weight(current));
        if let Some(weight) = weight
            && self.lrs_refuses(current, weight)
        {
            self.lrs_refuse(current);
            return false;
        }
        self.enqueue_weighted(current, weight);
        false
    }

    /// Enter a clause into passive and its selection queues.
    fn enqueue(&mut self, current: Id) {
        self.enqueue_weighted(current, None);
    }

    /// As `enqueue`, with the selection weight when it is already known.
    fn enqueue_weighted(&mut self, current: Id, weight: Option<u32>) {
        self.clauses[current as usize].state = State::Passive;
        let weight = weight.unwrap_or_else(|| self.selection_weight(current));
        self.age_queue.push_back(current);
        self.weight_queue.push(Reverse((weight, current)));
        // Under the set-of-support restriction the inputs outside the support set are selected first: they generate
        // nothing among themselves, and once active they are partners of every clause of the support set.
        if (self.options.inputs_first || (self.sos_active && !self.clauses[current as usize].goal))
            && self.stats.given == 0
        {
            self.input_queue.push_back(current);
        }
        for queue in 0..self.extra_queues.len() {
            let key = self.queue_key(queue, current, weight);
            self.extra_queues[queue].push(Reverse((key, current)));
            self.stats.queue_pushes += 1;
        }
        if !self.layers.is_empty() {
            let feature = self.layer_feature(current);
            for layer in 0..self.layers.len() {
                if feature <= self.layer_cutoffs[layer] {
                    self.layers[layer].0.push_back(current);
                    self.layers[layer].1.push(Reverse((weight, current)));
                }
            }
        }
        self.passive += 1;
        self.stats.passive_added += 1;
        self.stats.passive_peak = self.stats.passive_peak.max(self.passive);
    }

    /// The key of extra queue `queue` for clause `id` of selection weight `weight`: its priority class, then a weight.
    fn queue_key(&mut self, queue: usize, id: Id, weight: u32) -> u64 {
        let goal = self.clauses[id as usize].goal;
        let (class, weight) = match self.options.queues[queue].1 {
            QueueKind::Goal => (u64::from(!goal), weight),
            QueueKind::NonGoal => (u64::from(goal), weight),
            QueueKind::GoalWeight => (u64::from(!goal), self.goal_relative_weight(id)),
            QueueKind::False => (u64::from(!self.falsified(id)), weight),
        };
        (class << 32) | u64::from(weight)
    }

    /// The selection weight with goal symbols counting a quarter, as E's conjecture-relative symbol weight: four times
    /// the symbol count less three per goal symbol occurrence, plus four times the literal and depth penalties.
    fn goal_relative_weight(&self, id: Id) -> u32 {
        let record = &self.clauses[id as usize];
        let mut goal_occurrences = 0u64;
        if !self.goal_symbol_set.is_empty() {
            for literal in &self.store[record.lits] {
                let (left, right) = crate::clause::atom_terms(literal.atom);
                for term in std::iter::once(left).chain(right) {
                    goal_occurrences += self.count_goal_symbols(term);
                }
            }
        }
        let options = self.options;
        let weight = (u64::from(record.weight) * 4).saturating_sub(3 * goal_occurrences)
            + 4 * (u64::from(options.literal_weight) * record.lits.len() as u64
                + u64::from(options.depth_weight) * u64::from(record.depth));
        weight.min(u64::from(u32::MAX)) as u32
    }

    /// Whether the guiding interpretation makes the clause false; false without one and for a clause with more than
    /// `guidance::EVALUATIONS` instances. The evaluations are charged as work.
    fn falsified(&mut self, id: Id) -> bool {
        let Some(model) = self.interpretation.as_deref() else {
            return false;
        };
        let (verdict, steps) = model.falsified(
            &self.bank,
            &self.store[self.clauses[id as usize].lits],
            &mut self.guide_variables,
        );
        self.stats.guide_steps += steps;
        let falsified = verdict == Some(true);
        self.stats.guide_false += u64::from(falsified);
        falsified
    }

    /// The feature that places a clause in the selection layers: its SInE level, or its number of positive literals.
    fn layer_feature(&self, id: Id) -> u32 {
        let record = &self.clauses[id as usize];
        if self.options.sine_layer {
            record.level
        } else {
            self.store[record.lits]
                .iter()
                .filter(|literal| literal.positive)
                .count() as u32
        }
    }

    /// One checked renaming step: drop a literal t != t, or the second of two identical literals.
    fn cleanup_step(&mut self, id: Id) -> Option<Id> {
        let lits = self.lits_in(id);
        let mut rule = None;
        for (index, literal) in lits.iter().enumerate() {
            if let Atom::Eq(left, right) = literal.atom
                && !literal.positive
                && left == right
            {
                rule = Some(Rule::EqRes {
                    parent: id,
                    pivot: index as u16,
                });
                break;
            }
        }
        // Destructive equality resolution: a clause with x != t, x not in t, is equivalent to its resolvent.
        if rule.is_none() && self.options.der {
            for (index, literal) in lits.iter().enumerate() {
                let Atom::Eq(left, right) = literal.atom else {
                    continue;
                };
                if literal.positive {
                    continue;
                }
                let solvable = |variable: TermId, other: TermId| {
                    self.bank
                        .as_var(variable)
                        .is_some_and(|x| !self.bank.contains_var(other, x))
                };
                if solvable(left, right) || solvable(right, left) {
                    rule = Some(Rule::EqRes {
                        parent: id,
                        pivot: index as u16,
                    });
                    break;
                }
            }
        }
        if rule.is_none() {
            'pairs: for first in 0..lits.len() {
                for second in first + 1..lits.len() {
                    if lits[first] == lits[second] {
                        rule = Some(Rule::Factor {
                            parent: id,
                            first: first as u16,
                            second: second as u16,
                        });
                        break 'pairs;
                    }
                }
            }
        }
        self.give_lits(lits);
        let rule = rule?;
        // The renaming steps need no unifier; destructive equality resolution binds its variable.
        if !self.bind_rule(&rule) {
            self.binds.clear();
            return None;
        }
        let (out, _) = self.conclude(&rule, false);
        self.binds.clear();
        self.stats.cleanup_steps += 1;
        self.push_simplified(out, rule, id)
    }

    /// Whether the time limit or the work limit has passed or the portfolio cancelled this search, recording the
    /// stop. The per-clause simplification loops call it every 16 steps, since they can run up to `max_rewrites`
    /// steps without reaching another check; so do the subsumption loops and backward demodulation, one step per
    /// candidate clause.
    fn out_of_time(&mut self) -> bool {
        if self.interrupted.is_some() {
            return true;
        }
        if crate::portfolio::cancelled() {
            self.interrupted = Some(Stop::Cancelled);
            return true;
        }
        if self
            .limits
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            self.interrupted = Some(Stop::Time);
            return true;
        }
        if self.out_of_work() {
            self.interrupted = Some(Stop::Work);
            return true;
        }
        false
    }

    /// Run a debug cross-check without charging its work: the counters the work unit reads are restored after it, so
    /// a debug build stops where a release build does. The checks intern no terms.
    fn uncounted<T>(&mut self, check: impl FnOnce(&mut Self) -> T) -> T {
        let stats = self.stats.clone();
        let order = crate::work::order_steps();
        let result = check(self);
        self.stats = stats;
        crate::work::set_order_steps(order);
        result
    }

    /// The work units this search has used (`crate::work::units`).
    pub fn work(&self) -> u64 {
        let propagations = self
            .avatar
            .as_ref()
            .map_or(0, |avatar| avatar.sat.propagations);
        let order = crate::work::order_steps().wrapping_sub(self.order_base);
        crate::work::units(&self.stats, propagations, order, self.bank.created())
    }

    fn out_of_work(&self) -> bool {
        self.limits.work.is_some_and(|limit| self.work() >= limit)
    }

    /// The storage estimate of this search (`crate::work::storage_bytes`).
    pub fn storage_bytes(&self) -> u64 {
        let queued: u64 = self
            .extra_queues
            .iter()
            .map(|queue| queue.len() as u64)
            .sum();
        crate::work::storage_bytes(
            self.bank.len() as u64,
            self.clauses.len() as u64,
            self.store.len() as u64,
        )
        .saturating_add(queued.saturating_mul(crate::work::QUEUE_ENTRY_BYTES))
    }

    // ---- Simplification by the active set ----

    fn delete(&mut self, id: Id) {
        let previous = self.clauses[id as usize].state;
        self.clauses[id as usize].state = State::Deleted;
        if previous == State::Active {
            // The entries in `active` and `units` stay until the next compaction; every reader skips them.
            self.active_dead += 1;
            if self.active_dead > 64 && self.active_dead * 2 > self.active.len() {
                self.compact_active();
            }
            self.index_remove(id);
        }
    }

    /// Remove a deleted clause's entries from the two trees, which every reader would skip. Only without
    /// splitting: a clause reinstated by splitting is found again at its earlier entries, as in the lists.
    fn index_remove(&mut self, id: Id) {
        if self.avatar.is_some() {
            return;
        }
        let index = &mut self.index;
        if let Some(leaves) = index.demodulator_leaves.remove(&id) {
            for leaf in leaves {
                if leaf != 0 {
                    index.demodulators.retain(leaf, |&(_, unit, _)| unit != id);
                }
            }
        }
        if let Some(leaf) = index.literal_leaves.remove(&id) {
            index.literals.retain(leaf, |&other| other != id);
        }
    }

    /// Drop the entries of clauses no longer active from `active` and `units`, keeping the order of the rest.
    fn compact_active(&mut self) {
        let clauses = &self.clauses;
        self.active
            .retain(|&id| clauses[id as usize].state == State::Active);
        self.units
            .retain(|&id| clauses[id as usize].state == State::Active);
        self.active_dead = 0;
    }

    /// The active clauses in activation order, as `active` read without its stale entries.
    fn live_active(&self) -> Vec<Id> {
        self.active
            .iter()
            .copied()
            .filter(|&id| self.clauses[id as usize].state == State::Active)
            .collect()
    }

    fn is_unit_equation(&self, id: Id) -> bool {
        let lits = &self.store[self.clauses[id as usize].lits];
        lits.len() == 1 && lits[0].positive && matches!(lits[0].atom, Atom::Eq(..))
    }

    /// One demodulation step on `target` by an active unit equation (or only by `only`), as a conclusion and rule.
    fn rewrite_once(&mut self, target: Id, only: Option<Id>) -> Option<(Vec<Lit>, Rule)> {
        if only.is_none() && self.units.is_empty() {
            return None;
        }
        if only.is_none() && self.options.index {
            return self.rewrite_once_indexed(target);
        }
        let lits = self.lits(target);
        // Positions in `positions` order, in a buffer reused between calls; a `Pos` is built only for the one used.
        let mut buffer = std::mem::take(&mut self.position_buffer);
        let mut found = None;
        'literals: for (index, literal) in lits.iter().enumerate() {
            buffer.fill(&self.bank, *literal);
            for entry in 0..buffer.entries.len() {
                let (at, root, _, length) = buffer.entries[entry];
                // The root of a side of a positive equation: the one place the redundancy criterion can reject a rewrite.
                let root_of = length == 0
                    && literal.positive
                    && matches!(literal.atom, Atom::Eq(..))
                    && matches!(root, Root::Left | Root::Right);
                if let Some((unit, reverse)) = self.rewrite_at(target, only, at, root_of, None) {
                    let rule = Rule::Demod {
                        source: unit,
                        pivot: 0,
                        reverse,
                        target,
                        pos: buffer.pos(entry, index as u16),
                    };
                    let (out, _) = self.conclude(&rule, false);
                    self.binds.clear();
                    found = Some((out, rule));
                    break 'literals;
                }
            }
        }
        self.position_buffer = buffer;
        found
    }

    /// `rewrite_once` by any active unit, with the demodulator tree: each literal is flattened once, its
    /// non-variable items in order are the positions `PositionBuffer` lists, and each position is a range of it.
    /// A position is the root of a side of an equation when its item starts one of the two sides.
    /// With `rewrite_cache` a subterm listed as irreducible is skipped whole, and each subterm whose positions all
    /// failed for reasons that do not depend on `target` is listed. The rewrite found is the same either way.
    fn rewrite_once_indexed(&mut self, target: Id) -> Option<(Vec<Lit>, Rule)> {
        let lits = self.lits_in(target);
        let mut query = std::mem::take(&mut self.index.query);
        let cache = self.options.rewrite_cache && self.avatar.is_none();
        let mut marks = std::mem::take(&mut self.index.irreducible.marks);
        let mut found = None;
        'literals: for (index, literal) in lits.iter().enumerate() {
            query.clear();
            query.push_atom_args(&self.bank, literal.atom, false);
            let equation = literal.positive && matches!(literal.atom, Atom::Eq(..));
            if cfg!(debug_assertions) {
                // The positions, and which of them are roots of a side, are the ones `rewrite_once` reads.
                let mut buffer = crate::clause::PositionBuffer::default();
                buffer.fill(&self.bank, *literal);
                let listed: Vec<(TermId, bool)> = buffer
                    .entries
                    .iter()
                    .map(|&(at, root, _, length)| {
                        let root_of =
                            length == 0 && equation && matches!(root, Root::Left | Root::Right);
                        (at, root_of)
                    })
                    .collect();
                let flat: Vec<(TermId, bool)> = (0..query.items.len())
                    .filter(|&start| query.items[start].0 != VARIABLE)
                    .map(|start| {
                        let root_of =
                            equation && (start == 0 || start == query.items[0].1 as usize);
                        (query.terms[start], root_of)
                    })
                    .collect();
                assert_eq!(listed, flat);
            }
            marks.clear();
            marks.push(0);
            let mut start = 0;
            let mut rewrite = None;
            while start < query.items.len() {
                let (code, end) = query.items[start];
                let failed = marks[start];
                if code == VARIABLE {
                    marks.push(failed);
                    start += 1;
                    continue;
                }
                let at = query.terms[start];
                if cache && self.index.irreducible.contains(at) {
                    if cfg!(debug_assertions) {
                        self.check_irreducible(target, &query, start);
                    }
                    self.stats.rewrite_skips += 1;
                    marks.resize(end as usize + 1, failed);
                    start = end as usize;
                    continue;
                }
                let root_of = equation && (start == 0 || start == query.items[0].1 as usize);
                self.index.irreducible.dependent = false;
                if let Some(pair) =
                    self.rewrite_at(target, None, at, root_of, Some((&query, start)))
                {
                    rewrite = Some((start, pair));
                    break;
                }
                marks.push(failed + u32::from(self.index.irreducible.dependent));
                start += 1;
            }
            if cache {
                // The subterms whose positions were all tried or skipped, none failing because of `target`.
                let tried = marks.len() - 1;
                for first in 0..tried {
                    let (code, end) = query.items[first];
                    let end = end as usize;
                    if code != VARIABLE && end <= tried && marks[end] == marks[first] {
                        self.index.irreducible.insert(query.terms[first]);
                    }
                }
            }
            if let Some((start, (unit, reverse))) = rewrite {
                let at = query.terms[start];
                let pos = query.pos(literal.atom, index as u16, start);
                if cfg!(debug_assertions) {
                    let mut buffer = crate::clause::PositionBuffer::default();
                    buffer.fill(&self.bank, *literal);
                    let entry = query.items[..start]
                        .iter()
                        .filter(|&&(code, _)| code != VARIABLE)
                        .count();
                    assert_eq!(buffer.entries[entry].0, at);
                    assert_eq!(buffer.pos(entry, index as u16), pos);
                }
                let rule = Rule::Demod {
                    source: unit,
                    pivot: 0,
                    reverse,
                    target,
                    pos,
                };
                let (out, _) = self.conclude(&rule, false);
                self.binds.clear();
                found = Some((out, rule));
                break 'literals;
            }
        }
        self.index.irreducible.marks = marks;
        self.index.query = query;
        self.give_lits(lits);
        found
    }

    /// Debug builds: no position of the subterm at `start` of `query`, which `rewrite_cache` lists as irreducible,
    /// is rewritten by an active unit.
    fn check_irreducible(&mut self, target: Id, query: &Flat, start: usize) {
        for position in start..query.items[start].1 as usize {
            if query.items[position].0 == VARIABLE {
                continue;
            }
            let at = query.terms[position];
            let rewrites = self.uncounted(|search| {
                let found = search.rewrite_at(target, None, at, false, Some((query, position)));
                search.binds.clear();
                found.is_some()
            });
            assert!(!rewrites, "term {at}, listed as irreducible, is rewritten");
        }
    }

    /// The first (unit, side) that rewrites the subterm `at` of `target`, with the match left in the bindings.
    /// The pairs come in the order the linear scan tries them; the index keeps only those whose side may rewrite
    /// and generalizes the subterm (`flat` holds it from the given item on), the others cannot rewrite it.
    fn rewrite_at(
        &mut self,
        target: Id,
        only: Option<Id>,
        at: TermId,
        root_of: bool,
        flat: Option<(&Flat, usize)>,
    ) -> Option<(Id, bool)> {
        match (only, self.options.index, self.bank.head(at)) {
            (Some(unit), _, _) => {
                for reverse in [false, true] {
                    if self.rewrites_with(target, unit, reverse, at, root_of) {
                        return Some((unit, reverse));
                    }
                }
            }
            (None, true, Head::Sym(symbol)) => {
                let (query, start) = flat.expect("the flattened literal of an indexed rewrite");
                debug_assert_eq!(query.items[start].0, symbol);
                let mut candidates = std::mem::take(&mut self.index.found_demodulators);
                candidates.clear();
                self.index.demodulators.generalizations(
                    symbol as usize,
                    &query.items,
                    start + 1,
                    query.items[start].1 as usize,
                    &mut candidates,
                );
                // Sequence order is the order of the sides listed under this top symbol.
                if candidates.len() > 1 {
                    candidates.sort_unstable_by_key(|&(sequence, _, _)| sequence);
                }
                if cfg!(debug_assertions) {
                    self.uncounted(|search| search.check_demodulators(target, at, &candidates));
                }
                // The candidates are fixed before they are tried: nothing here activates or deletes a clause.
                let entries = self.index.demodulators.len();
                let mut result = None;
                for &(_, unit, reverse) in &candidates {
                    if self.clauses[unit as usize].state == State::Active
                        && self.rewrites_with(target, unit, reverse, at, root_of)
                    {
                        result = Some((unit, reverse));
                        break;
                    }
                }
                debug_assert_eq!(self.index.demodulators.len(), entries);
                self.index.found_demodulators = candidates;
                if result.is_some() {
                    return result;
                }
            }
            (None, true, Head::Var(_)) => {}
            (None, false, _) => {
                let length = self.units.len();
                for position in 0..length {
                    let unit = self.units[position];
                    if self.clauses[unit as usize].state != State::Active {
                        continue;
                    }
                    for reverse in [false, true] {
                        if self.rewrites_with(target, unit, reverse, at, root_of) {
                            return Some((unit, reverse));
                        }
                    }
                }
                debug_assert_eq!(self.units.len(), length);
            }
        }
        None
    }

    /// Debug builds: every active unit side that may rewrite and matches `at` is among the tree's candidates.
    fn check_demodulators(&mut self, target: Id, at: TermId, candidates: &[(u32, Id, bool)]) {
        for position in 0..self.units.len() {
            let unit = self.units[position];
            if unit == target || self.clauses[unit as usize].state != State::Active {
                continue;
            }
            for reverse in [false, true] {
                let (from, _) = self.equation_sides(unit, 0, reverse);
                if self.bank.as_var(from).is_some()
                    || matches!(self.side_order(unit, 0, reverse), Cmp::Less | Cmp::Equal)
                {
                    continue;
                }
                self.binds.clear();
                let matched = self.binds.matches(&self.bank, from, at);
                self.binds.clear();
                assert!(
                    !matched
                        || candidates
                            .iter()
                            .any(|&(_, other, side)| other == unit && side == reverse),
                    "demodulator {unit} side {reverse} matches but is not retrieved"
                );
            }
        }
    }

    /// Whether side `reverse` of the unit equation `unit` rewrites `at` in `target`: the side is not a variable and
    /// not smaller than the other, it matches `at` binding every variable of the other side, and for an
    /// incomparable pair the instance is ordered. With `root_of`, `at` is the root of a side of a positive equation of
    /// `target`, and a rewrite the redundancy criterion does not justify is skipped under `demod_check` and counted
    /// in `demod_unjustified` otherwise. On success the match stays in the bindings.
    fn rewrites_with(
        &mut self,
        target: Id,
        unit: Id,
        reverse: bool,
        at: TermId,
        root_of: bool,
    ) -> bool {
        self.stats.rewrite_tries += 1;
        if unit == target || !self.dependencies_within(unit, target) {
            self.index.irreducible.dependent = true;
            return false;
        }
        let (from, to) = self.equation_sides(unit, 0, reverse);
        if self.bank.as_var(from).is_some() {
            return false;
        }
        let oriented = self.side_order(unit, 0, reverse);
        if matches!(oriented, Cmp::Less | Cmp::Equal) {
            return false;
        }
        self.binds.clear();
        if !self.binds.matches(&self.bank, from, at) || !self.binds.side0_bound(&self.bank, to) {
            self.binds.clear();
            return false;
        }
        if oriented == Cmp::Incomparable {
            let mut renamer = Renamer::new();
            let from_instance = self.binds.apply(&mut self.bank, from, 0, &mut renamer);
            let to_instance = self.binds.apply(&mut self.bank, to, 0, &mut renamer);
            if self.order.compare(&self.bank, from_instance, to_instance) != Cmp::Greater {
                self.binds.clear();
                return false;
            }
        }
        if root_of {
            let lits = self.lits_in(target);
            let justified = self.root_rewrite_justified(&lits, at, to);
            self.give_lits(lits);
            if !justified {
                if self.options.demod_check {
                    self.binds.clear();
                    self.index.irreducible.dependent = true;
                    return false;
                }
                self.stats.demod_unjustified += 1;
            }
        }
        true
    }

    /// The atom fingerprints of literal `literal` of `id`: from its filter when it has one.
    fn atom_prints_of(&self, id: Id, literal: usize) -> [Fingerprint; 2] {
        let record = &self.clauses[id as usize];
        match record.filter() {
            Some(filter) => filter.atom_prints[literal],
            None => atom_prints(&self.bank, self.store[record.lits][literal].atom),
        }
    }

    /// False only when `rewrite_once(other, Some(unit))` finds nothing: no subterm of the active clause `other`
    /// matches a side of the unit equation `unit` that may rewrite. Then that call would only have read clauses,
    /// so skipping it changes nothing.
    fn may_be_rewritten(&mut self, unit: Id, other: Id) -> bool {
        let mut sides = [None; 2];
        for (slot, reverse) in [false, true].into_iter().enumerate() {
            let (from, _) = self.equation_sides(unit, 0, reverse);
            if self.bank.as_var(from).is_none()
                && !matches!(self.side_order(unit, 0, reverse), Cmp::Less | Cmp::Equal)
            {
                sides[slot] = Some(from);
            }
        }
        let Some(filter) = self.clauses[other as usize].filter() else {
            return true;
        };
        let (bank, binds, stats) = (&self.bank, &mut self.binds, &mut self.stats);
        for list in &filter.positions {
            for &(_, at) in list.iter() {
                for from in sides.into_iter().flatten() {
                    if bank.head(from) != bank.head(at) {
                        continue;
                    }
                    // A match attempt here stands in for a demodulation try (`crate::work`).
                    stats.rewrite_tries += 1;
                    binds.clear();
                    let matched = binds.matches(bank, from, at);
                    binds.clear();
                    if matched {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// The term order of equation literal `literal` of `id`, left side against right (or right against left
    /// with `reverse`). An active clause has both computed in its filter; others compute it here.
    fn side_order(&self, id: Id, literal: usize, reverse: bool) -> Cmp {
        let record = &self.clauses[id as usize];
        if let Some(&(forward, backward)) =
            record.filter().and_then(|filter| filter.sides.get(literal))
        {
            return if reverse { backward } else { forward };
        }
        let Atom::Eq(left, right) = self.store[record.lits][literal].atom else {
            unreachable!("the order of the sides of an equation");
        };
        if reverse {
            self.order.compare(&self.bank, right, left)
        } else {
            self.order.compare(&self.bank, left, right)
        }
    }

    /// Whether rewriting `rewritten`, the root of a side of a positive equation of `lits`, by the current match
    /// of a unit l = r (`to` is r) deletes a clause that the redundancy criterion makes redundant, that is (l = r)sigma
    /// is below the clause (Bachmair and Ganzinger 1994). Only such a root rewrite can fail: a strict subterm, a
    /// predicate argument and a negative literal are always above the instance. Incomparable counts as failure.
    fn root_rewrite_justified(&mut self, lits: &[Lit], rewritten: TermId, to: TermId) -> bool {
        let mut renamer = Renamer::new();
        let small = self.binds.apply(&mut self.bank, to, 0, &mut renamer);
        let big = self.binds.apply(&mut self.bank, rewritten, 1, &mut renamer);
        let unit = Lit {
            positive: true,
            atom: Atom::Eq(big, small),
        };
        for other in lits {
            let renamed = match other.atom {
                Atom::Eq(a, b) => Atom::Eq(
                    self.binds.apply(&mut self.bank, a, 1, &mut renamer),
                    self.binds.apply(&mut self.bank, b, 1, &mut renamer),
                ),
                Atom::Pred(a) => Atom::Pred(self.binds.apply(&mut self.bank, a, 1, &mut renamer)),
            };
            let renamed = Lit {
                positive: other.positive,
                atom: renamed,
            };
            match self.order.compare_literals(&self.bank, renamed, unit) {
                Cmp::Greater => return true,
                Cmp::Equal if lits.len() > 1 => return true,
                _ => {}
            }
        }
        false
    }

    /// Multiset subsumption: some instance of `general` maps its literals to distinct literals of `special`.
    fn subsumes(&mut self, general: Id, special: Id) -> bool {
        let small = &self.store[self.clauses[general as usize].lits];
        let large = &self.store[self.clauses[special as usize].lits];
        if small.len() > large.len() {
            return false;
        }
        for literal in small.iter() {
            if !large.iter().any(|other| {
                other.positive == literal.positive
                    && compatible_atoms(&self.bank, literal.atom, other.atom)
            }) {
                return false;
            }
        }
        let budget = u64::from(self.options.subsumption_budget);
        let found = self.match_set.subsumes(&self.bank, small, large, budget);
        self.stats.subsumption_tests += 1;
        self.stats.subsumption_steps += self.match_set.steps.min(budget);
        if cfg!(debug_assertions)
            && let Some(found) = found
        {
            // The literal-by-literal search finds the same answer when it stays within its budget.
            let (small, large) = (self.lits(general), self.lits(special));
            self.binds.clear();
            let mut left = self.options.subsumption_budget;
            let mut used = vec![false; large.len()];
            let linear = subsume_from(
                &mut self.binds,
                &self.bank,
                (&small, &large),
                0,
                &mut used,
                &mut left,
            );
            self.binds.clear();
            assert!(left == 0 || linear == found, "{general} {special}");
        }
        found.unwrap_or(false)
    }

    /// Forward subsumption resolution by an active clause D = L' | E of the clause C = L | R, when L'σ is the
    /// complement of L and every literal of Eσ is in R. Returns R as a new clause.
    fn subsumption_resolution(&mut self, target: Id) -> Option<Id> {
        let c = self.lits_in(target);
        // With the index: D's one indexed literal matches a literal of C either with the same key or, for the
        // resolved literal, with the complementary one; the tree returns the D whose indexed literal generalizes
        // one of them (equations in both orientations, a superset of the positional match).
        let candidates = if self.options.index {
            let mut found = Vec::new();
            let symbols = self.literal_query(&c, true, &mut found).all_bits();
            // Every symbol of D occurs in C: the literals of D other than the resolved one match literals of C,
            // and the resolved one matches the complement of one.
            found.retain(|&id| {
                let record = &self.clauses[id as usize];
                record.state == State::Active
                    && record
                        .filter()
                        .is_none_or(|filter| filter.summary.all_bits() & !symbols == 0)
            });
            let found = self.in_activation_order(found);
            if cfg!(debug_assertions) {
                self.uncounted(|search| search.check_resolvers(&c, target, &found));
            }
            found
        } else {
            self.live_active()
        };
        // D's literals are copied into a buffer reused between calls.
        let mut d = std::mem::take(&mut self.candidate_lits);
        let mut result = None;
        let budget = u64::from(self.options.subsumption_budget);
        for other in candidates {
            d.clear();
            d.extend_from_slice(&self.store[self.clauses[other as usize].lits]);
            if other == target || d.len() > c.len() || !self.dependencies_within(other, target) {
                continue;
            }
            if !d
                .iter()
                .all(|ld| c.iter().any(|lc| self.compatible(ld.atom, lc.atom)))
            {
                continue;
            }
            let found = self.match_set.resolves(&self.bank, &d, &c, budget);
            self.stats.subsumption_steps += self.match_set.steps.min(budget);
            if cfg!(debug_assertions)
                && let Some(found) = found
            {
                self.check_resolution(&d, &c, found);
            }
            if let Some(Some((j, i))) = found {
                let partners = self.match_set.chosen.clone();
                if let Some(made) = self.resolve_away(target, i, other, j, &partners) {
                    result = Some(made);
                    break;
                }
            }
        }
        self.candidate_lits = d;
        self.give_lits(c);
        result
    }

    /// Debug builds: the nested loops over (j, i) with `match_into` find the same first pair as the match set,
    /// unless they run out of budget.
    fn check_resolution(&mut self, d: &[Lit], c: &[Lit], found: Option<(usize, usize)>) {
        let mut first = None;
        let mut exhausted = false;
        'pairs: for (j, ld) in d.iter().enumerate() {
            for (i, lc) in c.iter().enumerate() {
                if ld.positive == lc.positive || !self.compatible(ld.atom, lc.atom) {
                    continue;
                }
                self.binds.clear();
                let mut budget = self.options.subsumption_budget;
                let matched = match_atom(&mut self.binds, &self.bank, ld.atom, lc.atom)
                    && match_into(&mut self.binds, &self.bank, (d, j), 0, (c, i), &mut budget);
                self.binds.clear();
                exhausted |= budget == 0;
                if matched {
                    first = Some((j, i));
                    break 'pairs;
                }
            }
        }
        assert!(exhausted || first == found, "{first:?} {found:?}");
    }

    /// Debug builds: every active clause whose literals pass the matching test of subsumption resolution
    /// against `c` is among the candidates.
    fn check_resolvers(&mut self, c: &[Lit], target: Id, candidates: &[Id]) {
        for other in self.live_active() {
            if other == target
                || candidates
                    .binary_search_by_key(&self.clauses[other as usize].activation, |&id| {
                        self.clauses[id as usize].activation
                    })
                    .is_ok()
            {
                continue;
            }
            let d = self.lits(other);
            let mut found = false;
            for (j, ld) in d.iter().enumerate() {
                for (i, lc) in c.iter().enumerate() {
                    if ld.positive == lc.positive || !self.compatible(ld.atom, lc.atom) {
                        continue;
                    }
                    self.binds.clear();
                    let mut budget = self.options.subsumption_budget;
                    found |= match_atom(&mut self.binds, &self.bank, ld.atom, lc.atom)
                        && match_into(&mut self.binds, &self.bank, (&d, j), 0, (c, i), &mut budget);
                    self.binds.clear();
                }
            }
            assert!(!found, "resolver {other} of {target} is not retrieved");
        }
    }

    /// Emit a subsumption resolution as the checker's steps: `resolve` of C (left) and D (right), then one
    /// `factor` for each literal of the instantiated E, which comes last, onto the literal of R that the match sent
    /// it to (`partners[k]`, a literal of C other than i, for literal k of D). Since the match binds only D's
    /// variables, each such literal of the resolvent equals its partner and the factor drops the copy. The result is
    /// kept only when it is exactly R with its variables renumbered; otherwise nothing is used.
    fn resolve_away(
        &mut self,
        target: Id,
        i: usize,
        other: Id,
        j: usize,
        partners: &[u16],
    ) -> Option<Id> {
        self.stats.resolutions_built += 1;
        let size = self.clauses[target as usize].lits.len() - 1;
        self.binds.clear();
        let mut renamer = Renamer::new();
        let mut expected = Vec::with_capacity(size);
        for (index, literal) in self.lits(target).into_iter().enumerate() {
            if index != i {
                expected.push(self.instance(literal, 0, &mut renamer));
            }
        }
        let rule = Rule::Resolve {
            left: target,
            left_lit: i as u16,
            right: other,
            right_lit: j as u16,
        };
        if !self.bind_rule(&rule) {
            self.binds.clear();
            return None;
        }
        let (out, _) = self.conclude(&rule, false);
        self.binds.clear();
        let mut current = self.push_simplified(out, rule, target)?;
        let mut made = vec![current];
        // The literals of E in the conclusion, in order: D's literals but j. The last one is factored first.
        let mut pending: Vec<usize> = (0..self.clauses[other as usize].lits.len())
            .filter(|&k| k != j)
            .collect();
        while self.clauses[current as usize].lits.len() > size {
            let last = self.clauses[current as usize].lits.len() - 1;
            let Some(k) = pending.pop() else { break };
            let Some(&target_literal) = partners.get(k) else {
                break;
            };
            let first = target_literal as usize - usize::from(target_literal as usize > i);
            let rule = Rule::Factor {
                parent: current,
                first: first as u16,
                second: last as u16,
            };
            if first >= size || !self.bind_rule(&rule) {
                self.binds.clear();
                break;
            }
            let (out, _) = self.conclude(&rule, false);
            self.binds.clear();
            current = self.push_simplified(out, rule, current)?;
            made.push(current);
        }
        if self.store[self.clauses[current as usize].lits].as_ref() != expected.as_slice() {
            for id in made {
                self.clauses[id as usize].state = State::Deleted;
            }
            return None;
        }
        for &id in &made[..made.len() - 1] {
            self.clauses[id as usize].state = State::Deleted;
        }
        Some(current)
    }

    /// Forward simplification of a selected clause: tautology deletion, renaming steps, demodulation, subsumption
    /// resolution and forward subsumption. Returns the simplified clause, or None when it was deleted.
    fn simplify_given(&mut self, id: Id) -> Option<Id> {
        let mut current = id;
        let mut rewrites = 0;
        let mut steps: u32 = 0;
        loop {
            if self.interrupted.is_some() {
                return None;
            }
            steps += 1;
            if steps.is_multiple_of(16) && self.out_of_time() {
                return None;
            }
            if self.options.tautologies
                && is_tautology(&self.store[self.clauses[current as usize].lits])
            {
                self.stats.tautologies += 1;
                self.delete(current);
                return None;
            }
            if self.options.cleanup
                && let Some(next) = self.cleanup_step(current)
            {
                self.delete(current);
                current = next;
                continue;
            }
            if self.options.forward_demodulation
                && rewrites < self.options.max_rewrites
                && let Some((lits, rule)) = self.rewrite_once(current, None)
            {
                self.delete(current);
                current = self.push_simplified(lits, rule, current)?;
                self.stats.forward_rewrites += 1;
                rewrites += 1;
                continue;
            }
            if self.options.subsumption_resolution
                && let Some(next) = self.subsumption_resolution(current)
            {
                self.delete(current);
                current = next;
                self.stats.subsumption_resolutions += 1;
                continue;
            }
            break;
        }
        if self.options.forward_subsumption && !self.clauses[current as usize].lits.is_empty() {
            for (step, other) in self.subsumer_candidates(current).into_iter().enumerate() {
                if step % 16 == 15 && self.out_of_time() {
                    return None;
                }
                if self.dependencies_within(other, current) && self.subsumes(other, current) {
                    self.stats.forward_subsumed += 1;
                    self.delete(current);
                    return None;
                }
            }
        }
        Some(current)
    }

    /// Backward subsumption and backward demodulation by the new given clause. Returns true on the empty clause.
    fn simplify_active(&mut self, given: Id) -> bool {
        if self.options.backward_subsumption {
            let candidates = self.subsumed_candidates(given);
            if cfg!(debug_assertions) && self.options.index {
                // Every active clause the given clause subsumes is a candidate.
                self.uncounted(|search| {
                    for other in search.live_active() {
                        assert!(
                            other == given
                                || candidates.contains(&other)
                                || !search.subsumes(given, other),
                            "subsumed clause {other} of {given} is not retrieved"
                        );
                    }
                });
            }
            for (step, other) in candidates.into_iter().enumerate() {
                if step % 16 == 15 && self.out_of_time() {
                    return false;
                }
                if other != given
                    && self.dependencies_within(given, other)
                    && self.subsumes(given, other)
                {
                    self.stats.backward_subsumed += 1;
                    self.delete(other);
                }
            }
        }
        if self.options.backward_demodulation && self.is_unit_equation(given) {
            for (step, other) in self.rewrite_candidates(given).into_iter().enumerate() {
                if self.interrupted.is_some() || (step % 16 == 15 && self.out_of_time()) {
                    return false;
                }
                if other == given || self.clauses[other as usize].state != State::Active {
                    continue;
                }
                if !self.may_be_rewritten(given, other) {
                    if cfg!(debug_assertions) {
                        let rewritten = self
                            .uncounted(|search| search.rewrite_once(other, Some(given)).is_some());
                        assert!(!rewritten);
                    }
                    continue;
                }
                if let Some((lits, rule)) = self.rewrite_once(other, Some(given)) {
                    self.stats.backward_rewrites += 1;
                    self.delete(other);
                    if self.derived_with_parents(lits, rule, self.generating_parents(other)) {
                        return true;
                    }
                }
            }
        }
        false
    }

    // ---- Selection and eligibility ----

    fn eligibility(&mut self, id: Id) {
        if self.clauses[id as usize].given.is_some() {
            return;
        }
        let lits = self.lits(id);
        let count = lits.len();
        let mut result = Eligibility {
            selected: None,
            maximal: vec![true; count],
            strictly_maximal: vec![true; count],
        };
        if self.options.ordering {
            let is_negative = |literal: &Lit| {
                !(literal.positive
                    ^ (self.options.selection_reverse && matches!(literal.atom, Atom::Pred(_))))
            };
            let lookahead: Vec<(usize, u64)> = if matches!(
                self.options.selection,
                Selection::Lookahead | Selection::LookaheadAny | Selection::LookaheadBalanced
            ) {
                let negative: Vec<(usize, Lit)> = lits
                    .iter()
                    .copied()
                    .enumerate()
                    .filter(|(_, literal)| {
                        matches!(
                            self.options.selection,
                            Selection::LookaheadAny | Selection::LookaheadBalanced
                        ) || is_negative(literal)
                    })
                    .collect();
                negative
                    .into_iter()
                    .map(|(index, literal)| (index, self.lookahead_count(literal)))
                    .collect()
            } else {
                Vec::new()
            };
            let weight = |literal: &Lit| match literal.atom {
                Atom::Pred(term) => self.bank.weight(term),
                Atom::Eq(left, right) => self
                    .bank
                    .weight(left)
                    .saturating_add(self.bank.weight(right)),
            };
            let is_negative = |literal: &Lit| {
                !(literal.positive
                    ^ (self.options.selection_reverse && matches!(literal.atom, Atom::Pred(_))))
            };
            let negatives = lits
                .iter()
                .enumerate()
                .filter(|(_, literal)| is_negative(literal));
            let partners = &lookahead;
            result.selected = match self.options.selection {
                Selection::None => None,
                Selection::GroundNegative => negatives
                    .max_by_key(|(index, literal)| {
                        let ground = match literal.atom {
                            Atom::Pred(term) => self.bank.ground(term),
                            Atom::Eq(left, right) => {
                                self.bank.ground(left) && self.bank.ground(right)
                            }
                        };
                        (ground, weight(literal), Reverse(*index))
                    })
                    .map(|(index, _)| index as u16),
                Selection::NegativeEquality => negatives
                    .max_by_key(|(index, literal)| {
                        (
                            matches!(literal.atom, Atom::Eq(_, _)),
                            weight(literal),
                            Reverse(*index),
                        )
                    })
                    .map(|(index, _)| index as u16),
                Selection::HeaviestNegative | Selection::HeaviestBalanced => negatives
                    .max_by_key(|(index, literal)| (weight(literal), Reverse(*index)))
                    .map(|(index, _)| index as u16),
                Selection::HeaviestAny => lits
                    .iter()
                    .enumerate()
                    .max_by_key(|(index, literal)| (weight(literal), Reverse(*index)))
                    .map(|(index, _)| index as u16),
                Selection::NegativeEqualityAny => lits
                    .iter()
                    .enumerate()
                    .max_by_key(|(index, literal)| {
                        (
                            !literal.positive && matches!(literal.atom, Atom::Eq(_, _)),
                            weight(literal),
                            is_negative(literal),
                            Reverse(*index),
                        )
                    })
                    .map(|(index, _)| index as u16),
                Selection::LightestNegative => negatives
                    .min_by_key(|(index, literal)| (weight(literal), *index))
                    .map(|(index, _)| index as u16),
                // Fewest partners first; among equals the heavier literal, then the first one.
                Selection::Lookahead | Selection::LookaheadAny => partners
                    .iter()
                    .min_by_key(|&&(index, count)| (count, Reverse(weight(&lits[index])), index))
                    .map(|&(index, _)| index as u16),
                Selection::LookaheadBalanced => partners
                    .iter()
                    .filter(|&&(index, _)| is_negative(&lits[index]))
                    .min_by_key(|&&(index, count)| (count, Reverse(weight(&lits[index])), index))
                    .map(|&(index, _)| index as u16),
            };
            for index in 0..count {
                for other in 0..count {
                    if other == index {
                        continue;
                    }
                    match self
                        .order
                        .compare_literals(&self.bank, lits[other], lits[index])
                    {
                        Cmp::Greater => {
                            result.maximal[index] = false;
                            result.strictly_maximal[index] = false;
                        }
                        Cmp::Equal => result.strictly_maximal[index] = false,
                        _ => {}
                    }
                }
            }
            if let Some(selected) = result.selected.map(usize::from) {
                let use_maximals = match self.options.selection {
                    Selection::HeaviestBalanced => result
                        .maximal
                        .iter()
                        .enumerate()
                        .filter(|(_, maximal)| **maximal)
                        .all(|(index, _)| {
                            (weight(&lits[index]), Reverse(index))
                                > (weight(&lits[selected]), Reverse(selected))
                        }),
                    Selection::LookaheadBalanced => {
                        let score = |index: usize| {
                            (partners[index].1, Reverse(weight(&lits[index])), index)
                        };
                        result
                            .maximal
                            .iter()
                            .enumerate()
                            .filter(|(_, maximal)| **maximal)
                            .all(|(index, _)| score(index) < score(selected))
                    }
                    _ => false,
                };
                if use_maximals {
                    result.selected = None;
                }
            }
        }
        self.clauses[id as usize].given = Some(Box::new(crate::clause::GivenData {
            eligibility: result,
            filter: None,
        }));
    }

    /// Inference partners among the active clauses, counted up to a cap: for a predicate
    /// literal the eligible opposite literals it unifies with, for an equation the active clauses with a
    /// rewriting side whose top symbol is that of one of its subterms. Selection only orders the search.
    fn lookahead_count(&mut self, literal: Lit) -> u64 {
        const CAP: u64 = 100_000;
        match literal.atom {
            Atom::Pred(term) => {
                let Head::Sym(symbol) = self.bank.head(term) else {
                    return 0;
                };
                let candidates: Vec<Id> = if self.options.index {
                    self.index
                        .resolution
                        .get(key_slot((symbol, !literal.positive)))
                        .to_vec()
                } else {
                    self.live_active()
                };
                let mut count = 0;
                for other in candidates {
                    if self.clauses[other as usize].state != State::Active {
                        continue;
                    }
                    for (position, other_literal) in self.lits(other).into_iter().enumerate() {
                        let Atom::Pred(other_term) = other_literal.atom else {
                            continue;
                        };
                        if other_literal.positive == literal.positive
                            || self.bank.head(other_term) != Head::Sym(symbol)
                            || !self.eligible(other, position)
                        {
                            continue;
                        }
                        self.binds.clear();
                        if self.binds.unify(&self.bank, term, 0, other_term, 1) {
                            count += 1;
                            if count >= CAP {
                                self.binds.clear();
                                return count;
                            }
                        }
                    }
                }
                self.binds.clear();
                count
            }
            Atom::Eq(left, right) => {
                if !self.options.index {
                    return self.live_active().len() as u64;
                }
                let mut heads = Vec::new();
                for side in [left, right] {
                    self.subterm_heads(side, &mut heads);
                }
                heads.sort_unstable();
                heads.dedup();
                let mut lists: Vec<&[Id]> = heads
                    .iter()
                    .map(|&symbol| self.index.from.get(symbol as usize))
                    .collect();
                lists.push(&self.index.from_variable);
                // Equality resolution is one more partner.
                self.merged(&lists).len() as u64 + u64::from(!literal.positive)
            }
        }
    }

    fn subterm_heads(&self, term: TermId, heads: &mut Vec<u32>) {
        if let Head::Sym(symbol) = self.bank.head(term) {
            heads.push(symbol);
            for &child in self.bank.args(term) {
                self.subterm_heads(child, heads);
            }
        }
    }

    fn info(&self, id: Id) -> &Eligibility {
        &self.clauses[id as usize]
            .given
            .as_ref()
            .expect("eligibility of an active clause")
            .eligibility
    }

    /// A positive literal may take part when selected by an incomplete heuristic,
    /// or when nothing is selected and it is strictly maximal.
    fn positive_eligible(&self, id: Id, index: usize) -> bool {
        if !self.options.ordering {
            return true;
        }
        let info = self.info(id);
        match info.selected {
            Some(selected) => selected as usize == index,
            None => info.strictly_maximal[index],
        }
    }

    /// A negative literal may take part: it is selected, or nothing is selected and it is maximal.
    fn negative_eligible(&self, id: Id, index: usize) -> bool {
        if !self.options.ordering {
            return true;
        }
        let info = self.info(id);
        match info.selected {
            Some(selected) => selected as usize == index,
            None => info.maximal[index],
        }
    }

    fn eligible(&self, id: Id, index: usize) -> bool {
        if self.store[self.clauses[id as usize].lits][index].positive {
            self.positive_eligible(id, index)
        } else {
            self.negative_eligible(id, index)
        }
    }

    fn take_passive(&mut self, id: Id) -> Option<Id> {
        if self.clauses[id as usize].state != State::Passive {
            return None;
        }
        let deleted = |parent: Id| self.clauses[parent as usize].state == State::Deleted;
        let orphan = match self.generating_parents(id) {
            Some(GeneratingParents::One(parent)) => deleted(parent),
            Some(GeneratingParents::Two(left, right)) => deleted(left) || deleted(right),
            Some(GeneratingParents::Input) | None => false,
        };
        self.passive -= 1;
        if orphan {
            let clause = &mut self.clauses[id as usize];
            clause.state = State::Deleted;
            // A passive clause has never generated children. Keep its rule and
            // identity; only its unreferenced literals are released.
            self.store.release(&mut clause.lits);
            self.stats.orphaned += 1;
            self.stats.pruned += 1;
            None
        } else {
            self.clauses[id as usize].state = State::New;
            Some(id)
        }
    }

    fn select(&mut self) -> Option<Id> {
        while let Some(id) = self.input_queue.pop_front() {
            if let Some(id) = self.take_passive(id) {
                return Some(id);
            }
        }
        if !self.layers.is_empty() {
            return self.select_layered();
        }
        // Each cycle makes the age picks, then the weight picks, then the picks of each extra queue in order. A pick
        // that meets a stale entry is spent, in every queue alike.
        let extra: u64 = self
            .options
            .queues
            .iter()
            .map(|&(picks, _)| u64::from(picks))
            .sum();
        loop {
            if self.passive == 0 {
                return None;
            }
            let (age, weight) = (
                u64::from(self.options.age_ratio),
                u64::from(self.options.weight_ratio),
            );
            let slot = self.pick % (age + weight + extra);
            self.pick += 1;
            let candidate = if slot < age {
                self.age_queue.pop_front()
            } else if slot < age + weight {
                self.weight_queue.pop().map(|Reverse((_, id))| id)
            } else {
                let mut bound = age + weight;
                let queue = self
                    .options
                    .queues
                    .iter()
                    .position(|&(picks, _)| {
                        bound += u64::from(picks);
                        slot < bound
                    })
                    .expect("slot below the cycle");
                self.stats.queue_picks += 1;
                self.extra_queues[queue].pop().map(|Reverse((_, id))| id)
            };
            if let Some(id) = candidate
                && let Some(id) = self.take_passive(id)
            {
                return Some(id);
            }
        }
    }

    /// Layered selection: pick a layer by the layer ratio, falling through to the next wider layer when it has no
    /// passive clause, then age or weight inside it. The widest layer holds every passive clause.
    fn select_layered(&mut self) -> Option<Id> {
        let cycle = (self.options.age_ratio + self.options.weight_ratio) as u64;
        let widest = self.layers.len() - 1;
        let picks = *self.layer_bounds.last().expect("one bound per layer");
        loop {
            if self.passive == 0 {
                return None;
            }
            let slot = self.layer_pick % picks;
            self.layer_pick += 1;
            let first = self
                .layer_bounds
                .iter()
                .position(|&bound| slot < bound)
                .expect("slot below the last bound");
            for layer in first..=widest {
                let by_age = (self.pick % cycle) < self.options.age_ratio as u64;
                self.pick += 1;
                let (ages, weights) = &mut self.layers[layer];
                let mut candidate = None;
                if by_age {
                    while let Some(id) = ages.pop_front() {
                        if self.clauses[id as usize].state == State::Passive {
                            candidate = Some(id);
                            break;
                        }
                    }
                } else {
                    while let Some(Reverse((_, id))) = weights.pop() {
                        if self.clauses[id as usize].state == State::Passive {
                            candidate = Some(id);
                            break;
                        }
                    }
                }
                if let Some(id) = candidate
                    && let Some(id) = self.take_passive(id)
                {
                    return Some(id);
                }
            }
        }
    }

    // ---- Limits ----

    fn over_limits(&mut self) -> Option<Stop> {
        if crate::portfolio::cancelled() {
            return Some(Stop::Cancelled);
        }
        if self
            .limits
            .deadline
            .is_some_and(|deadline| Instant::now() >= deadline)
        {
            return Some(Stop::Time);
        }
        if self.out_of_work() {
            return Some(Stop::Work);
        }
        // With a storage share the search stops and relieves on its own storage estimate, which other searches in the
        // process cannot change. Resident memory still starts a relief through the portfolio guard's requests and,
        // outside a portfolio, through the backstop below; such a relief depends on timing.
        if let Some(share) = self.limits.storage_bytes {
            let used = self.storage_bytes();
            if used > share {
                return Some(Stop::Memory);
            }
            // The portfolio's memory guard asks every lane to relieve its storage under real memory pressure
            // (`portfolio::poll`).
            let requested = crate::portfolio::prune_requested();
            let due = crate::work::prune_due(used, share, self.pruned_at_bytes);
            if requested || due {
                if !due && !self.pruning {
                    self.stats.timed_reliefs += 1;
                }
                self.pruned_at_bytes = used;
                self.pruning = true;
            }
            // With one search lane no portfolio watches the process: its resident memory stops the slice at the
            // budget, a backstop for an estimate that is far below the real use, and asks for relief below it.
            if !crate::portfolio::in_portfolio()
                && let Some(limit) = self.limits.memory_kib
                && let Some(used) = resident_kib()
            {
                // The search's own share when it runs as a thread of a larger process (`portfolio::External`).
                let (own, bound) = crate::portfolio::own_memory_kib(used);
                if bound || own > limit {
                    return Some(Stop::Memory);
                }
                // Relief on the portfolio guard's measure, so that the caller's bound is approached with relief too.
                let pressure = crate::portfolio::memory_pressure(used, limit);
                if pressure > crate::portfolio::PRUNE_PRESSURE
                    && pressure > self.relieved_at + crate::portfolio::PRUNE_STEP
                {
                    if !self.pruning {
                        self.stats.timed_reliefs += 1;
                    }
                    self.relieved_at = pressure;
                    self.pruning = true;
                }
            }
        } else if let Some(limit) = self.limits.memory_kib
            && let Some(used) = resident_kib()
        {
            // The search's own share when it runs as a thread of a larger process (`portfolio::External`).
            let (own, bound) = crate::portfolio::own_memory_kib(used);
            if bound || own > limit {
                return Some(Stop::Memory);
            }
            // From 70 percent of the nearer limit, and again only after a further 5 percent: freed memory is reused
            // but rarely returned.
            let requested = crate::portfolio::prune_requested();
            let pressure = crate::portfolio::memory_pressure(used, limit);
            if requested || (pressure > 700 && pressure > self.relieved_at + 50) {
                if !self.pruning {
                    self.stats.timed_reliefs += 1;
                }
                self.relieved_at = pressure;
                self.pruning = true;
            }
        }
        None
    }

    /// Checked every 4096 unification attempts inside one given clause's inferences.
    fn tick(&mut self) -> bool {
        if self.interrupted.is_some() {
            return true;
        }
        self.stats.attempts += 1;
        if self.stats.attempts.is_multiple_of(4096)
            && let Some(stop) = self.over_limits()
        {
            self.interrupted = Some(stop);
            return true;
        }
        false
    }

    // ---- Generating inferences ----

    fn unary(&mut self, given: Id) -> bool {
        let lits = self.lits(given);
        for (index, literal) in lits.iter().enumerate() {
            if let Atom::Eq(left, right) = literal.atom
                && !literal.positive
                && self.negative_eligible(given, index)
            {
                if self.tick() {
                    return false;
                }
                self.binds.clear();
                if self.binds.unify(&self.bank, left, 0, right, 0) {
                    let rule = Rule::EqRes {
                        parent: given,
                        pivot: index as u16,
                    };
                    let (out, _) = self.conclude(&rule, false);
                    self.binds.clear();
                    self.stats.equality_resolutions += 1;
                    if self.derived(out, rule) {
                        return true;
                    }
                }
            }
        }
        for first in 0..lits.len() {
            for second in first + 1..lits.len() {
                let (a, b) = (lits[first], lits[second]);
                if a.positive != b.positive || !self.compatible(a.atom, b.atom) {
                    continue;
                }
                if self.options.ordering || !self.options.unrestricted_rules {
                    if !a.positive {
                        continue;
                    }
                    let info = self.info(given);
                    if self.options.ordering
                        && (info.selected.is_some()
                            || !(info.maximal[first] || info.maximal[second]))
                    {
                        continue;
                    }
                }
                if self.tick() {
                    return false;
                }
                self.binds.clear();
                if self.unify_atoms(a.atom, 0, b.atom, 0) {
                    let rule = Rule::Factor {
                        parent: given,
                        first: first as u16,
                        second: second as u16,
                    };
                    let (out, _) = self.conclude(&rule, false);
                    self.binds.clear();
                    self.stats.factorings += 1;
                    if self.derived(out, rule) {
                        return true;
                    }
                }
            }
        }
        if self.options.equality_factoring {
            for first in 0..lits.len() {
                let Atom::Eq(left, _) = lits[first].atom else {
                    continue;
                };
                if !lits[first].positive {
                    continue;
                }
                if self.options.ordering {
                    let info = self.info(given);
                    if info.selected.is_some() || !info.maximal[first] {
                        continue;
                    }
                }
                for (second, literal) in lits.iter().enumerate() {
                    let Atom::Eq(other, _) = literal.atom else {
                        continue;
                    };
                    if second == first || !literal.positive {
                        continue;
                    }
                    if self.tick() {
                        return false;
                    }
                    self.binds.clear();
                    if self.binds.unify(&self.bank, left, 0, other, 0) {
                        let rule = Rule::EqFactor {
                            parent: given,
                            first: first as u16,
                            second: second as u16,
                        };
                        let (out, _) = self.conclude(&rule, false);
                        self.binds.clear();
                        self.stats.equality_factorings += 1;
                        if self.derived(out, rule) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Binary resolution with `left` on side 0 and `right` on side 1.
    #[allow(clippy::needless_range_loop)]
    fn resolve(&mut self, left: Id, right: Id) -> bool {
        let [mut a, mut b] = std::mem::take(&mut self.parent_lits);
        a.clear();
        a.extend_from_slice(&self.store[self.clauses[left as usize].lits]);
        b.clear();
        b.extend_from_slice(&self.store[self.clauses[right as usize].lits]);
        let found = self.resolve_with(left, right, &a, &b);
        self.parent_lits = [a, b];
        found
    }

    /// `resolve` on copies of the two parents' literals.
    fn resolve_with(&mut self, left: Id, right: Id, a: &[Lit], b: &[Lit]) -> bool {
        for (i, first) in a.iter().enumerate() {
            for (j, second) in b.iter().enumerate() {
                if first.positive == second.positive || !self.compatible(first.atom, second.atom) {
                    continue;
                }
                if matches!(first.atom, Atom::Eq(..)) && !self.options.unrestricted_rules {
                    continue;
                }
                if !self.eligible(left, i) || !self.eligible(right, j) {
                    continue;
                }
                if self.tick() {
                    return false;
                }
                self.binds.clear();
                // The fingerprint test comes after the attempt is counted, so counts and limit checks stay put.
                let may = prints_unifiable(
                    first.atom,
                    &self.atom_prints_of(left, i),
                    second.atom,
                    &self.atom_prints_of(right, j),
                );
                debug_assert!(may || !self.unify_atoms(first.atom, 0, second.atom, 1));
                if may && self.unify_atoms(first.atom, 0, second.atom, 1) {
                    let rule = Rule::Resolve {
                        left,
                        left_lit: i as u16,
                        right,
                        right_lit: j as u16,
                    };
                    let (out, _) = self.conclude(&rule, false);
                    self.binds.clear();
                    self.stats.resolutions += 1;
                    if self.derived(out, rule) {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Whether `big` stays not smaller than `small` after the current bindings (both read on `side`).
    fn not_smaller_instance(&mut self, big: TermId, small: TermId, side: u8, before: Cmp) -> bool {
        match before {
            Cmp::Greater => true,
            Cmp::Less | Cmp::Equal => false,
            Cmp::Incomparable => {
                let mut renamer = Renamer::new();
                let big = self.binds.apply(&mut self.bank, big, side, &mut renamer);
                let small = self.binds.apply(&mut self.bank, small, side, &mut renamer);
                !matches!(
                    self.order.compare(&self.bank, big, small),
                    Cmp::Less | Cmp::Equal
                )
            }
        }
    }

    /// Superposition from the equations of `source` (side 0) into `target` (side 1).
    fn superpose(&mut self, source: Id, target: Id) -> bool {
        let [mut from_lits, mut into_lits] = std::mem::take(&mut self.parent_lits);
        from_lits.clear();
        from_lits.extend_from_slice(&self.store[self.clauses[source as usize].lits]);
        into_lits.clear();
        into_lits.extend_from_slice(&self.store[self.clauses[target as usize].lits]);
        let found = self.superpose_with(source, target, &from_lits, &into_lits);
        self.parent_lits = [from_lits, into_lits];
        found
    }

    /// `superpose` on copies of the two parents' literals.
    fn superpose_with(
        &mut self,
        source: Id,
        target: Id,
        from_lits: &[Lit],
        into_lits: &[Lit],
    ) -> bool {
        for (pivot, literal) in from_lits.iter().enumerate() {
            let Atom::Eq(left, right) = literal.atom else {
                continue;
            };
            if !literal.positive || !self.positive_eligible(source, pivot) {
                continue;
            }
            for reverse in [false, true] {
                let (from, to) = if reverse {
                    (right, left)
                } else {
                    (left, right)
                };
                if self.bank.as_var(from).is_some() && !self.options.from_variables {
                    continue;
                }
                let oriented = if self.options.ordering {
                    self.side_order(source, pivot, reverse)
                } else {
                    Cmp::Greater
                };
                if matches!(oriented, Cmp::Less | Cmp::Equal) {
                    continue;
                }
                // The fingerprints of an equation's two sides are its atom's, kept in the filter of an active clause.
                let from_print = self.atom_prints_of(source, pivot)[usize::from(reverse)];
                debug_assert_eq!(from_print, fingerprint(&self.bank, from));
                for (index, target_literal) in into_lits.iter().enumerate() {
                    if !self.eligible(target, index) {
                        continue;
                    }
                    let sides = match target_literal.atom {
                        Atom::Eq(a, b) if self.options.ordering => {
                            Some((a, b, self.side_order(target, index, false)))
                        }
                        _ => None,
                    };
                    // The subterms, with their fingerprints when the target is active (it always is here).
                    let (listed, prints) = match self.clauses[target as usize].filter() {
                        Some(filter) => (
                            std::rc::Rc::clone(&filter.positions[index]),
                            Some(std::rc::Rc::clone(&filter.prints[index])),
                        ),
                        None => (
                            std::rc::Rc::new(positions(&self.bank, index as u16, *target_literal)),
                            None,
                        ),
                    };
                    for (entry, (pos, at)) in listed.iter().enumerate() {
                        let at = *at;
                        let side_order = sides.map(|(a, b, order)| match pos.root {
                            Root::Left => (a, b, order),
                            _ => (b, a, order.reverse()),
                        });
                        if let Some((_, _, order)) = side_order
                            && matches!(order, Cmp::Less | Cmp::Equal)
                        {
                            continue;
                        }
                        // Distinct top symbols cannot unify; skip without counting an attempt.
                        if self.options.filter
                            && let (Head::Sym(f), Head::Sym(g)) =
                                (self.bank.head(from), self.bank.head(at))
                            && f != g
                        {
                            continue;
                        }
                        if self.tick() {
                            return false;
                        }
                        self.binds.clear();
                        // After the attempt is counted, so counts and limit checks stay put.
                        let may = match &prints {
                            Some(prints) => unifiable(&from_print, &prints[entry]),
                            None => unifiable(&from_print, &fingerprint(&self.bank, at)),
                        };
                        debug_assert!(may || !self.binds.unify(&self.bank, from, 0, at, 1));
                        if !may || !self.binds.unify(&self.bank, from, 0, at, 1) {
                            continue;
                        }
                        if self.options.ordering {
                            let keep_source = self.not_smaller_instance(from, to, 0, oriented);
                            let keep_target = match side_order {
                                Some((big, small, order)) => {
                                    self.not_smaller_instance(big, small, 1, order)
                                }
                                None => true,
                            };
                            if !keep_source || !keep_target {
                                self.binds.clear();
                                continue;
                            }
                        }
                        let rule = Rule::Para {
                            source,
                            pivot: pivot as u16,
                            reverse,
                            target,
                            pos: pos.clone(),
                        };
                        let (out, _) = self.conclude(&rule, false);
                        self.binds.clear();
                        self.stats.superpositions += 1;
                        if self.derived(out, rule) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn literal_key(&self, literal: Lit) -> Key {
        match literal.atom {
            Atom::Pred(term) => match self.bank.head(term) {
                Head::Sym(symbol) => (symbol, literal.positive),
                Head::Var(_) => (u32::MAX - 1, literal.positive),
            },
            Atom::Eq(..) => (u32::MAX, literal.positive),
        }
    }

    fn keys(&self, id: Id) -> Vec<Key> {
        let mut keys: Vec<Key> = self.store[self.clauses[id as usize].lits]
            .iter()
            .map(|&literal| self.literal_key(literal))
            .collect();
        keys.sort_unstable();
        keys.dedup();
        keys
    }

    /// Active clauses among `ids`, in activation order, each once.
    fn in_activation_order(&self, mut ids: Vec<Id>) -> Vec<Id> {
        ids.retain(|&id| self.clauses[id as usize].state == State::Active);
        ids.sort_unstable_by_key(|&id| self.clauses[id as usize].activation);
        ids.dedup();
        ids
    }

    fn index_insert(&mut self, id: Id) {
        let filter = self.filter(id);
        let (into, from, from_variable, resolution) = (
            filter.into_symbols.clone(),
            filter.from_symbols.clone(),
            filter.from_variable,
            filter.resolution_keys.clone(),
        );
        let mut symbols: Vec<u32> = filter
            .positions
            .iter()
            .flat_map(|list| list.iter().map(|&(_, at)| at))
            .filter_map(|at| match self.bank.head(at) {
                Head::Sym(symbol) => Some(symbol),
                Head::Var(_) => None,
            })
            .collect();
        symbols.sort_unstable();
        symbols.dedup();
        let keys = self.keys(id);
        let index = &mut self.index;
        for symbol in into {
            index.into.push(symbol as usize, id);
        }
        for symbol in from {
            index.from.push(symbol as usize, id);
        }
        if from_variable {
            index.from_variable.push(id);
        }
        for key in resolution {
            index.resolution.push(key_slot(key), id);
        }
        for symbol in symbols {
            index.symbols.push(symbol as usize, id);
        }
        for &key in &keys {
            index.subsume_all.push(key_slot(key), id);
        }
        let record = &self.clauses[id as usize];
        if record.lits.len() > 1 {
            for &literal in self.store[record.lits].iter() {
                let ground = match literal.atom {
                    Atom::Pred(term) => self.bank.ground(term),
                    Atom::Eq(left, right) => self.bank.ground(left) && self.bank.ground(right),
                };
                if ground {
                    let list = index
                        .ground_in_nonunits
                        .entry(ground_unit_key(literal))
                        .or_default();
                    // Repeated literals and reversed equalities share one posting.
                    if list.last() != Some(&id) {
                        list.push(id);
                    }
                }
            }
        }
        if record.lits.len() == 1 && record.vars == 0 {
            index
                .ground_units
                .entry(ground_unit_key(self.store[record.lits][0]))
                .or_default()
                .push(id);
        } else if let Some(&rarest) = keys
            .iter()
            .min_by_key(|key| (index.subsume_all.len_of(key_slot(**key)), **key))
        {
            // The clause is stored under one literal with that key, the one with the most symbols.
            let mut chosen: Option<(u32, Lit)> = None;
            for &literal in self.store[record.lits].iter() {
                if self.literal_key(literal) != rarest {
                    continue;
                }
                let weight = match literal.atom {
                    Atom::Pred(term) => self.bank.weight(term),
                    Atom::Eq(left, right) => self
                        .bank
                        .weight(left)
                        .saturating_add(self.bank.weight(right)),
                };
                if chosen.is_none_or(|(best, _)| weight > best) {
                    chosen = Some((weight, literal));
                }
            }
            let (_, literal) = chosen.expect("a literal with the clause's key");
            let index = &mut self.index;
            index.query.clear();
            index.query.push_atom_args(&self.bank, literal.atom, false);
            let leaf = index
                .literals
                .insert(key_slot(rarest), &index.query.items, id);
            if self.avatar.is_none() {
                index.literal_leaves.insert(id, leaf);
            }
        }
        if self.is_unit_equation(id) {
            let Atom::Eq(left, right) = self.store[self.clauses[id as usize].lits][0].atom else {
                unreachable!("unit equation");
            };
            let mut leaves = [0; 2];
            for (slot, (side, reverse)) in [(left, false), (right, true)].into_iter().enumerate() {
                let Head::Sym(symbol) = self.bank.head(side) else {
                    continue;
                };
                // Every side with a top symbol gets a number, in the order the sides are listed by top symbol.
                let sequence = self.index.demodulator_sequence;
                self.index.demodulator_sequence += 1;
                // A side not greater than the other never rewrites (`rewrites_with`); the order is fixed.
                if matches!(self.side_order(id, 0, reverse), Cmp::Less | Cmp::Equal) {
                    continue;
                }
                let index = &mut self.index;
                index.query.clear();
                index.query.push_term(&self.bank, side);
                leaves[slot] = index.demodulators.insert(
                    symbol as usize,
                    &index.query.items[1..],
                    (sequence, id, reverse),
                );
                // The new side may rewrite a term listed as irreducible.
                index.irreducible.clear();
            }
            if self.avatar.is_none() && leaves != [0, 0] {
                self.index.demodulator_leaves.insert(id, leaves);
            }
        }
    }

    /// The active clauses of `lists`, each once, in activation order: what `in_activation_order` returns for the
    /// lists joined. Every index list is in activation order (a clause is appended when it is activated), so while
    /// no clause has been activated twice a merge of the lists gives that order without sorting. Once one has
    /// (splitting reinstates clauses), its earlier entries are out of place, so the lists are joined and sorted.
    fn merged(&self, lists: &[&[Id]]) -> Vec<Id> {
        if self.reactivated {
            let mut joined = Vec::with_capacity(lists.iter().map(|list| list.len()).sum());
            for list in lists {
                joined.extend_from_slice(list);
            }
            return self.in_activation_order(joined);
        }
        let activation = |id: Id| {
            let record = &self.clauses[id as usize];
            (record.state == State::Active).then_some(record.activation)
        };
        let mut out = Vec::new();
        if let [list] = lists {
            let mut previous = 0;
            for &id in *list {
                if let Some(number) = activation(id) {
                    debug_assert!(number >= previous, "an index list out of activation order");
                    previous = number;
                    if out.last() != Some(&id) {
                        out.push(id);
                    }
                }
            }
            return out;
        }
        let out = self.merged_by_activation(lists);
        if cfg!(debug_assertions) {
            assert_eq!(out, self.merged_by_heap(lists));
        }
        out
    }

    /// The active clauses of several lists in activation order, each once: every entry marks its activation number
    /// in a bit set, which is then read in order. Activation numbers are unique while no clause has been activated
    /// twice, so this is the merge of the lists, whatever order they are in.
    fn merged_by_activation(&self, lists: &[&[Id]]) -> Vec<Id> {
        let mut scratch = self.merge_scratch.borrow_mut();
        let size = self.activations as usize + 1;
        if scratch.ids.len() < size {
            scratch.ids.resize(size, 0);
            scratch.bits.resize(size.div_ceil(64), 0);
        }
        let (mut low, mut high, mut count) = (usize::MAX, 0, 0);
        for list in lists {
            for &id in *list {
                let record = &self.clauses[id as usize];
                if record.state != State::Active {
                    continue;
                }
                let number = record.activation as usize;
                let (word, bit) = (number / 64, 1u64 << (number % 64));
                if scratch.bits[word] & bit == 0 {
                    scratch.bits[word] |= bit;
                    scratch.ids[number] = id;
                    count += 1;
                    low = low.min(word);
                    high = high.max(word);
                }
            }
        }
        let mut out = Vec::with_capacity(count);
        if count > 0 {
            for word in low..=high {
                let mut bits = scratch.bits[word];
                scratch.bits[word] = 0;
                while bits != 0 {
                    out.push(scratch.ids[word * 64 + bits.trailing_zeros() as usize]);
                    bits &= bits - 1;
                }
            }
        }
        out
    }

    /// Debug builds: the merge of lists in activation order by their heads, which `merged_by_activation` replaces.
    fn merged_by_heap(&self, lists: &[&[Id]]) -> Vec<Id> {
        let activation = |id: Id| {
            let record = &self.clauses[id as usize];
            (record.state == State::Active).then_some(record.activation)
        };
        let mut out = Vec::new();
        // The next active entry of each list, smallest activation first.
        let mut cursors = vec![0usize; lists.len()];
        let mut heads = BinaryHeap::with_capacity(lists.len());
        let advance = |list: usize, cursors: &mut [usize]| {
            while let Some(&id) = lists[list].get(cursors[list]) {
                if let Some(number) = activation(id) {
                    return Some(Reverse((number, list)));
                }
                cursors[list] += 1;
            }
            None
        };
        for list in 0..lists.len() {
            if let Some(head) = advance(list, &mut cursors) {
                heads.push(head);
            }
        }
        let mut previous = 0;
        while let Some(Reverse((number, list))) = heads.pop() {
            debug_assert!(number >= previous, "an index list out of activation order");
            previous = number;
            let id = lists[list][cursors[list]];
            // A clause in several lists comes out of each in turn, with nothing between: its activation is its own.
            if out.last() != Some(&id) {
                out.push(id);
            }
            cursors[list] += 1;
            if let Some(head) = advance(list, &mut cursors) {
                heads.push(head);
            }
        }
        out
    }

    /// Active clauses that may share an inference with `given`: all of them without the index.
    fn partners(&self, given: Id) -> Vec<Id> {
        let filter = self.filter(given);
        if !self.options.index || filter.from_variable {
            return self.live_active();
        }
        let given_list = [given];
        let mut lists: Vec<&[Id]> = Vec::with_capacity(
            2 + filter.from_symbols.len()
                + filter.into_symbols.len()
                + filter.resolution_keys.len(),
        );
        lists.push(&given_list);
        for &symbol in &filter.from_symbols {
            lists.push(self.index.into.get(symbol as usize));
        }
        for &symbol in &filter.into_symbols {
            lists.push(self.index.from.get(symbol as usize));
        }
        lists.push(&self.index.from_variable);
        for &(symbol, positive) in &filter.resolution_keys {
            lists.push(self.index.resolution.get(key_slot((symbol, !positive))));
        }
        self.merged(&lists)
    }

    /// Query the literal tree with every literal of `lits` (equations in both orientations) under the literal's
    /// key and, with `complement`, also under the complementary key; append the stored clauses to `found` and the
    /// ground units with the literal (or its complement) to it, and return the summary of `lits`.
    fn literal_query(&mut self, lits: &[Lit], complement: bool, found: &mut Vec<Id>) -> Summary {
        let mut query = std::mem::take(&mut self.index.query);
        let mut summary = Summary::default();
        for &literal in lits {
            let (symbol, positive) = self.literal_key(literal);
            let roots = [key_slot((symbol, positive)), key_slot((symbol, !positive))];
            let roots = if complement { &roots[..] } else { &roots[..1] };
            let swaps: &[bool] = match literal.atom {
                Atom::Eq(..) => &[false, true],
                Atom::Pred(_) => &[false],
            };
            for &swap in swaps {
                query.clear();
                query.push_atom_args(&self.bank, literal.atom, swap);
                if !swap {
                    summary.add_literal(&self.bank, literal, &query.items);
                }
                for &root in roots {
                    self.index.literals.generalizations(
                        root,
                        &query.items,
                        0,
                        query.items.len(),
                        found,
                    );
                }
            }
            let ground = ground_unit_key(Lit {
                positive: literal.positive != complement,
                atom: literal.atom,
            });
            found.extend_from_slice(ground_list(&self.index.ground_units, ground));
        }
        self.index.query = query;
        debug_assert_eq!(summary, Summary::of(&self.bank, lits));
        summary
    }

    /// Active clauses that may subsume `special`, in activation order: each has its one indexed literal
    /// generalizing a literal of `special` with the same key, and passes the summary test.
    fn subsumer_candidates(&mut self, special: Id) -> Vec<Id> {
        if !self.options.index {
            return self.live_active();
        }
        let literals = self.lits(special);
        let mut found = Vec::new();
        let summary = self.literal_query(&literals, false, &mut found);
        found.retain(|&id| {
            let record = &self.clauses[id as usize];
            record.state == State::Active
                && record
                    .filter()
                    .is_none_or(|filter| filter.summary.may_subsume(&summary))
        });
        let found = self.in_activation_order(found);
        if cfg!(debug_assertions) {
            // Every active subsumer is a candidate.
            self.uncounted(|search| {
                for other in search.live_active() {
                    assert!(
                        found.contains(&other) || !search.subsumes(other, special),
                        "subsumer {other} of {special} is not retrieved"
                    );
                }
            });
        }
        found
    }

    /// Active clauses that `general` may subsume: each has every key of `general` (take the shortest list) and
    /// passes the summary test.
    fn subsumed_candidates(&self, general: Id) -> Vec<Id> {
        if !self.options.index {
            return self.live_active();
        }
        let record = &self.clauses[general as usize];
        if record.lits.len() == 1 && record.vars == 0 {
            let key = ground_unit_key(self.store[record.lits][0]);
            return self.merged(&[
                ground_list(&self.index.ground_units, key),
                ground_list(&self.index.ground_in_nonunits, key),
            ]);
        }
        let shortest = self
            .keys(general)
            .into_iter()
            .min_by_key(|&key| (self.index.subsume_all.len_of(key_slot(key)), key));
        let Some(key) = shortest else {
            return Vec::new();
        };
        let mut candidates = self.merged(&[self.index.subsume_all.get(key_slot(key))]);
        if let Some(filter) = record.filter() {
            let summary = filter.summary;
            candidates.retain(|&id| {
                self.clauses[id as usize]
                    .filter()
                    .is_none_or(|filter| summary.may_subsume(&filter.summary))
            });
        }
        candidates
    }

    /// Active clauses a unit equation may rewrite: each has a subterm with the top symbol of a side.
    fn rewrite_candidates(&self, unit: Id) -> Vec<Id> {
        if !self.options.index {
            return self.live_active();
        }
        let Atom::Eq(left, right) = self.store[self.clauses[unit as usize].lits][0].atom else {
            return Vec::new();
        };
        let lists: Vec<&[Id]> = [left, right]
            .into_iter()
            .filter_map(|side| match self.bank.head(side) {
                Head::Sym(symbol) => Some(self.index.symbols.get(symbol as usize)),
                Head::Var(_) => None,
            })
            .collect();
        self.merged(&lists)
    }

    fn prepare_filter(&mut self, id: Id) {
        let lits = self.lits(id);
        let mut filter = Filter::default();
        for (index, literal) in lits.iter().enumerate() {
            let listed = std::rc::Rc::new(positions(&self.bank, index as u16, *literal));
            filter.positions.push(std::rc::Rc::clone(&listed));
            let order_of_sides = match literal.atom {
                Atom::Eq(left, right) => (
                    self.order.compare(&self.bank, left, right),
                    self.order.compare(&self.bank, right, left),
                ),
                Atom::Pred(_) => (Cmp::Equal, Cmp::Equal),
            };
            filter.sides.push(order_of_sides);
            filter.prints.push(
                listed
                    .iter()
                    .map(|&(_, at)| fingerprint(&self.bank, at))
                    .collect(),
            );
            filter
                .atom_prints
                .push(atom_prints(&self.bank, literal.atom));
            if let Atom::Eq(left, right) = literal.atom
                && literal.positive
                && self.positive_eligible(id, index)
            {
                for (from, order) in [(left, order_of_sides.0), (right, order_of_sides.1)] {
                    match self.bank.head(from) {
                        Head::Var(_) => filter.from_variable |= self.options.from_variables,
                        Head::Sym(symbol) => {
                            if !self.options.ordering || !matches!(order, Cmp::Less | Cmp::Equal) {
                                filter.from_symbols.push(symbol);
                            }
                        }
                    }
                }
            }
            if !self.eligible(id, index) {
                continue;
            }
            let sides = match literal.atom {
                Atom::Eq(..) if self.options.ordering => Some(order_of_sides.0),
                _ => None,
            };
            for (pos, at) in listed.iter() {
                let order = sides.map(|order| {
                    if pos.root == Root::Left {
                        order
                    } else {
                        order.reverse()
                    }
                });
                if matches!(order, Some(Cmp::Less | Cmp::Equal)) {
                    continue;
                }
                if let Head::Sym(symbol) = self.bank.head(*at) {
                    filter.into_symbols.push(symbol);
                }
            }
            match literal.atom {
                Atom::Pred(term) => {
                    if let Head::Sym(symbol) = self.bank.head(term) {
                        filter.resolution_keys.push((symbol, literal.positive));
                    }
                }
                Atom::Eq(..) => {
                    if self.options.unrestricted_rules {
                        filter.resolution_keys.push((u32::MAX, literal.positive));
                    }
                }
            }
        }
        for list in [&mut filter.into_symbols, &mut filter.from_symbols] {
            list.sort_unstable();
            list.dedup();
        }
        filter.resolution_keys.sort_unstable();
        filter.resolution_keys.dedup();
        filter.summary = Summary::of(&self.bank, &lits);
        self.clauses[id as usize]
            .given
            .as_mut()
            .expect("eligibility precedes filter construction")
            .filter = Some(filter);
    }

    fn filter(&self, id: Id) -> &Filter {
        self.clauses[id as usize]
            .filter()
            .expect("filter of an active clause")
    }

    /// False only when no superposition from `source` into `target` can unify.
    fn may_superpose(&self, source: Id, target: Id) -> bool {
        let (from, into) = (self.filter(source), self.filter(target));
        from.from_variable
            || from
                .from_symbols
                .iter()
                .any(|symbol| into.into_symbols.binary_search(symbol).is_ok())
    }

    /// False only when no resolution between `left` and `right` can unify.
    fn may_resolve(&self, left: Id, right: Id) -> bool {
        let (a, b) = (self.filter(left), self.filter(right));
        a.resolution_keys.iter().any(|&(symbol, positive)| {
            b.resolution_keys
                .binary_search(&(symbol, !positive))
                .is_ok()
        })
    }

    fn generate(&mut self, given: Id) -> bool {
        // Under the set-of-support restriction an inference needs a premise with a goal ancestor: a given clause
        // outside the support set has no unary inference and only partners inside it.
        let outside = self.sos_active && !self.clauses[given as usize].goal;
        if !outside && self.unary(given) {
            return true;
        }
        let filter = self.options.filter || self.options.index;
        for partner in self.partners(given) {
            if self.interrupted.is_some() {
                return false;
            }
            if self.clauses[partner as usize].state != State::Active {
                continue;
            }
            if outside && !self.clauses[partner as usize].goal {
                self.stats.sos_skipped += 1;
                continue;
            }
            if (!filter || self.may_resolve(given, partner)) && self.resolve(given, partner) {
                return true;
            }
            if (!filter || self.may_superpose(given, partner)) && self.superpose(given, partner) {
                return true;
            }
            if partner != given
                && (!filter || self.may_superpose(partner, given))
                && self.superpose(partner, given)
            {
                return true;
            }
        }
        false
    }

    /// Forget a dead clause's literals. They still count toward the storage limit until collection.
    fn release_literals(&mut self, id: Id) {
        self.store.release(&mut self.clauses[id as usize].lits);
    }

    /// Under memory pressure, drop the heavier half of passive. A passive clause has no children, so its
    /// literals can be freed; the search stays sound and loses only completeness.
    fn prune_passive(&mut self) {
        let mut entries: Vec<(u32, Id)> = std::mem::take(&mut self.weight_queue)
            .into_vec()
            .into_iter()
            .map(|Reverse(entry)| entry)
            .filter(|&(_, id)| self.clauses[id as usize].state == State::Passive)
            .collect();
        entries.sort_unstable();
        // A clause reinstated by splitting can be queued twice.
        entries.dedup();
        let keep = entries.len() / 2;
        for &(_, id) in &entries[keep..] {
            let record = &mut self.clauses[id as usize];
            record.state = State::Deleted;
            // A clause reinstated by splitting may have been active and have children; it keeps its literals.
            if record.activation == 0 {
                self.store.release(&mut record.lits);
            }
            self.passive -= 1;
            self.stats.pruned += 1;
        }
        self.weight_queue = entries[..keep]
            .iter()
            .map(|&entry| Reverse(entry))
            .collect();
        self.age_queue
            .retain(|&id| self.clauses[id as usize].state == State::Passive);
        // Layered selection skips a clause that is no longer passive without spending a pick, so dropping such
        // entries changes no selection and lets a collection drop the pruned clauses.
        let clauses = &self.clauses;
        for (ages, weights) in &mut self.layers {
            ages.retain(|&id| clauses[id as usize].state == State::Passive);
            weights.retain(|&Reverse((_, id))| clauses[id as usize].state == State::Passive);
        }
        for queue in &mut self.extra_queues {
            queue.retain(|&Reverse((_, id))| clauses[id as usize].state == State::Passive);
        }
    }

    // ---- The loop ----

    /// Run the given-clause loop until a stop, and charge the work it used to this thread (`crate::work::used`).
    pub fn run(&mut self) -> Stop {
        let stop = self.saturate();
        self.audit_pending = self.options.audit_passive
            && self.passive > 0
            && matches!(
                stop,
                Stop::Work | Stop::GivenLimit | Stop::StoredLimit | Stop::GeneratedLimit
            );
        let work = self.work();
        crate::work::charge(work.saturating_sub(self.charged));
        self.charged = self.charged.max(work);
        stop
    }

    fn saturate(&mut self) -> Stop {
        if crate::portfolio::cancelled() {
            return Stop::Cancelled;
        }
        if let Some(id) = self.found {
            return Stop::Proof(id);
        }
        loop {
            if crate::portfolio::cancelled() {
                return Stop::Cancelled;
            }
            if let Some(stop) = self.interrupted {
                return stop;
            }
            if self.pick.is_multiple_of(32)
                && let Some(stop) = self.over_limits()
            {
                return stop;
            }
            if self
                .limits
                .deadline
                .is_some_and(|deadline| Instant::now() >= deadline)
            {
                return Stop::Time;
            }
            if self.out_of_work() {
                return Stop::Work;
            }
            if self
                .options
                .given_limit
                .is_some_and(|limit| self.stats.given >= limit)
            {
                return Stop::GivenLimit;
            }
            if self.pruning {
                self.pruning = false;
                self.relieve();
            }
            #[cfg(test)]
            if self.collect_every.0 > 0
                && self.stats.given.is_multiple_of(self.collect_every.0)
                && self.stats.given != self.collect_every.1
            {
                self.collect_every.1 = self.stats.given;
                self.collect();
            }
            if self.options.ground_joinability && !self.ground_join_tried {
                self.ground_join_tried = true;
                if let Some(empty) = self.ground_join_inputs() {
                    self.found = Some(empty);
                    return Stop::Proof(empty);
                }
                if let Some(stop) = self.interrupted {
                    return stop;
                }
            }
            if self.avatar.as_ref().is_some_and(|avatar| avatar.dirty) {
                if let Some(stop) = self.avatar_follow() {
                    return stop;
                }
                if let Some(stop) = self.interrupted {
                    return stop;
                }
                continue;
            }
            self.lrs_maintain();
            let Some(selected) = self.select() else {
                return Stop::Saturated;
            };
            self.lrs_selected();
            if let Some(trace) = &mut self.learning_trace {
                trace.record(
                    selected,
                    crate::learned::Features::of_clause(
                        &self.clauses[selected as usize],
                        &self.store[self.clauses[selected as usize].lits],
                    ),
                );
            }
            let Some(given) = self.simplify_given(selected) else {
                continue;
            };
            if let Some(stop) = self.interrupted {
                return stop;
            }
            if self.clauses[given as usize].lits.is_empty() {
                if self.is_conditional(given) {
                    self.avatar_conflict(given);
                    continue;
                }
                return Stop::Proof(given);
            }
            self.stats.given += 1;
            if (self.given_trace.len() as u32) < self.options.trace_given {
                self.given_trace.push(given);
            }
            if self.options.trace_sample > 0 {
                self.sample(given);
            }
            self.eligibility(given);
            self.prepare_filter(given);
            if self.simplify_active(given) {
                return Stop::Proof(self.found.expect("empty clause"));
            }
            if let Some(stop) = self.interrupted {
                return stop;
            }
            // A clause that was active before (splitting reinstates clauses) loses its stale entries first, so that
            // it is listed once, at its new place, as an immediate removal at its deletion would have left it.
            if self.clauses[given as usize].activation != 0 {
                self.reactivated = true;
                if self.active_dead > 0 {
                    self.compact_active();
                }
            }
            self.clauses[given as usize].state = State::Active;
            self.activations += 1;
            self.clauses[given as usize].activation = self.activations;
            self.active.push(given);
            if self.is_unit_equation(given) {
                self.units.push(given);
            }
            if self.options.index {
                self.index_insert(given);
            }
            if self.generate(given) {
                return Stop::Proof(self.found.expect("empty clause"));
            }
            if let Some(stop) = self.interrupted {
                return stop;
            }
        }
    }

    pub fn finish_stats(&mut self) {
        self.stats.active_final = self.live_active().len() as u64;
        self.stats.terms_stored = self.bank.created();
        self.stats.work = self.work();
        self.stats.order_steps = crate::work::order_steps().wrapping_sub(self.order_base);
        self.stats.storage_bytes = self.storage_bytes();
        // After the work and storage are read: the audit may build terms, and its counters are restored.
        if self.options.audit_passive {
            let audit = if self.audit_pending {
                self.uncounted(|search| search.audit_passive())
            } else {
                None
            };
            let (passive, sampled, subsumed, rewritable) = audit.unwrap_or_default();
            self.stats.audit_passive = passive;
            self.stats.audit_sampled = sampled;
            self.stats.audit_subsumed = subsumed;
            self.stats.audit_rewritable = rewritable;
        }
    }

    /// An audit may follow a work stop. Respect the remaining hard limits without
    /// consuming a prune request or updating the search's interruption state.
    fn audit_allowed(&self, check_memory: bool) -> bool {
        if crate::portfolio::cancelled()
            || self
                .limits
                .deadline
                .is_some_and(|end| Instant::now() >= end)
        {
            return false;
        }
        if check_memory {
            if self
                .limits
                .storage_bytes
                .is_some_and(|limit| self.storage_bytes() > limit)
            {
                return false;
            }
            if let Some(limit) = self.limits.memory_kib
                && let Some(used) = resident_kib()
            {
                let (own, bound) = crate::portfolio::own_memory_kib(used);
                return !bound && own <= limit;
            }
        }
        true
    }

    /// The passive audit (`Options::audit_passive`), for an audit of the loop: how much of the passive set an Otter
    /// loop, which also simplifies passive clauses by new active clauses, could have removed or rewritten by the end
    /// of the run. Up to 2000 passive clauses spread evenly over the clause numbers are tested for subsumption by an
    /// active clause and, if not subsumed, for a rewrite by an active unit equation. Returns the passive count, the
    /// sample size and the two counts.
    fn audit_passive(&mut self) -> Option<(u64, u64, u64, u64)> {
        let step = self.passive.div_ceil(2000).max(1);
        let (mut passive, mut sampled, mut subsumed, mut rewritable) = (0u64, 0u64, 0, 0);
        // Stream clause IDs in their original order. Discard a partial sample on interruption.
        'clauses: for id in 0..self.clauses.len() as Id {
            if id.is_multiple_of(1024) && !self.audit_allowed(true) {
                return None;
            }
            let record = &self.clauses[id as usize];
            if record.state != State::Passive || record.lits.is_empty() {
                continue;
            }
            passive += 1;
            if !(passive - 1).is_multiple_of(step) {
                continue;
            }
            if !self.audit_allowed(sampled.is_multiple_of(32)) {
                return None;
            }
            sampled += 1;
            for (at, other) in self.subsumer_candidates(id).into_iter().enumerate() {
                if at.is_multiple_of(16) && !self.audit_allowed(false) {
                    return None;
                }
                if other != id && self.dependencies_within(other, id) && self.subsumes(other, id) {
                    subsumed += 1;
                    continue 'clauses;
                }
            }
            if self.options.forward_demodulation {
                if !self.audit_allowed(false) {
                    return None;
                }
                if self.rewrite_once(id, None).is_some() {
                    rewritable += 1;
                }
            }
        }
        self.audit_allowed(true)
            .then_some((passive, sampled, subsumed, rewritable))
    }

    /// Record the given clause `given` and the search's state when the given-clause count is a multiple of the sample
    /// interval. Reads only counters, so the samples are the same wherever the search is.
    fn sample(&mut self, given: Id) {
        let interval = self
            .samples
            .as_ref()
            .map_or(u64::from(self.options.trace_sample), |samples| {
                samples.interval
            });
        if !self.stats.given.is_multiple_of(interval) {
            return;
        }
        let record = &self.clauses[given as usize];
        let row = [
            self.stats.given,
            self.work(),
            (self.active.len() - self.active_dead) as u64,
            self.passive,
            self.storage_bytes(),
            self.stats.generated,
            u64::from(record.weight),
            record.lits.len() as u64,
            u64::from(record.depth),
            u64::from(record.goal),
        ];
        let samples = self.samples.get_or_insert_with(|| {
            Box::new(Samples {
                interval,
                rows: Vec::new(),
            })
        });
        samples.rows.push(row);
        if samples.rows.len() >= SAMPLE_ROWS {
            samples.interval *= 2;
            let interval = samples.interval;
            samples.rows.retain(|row| row[0].is_multiple_of(interval));
        }
    }

    /// The sampled trace as a JSON object, when `trace_sample` is on.
    pub fn samples_json(&self) -> Option<String> {
        let samples = self.samples.as_ref()?;
        let fields: Vec<String> = SAMPLE_FIELDS.iter().map(|name| quote(name)).collect();
        let rows: Vec<String> = samples
            .rows
            .iter()
            .map(|row| {
                let values: Vec<String> = row.iter().map(u64::to_string).collect();
                format!("[{}]", values.join(","))
            })
            .collect();
        Some(format!(
            "{{\"interval\":{},\"fields\":[{}],\"rows\":[{}]}}",
            samples.interval,
            fields.join(","),
            rows.join(",")
        ))
    }
}

/// The given clauses `Search::sample` records, every `interval`-th of them. At `SAMPLE_ROWS` rows the interval doubles
/// and the rows off the new interval are dropped, so a trace stays bounded and evenly spaced.
struct Samples {
    interval: u64,
    rows: Vec<[u64; SAMPLE_FIELDS.len()]>,
}

/// The columns of a sampled row: the given-clause count, the work so far, live active and passive clauses, the storage
/// estimate and the conclusions generated so far, then the given clause's weight, literals, depth and goal flag.
pub const SAMPLE_FIELDS: [&str; 10] = [
    "given",
    "work",
    "active",
    "passive",
    "storage_bytes",
    "generated",
    "weight",
    "literals",
    "depth",
    "goal",
];

const SAMPLE_ROWS: usize = 128;

#[cfg(test)]
mod strategy_selection_tests {
    use super::*;
    use fang::syntax::Term;
    use fang_equality_inference_core::{Atom as InputAtom, Literal};

    #[test]
    fn balanced_selection_can_leave_a_larger_positive_literal_eligible() {
        for selection in [Selection::HeaviestBalanced, Selection::LookaheadBalanced] {
            for positive_heavier in [true, false] {
                let clauses = vec![vec![
                    Literal {
                        positive: positive_heavier,
                        atom: InputAtom::Predicate(0, vec![Term::Fun(0, vec![])]),
                    },
                    Literal {
                        positive: !positive_heavier,
                        atom: InputAtom::Predicate(1, vec![]),
                    },
                ]];
                let mut options = Options::preset("step5").unwrap();
                options.selection = selection;
                let mut search =
                    Search::new(&clauses, &[0], &[1, 0], &options, Limits::default()).unwrap();
                search.eligibility(0);
                if positive_heavier {
                    assert_eq!(search.info(0).selected, None);
                    assert!(search.positive_eligible(0, 0));
                } else {
                    assert_eq!(search.info(0).selected, Some(0));
                    assert!(search.negative_eligible(0, 0));
                }
            }
        }
    }

    #[test]
    fn reverse_polarity_keeps_equality_positive() {
        let clauses = vec![vec![
            Literal {
                positive: true,
                atom: InputAtom::Equal(Term::Fun(0, vec![]), Term::Fun(1, vec![])),
            },
            Literal {
                positive: false,
                atom: InputAtom::Predicate(0, vec![]),
            },
        ]];
        let mut options = Options::preset("step5").unwrap();
        options.selection = Selection::NegativeEquality;
        options.selection_reverse = true;
        let mut search = Search::new(&clauses, &[0, 0], &[0], &options, Limits::default()).unwrap();
        search.eligibility(0);
        assert_eq!(search.info(0).selected, None);
    }
}
