// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Search options, set from `--set key=value`. A preset names the configuration of one measured step of the search's development;
//! keys given after it override it.

use crate::kbo::{OrderKind, Precedence};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Selection {
    None,
    /// The heaviest negative literal, the first one on ties.
    HeaviestNegative,
    /// The lightest negative literal, the first one on ties.
    LightestNegative,
    /// The negative literal with the fewest inference partners among the active clauses (lookahead selection).
    Lookahead,
    /// Prefer ground negative literals, then weight, then the first occurrence.
    GroundNegative,
    /// Prefer negative equalities, then weight, then the first occurrence.
    NegativeEquality,
    /// Heaviest literal of either sign. Incomplete; cannot justify a saturation claim.
    HeaviestAny,
    /// Prefer a negative equality, then weight and negative polarity, among all literals.
    NegativeEqualityAny,
    /// Fewest estimated inference partners among all literals. Incomplete.
    LookaheadAny,
    /// Keep maximal literals when all outrank the best negative by size.
    HeaviestBalanced,
    /// Keep maximal literals when all outrank the best negative by estimated inference count.
    LookaheadBalanced,
}

/// The set-of-support restriction (`sos`). Every inference needs a premise with an ancestor in the support set, and
/// the other input clauses are selected before any derived clause; they generate nothing among themselves. The
/// restriction is incomplete unless the clauses outside the support set are saturated, which the search does not
/// check, so `saturation_claim` refuses it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Support {
    Off,
    /// The support set is the goal inputs (the negated conjecture and negated_conjecture items).
    Goal,
    /// The goal inputs and, in a task with included files, the declarations of the top-level file: only included
    /// axioms are set aside, as Vampire's `sos_affinity_threshold=axiom`.
    TopLevel,
}

/// An extra passive queue (`queues`): its priority classes, lightest first within a class.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueueKind {
    /// Clauses with a goal ancestor first, then the selection weight.
    Goal,
    /// Clauses without a goal ancestor first, then the selection weight.
    NonGoal,
    /// Clauses with a goal ancestor first, then a weight in which goal symbols count a quarter.
    GoalWeight,
    /// Clauses false in the guiding interpretation first (`semantic`), then the selection weight.
    False,
}

#[derive(Clone, Debug)]
pub struct Options {
    pub preset: String,
    /// Term-ordering restrictions; off means the second release's unrestricted rules.
    pub ordering: bool,
    pub term_order: OrderKind,
    pub kbo_weights: crate::weights::Scheme,
    /// Apply a nonuniform scheme to function symbols, keeping predicate weights at one.
    pub kbo_functions_only: bool,
    pub precedence: Precedence,
    pub selection: Selection,
    /// Reverse predicate polarity for selection only; equality keeps its sign.
    pub selection_reverse: bool,
    /// Resolution and factoring on equations and negative factoring, as the second release does.
    pub unrestricted_rules: bool,
    /// Paramodulation from a variable side of an equation, as the second release does.
    pub from_variables: bool,
    pub age_ratio: u32,
    pub weight_ratio: u32,
    /// Skip a new clause identical to a stored one.
    pub duplicates: bool,
    pub tautologies: bool,
    /// Duplicate literals and t != t literals removed by checked renaming steps.
    pub cleanup: bool,
    pub forward_subsumption: bool,
    /// Forward subsumption resolution and unit deletion, stated as `resolve` and `factor` steps.
    pub subsumption_resolution: bool,
    pub backward_subsumption: bool,
    pub forward_demodulation: bool,
    pub backward_demodulation: bool,
    /// Rewrite new clauses before they enter passive, not only when selected.
    pub demodulate_new: bool,
    pub equality_factoring: bool,
    /// Bounded ground congruence closure before the first given clause, expanded
    /// to ordinary paramodulation and equality-resolution proof records.
    pub ground_joinability: bool,
    pub goal_transform: bool,
    /// Ground-joinability redundancy for generated positive unit equations in UEQ.
    pub unit_ground_joinability: bool,
    pub connectedness: bool,
    pub max_weight: Option<u32>,
    pub max_depth: u32,
    pub max_literals: usize,
    pub given_limit: Option<u64>,
    pub max_certificate_bytes: usize,
    /// Stop rewriting one clause after this many steps.
    pub max_rewrites: u32,
    /// Matching steps allowed for one subsumption test.
    pub subsumption_budget: u32,
    /// Skip clause pairs whose symbols cannot unify; this changes no inference, only the work.
    pub filter: bool,
    /// Drop the heavier half of passive when memory passes 70% of the bound.
    pub prune_passive: bool,
    /// Drop passive inferences whose generating parent was deleted. This is an incomplete heuristic.
    pub orphan_deletion: bool,
    /// Maximum queued passive clauses. Dropping a nonempty clause loses completeness.
    pub max_passive: Option<u64>,
    /// Stop before storing more proof records, including inputs and simplifications.
    pub max_stored: Option<u64>,
    /// Stop before admitting more generated conclusions, including discarded ones.
    pub max_generated: Option<u64>,
    /// Candidate indexes over the active set; the same inferences as the linear scan, in the same order.
    pub index: bool,
    /// Sequential time slices, each a share of the remaining search time and its own options; empty for one search.
    pub portfolio: Vec<(u32, Options)>,
    /// Concurrent search lanes, bounded to eight. One preserves sequential search.
    pub parallel_workers: usize,
    /// Aggregate sampled CPU milliseconds for the search workers, including
    /// their preparation and certificate reconstruction. Required for parallel search.
    pub parallel_cpu_ms: Option<u64>,
    /// The last parallel lane starts this many milliseconds after the search starts, its thread asleep until
    /// then, so that another process can use that processor first; None starts every lane at once.
    pub parallel_late_ms: Option<u64>,
    /// Work units (`crate::work`) of one lane, or of the whole search without parallel lanes. When set, slices get
    /// shares of it instead of shares of the time left and prune and stop on their own storage estimate; each slice
    /// also stops at its nominal time at the lane's pace (`work::Pace`), and the process memory guard can ask it to
    /// prune, so a slice that either ends or prunes depends on timing. None keeps the time-sliced search.
    pub work_limit: Option<u64>,
    /// Work units of the last parallel lane, the one `parallel_late_ms` starts late; None gives it `work_limit`.
    pub late_work_limit: Option<u64>,
    /// With `work_limit`, the lanes' pace (`work::Pace`) runs this many milliseconds past the search deadline: a slice's time cap is its nominal time over that longer span, and still never after the deadline. A checked run's producer stops its checker reserve before an unchecked run's producer does; with the difference here its slices keep the unchecked run's caps. None paces the lanes to the deadline.
    pub pace_extra_ms: Option<u64>,
    /// SInE premise selection with this tolerance, when the producer knows the goal.
    pub sine: Option<f64>,
    /// Alternative to SInE. Keep at most this many non-seed declarations by symbol overlap.
    pub premise_rank: Option<usize>,
    /// Rounds of SInE selection from the goal; None runs to the fixpoint.
    pub sine_depth: Option<u32>,
    /// Symbols occurring in fewer premise groups than this also trigger selection.
    pub sine_generality: u64,
    /// SInE also seeds from the premises read from the top-level problem file of a task with included files, and
    /// selects only among the included and generated premises, as Vampire's `sine_affinity_threshold=axiom`.
    /// Off by default.
    pub sine_top_level: bool,
    /// SInE leaves out the symbols that task preparation introduced (Skolem functions, naming predicates), so
    /// occurrences and triggers are those of the original formulas. Off by default.
    pub sine_original_symbols: bool,
    /// Percent applied to the selection weight of a clause with no goal ancestor (100 leaves it unchanged).
    pub nongoal_weight: u32,
    /// Symbols of the goal count half in the selection weight.
    pub goal_symbols: bool,
    /// Added to the selection weight per literal.
    pub literal_weight: u32,
    /// Added to the selection weight per level of the deepest term.
    pub depth_weight: u32,
    /// Optional fixed integer clause ranker. Age picks remain unchanged.
    pub learned: Option<crate::learned::Model>,
    pub critical_pair_score: crate::critical_score::Mode,
    /// Record the first given clauses for `--trace` (debugging only).
    pub trace_given: u32,
    /// Sample every this-many-th given clause with the search's state into the stats record (`Search::sample`), at
    /// most 128 rows; 0 is off. Set at the top level it applies to every portfolio slice that does not set it.
    pub trace_sample: u32,
    /// Destructive equality resolution among the cleanup steps.
    pub der: bool,
    /// Simplify each new clause by the active set (cleanup, demodulation, subsumption resolution, forward
    /// subsumption) before it enters passive.
    pub simplify_new: bool,
    /// Layered clause selection over the SInE level, cutoffs 0, 1 and unbounded, picked 1:2:3 by default.
    pub sine_layer: bool,
    /// Layered clause selection over the number of positive literals, cutoffs 1 (Horn) and unbounded, picked 1:1 by
    /// default. It excludes `sine_layer`.
    pub horn_layer: bool,
    /// Picks per layer of a layered selection, from the narrowest layer out; empty for the default ratio.
    pub layer_ratio: Vec<u32>,
    /// Select every clause admitted before the first given clause ahead of any derived clause.
    pub inputs_first: bool,
    /// The goal set also takes every input clause that mentions a constant of a goal clause.
    pub goal_constants: bool,
    /// AVATAR splitting of new clauses into variable-disjoint components (experimental). A refutation that
    /// uses a split is written as a version-9 certificate.
    pub avatar: bool,
    /// Skip rewrites at the root of either side of a positive equation unless the redundancy criterion
    /// justifies them; needed for a complete configuration (see `search::saturation_claim`).
    pub demod_check: bool,
    /// Forward demodulation skips subterms already found irreducible by the current demodulators
    /// (`index::Irreducible`). The rewrites found are the same; only the tries saved differ. Off under `avatar`.
    pub rewrite_cache: bool,
    /// The limited resource strategy (`lrs` and its `lrs_*` keys): discard and refuse clauses the search cannot
    /// select within its work or given-clause budget. Incomplete by design.
    pub lrs: LimitedResource,
    /// Set-of-support restriction; off by default.
    pub sos: Support,
    /// Extra passive queues picked after the age and weight picks of each selection cycle, with their picks; empty
    /// keeps the two queues. They exclude `lrs` and layered selection.
    pub queues: Vec<(u32, QueueKind)>,
    /// Largest domain size tried for the guiding interpretation of a `false` queue, a model of the input clauses
    /// outside the goal set (`crate::guidance`). It only orders passive clauses; 0 finds none.
    pub semantic: u32,
    /// After the search stops, test a sample of passive clauses for subsumption and rewriting by the active set and
    /// record the counts (diagnostics only; the search and its work are unchanged).
    pub audit_passive: bool,
}

/// Parameters of the limited resource strategy (`search::lrs_search`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LimitedResource {
    /// `lrs`: on or off (default off).
    pub on: bool,
    /// `lrs_first`: percent of the budget used before the first estimate (default 5).
    pub first: u32,
    /// `lrs_coef`: percent applied to the estimated number of selections left (default 100).
    pub coef: u32,
    /// `lrs_period`: selections between estimates, a tenth of it while limits hold (default 500).
    pub period: u32,
    /// `lrs_discard`: also delete passive clauses beyond the limits, not only refuse new ones (default on).
    pub discard: bool,
    /// `lrs_early`: test a new clause before its forward simplification, on its unsimplified weight, so that a
    /// refused clause costs no simplification; unit clauses are still tested only after it (default off).
    pub early: bool,
}

impl Default for LimitedResource {
    fn default() -> Self {
        Self {
            on: false,
            first: 5,
            coef: 100,
            period: 500,
            discard: true,
            early: false,
        }
    }
}

impl Options {
    pub fn preset(name: &str) -> Result<Self, String> {
        let mut options = Options {
            preset: name.to_owned(),
            ordering: false,
            term_order: OrderKind::Kbo,
            kbo_weights: crate::weights::Scheme::Uniform,
            kbo_functions_only: false,
            precedence: Precedence::Arity,
            selection: Selection::None,
            selection_reverse: false,
            unrestricted_rules: true,
            from_variables: true,
            age_ratio: 1,
            weight_ratio: 4,
            duplicates: true,
            tautologies: false,
            cleanup: false,
            forward_subsumption: false,
            subsumption_resolution: false,
            backward_subsumption: false,
            forward_demodulation: false,
            backward_demodulation: false,
            demodulate_new: false,
            equality_factoring: false,
            ground_joinability: false,
            goal_transform: false,
            unit_ground_joinability: false,
            connectedness: false,
            max_weight: None,
            max_depth: 64,
            max_literals: fang_tptp_signed_roles::BRIDGE_LITERALS,
            given_limit: None,
            max_certificate_bytes: crate::proof::MAX_CERTIFICATE_BYTES,
            max_rewrites: 10_000,
            subsumption_budget: 100_000,
            filter: false,
            prune_passive: false,
            orphan_deletion: false,
            max_passive: None,
            max_stored: None,
            max_generated: None,
            index: false,
            portfolio: Vec::new(),
            parallel_workers: 1,
            parallel_cpu_ms: None,
            parallel_late_ms: None,
            work_limit: None,
            late_work_limit: None,
            pace_extra_ms: None,
            sine: None,
            premise_rank: None,
            sine_depth: None,
            sine_generality: 0,
            sine_top_level: false,
            sine_original_symbols: false,
            nongoal_weight: 100,
            goal_symbols: false,
            literal_weight: 1,
            depth_weight: 0,
            learned: None,
            critical_pair_score: crate::critical_score::Mode::Standard,
            trace_given: 0,
            trace_sample: 0,
            der: false,
            simplify_new: false,
            sine_layer: false,
            horn_layer: false,
            layer_ratio: Vec::new(),
            inputs_first: false,
            goal_constants: false,
            avatar: false,
            demod_check: false,
            rewrite_cache: true,
            lrs: LimitedResource::default(),
            sos: Support::Off,
            queues: Vec::new(),
            semantic: 0,
            audit_passive: false,
        };
        let step = match name {
            "step1" => 1,
            "step2" => 2,
            "step3" => 3,
            "step4" => 4,
            "step5" => 5,
            _ => return Err(format!("unknown preset {name}")),
        };
        if step >= 2 {
            options.ordering = true;
            options.selection = Selection::HeaviestNegative;
            options.unrestricted_rules = false;
            options.from_variables = false;
        }
        if step >= 3 {
            options.tautologies = true;
            options.cleanup = true;
            options.forward_subsumption = true;
        }
        if step >= 5 {
            // The step 2 gate showed that turning this off loses domain-size problems (STEPS.md).
            options.from_variables = true;
            options.subsumption_resolution = true;
        }
        if step >= 4 {
            options.forward_demodulation = true;
            options.backward_demodulation = true;
            options.backward_subsumption = true;
        }
        Ok(options)
    }

    /// The preset given by `preset=NAME` (default step1), then every other key in order.
    pub fn from_settings(settings: &[(String, String)]) -> Result<Self, String> {
        let name = settings
            .iter()
            .filter(|(key, _)| key == "preset")
            .map(|(_, value)| value.as_str())
            .next_back()
            .unwrap_or("step1");
        let mut options = Self::preset(name)?;
        for (key, value) in settings {
            if key != "preset" {
                options.set(key, value)?;
            }
        }
        if options.trace_sample > 0 {
            for (_, slice) in &mut options.portfolio {
                if slice.trace_sample == 0 {
                    slice.trace_sample = options.trace_sample;
                }
            }
        }
        if options.premise_rank.is_some() && (options.sine.is_some() || options.sine_layer) {
            return Err("premise_rank excludes sine and sine_layer".into());
        }
        if options.sine_layer && options.horn_layer {
            return Err("sine_layer and horn_layer exclude each other".into());
        }
        if options.learned.is_some() && options.age_ratio == 0 {
            return Err("learned selection requires a positive age share".into());
        }
        if options.parallel_workers > 1 && options.parallel_cpu_ms.is_none() {
            return Err("parallel_workers requires parallel_cpu_ms".into());
        }
        if options.parallel_late_ms.is_some() && options.parallel_workers < 2 {
            return Err("parallel_late_ms requires parallel_workers above 1".into());
        }
        if options.late_work_limit.is_some()
            && (options.work_limit.is_none() || options.parallel_workers < 2)
        {
            return Err("late_work_limit requires work_limit and parallel_workers above 1".into());
        }
        if options.pace_extra_ms.is_some() && options.work_limit.is_none() {
            return Err("pace_extra_ms requires work_limit".into());
        }
        if options.avatar
            && (options.goal_transform
                || options.ground_joinability
                || options.unit_ground_joinability
                || options.connectedness
                || options.orphan_deletion)
        {
            return Err("avatar excludes goal_transform, ground_joinability, unit_ground_joinability, connectedness and orphan_deletion".into());
        }
        if !options.queues.is_empty()
            && (options.lrs.on || options.sine_layer || options.horn_layer)
        {
            return Err("queues exclude lrs, sine_layer and horn_layer".into());
        }
        if !options.layer_ratio.is_empty()
            && options.layer_ratio.len() != options.layer_cutoffs().len()
        {
            return Err(format!(
                "layer_ratio needs {} parts for the layering chosen",
                options.layer_cutoffs().len()
            ));
        }
        Ok(options)
    }

    /// The cutoffs of the layered selection, narrowest first (empty without layering).
    pub fn layer_cutoffs(&self) -> Vec<u32> {
        if self.sine_layer {
            vec![0, 1, u32::MAX]
        } else if self.horn_layer {
            vec![1, u32::MAX]
        } else {
            Vec::new()
        }
    }

    /// The picks per layer: `layer_ratio` when given, else 1:2:3 over the SInE level and 1:1 over Horn.
    pub fn layer_picks(&self) -> Vec<u32> {
        if !self.layer_ratio.is_empty() {
            self.layer_ratio.clone()
        } else if self.sine_layer {
            vec![1, 2, 3]
        } else if self.horn_layer {
            vec![1, 1]
        } else {
            Vec::new()
        }
    }

    fn set(&mut self, key: &str, value: &str) -> Result<(), String> {
        let flag = || match value {
            "on" | "true" | "1" => Ok(true),
            "off" | "false" | "0" => Ok(false),
            _ => Err(format!("{key} needs on or off")),
        };
        let number = || {
            value
                .parse::<u64>()
                .map_err(|_| format!("{key} needs a number"))
        };
        match key {
            "ordering" => match value {
                "kbo" | "lpo" => {
                    self.ordering = true;
                    self.term_order = if value == "kbo" {
                        OrderKind::Kbo
                    } else {
                        OrderKind::Lpo
                    };
                }
                _ => self.ordering = flag()?,
            },
            "kbo_weights" => {
                self.kbo_weights = match value {
                    "uniform" => crate::weights::Scheme::Uniform,
                    "constant-heavy" => crate::weights::Scheme::ConstantHeavy,
                    "invfreq" => crate::weights::Scheme::InverseFrequency,
                    "arity" => crate::weights::Scheme::Arity,
                    "inverse-arity" => crate::weights::Scheme::InverseArity,
                    "arity-squared" => crate::weights::Scheme::AritySquared,
                    "inverse-arity-squared" => crate::weights::Scheme::InverseAritySquared,
                    "precedence" => crate::weights::Scheme::Precedence,
                    "inverse-precedence" => crate::weights::Scheme::InversePrecedence,
                    _ => return Err("unknown kbo_weights scheme".into()),
                };
            }
            "precedence" => {
                self.precedence = match value {
                    "arity" => Precedence::Arity,
                    "invfreq" => Precedence::InverseFrequency,
                    "frequency" => Precedence::Frequency,
                    "reverse-arity" => Precedence::ReverseArity,
                    "unary-first" => Precedence::UnaryFirst,
                    "unary-frequency" => Precedence::UnaryFrequency,
                    "constant-max" => Precedence::ConstantMax,
                    "constant-min" => Precedence::ConstantMin,
                    "constant-frequency" => Precedence::ConstantFrequency,
                    _ => return Err("unknown precedence".into()),
                }
            }
            "selection" => {
                self.selection = match value {
                    "none" => Selection::None,
                    "heaviest-negative" => Selection::HeaviestNegative,
                    "lightest-negative" => Selection::LightestNegative,
                    "lookahead" => Selection::Lookahead,
                    "ground-negative" => Selection::GroundNegative,
                    "negative-equality" => Selection::NegativeEquality,
                    "heaviest-any" => Selection::HeaviestAny,
                    "negative-equality-any" => Selection::NegativeEqualityAny,
                    "lookahead-any" => Selection::LookaheadAny,
                    "heaviest-balanced" => Selection::HeaviestBalanced,
                    "lookahead-balanced" => Selection::LookaheadBalanced,
                    _ => {
                        return Err("unknown literal selection method".into());
                    }
                }
            }
            "unrestricted_rules" => self.unrestricted_rules = flag()?,
            "from_variables" => self.from_variables = flag()?,
            "age_weight" => {
                let (age, weight) = value.split_once(':').ok_or("age_weight is A:W")?;
                self.age_ratio = age.parse().map_err(|_| "age_weight is A:W")?;
                self.weight_ratio = weight.parse().map_err(|_| "age_weight is A:W")?;
                let total = self
                    .age_ratio
                    .checked_add(self.weight_ratio)
                    .ok_or("age_weight total exceeds u32")?;
                if total == 0 {
                    return Err("age_weight needs a nonzero part".into());
                }
            }
            "duplicates" => self.duplicates = flag()?,
            "tautologies" => self.tautologies = flag()?,
            "cleanup" => self.cleanup = flag()?,
            "forward_subsumption" => self.forward_subsumption = flag()?,
            "subsumption_resolution" => self.subsumption_resolution = flag()?,
            "backward_subsumption" => self.backward_subsumption = flag()?,
            "forward_demodulation" => self.forward_demodulation = flag()?,
            "backward_demodulation" => self.backward_demodulation = flag()?,
            "demodulate_new" => self.demodulate_new = flag()?,
            "equality_factoring" => self.equality_factoring = flag()?,
            "ground_joinability" => self.ground_joinability = flag()?,
            "goal_transform" => self.goal_transform = flag()?,
            "unit_ground_joinability" => self.unit_ground_joinability = flag()?,
            "connectedness" => self.connectedness = flag()?,
            "max_weight" => self.max_weight = Some(number()? as u32),
            "max_depth" => self.max_depth = (number()? as u32).min(64),
            "max_literals" => {
                self.max_literals =
                    (number()? as usize).min(fang_tptp_signed_roles::BRIDGE_LITERALS)
            }
            "given_limit" => self.given_limit = Some(number()?),
            "max_certificate_bytes" => self.max_certificate_bytes = number()? as usize,
            "max_rewrites" => self.max_rewrites = number()? as u32,
            "subsumption_budget" => self.subsumption_budget = number()? as u32,
            "filter" => self.filter = flag()?,
            "prune_passive" => self.prune_passive = flag()?,
            "orphan_deletion" => self.orphan_deletion = flag()?,
            "max_passive" => self.max_passive = Some(value.parse().map_err(|_| "bad max_passive")?),
            "max_stored" => self.max_stored = Some(value.parse().map_err(|_| "bad max_stored")?),
            "max_generated" => {
                self.max_generated = Some(value.parse().map_err(|_| "bad max_generated")?)
            }
            "index" => self.index = flag()?,
            "sine" => {
                self.sine = match value {
                    "off" => None,
                    _ => Some(
                        value
                            .parse::<f64>()
                            .ok()
                            .filter(|t| *t >= 1.0)
                            .ok_or("sine is off or a tolerance of at least 1")?,
                    ),
                }
            }
            "premise_rank" => {
                self.premise_rank = match value {
                    "off" => None,
                    _ => Some(
                        value
                            .parse::<usize>()
                            .ok()
                            .filter(|n| *n > 0)
                            .ok_or("premise_rank is off or a positive declaration count")?,
                    ),
                }
            }
            "sine_depth" => self.sine_depth = Some(number()? as u32),
            "sine_generality" => self.sine_generality = number()?,
            "sine_top_level" => self.sine_top_level = flag()?,
            "sine_original_symbols" => self.sine_original_symbols = flag()?,
            "selection_reverse" => self.selection_reverse = flag()?,
            "kbo_functions_only" => self.kbo_functions_only = flag()?,
            "nongoal_weight" => self.nongoal_weight = (number()? as u32).max(1),
            "goal_symbols" => self.goal_symbols = flag()?,
            "literal_weight" => self.literal_weight = number()? as u32,
            "depth_weight" => self.depth_weight = number()? as u32,
            "critical_pair_score" => {
                self.critical_pair_score = crate::critical_score::Mode::parse(value)?
            }
            "trace_given" => self.trace_given = number()? as u32,
            "trace_sample" => {
                self.trace_sample =
                    u32::try_from(number()?).map_err(|_| "trace_sample is too large")?
            }
            "learned" => {
                self.learned = if value == "off" {
                    None
                } else {
                    Some(value.parse()?)
                };
            }
            "der" => self.der = flag()?,
            "simplify_new" => self.simplify_new = flag()?,
            "sine_layer" => self.sine_layer = flag()?,
            "horn_layer" => self.horn_layer = flag()?,
            "layer_ratio" => {
                let parts: Result<Vec<u32>, _> = value.split(':').map(str::parse).collect();
                self.layer_ratio = parts.map_err(|_| "layer_ratio is A:B[:C]")?;
                if self.layer_ratio.iter().all(|&part| part == 0) {
                    return Err("layer_ratio needs a nonzero part".into());
                }
            }
            "inputs_first" => self.inputs_first = flag()?,
            "goal_constants" => self.goal_constants = flag()?,
            "avatar" => self.avatar = flag()?,
            "demod_check" => self.demod_check = flag()?,
            "rewrite_cache" => self.rewrite_cache = flag()?,
            "sos" => {
                self.sos = match value {
                    "off" => Support::Off,
                    "on" => Support::Goal,
                    "top" => Support::TopLevel,
                    _ => return Err("sos is off, on or top".into()),
                }
            }
            // PICKS KIND joined by '+', for example 2goal+1false.
            "queues" => {
                let mut queues = Vec::new();
                if value != "none" {
                    for part in value.split('+') {
                        let digits = part.bytes().take_while(u8::is_ascii_digit).count();
                        let picks: u32 = part[..digits]
                            .parse()
                            .ok()
                            .filter(|picks| (1..=1000).contains(picks))
                            .ok_or("queues is PICKS KIND joined by '+', picks 1..1000")?;
                        let kind = match &part[digits..] {
                            "goal" => QueueKind::Goal,
                            "nongoal" => QueueKind::NonGoal,
                            "gweight" => QueueKind::GoalWeight,
                            "false" => QueueKind::False,
                            _ => return Err("queue kind is goal, nongoal, gweight or false".into()),
                        };
                        queues.push((picks, kind));
                    }
                }
                self.queues = queues;
            }
            "semantic" => {
                self.semantic = value
                    .parse()
                    .ok()
                    .filter(|size| *size <= 4)
                    .ok_or("semantic is a domain size 0..4")?;
            }
            "audit_passive" => self.audit_passive = flag()?,
            "lrs" => self.lrs.on = flag()?,
            "lrs_discard" => self.lrs.discard = flag()?,
            "lrs_early" => self.lrs.early = flag()?,
            "lrs_first" => {
                self.lrs.first = value
                    .parse()
                    .ok()
                    .filter(|percent| *percent < 100)
                    .ok_or("lrs_first is 0..99")?;
            }
            "lrs_coef" => {
                self.lrs.coef = value
                    .parse()
                    .ok()
                    .filter(|percent| (1..=1000).contains(percent))
                    .ok_or("lrs_coef is 1..1000")?;
            }
            "lrs_period" => {
                self.lrs.period = value
                    .parse()
                    .ok()
                    .filter(|count| (1..=1_000_000).contains(count))
                    .ok_or("lrs_period is 1..1000000")?;
            }
            "parallel_workers" => {
                self.parallel_workers = value.parse().map_err(|_| "parallel_workers is 1..8")?;
                if !(1..=8).contains(&self.parallel_workers) {
                    return Err("parallel_workers is 1..8".into());
                }
            }
            "parallel_cpu_ms" => {
                let milliseconds = value
                    .parse()
                    .map_err(|_| "parallel_cpu_ms is 1..86400000")?;
                if !(1..=86_400_000).contains(&milliseconds) {
                    return Err("parallel_cpu_ms is 1..86400000".into());
                }
                self.parallel_cpu_ms = Some(milliseconds);
            }
            "parallel_late_ms" => {
                let milliseconds = value
                    .parse()
                    .map_err(|_| "parallel_late_ms is 0..86400000")?;
                if milliseconds > 86_400_000 {
                    return Err("parallel_late_ms is 0..86400000".into());
                }
                self.parallel_late_ms = Some(milliseconds);
            }
            "work_limit" => {
                self.work_limit = Some(value.parse().map_err(|_| "bad work_limit")?);
            }
            "late_work_limit" => {
                self.late_work_limit = Some(value.parse().map_err(|_| "bad late_work_limit")?);
            }
            "pace_extra_ms" => {
                let milliseconds = value.parse().map_err(|_| "pace_extra_ms is 0..86400000")?;
                if milliseconds > 86_400_000 {
                    return Err("pace_extra_ms is 0..86400000".into());
                }
                self.pace_extra_ms = Some(milliseconds);
            }
            // SHARE/PRESET[,KEY:VALUE]... separated by ';', for example 30/step3,filter:on;70/step5.
            "portfolio" => {
                let mut slices = Vec::new();
                for slice in value.split(';') {
                    let (share, rest) = slice
                        .split_once('/')
                        .ok_or("portfolio slice is SHARE/PRESET[,KEY:VALUE]...")?;
                    let share: u32 = share
                        .parse()
                        .map_err(|_| "portfolio share is a whole number")?;
                    let mut parts = rest.split(',');
                    let mut settings = vec![(
                        "preset".to_string(),
                        parts.next().unwrap_or_default().to_string(),
                    )];
                    for part in parts {
                        let (key, setting) = part
                            .split_once(':')
                            .ok_or("portfolio option is KEY:VALUE")?;
                        if matches!(
                            key,
                            "portfolio"
                                | "parallel_workers"
                                | "parallel_cpu_ms"
                                | "parallel_late_ms"
                                | "work_limit"
                                | "late_work_limit"
                                | "pace_extra_ms"
                        ) {
                            return Err(
                                "portfolio slices cannot nest or set parallel budgets".into()
                            );
                        }
                        settings.push((key.to_string(), setting.to_string()));
                    }
                    if share == 0 {
                        return Err("portfolio share must be positive".into());
                    }
                    slices.push((share, Options::from_settings(&settings)?));
                }
                self.portfolio = slices;
            }
            _ => return Err(format!("unknown option {key}")),
        }
        Ok(())
    }

    pub fn describe(&self) -> String {
        format!("{self:?}")
    }

    /// Whether a guidance option of this search is on: the set of support, extra queues, semantic guidance or the
    /// passive audit. Only such searches report their counters with a parallel slice.
    pub fn guided(&self) -> bool {
        self.sos != Support::Off
            || !self.queues.is_empty()
            || self.semantic > 0
            || self.audit_passive
    }

    /// Whether this search or one of its portfolio slices uses the limited resource strategy.
    pub fn uses_lrs(&self) -> bool {
        self.lrs.on || self.portfolio.iter().any(|(_, slice)| slice.uses_lrs())
    }

    /// How far the lanes' pace runs past the search deadline (`pace_extra_ms`).
    pub fn pace_extra(&self) -> std::time::Duration {
        std::time::Duration::from_millis(self.pace_extra_ms.unwrap_or(0))
    }

    /// These options with the pace running `extra` further past the deadline (`pace_extra_ms`); without a work budget there is no pace, and the options stay as they are.
    pub fn with_pace_extra(&self, extra: std::time::Duration) -> Self {
        let mut options = self.clone();
        if options.work_limit.is_some() {
            let milliseconds = u64::try_from(extra.as_millis()).unwrap_or(u64::MAX);
            options.pace_extra_ms = Some(
                options
                    .pace_extra_ms
                    .unwrap_or(0)
                    .saturating_add(milliseconds)
                    .min(86_400_000),
            );
        }
        options
    }

    /// These options with the limited resource strategy off in the search and in every slice.
    pub fn without_lrs(&self) -> Self {
        let mut options = self.clone();
        options.lrs.on = false;
        for (_, slice) in &mut options.portfolio {
            slice.lrs.on = false;
        }
        options
    }

    /// These options with the certificate cap at most `bytes` in the search and in every slice, since a slice reads
    /// its own cap.
    pub fn with_certificate_bytes(mut self, bytes: usize) -> Self {
        self.max_certificate_bytes = self.max_certificate_bytes.min(bytes);
        for (_, slice) in &mut self.portfolio {
            slice.max_certificate_bytes =
                slice.max_certificate_bytes.min(self.max_certificate_bytes);
        }
        self
    }
}
