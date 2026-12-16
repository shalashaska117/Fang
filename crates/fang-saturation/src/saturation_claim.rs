// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! When an empty passive set is a satisfiability claim. Superposition with selection and the standard redundancy
//! criterion is refutationally complete (Bachmair and Ganzinger, J. Logic Comput. 4(3), 1994): a set saturated up
//! to redundancy without the empty clause has a model. A run that ends with an empty passive set leaves such a set
//! only if it performed every inference the calculus requires and deleted only redundant clauses. The checks below
//! refuse the claim whenever the configuration or the run departed from that. The claim is unchecked: no certificate
//! states it.
use super::*;
use crate::kbo::{OrderKind, Precedence};
use crate::options::Support;
use crate::weights::Scheme;

/// The options under which saturation proves satisfiability; the first reason it does not, otherwise.
///
/// A whitelist: the configuration is preset step5 with every inference and simplification switch at its step5 value
/// (ordered superposition with superposition from variable sides, the restricted rules, and only deletions the
/// redundancy criterion justifies). The only freedoms are those argued in DESIGN.md Part 1: the selection function
/// (each selects at most one negative literal, fixed per clause), KBO or LPO with any precedence and positive weights,
/// clause-selection heuristics (they cannot matter at an empty passive set), work limits that only stop a search or
/// leave a clause unsimplified, equality factoring (the final scan covers it either way), `demod_check` (the run
/// counter covers it either way), indexes and filters (same inferences), and the bounds whose drops the run counts.
/// The destructuring names every field, so a new option does not compile until it is classified here.
pub fn complete_configuration(options: &Options) -> Result<(), &'static str> {
    let Options {
        preset,
        ordering,
        term_order,
        kbo_weights,
        kbo_functions_only: _,
        precedence,
        selection,
        selection_reverse,
        unrestricted_rules,
        from_variables,
        // Clause selection only orders the passive set; a claim is read when it is empty.
        age_ratio: _,
        weight_ratio: _,
        duplicates,
        tautologies,
        cleanup,
        forward_subsumption,
        subsumption_resolution,
        backward_subsumption,
        forward_demodulation,
        backward_demodulation,
        // Simplifying new clauses by the same rules; root rewrites are checked in `rewrites_with` either way.
        demodulate_new: _,
        // Covered by the final equality-factoring scan whether on or off.
        equality_factoring: _,
        // A pre-pass that only looks for a refutation and deletes nothing.
        ground_joinability: _,
        goal_transform,
        unit_ground_joinability,
        connectedness,
        max_weight,
        // Drops are counted (`dropped_depth`, `dropped_literals`, `inputs_dropped`) and refuse the claim.
        max_depth: _,
        max_literals: _,
        // These stop the search, which is then not saturated.
        given_limit: _,
        max_stored: _,
        max_generated: _,
        max_certificate_bytes: _,
        // A rewrite or subsumption cut short keeps the clause: fewer deletions only.
        max_rewrites: _,
        subsumption_budget: _,
        filter: _,
        // Pruning and passive-limit drops are counted in `pruned`, which refuses the claim.
        prune_passive: _,
        orphan_deletion,
        max_passive: _,
        index: _,
        // Each slice is judged with its own options; a slice has no portfolio of its own.
        portfolio: _,
        parallel_workers: _,
        parallel_cpu_ms: _,
        parallel_late_ms: _,
        // Work budgets only stop a search (`crate::work`); a search that stops on work has passive clauses left.
        work_limit: _,
        late_work_limit: _,
        // The pace only sets when a slice stops on time.
        pace_extra_ms: _,
        sine,
        premise_rank,
        sine_depth: _,
        sine_generality: _,
        // They change which premises SInE selects, or only its levels under `sine_layer`, which keeps every clause;
        // selection itself refuses the claim below.
        sine_top_level: _,
        sine_original_symbols: _,
        nongoal_weight: _,
        goal_symbols: _,
        literal_weight: _,
        depth_weight: _,
        learned: _,
        critical_pair_score: _,
        trace_given: _,
        // Records only.
        trace_sample: _,
        der,
        simplify_new: _,
        sine_layer,
        horn_layer: _,
        layer_ratio: _,
        inputs_first: _,
        goal_constants: _,
        avatar,
        // Skipped root rewrites leave clauses; counted ones refuse the claim.
        demod_check: _,
        // Skips only tries that cannot rewrite; the rewrites are the same.
        rewrite_cache: _,
        // Discards and refusals by estimate: incomplete by design, refused below whatever its parameters.
        lrs,
        // The set-of-support restriction leaves out inferences among clauses outside the support set; refused below.
        sos,
        // Extra queues and their interpretation only order the passive set.
        queues: _,
        semantic: _,
        // Runs after the search stops and changes no clause.
        audit_passive: _,
    } = options;
    if preset != "step5" {
        return Err("preset other than step5");
    }
    if *selection_reverse {
        return Err("reversed selection polarity");
    }
    // Complete selectors choose at most one negative literal, fixed for the clause's life.
    match selection {
        Selection::None
        | Selection::HeaviestNegative
        | Selection::LightestNegative
        | Selection::Lookahead
        | Selection::GroundNegative
        | Selection::NegativeEquality
        | Selection::HeaviestBalanced
        | Selection::LookaheadBalanced => {}
        Selection::HeaviestAny | Selection::NegativeEqualityAny | Selection::LookaheadAny => {
            return Err("incomplete literal selection");
        }
    }
    // Reduction orders total on ground terms; every weight scheme keeps weights positive (`weights.rs`).
    match (term_order, kbo_weights, precedence) {
        (
            OrderKind::Kbo | OrderKind::Lpo,
            Scheme::Uniform
            | Scheme::ConstantHeavy
            | Scheme::InverseFrequency
            | Scheme::Arity
            | Scheme::InverseArity
            | Scheme::AritySquared
            | Scheme::InverseAritySquared
            | Scheme::Precedence
            | Scheme::InversePrecedence,
            Precedence::Arity
            | Precedence::InverseFrequency
            | Precedence::Frequency
            | Precedence::ReverseArity
            | Precedence::UnaryFirst
            | Precedence::UnaryFrequency
            | Precedence::ConstantMax
            | Precedence::ConstantMin
            | Precedence::ConstantFrequency,
        ) => {}
    }
    let switches = [
        (*ordering, true, "ordering off"),
        (*unrestricted_rules, false, "unrestricted rules"),
        (*from_variables, true, "superposition from variables off"),
        (*duplicates, true, "duplicate deletion off"),
        (*tautologies, true, "tautology deletion off"),
        (*cleanup, true, "cleanup off"),
        (*forward_subsumption, true, "forward subsumption off"),
        (*subsumption_resolution, true, "subsumption resolution off"),
        (*backward_subsumption, true, "backward subsumption off"),
        (*forward_demodulation, true, "forward demodulation off"),
        (*backward_demodulation, true, "backward demodulation off"),
        // Waldmann, IJCAR 2024: destructive equality resolution is not justified by the standard redundancy criterion.
        (*der, false, "destructive equality resolution"),
        (*avatar, false, "splitting"),
        (*goal_transform, false, "goal transformation"),
        (*connectedness, false, "connectedness"),
        (*unit_ground_joinability, false, "unit ground joinability"),
        (*orphan_deletion, false, "orphan deletion"),
        (lrs.on, false, "limited resource strategy"),
        // Complete only when the clauses outside the support set are saturated, which no run checks.
        (*sos != Support::Off, false, "set of support"),
    ];
    if let Some((_, _, reason)) = switches.iter().find(|(value, wanted, _)| value != wanted) {
        return Err(reason);
    }
    if premise_rank.is_some() || (sine.is_some() && !sine_layer) {
        return Err("premise selection");
    }
    if max_weight.is_some() {
        return Err("weight limit");
    }
    Ok(())
}

impl Search<'_> {
    /// Whether the empty passive set at the end of `run` is a satisfiability claim; the first reason it is not.
    pub fn saturation_claim(&mut self) -> Result<(), &'static str> {
        complete_configuration(self.options)?;
        if self.found.is_some() {
            return Err("proof found");
        }
        let stats = &self.stats;
        let dropped = [
            (stats.inputs_dropped, "input clauses dropped"),
            (stats.inputs_unselected, "input clauses unselected"),
            (stats.pruned, "passive clauses pruned"),
            (stats.dropped_depth, "clauses dropped on depth"),
            (stats.dropped_literals, "clauses dropped on literals"),
            (stats.dropped_weight, "clauses dropped on weight"),
            (stats.connected_redundant, "connectedness deletions"),
            (
                stats.unit_join_redundant,
                "unit ground joinability deletions",
            ),
            (
                stats.demod_unjustified,
                "demodulation at the root of a maximal side",
            ),
            (
                stats.lrs_discarded,
                "passive clauses discarded by the limited resource strategy",
            ),
            (
                stats.lrs_refused,
                "new clauses refused by the limited resource strategy",
            ),
        ];
        if let Some((_, reason)) = dropped.iter().find(|(count, _)| *count > 0) {
            return Err(reason);
        }
        if self.missed_equality_factoring() {
            return Err("equality factoring");
        }
        Ok(())
    }

    /// Whether some live clause has an equality-factoring inference the run did not perform. Equality factoring
    /// takes a maximal positive equation s = t of a clause with nothing selected, with s not below t, and another
    /// positive equation with a side that unifies with s. The search unifies only the stored left sides, and only
    /// when the option is on; every other orientation is tested here. Unifiability alone refuses, which is
    /// conservative.
    fn missed_equality_factoring(&mut self) -> bool {
        let active = self.live_active();
        for id in active {
            let lits = self.lits(id);
            let info = self.info(id);
            if info.selected.is_some() {
                continue;
            }
            let maximal = info.maximal.clone();
            for (first, literal) in lits.iter().enumerate() {
                let Atom::Eq(left, right) = literal.atom else {
                    continue;
                };
                if !literal.positive || !maximal[first] {
                    continue;
                }
                for (big, small, first_left) in [(left, right, true), (right, left, false)] {
                    if matches!(
                        self.order.compare(&self.bank, big, small),
                        Cmp::Less | Cmp::Equal
                    ) {
                        continue;
                    }
                    for (second, other) in lits.iter().enumerate() {
                        let Atom::Eq(other_left, other_right) = other.atom else {
                            continue;
                        };
                        if second == first || !other.positive {
                            continue;
                        }
                        for (partner, second_left) in [(other_left, true), (other_right, false)] {
                            if self.options.equality_factoring && first_left && second_left {
                                continue;
                            }
                            self.binds.clear();
                            let unifies = self.binds.unify(&self.bank, big, 0, partner, 0);
                            self.binds.clear();
                            if unifies {
                                return true;
                            }
                        }
                    }
                }
            }
        }
        false
    }
}
