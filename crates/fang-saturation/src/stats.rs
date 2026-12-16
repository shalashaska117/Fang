// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Search counters and a small JSON writer for the `--stats` file. Nothing here reaches standard output or
//! standard error.

use std::fmt::Write;

#[derive(Clone, Debug, Default)]
pub struct Stats {
    pub input_clauses: u64,
    pub inputs_dropped: u64,
    pub inputs_unselected: u64,
    pub given: u64,
    pub attempts: u64,
    pub generated: u64,
    pub passive_added: u64,
    pub passive_peak: u64,
    pub active_final: u64,
    pub duplicates: u64,
    pub tautologies: u64,
    pub cleanup_steps: u64,
    pub forward_subsumed: u64,
    pub connected_attempts: u64,
    pub connected_redundant: u64,
    pub connected_refused: u64,
    pub unit_join_attempts: u64,
    pub unit_join_redundant: u64,
    pub unit_join_refused: u64,
    pub subsumption_resolutions: u64,
    pub pruned: u64,
    pub orphaned: u64,
    pub passive_limit_dropped: u64,
    pub backward_subsumed: u64,
    pub forward_rewrites: u64,
    pub backward_rewrites: u64,
    pub dropped_depth: u64,
    pub dropped_literals: u64,
    pub dropped_weight: u64,
    /// Rewrites at the root of either side of a positive equation that the redundancy criterion does not justify.
    pub demod_unjustified: u64,
    pub resolutions: u64,
    pub superpositions: u64,
    pub equality_resolutions: u64,
    pub factorings: u64,
    pub equality_factorings: u64,
    pub clauses_stored: u64,
    pub terms_stored: u64,
    pub search_ms: u64,
    pub extract_ms: u64,
    pub proof_nodes: u64,
    pub proof_rules: Vec<(String, u64)>,
    pub unchecked_nodes: u64,
    pub goal_definition_inputs: u64,
    /// Work units (`crate::work`) and the operation counts they weigh, beside `attempts` and `generated`.
    pub work: u64,
    pub generated_symbols: u64,
    pub subsumption_tests: u64,
    pub subsumption_steps: u64,
    pub rewrite_tries: u64,
    /// Subterms forward demodulation skipped as irreducible (`rewrite_cache`). Not charged as work: a position
    /// costs no work in itself, only the tries made there do. Written only when nonzero.
    pub rewrite_skips: u64,
    pub resolutions_built: u64,
    pub order_steps: u64,
    /// The storage estimate (`crate::work::storage_bytes`) when the search ended.
    pub storage_bytes: u64,
    /// Limited resource strategy (`search::lrs_search`): estimates made, estimates that set limits, passive clauses
    /// discarded, new clauses refused, the steps its maintenance took (counted in the work) and the last estimate
    /// of the selections left. Written only when an estimate was made.
    pub lrs_estimates: u64,
    pub lrs_limited: u64,
    pub lrs_discarded: u64,
    pub lrs_refused: u64,
    pub lrs_steps: u64,
    pub lrs_horizon: u64,
    /// Storage collections under memory pressure (`search::collect_search`), the clauses and terms they dropped, and
    /// the steps of every relief, charged as work (`crate::work::RELIEF_STEP`). Written only when a relief ran.
    pub collections: u64,
    pub collected_clauses: u64,
    pub collected_terms: u64,
    pub relief_steps: u64,
    /// Partner pairs the set-of-support restriction left out (`Options::sos`). Written only when nonzero.
    pub sos_skipped: u64,
    /// Picks from extra queues and entries pushed into them (`Options::queues`), the pushes charged as work. Written
    /// only when nonzero.
    pub queue_picks: u64,
    pub queue_pushes: u64,
    /// Semantic guidance (`crate::guidance`): the steps of the model search and of clause evaluations (charged as
    /// work), the domain size of the interpretation found (0 for none) and the clauses found false in it. Written
    /// only when steps were taken.
    pub guide_steps: u64,
    pub guide_size: u32,
    pub guide_false: u64,
    /// The passive audit (`Options::audit_passive`): passive clauses left, sampled, subsumed by an active clause,
    /// and rewritable by an active unit equation. Written only when the audit ran.
    pub audit_passive: u64,
    pub audit_sampled: u64,
    pub audit_subsumed: u64,
    pub audit_rewritable: u64,
    /// Reliefs that resident memory started (the portfolio guard's requests, or a backstop without a portfolio) rather
    /// than the search's own storage estimate. A search with any depends on timing. Written only when nonzero.
    pub timed_reliefs: u64,
}

/// A JSON object written field by field.
pub struct Json {
    text: String,
    first: bool,
}

pub fn quote(value: &str) -> String {
    let mut output = String::from("\"");
    for character in value.chars() {
        match character {
            '"' => output.push_str("\\\""),
            '\\' => output.push_str("\\\\"),
            c if (c as u32) < 0x20 || (c as u32) > 0x7e => {
                let _ = write!(output, "\\u{:04x}", c as u32);
            }
            c => output.push(c),
        }
    }
    output.push('"');
    output
}

impl Json {
    pub fn new() -> Self {
        Self {
            text: String::from("{"),
            first: true,
        }
    }

    fn key(&mut self, key: &str) {
        if !self.first {
            self.text.push(',');
        }
        self.first = false;
        self.text.push_str(&quote(key));
        self.text.push(':');
    }

    pub fn string(&mut self, key: &str, value: &str) -> &mut Self {
        self.key(key);
        self.text.push_str(&quote(value));
        self
    }

    pub fn number(&mut self, key: &str, value: u64) -> &mut Self {
        self.key(key);
        let _ = write!(self.text, "{value}");
        self
    }

    pub fn float(&mut self, key: &str, value: f64) -> &mut Self {
        self.key(key);
        let _ = write!(self.text, "{value:.3}");
        self
    }

    pub fn raw(&mut self, key: &str, value: &str) -> &mut Self {
        self.key(key);
        self.text.push_str(value);
        self
    }

    pub fn finish(&mut self) -> String {
        self.text.push('}');
        std::mem::take(&mut self.text)
    }
}

impl Default for Json {
    fn default() -> Self {
        Self::new()
    }
}

impl Stats {
    pub fn json(&self) -> String {
        let mut json = Json::new();
        let fields: [(&str, u64); 51] = [
            ("input_clauses", self.input_clauses),
            ("inputs_dropped", self.inputs_dropped),
            ("inputs_unselected", self.inputs_unselected),
            ("given", self.given),
            ("attempts", self.attempts),
            ("generated", self.generated),
            ("passive_added", self.passive_added),
            ("passive_peak", self.passive_peak),
            ("active_final", self.active_final),
            ("duplicates", self.duplicates),
            ("tautologies", self.tautologies),
            ("cleanup_steps", self.cleanup_steps),
            ("forward_subsumed", self.forward_subsumed),
            ("connected_attempts", self.connected_attempts),
            ("connected_redundant", self.connected_redundant),
            ("connected_refused", self.connected_refused),
            ("unit_join_attempts", self.unit_join_attempts),
            ("unit_join_redundant", self.unit_join_redundant),
            ("unit_join_refused", self.unit_join_refused),
            ("subsumption_resolutions", self.subsumption_resolutions),
            ("pruned", self.pruned),
            ("orphaned", self.orphaned),
            ("passive_limit_dropped", self.passive_limit_dropped),
            ("backward_subsumed", self.backward_subsumed),
            ("forward_rewrites", self.forward_rewrites),
            ("backward_rewrites", self.backward_rewrites),
            ("dropped_depth", self.dropped_depth),
            ("dropped_literals", self.dropped_literals),
            ("dropped_weight", self.dropped_weight),
            ("demod_unjustified", self.demod_unjustified),
            ("resolutions", self.resolutions),
            ("superpositions", self.superpositions),
            ("equality_resolutions", self.equality_resolutions),
            ("factorings", self.factorings),
            ("equality_factorings", self.equality_factorings),
            ("clauses_stored", self.clauses_stored),
            ("terms_stored", self.terms_stored),
            ("search_ms", self.search_ms),
            ("extract_ms", self.extract_ms),
            ("proof_nodes", self.proof_nodes),
            ("unchecked_nodes", self.unchecked_nodes),
            ("goal_definition_inputs", self.goal_definition_inputs),
            ("rules_in_proof", self.proof_rules.len() as u64),
            ("work", self.work),
            ("generated_symbols", self.generated_symbols),
            ("subsumption_tests", self.subsumption_tests),
            ("subsumption_steps", self.subsumption_steps),
            ("rewrite_tries", self.rewrite_tries),
            ("resolutions_built", self.resolutions_built),
            ("order_steps", self.order_steps),
            ("storage_bytes", self.storage_bytes),
        ];
        for (key, value) in fields {
            json.number(key, value);
        }
        if self.rewrite_skips > 0 {
            json.number("rewrite_skips", self.rewrite_skips);
        }
        if self.lrs_estimates > 0 {
            let lrs = [
                ("lrs_estimates", self.lrs_estimates),
                ("lrs_limited", self.lrs_limited),
                ("lrs_discarded", self.lrs_discarded),
                ("lrs_refused", self.lrs_refused),
                ("lrs_steps", self.lrs_steps),
                ("lrs_horizon", self.lrs_horizon),
            ];
            for (key, value) in lrs {
                json.number(key, value);
            }
        }
        if self.relief_steps > 0 {
            json.number("collections", self.collections)
                .number("collected_clauses", self.collected_clauses)
                .number("collected_terms", self.collected_terms)
                .number("relief_steps", self.relief_steps);
        }
        if self.sos_skipped > 0 {
            json.number("sos_skipped", self.sos_skipped);
        }
        if self.queue_pushes > 0 {
            json.number("queue_picks", self.queue_picks)
                .number("queue_pushes", self.queue_pushes);
        }
        if self.guide_steps > 0 {
            json.number("guide_steps", self.guide_steps)
                .number("guide_size", u64::from(self.guide_size))
                .number("guide_false", self.guide_false);
        }
        if self.audit_sampled > 0 {
            json.number("audit_passive", self.audit_passive)
                .number("audit_sampled", self.audit_sampled)
                .number("audit_subsumed", self.audit_subsumed)
                .number("audit_rewritable", self.audit_rewritable);
        }
        if self.timed_reliefs > 0 {
            json.number("timed_reliefs", self.timed_reliefs);
        }
        let mut rules = Json::new();
        for (name, count) in &self.proof_rules {
            rules.number(name, *count);
        }
        json.raw("proof_by_rule", &rules.finish());
        json.finish()
    }
}
