// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Signed EPR candidate generation; no unchecked solver status is accepted.
#![forbid(unsafe_code)]
#[path = "../../fang-saturation/src/experimental/final_limits.rs"]
pub mod final_limits;
pub mod model;

use epr::{cdcl, proof, rup};
pub use fang_tptp_signed_roles::Selection;
use std::time::Instant;

pub fn produce(input: &[u8], selection: Selection, deadline: Instant) -> Result<String, String> {
    let limits = final_limits::replay_limits();
    if Instant::now() >= deadline {
        return Err("resource: deadline".into());
    }
    let prepared = fang_tptp_signed_roles::prepare_task_named(
        input,
        selection,
        &limits,
        final_limits::NAMING_THRESHOLD,
    )
    .map_err(|error| format!("prepare: {error:?}"))?;
    let ground = epr::ground(
        &prepared.clauses,
        &prepared.function_arities,
        &prepared.predicate_arities,
        &epr::Limits {
            deadline: Some(deadline),
            ..Default::default()
        },
    )
    .map_err(|error| format!("ground: {error:?}"))?;
    let inputs: Vec<_> = ground
        .clauses
        .iter()
        .map(|clause| clause.literals.clone())
        .collect();
    let candidate = epr::theory::solve(
        &inputs,
        &ground.atoms,
        ground.constants.len(),
        &cdcl::Limits {
            proof: rup::Limits {
                atoms: ground.atoms.len(),
                nodes: 100_000,
                literals: 1_000_000,
                operations: 20_000_000,
                deadline: Some(deadline),
            },
            trace_units: 1_000_000,
            sat_literals: 1_000_000,
            conflicts: 100_000,
            deadline,
        },
        1024,
    )
    .map_err(|error| format!("sat: {error:?}"))?;
    match candidate {
        epr::theory::Candidate::Refutation {
            proof: refutation,
            lemmas,
        } => epr::theory_witness::expand(
            &prepared.clauses,
            &prepared.function_arities,
            &prepared.predicate_arities,
            &ground,
            &refutation,
            &lemmas,
            proof::Limits {
                deadline: Some(deadline),
                ..Default::default()
            },
        )
        .map_err(|error| format!("proof: {error:?}")),
        epr::theory::Candidate::Assignment { values, .. } => {
            let parsed = fang_tptp_full_frontend_candidate::parse(input, &limits.input)
                .map_err(|error| format!("model signature: {error:?}"))?;
            let original = fang_models::problem::load(vec![(
                fang_tptp_coverage_candidate::Root::Base,
                "input.p".into(),
                input.to_vec(),
            )])
            .map_err(|error| format!("model input: {error:?}"))?;
            let task = match selection {
                Selection::Inputs => fang_models::problem::Task::Inputs,
                Selection::Goal(index) => fang_models::problem::Task::Goal(index),
            };
            model::render(
                &original,
                &model::Tables {
                    functions: &parsed.functions,
                    predicates: &parsed.predicates,
                    function_count: prepared.function_arities.len(),
                },
                &ground,
                &values,
                task,
                deadline,
            )
            .map_err(|error| format!("model: {error:?}"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    fn run(input: &[u8], selection: Selection) -> Result<String, String> {
        produce(input, selection, Instant::now() + Duration::from_secs(5))
    }

    #[test]
    fn selected_goal_keeps_other_conjectures_out_of_premises() {
        let input = b"fof(a,axiom,p(a)).fof(g,conjecture,p(a)).fof(h,conjecture,q(a)).";
        assert!(
            run(input, Selection::Goal(0))
                .unwrap()
                .starts_with("(fang-proof 8")
        );
        assert!(
            run(input, Selection::Goal(1))
                .unwrap()
                .starts_with("fang-model 1")
        );
        assert!(run(input, Selection::Inputs).is_err());
        assert!(run(input, Selection::Goal(2)).is_err());
    }

    #[test]
    fn goal_equality_uses_theory_witnesses() {
        let input = b"fof(a,axiom,a=b).fof(b,axiom,b=c).fof(g,conjecture,a=c).";
        assert!(
            run(input, Selection::Goal(0))
                .unwrap()
                .starts_with("(fang-epr-proof 1")
        );
    }

    #[test]
    fn goal_countermodel_handles_skolem_constants_and_unused_predicates() {
        let input = b"fof(a,axiom,p(a)).fof(g,conjecture,(![X]:p(X))).fof(h,conjecture,q(a)).";
        assert!(
            run(input, Selection::Goal(0))
                .unwrap()
                .starts_with("fang-model 1")
        );
    }

    #[test]
    fn signed_inputs_cover_proof_model_and_negated_goal() {
        assert!(
            run(
                b"cnf(a,axiom,p(a)).cnf(b,negated_conjecture,~p(a)).",
                Selection::Inputs
            )
            .unwrap()
            .starts_with("(fang-proof 8")
        );
        assert!(
            run(b"cnf(a,axiom,a=b).cnf(b,axiom,p(a)).", Selection::Inputs)
                .unwrap()
                .starts_with("fang-model 1")
        );
    }

    #[test]
    fn unsupported_and_expired_tasks_return_no_candidate() {
        assert!(run(b"cnf(a,axiom,p(f(a))).", Selection::Inputs).is_err());
        assert!(produce(b"cnf(a,axiom,p(a)).", Selection::Inputs, Instant::now()).is_err());
    }
}
