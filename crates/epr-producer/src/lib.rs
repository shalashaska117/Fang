// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! EPR candidates for sealed bundles. Acceptance reads the original files.
#![forbid(unsafe_code)]
mod ackermann;
pub mod cli;
use epr::{cdcl, proof, rup};
use fang::syntax::Symbol;
use fang_models::problem::{Problem, Task};
pub use fang_tptp_coverage_candidate::Root;
pub use signed::Selection;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
pub type File = (Root, String, Vec<u8>);
pub const FILE_BYTES: usize = 1 << 20;
pub const BUNDLE_BYTES: usize = 4 << 20;
pub const MAX_FILES: usize = 4096;

// The flat renderer replaces distinct objects with fresh ordinary constants.
// Restore their original names for model transport; the independent checker
// evaluates the resulting model on the sealed original bundle.
fn model_functions(original: &Problem, flat: &[Symbol]) -> Result<Vec<Symbol>, String> {
    let object_ids: BTreeSet<_> = original.objects.iter().copied().collect();
    let ordinary: BTreeSet<_> = original
        .functions
        .iter()
        .enumerate()
        .filter(|(id, _)| !object_ids.contains(&(*id as u32)))
        .map(|(_, symbol)| symbol.name.as_str())
        .collect();
    let mut prefix = "fang_object_".to_string();
    while (0..original.objects.len())
        .any(|index| ordinary.contains(format!("{prefix}{index}").as_str()))
    {
        if prefix.len() > FILE_BYTES {
            return Err("resource: object names".into());
        }
        prefix.insert(0, 'x');
    }
    let mut renamed = BTreeMap::new();
    for (index, &id) in original.objects.iter().enumerate() {
        let symbol = original
            .functions
            .get(id as usize)
            .ok_or("invalid object id")?;
        if symbol.arity != 0 || !symbol.name.starts_with('\0') {
            return Err("invalid object signature".into());
        }
        renamed.insert(format!("{prefix}{index}"), symbol.name.clone());
    }
    let restored: Vec<_> = flat
        .iter()
        .map(|symbol| Symbol {
            name: renamed
                .get(&symbol.name)
                .cloned()
                .unwrap_or_else(|| symbol.name.clone()),
            arity: symbol.arity,
        })
        .collect();
    let names: BTreeSet<_> = restored
        .iter()
        .map(|symbol| (&symbol.name, symbol.arity))
        .collect();
    if names.len() != restored.len()
        || original.functions.len() != restored.len()
        || !original
            .functions
            .iter()
            .all(|symbol| names.contains(&(&symbol.name, symbol.arity)))
    {
        return Err("flat/original function signature mismatch".into());
    }
    Ok(restored)
}

/// The original problem and the flat text's function and predicate symbols, with distinct
/// objects under their original names, for model transport.
fn model_signature(
    files: Vec<File>,
    flat: &fang_tptp_signed_bundle::Flat,
    bundle_files: usize,
    limits: &fang_tptp_signed_roles::Limits,
) -> Result<(Problem, Vec<Symbol>, Vec<Symbol>), String> {
    let original =
        fang_models::problem::load(files).map_err(|error| format!("model input: {error:?}"))?;
    let mut flat_limits = limits.input.clone();
    flat_limits.input.max_input_bytes = flat.text.len();
    flat_limits.input.max_clauses = flat_limits
        .input
        .max_clauses
        .saturating_mul(bundle_files)
        .saturating_add(flat.distinct_clauses);
    flat_limits.input.max_term_nodes = flat_limits
        .input
        .max_term_nodes
        .saturating_mul(bundle_files);
    flat_limits.max_formula_nodes = flat_limits.max_formula_nodes.saturating_mul(bundle_files);
    flat_limits.max_binders = flat_limits.max_binders.saturating_mul(bundle_files);
    let parsed = fang_tptp_full_frontend_candidate::parse(flat.text.as_bytes(), &flat_limits)
        .map_err(|error| format!("model flat signature: {error:?}"))?;
    let functions = model_functions(&original, &parsed.functions)?;
    Ok((original, functions, parsed.predicates))
}

/// Which groundings `produce` and `classify` may use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Grounding {
    /// Full grounding within the static bounds, model-guided instantiation beyond them, and the
    /// reduction of `epr::ackermann` for variable-free inputs with functions of positive arity.
    Any,
    /// Full grounding only: an input over the static bounds, or with a function of positive
    /// arity, is not EPR, as before model-guided instantiation and the reduction existed. The
    /// kernel route asks for this, since its generator and checking budget are qualified only
    /// on such certificates.
    StaticOnly,
}

pub fn produce(
    files: Vec<File>,
    selection: Selection,
    deadline: Instant,
) -> Result<String, String> {
    produce_with(files, selection, deadline, Grounding::Any)
}

pub fn produce_with(
    files: Vec<File>,
    selection: Selection,
    deadline: Instant,
    grounding_choice: Grounding,
) -> Result<String, String> {
    if files.is_empty() || files.len() > MAX_FILES {
        return Err("resource: bundle files".into());
    }
    let mut total = 0usize;
    for (_, path, bytes) in &files {
        total = total
            .checked_add(bytes.len())
            .filter(|&value| value <= BUNDLE_BYTES)
            .ok_or("resource: bundle bytes")?;
        if bytes.len() > FILE_BYTES || path.len() > FILE_BYTES {
            return Err("resource: file bytes".into());
        }
    }
    if fang_models::cli_io::past(deadline) {
        return Err("resource: deadline".into());
    }
    let bundle = fang_tptp_signed_bundle::sealed(files.clone());
    let limits = signed::final_limits::replay_limits();
    let (flat, prepared) = fang_tptp_signed_bundle::prepare_bundle_task_named(
        &bundle,
        selection,
        &limits,
        signed::final_limits::NAMING_THRESHOLD,
    )
    .map_err(|error| format!("prepare bundle: {error:?}"))?;
    let task = match selection {
        Selection::Inputs => Task::Inputs,
        Selection::Goal(index) => Task::Goal(index),
    };
    // With `StaticOnly`, such inputs go on to `epr::ground`, which refuses them as before.
    if grounding_choice == Grounding::Any
        && prepared.function_arities.iter().any(|&arity| arity != 0)
    {
        let signature = || model_signature(files, &flat, bundle.files.len(), &limits);
        return ackermann::produce(&prepared, signature, task, deadline);
    }
    let grounding = epr::Limits {
        deadline: Some(deadline),
        ..Default::default()
    };
    let sat = |atoms: usize| cdcl::Limits {
        proof: rup::Limits {
            atoms,
            nodes: 100_000,
            literals: 1_000_000,
            operations: 20_000_000,
            deadline: Some(deadline),
        },
        trace_units: 1_000_000,
        sat_literals: 1_000_000,
        conflicts: 100_000,
        deadline,
    };
    // Within the static bounds the full grounding runs, as before. Beyond them, instances are
    // added only when the candidate model falsifies them, under the same limits.
    let within = static_bounds(&prepared.clauses, &prepared.function_arities);
    if let (Err(bound), Grounding::StaticOnly) = (&within, grounding_choice) {
        return Err(format!("resource: static bounds: {bound}"));
    }
    let (ground, candidate) = if within.is_ok() {
        let ground = epr::ground(
            &prepared.clauses,
            &prepared.function_arities,
            &prepared.predicate_arities,
            &grounding,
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
            &sat(ground.atoms.len()),
            1024,
        )
        .map_err(|error| format!("sat: {error:?}"))?;
        (ground, candidate)
    } else {
        match epr::lazy::solve(
            &prepared.clauses,
            &prepared.function_arities,
            &prepared.predicate_arities,
            &grounding,
            &sat(0),
            1024,
        )
        .map_err(|error| format!("lazy ground: {error:?}"))?
        {
            epr::lazy::Outcome::Refutation {
                grounded,
                proof,
                lemmas,
            } => (
                grounded,
                epr::theory::Candidate::Refutation { proof, lemmas },
            ),
            epr::lazy::Outcome::Model {
                grounded,
                values,
                classes,
            } => (
                grounded,
                epr::theory::Candidate::Assignment { values, classes },
            ),
        }
    };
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
            let (original, functions, predicates) =
                model_signature(files, &flat, bundle.files.len(), &limits)?;
            signed::model::render(
                &original,
                &signed::model::Tables {
                    functions: &functions,
                    predicates: &predicates,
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

/// Why a task is not classified EPR, as `--classify` reports it: a classification (`not-epr: REASON`) or a refusal of
/// the bundle before classifying (`refused: REASON`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unclassified {
    NotEpr(String),
    Refused(String),
}

impl std::fmt::Display for Unclassified {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Unclassified::NotEpr(reason) => write!(f, "not-epr: {reason}"),
            Unclassified::Refused(reason) => write!(f, "refused: {reason}"),
        }
    }
}

/// What `fang-epr-producer --classify` gives for one task of files already read: the bundle checks of its argument
/// reading, in the same order and with the same reasons, then `classify_with`. The binary's `--classify` and the
/// first producer call of a signed run (`fang_saturation::first_call`, any grounding) both classify through it.
pub fn classify_task(
    files: Vec<File>,
    selection: Selection,
    grounding: Grounding,
) -> Result<(), Unclassified> {
    if files.is_empty() || files.len() > MAX_FILES {
        return Err(Unclassified::Refused("invalid bundle arguments".into()));
    }
    let mut total = 0usize;
    for (_, _, bytes) in &files {
        total = total
            .checked_add(bytes.len())
            .filter(|&value| value <= BUNDLE_BYTES)
            .ok_or_else(|| Unclassified::Refused("resource: bundle bytes".into()))?;
        if bytes.len() > FILE_BYTES {
            return Err(Unclassified::Refused(
                "resource: file bytes or deadline".into(),
            ));
        }
    }
    classify_with(files, selection, grounding).map_err(Unclassified::NotEpr)
}

/// The EPR criterion the launcher's first step uses: after the shared preparation (roles,
/// Skolemization, naming, clausification), no function symbol of positive arity remains and
/// there are at most as many constants as the grounder and model transport accept. Returns the
/// first condition that fails. Inputs beyond the static instance and variable bounds are EPR
/// too; `produce` instantiates them lazily. Variable-free clause sets with functions of positive
/// arity are EPR as well, within the bounds of `epr::ackermann`; `produce` reduces them.
pub fn classify(files: Vec<File>, selection: Selection) -> Result<(), String> {
    classify_with(files, selection, Grounding::Any)
}

/// `classify` for the given groundings: with `StaticOnly`, an input with a function of positive
/// arity or over the static bounds is not EPR and the first failing condition is returned, as
/// before model-guided instantiation and the reduction existed.
pub fn classify_with(
    files: Vec<File>,
    selection: Selection,
    grounding: Grounding,
) -> Result<(), String> {
    let bundle = fang_tptp_signed_bundle::sealed(files);
    let limits = signed::final_limits::replay_limits();
    let (_, prepared) = fang_tptp_signed_bundle::prepare_bundle_task_named(
        &bundle,
        selection,
        &limits,
        signed::final_limits::NAMING_THRESHOLD,
    )
    .map_err(|error| format!("prepare bundle: {error:?}"))?;
    let bounds = epr::Limits::default();
    if prepared.function_arities.iter().any(|&arity| arity != 0) {
        return match grounding {
            Grounding::Any => ackermann::classify(&prepared),
            Grounding::StaticOnly => Err("positive-arity function".into()),
        };
    }
    let domain = prepared.function_arities.len().max(1);
    if domain > bounds.constants {
        return Err("constants".into());
    }
    if grounding == Grounding::StaticOnly {
        static_bounds(&prepared.clauses, &prepared.function_arities)?;
    }
    Ok(())
}

/// Whether the full grounding stays within the static bounds: variables per clause and ground
/// instances. Returns the first bound that fails.
pub fn static_bounds(
    clauses: &[fang_equality_inference_core::Clause],
    function_arities: &[usize],
) -> Result<(), String> {
    let bounds = epr::Limits::default();
    let domain = function_arities.len().max(1);
    let mut instances = 0usize;
    for clause in clauses {
        let mut variables = BTreeSet::new();
        let mut pending: Vec<&fang::syntax::Term> = Vec::new();
        for literal in clause {
            match &literal.atom {
                fang_equality_inference_core::Atom::Predicate(_, arguments) => {
                    pending.extend(arguments.iter())
                }
                fang_equality_inference_core::Atom::Equal(left, right) => {
                    pending.push(left);
                    pending.push(right);
                }
            }
        }
        while let Some(term) = pending.pop() {
            match term {
                fang::syntax::Term::Var(id) => {
                    variables.insert(*id);
                }
                fang::syntax::Term::Fun(_, arguments) => pending.extend(arguments.iter()),
            }
        }
        if variables.len() > bounds.variables_per_clause {
            return Err("variables per clause".into());
        }
        let count = u32::try_from(variables.len())
            .ok()
            .and_then(|exponent| domain.checked_pow(exponent))
            .unwrap_or(usize::MAX);
        instances = instances.saturating_add(count);
    }
    if instances > bounds.instances {
        return Err("instances".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;
    fn run(files: &[(&str, &str)], selection: Selection) -> Result<String, String> {
        produce(
            files
                .iter()
                .map(|(path, text)| (Root::Base, (*path).into(), text.as_bytes().to_vec()))
                .collect(),
            selection,
            Instant::now() + Duration::from_secs(5),
        )
    }
    #[test]
    fn inputs_beyond_the_static_bounds_are_classified_and_instantiated_lazily() {
        let wide = "cnf(w,axiom,p(A)|p(B)|p(C)|p(D)|p(E)|p(F)|p(G)|p(H)|p(I)).";
        let refuted = format!("{wide}cnf(a,axiom,~p(a)).cnf(b,axiom,~p(b)).");
        let satisfied = format!("{wide}cnf(a,axiom,~q(a)).cnf(b,axiom,q(b)|~p(b)).");
        for text in [&refuted, &satisfied] {
            let files = vec![(Root::Base, "w.p".to_string(), text.as_bytes().to_vec())];
            assert_eq!(classify(files, Selection::Inputs), Ok(()));
        }
        let refutation = run(&[("w.p", &refuted)], Selection::Inputs).unwrap();
        assert!(refutation.starts_with("(fang-proof 8"), "{refutation}");
        let model = run(&[("w.p", &satisfied)], Selection::Inputs).unwrap();
        assert!(model.starts_with("fang-model 1"), "{model}");
    }
    #[test]
    fn static_only_grounding_keeps_the_earlier_classification_and_refuses_lazy_inputs() {
        let wide = "cnf(w,axiom,p(A)|p(B)|p(C)|p(D)|p(E)|p(F)|p(G)|p(H)|p(I)).cnf(a,axiom,~p(a)).";
        let narrow = "cnf(w,axiom,p(A)|p(B)).cnf(a,axiom,~p(a)).cnf(b,axiom,~p(b)).";
        let files = |text: &str| vec![(Root::Base, "w.p".to_string(), text.as_bytes().to_vec())];
        let end = || Instant::now() + Duration::from_secs(5);
        assert_eq!(
            classify_with(files(wide), Selection::Inputs, Grounding::StaticOnly),
            Err("variables per clause".to_string())
        );
        assert_eq!(
            produce_with(files(wide), Selection::Inputs, end(), Grounding::StaticOnly),
            Err("resource: static bounds: variables per clause".to_string())
        );
        assert!(produce_with(files(wide), Selection::Inputs, end(), Grounding::Any).is_ok());
        assert_eq!(
            classify_with(files(narrow), Selection::Inputs, Grounding::StaticOnly),
            Ok(())
        );
        let full = produce_with(
            files(narrow),
            Selection::Inputs,
            end(),
            Grounding::StaticOnly,
        );
        assert!(
            full.as_ref()
                .is_ok_and(|text| text.starts_with("(fang-proof 8"))
        );
        assert_eq!(
            full,
            produce_with(files(narrow), Selection::Inputs, end(), Grounding::Any)
        );
    }
    #[test]
    fn variable_free_inputs_with_functions_are_reduced() {
        let refuted = "fof(a,axiom,f(a)=b).fof(b,axiom,f(c)=d).fof(c,axiom,a=c).\
                       fof(g,conjecture,b=d).";
        let files = vec![(Root::Base, "f.p".to_string(), refuted.as_bytes().to_vec())];
        assert_eq!(classify(files, Selection::Goal(0)), Ok(()));
        let proof = run(&[("f.p", refuted)], Selection::Goal(0)).unwrap();
        assert!(proof.starts_with("(fang-epr-proof 1"), "{proof}");
        assert!(proof.contains("(paramodulate "), "{proof}");
        let satisfied = "cnf(a,axiom,f(a)=b).cnf(b,axiom,a!=b).cnf(c,axiom,g(f(b),a)=b|f(b)=a).";
        let model = run(&[("s.p", satisfied)], Selection::Inputs).unwrap();
        assert!(model.starts_with("fang-model 1"), "{model}");
        let variable = "cnf(a,axiom,f(X)=a).cnf(b,axiom,f(a)!=a).";
        let files = vec![(Root::Base, "v.p".to_string(), variable.as_bytes().to_vec())];
        assert_eq!(
            classify(files, Selection::Inputs),
            Err("positive-arity function".to_string())
        );
        // The negated universal conjecture becomes variable-free through its Skolem constant.
        let skolem = "fof(a,axiom,f(a)=a).fof(g,conjecture,![X]:(X=a=>f(X)=a)).";
        let proof = run(&[("k.p", skolem)], Selection::Goal(0)).unwrap();
        assert!(proof.starts_with("(fang-epr-proof 1"), "{proof}");
    }
    #[test]
    fn models_of_skolemized_inputs_omit_the_skolem_symbols() {
        // An existential axiom gives a Skolem constant after the original symbols a, f and p.
        let existential = "fof(s,axiom,?[X]:p(X)).fof(f,axiom,f(a)=a).";
        let model = run(&[("s.p", existential)], Selection::Inputs).unwrap();
        assert!(model.starts_with("fang-model 1"), "{model}");
        assert_eq!(model.matches("\nfunction ").count(), 2, "{model}");
        assert!(model.contains("\nfunction 66 1"), "{model}");
        assert!(model.contains("\npredicate 70 1"), "{model}");
        // A countermodel to a universal conjecture, whose negation names its witness.
        let universal = "fof(a,axiom,f(a)=b).fof(n,axiom,a!=b).fof(g,conjecture,![X]:f(X)=X).";
        let countermodel = run(&[("u.p", universal)], Selection::Goal(0)).unwrap();
        assert!(countermodel.starts_with("fang-model 1"), "{countermodel}");
        assert_eq!(
            countermodel.matches("\nfunction ").count(),
            3,
            "{countermodel}"
        );
        // With the witness constrained by functions, through two Skolem constants.
        let both = "fof(s,axiom,?[X]:(f(X)=b&p(X))).fof(n,axiom,~p(a)).\
                    fof(g,conjecture,![Y]:(p(Y)=>f(Y)=f(a))).";
        let model = run(&[("b.p", both)], Selection::Goal(0)).unwrap();
        assert!(model.starts_with("fang-model 1"), "{model}");
    }
    #[test]
    fn static_only_grounding_refuses_functions_as_before_the_reduction() {
        let end = || Instant::now() + Duration::from_secs(5);
        for (text, selection) in [
            (
                "fof(a,axiom,f(a)=b).fof(b,axiom,f(c)=d).fof(c,axiom,a=c).fof(g,conjecture,b=d).",
                Selection::Goal(0),
            ),
            ("cnf(a,axiom,f(a)=b).cnf(b,axiom,a!=b).", Selection::Inputs),
        ] {
            let files = || vec![(Root::Base, "f.p".to_string(), text.as_bytes().to_vec())];
            assert_eq!(
                classify_with(files(), selection, Grounding::StaticOnly),
                Err("positive-arity function".to_string())
            );
            assert_eq!(
                produce_with(files(), selection, end(), Grounding::StaticOnly),
                Err("ground: Unsupported(\"positive-arity function\")".to_string())
            );
            assert_eq!(classify_with(files(), selection, Grounding::Any), Ok(()));
            assert!(produce_with(files(), selection, end(), Grounding::Any).is_ok());
        }
    }
    #[test]
    fn nested_selection_excludes_uncited_false_premise() {
        let files = [
            ("top.p", "include('mid.ax').fof(g,conjecture,p(a))."),
            ("mid.ax", "include('inner.ax',[kept])."),
            (
                "inner.ax",
                "fof(kept,axiom,q(a)).fof(excluded,axiom,$false).",
            ),
        ];
        assert!(
            run(&files, Selection::Goal(0))
                .unwrap()
                .starts_with("fang-model 1")
        );
    }
    #[test]
    fn included_theory_proof_keeps_original_goal_selection() {
        let files = [
            (
                "top.p",
                "include('eq.ax').fof(g,conjecture,a=c).fof(h,conjecture,a=d).",
            ),
            ("eq.ax", "fof(a,axiom,a=b).fof(b,axiom,b=c)."),
        ];
        assert!(
            run(&files, Selection::Goal(0))
                .unwrap()
                .starts_with("(fang-epr-proof 1")
        );
        assert!(
            run(&files, Selection::Goal(1))
                .unwrap()
                .starts_with("fang-model 1")
        );
    }
    #[test]
    fn distinct_objects_restore_names_and_avoid_fresh_name_collision() {
        let files = [
            (
                "top.p",
                "include('objects.ax').fof(g,conjecture,p(\"second\")).",
            ),
            (
                "objects.ax",
                "cnf(a,axiom,p(\"first\")).cnf(b,axiom,q(fang_object_0)).",
            ),
        ];
        let model = run(&files, Selection::Goal(0)).unwrap();
        assert!(model.starts_with("fang-model 1"));
        assert!(model.contains("function 006669727374 0"));
        assert!(model.contains("function 007365636f6e64 0"));
    }
    #[test]
    fn object_disequalities_are_part_of_the_prepared_problem() {
        assert!(
            run(
                &[("top.p", "fof(g,conjecture,\"left\" != \"right\").")],
                Selection::Goal(0)
            )
            .unwrap()
            .starts_with("(fang-proof 8")
        );
        assert!(
            run(
                &[("top.p", "cnf(a,axiom,\"left\" = \"right\").")],
                Selection::Inputs
            )
            .unwrap()
            .starts_with("(fang-proof 8")
        );
    }
    #[test]
    fn missing_selection_cycle_duplicate_and_byte_limits_refuse() {
        assert!(run(&[("top.p", "include('missing.ax').")], Selection::Inputs).is_err());
        assert!(
            run(
                &[
                    ("top.p", "include('a.ax',[absent])."),
                    ("a.ax", "cnf(a,axiom,p(a)).")
                ],
                Selection::Inputs
            )
            .is_err()
        );
        assert!(run(&[("top.p", "include('top.p').")], Selection::Inputs).is_err());
        assert!(
            run(
                &[("top.p", ""), ("top.p", "cnf(a,axiom,$false).")],
                Selection::Inputs
            )
            .is_err()
        );
        assert!(
            produce(
                vec![(Root::Base, "top.p".into(), vec![b' '; FILE_BYTES + 1])],
                Selection::Inputs,
                Instant::now() + Duration::from_secs(1)
            )
            .is_err()
        );
    }
}
