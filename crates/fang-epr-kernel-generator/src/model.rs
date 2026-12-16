use crate::{Output, quoted};
use fang_tptp_signed_roles::Selection;
use std::fmt::Write as _;

const OPEN: &str = "\nnamespace EprGeneratedFront\nopen Fang.TptpCandidate\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\nset_option cbv.maxSteps 2000000\n\n";
const READ: &str = "  unfold frame\n  rw [Roles.Bundle.V3.Depth.frameBundleHashed_eq]\n  cbv\n";
const PLACE: &str = "frame files Fang.NativeLimits.byteLimit Roles.Bundle.bundleFuel";

/// Applies the unchanged finite-model entry to the original bytes with an untrusted
/// candidate model. Inputs tasks get satisfiability of the positive inputs; a goal gets
/// a countermodel for that conjecture, which refutes the whole-file theorem.
pub(crate) fn generate(
    selection: Selection,
    item: Option<(usize, usize)>,
    certificate: &str,
) -> Result<String, String> {
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedFront\nimport ModelEntries\n")?;
        out.write_str(OPEN)?;
        out.write_str("def modelCertificate : String := ")?;
        quoted(&mut out, certificate)?;
        out.write_str("\n\n")?;
        match (selection, item) {
            (Selection::Goal(index), Some((file, statement))) => writeln!(
                out,
                "theorem model_accepted : FullFof.Model.acceptsGoal FullFof.Model.defaultLimits frame files\n    Fang.NativeLimits.byteLimit {index} modelCertificate = .ok ({file}, {statement}) := by\n{READ}\ntheorem original_countermodel : Roles.Bundle.V3.GoalCountermodel {PLACE} ({file}, {statement}) :=\n  FullFof.Model.acceptsGoal_countermodel model_accepted\n\ntheorem original_not_theorem : ¬ Roles.Bundle.V3.ByteTheorem {PLACE} :=\n  Roles.Bundle.V3.counterSatisfiable_not_theorem ⟨({file}, {statement}), original_countermodel⟩\n\n#print axioms model_accepted\n#print axioms original_countermodel\n#print axioms original_not_theorem"
            )?,
            _ => writeln!(
                out,
                "theorem model_accepted : FullFof.Model.acceptsInputs FullFof.Model.defaultLimits frame files\n    Fang.NativeLimits.byteLimit modelCertificate = .ok () := by\n{READ}\ntheorem original_satisfiable : Roles.Bundle.V3.ByteInputsSatisfiable {PLACE} :=\n  FullFof.Model.acceptsInputs_satisfiable model_accepted\n\ntheorem original_not_unsatisfiable : ¬ Roles.Bundle.V3.ByteUnsatisfiable {PLACE} :=\n  Roles.Bundle.V3.inputsSatisfiable_not_unsatisfiable original_satisfiable\n\n#print axioms model_accepted\n#print axioms original_satisfiable\n#print axioms original_not_unsatisfiable"
            )?,
        }
        out.write_str("end EprGeneratedFront\n")
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}

/// The whole-file statement for a goal task. With one conjecture, the accepted goal
/// entailment and the observed goal list give `ByteTheorem`. With more, the module also
/// imports a countermodel module and states what holds: the whole-file theorem fails and
/// the selected goal is entailed.
pub(crate) fn whole(item: (usize, usize), goals: &[(usize, usize)]) -> Result<String, String> {
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedAcceptance\n")?;
        if goals.len() > 1 {
            out.write_str("import GeneratedModel\n")?;
        }
        out.write_str(OPEN)?;
        out.write_str("theorem goal_items_eq : (Roles.Bundle.V3.readBundle frame files Fang.NativeLimits.byteLimit).map\n    (fun read => (Roles.Bundle.goalItems read.bundle read.items).map Prod.fst) = .ok [")?;
        for (index, (file, statement)) in goals.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "({file}, {statement})")?;
        }
        writeln!(out, "] := by\n{READ}")?;
        let (file, statement) = item;
        if goals.len() == 1 {
            writeln!(
                out,
                "theorem original_byte_theorem : Roles.Bundle.V3.ByteTheorem {PLACE} := by\n  cases reading : Roles.Bundle.V3.readBundle frame files Fang.NativeLimits.byteLimit with\n  | error problem =>\n    have observed := goal_items_eq\n    rw [reading] at observed\n    cases observed\n  | ok read =>\n    have observed := goal_items_eq\n    rw [reading] at observed\n    have items : (Roles.Bundle.goalItems read.bundle read.items).map Prod.fst = [({file}, {statement})] :=\n      Except.ok.inj observed\n    apply Roles.Bundle.V3.byteTheorem_of_entailed (Roles.Bundle.V3.readBundle_witness reading).1\n    · intro empty\n      rw [empty] at items\n      cases items\n    · intro pair member\n      have listed := List.mem_map_of_mem (f := Prod.fst) member\n      rw [items] at listed\n      rw [List.mem_singleton.mp listed, ← item_eq]\n      exact original_goal_entailed\n\n#print axioms goal_items_eq\n#print axioms original_byte_theorem"
            )?;
        } else {
            writeln!(
                out,
                "theorem whole_file : ¬ Roles.Bundle.V3.ByteTheorem {PLACE} ∧\n    Roles.Bundle.V3.GoalEntailed {PLACE} ({file}, {statement}) := by\n  refine ⟨original_not_theorem, ?_⟩\n  rw [← item_eq]\n  exact original_goal_entailed\n\n#print axioms goal_items_eq\n#print axioms whole_file"
            )?;
        }
        out.write_str("end EprGeneratedFront\n")
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
