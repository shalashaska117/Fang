use crate::Output;
use fang_tptp_signed_roles::Selection;
use std::fmt::Write as _;

/// Composes the checked stage equations into `Signed.replayNamedTask` and the
/// bundle preparation entry. Every value named here is fixed by an earlier checked
/// module, so the text depends only on the task selection.
pub(crate) fn generate(selection: Selection) -> Result<String, String> {
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedConversion\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen Fang.TptpCandidate FullFof Roles\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n")?;
        out.write_str("def prepared : Signed.SignedPrepared :=\n  ⟨front.input, task, equalityProblem, skolemized.signature.functions.val.map (fun value => value.val),\n    front.input.predicates.map Prod.snd ++ blocksTail0.2.2.map (fun value => value.val)⟩\n\n")?;
        out.write_str("theorem task_replay_eq : Signed.replayNamedTask front.input task Fang.NativeLimits.replayLimits 8#usize\n    Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals = .ok prepared := by\n  unfold Signed.replayNamedTask\n  rw [transport_eq]\n  dsimp only [Except.mapError, Bind.bind, Except.bind]\n  rw [declarations_eq]\n  dsimp only [Except.mapError, Bind.bind, Except.bind]\n  rw [checked_declarations_eq]\n  dsimp only [Except.mapError, Bind.bind, Except.bind]\n  erw [skolem_eq]\n  simp only [FangOriginalReplay.observe, Result.match.ok]\n  erw [first_named_eq]\n  dsimp only [Except.mapError, Bind.bind, Except.bind]\n  erw [blocks_eq]\n  dsimp only [Except.mapError, Bind.bind, Except.bind]\n  rw [assembly_eq]\n  dsimp only [Except.mapError, Bind.bind, Except.bind]\n  erw [finish_eq]\n  rfl\n\n")?;
        out.write_str("theorem replay_eq : Signed.replayNamedTask front.input front.task Fang.NativeLimits.replayLimits 8#usize\n    Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals = .ok prepared := by\n  rw [task_eq]\n  exact task_replay_eq\n\n")?;
        match selection {
            Selection::Inputs => out.write_str("theorem prepared_eq : Roles.Bundle.V3.Depth.Named.prepareInputs frame files Fang.NativeLimits.byteLimit\n    Fang.NativeLimits.replayLimits 8#usize Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals =\n      .ok prepared := by\n  rw [FangEprKernelFront.inputs_factor,\n    show FangEprKernelFront.inputs frame files Fang.NativeLimits.byteLimit = .ok front from front_eq]\n  simp only [Bind.bind, Except.bind, replay_eq, Except.mapError]\n\n")?,
            Selection::Goal(index) => writeln!(
                out,
                "theorem prepared_eq : Roles.Bundle.V3.Depth.Named.prepareGoal frame files Fang.NativeLimits.byteLimit {index}\n    Fang.NativeLimits.replayLimits 8#usize Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals =\n      .ok ⟨front.item, prepared⟩ := by\n  rw [FangEprKernelFront.goal_factor,\n    show FangEprKernelFront.goal frame files Fang.NativeLimits.byteLimit {index} = .ok front from front_eq]\n  simp only [Bind.bind, Except.bind, replay_eq, Except.mapError, Pure.pure, Except.pure]\n"
            )?,
        }
        out.write_str("#print axioms task_replay_eq\n#print axioms replay_eq\n#print axioms prepared_eq\nend EprGeneratedFront\n")
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
