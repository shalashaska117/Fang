use crate::{Output, quoted};
use fang_tptp_signed_roles::Selection;
use std::fmt::Write as _;

/// Applies the unchanged acceptance entry to the original bytes with an untrusted
/// candidate certificate. Lean checks the certificate by evaluation; the generator
/// only chooses the entry that matches the certificate envelope.
pub(crate) fn generate(selection: Selection, certificate: &str) -> Result<String, String> {
    let (entry, check) = if certificate.starts_with("(fang-epr-proof") {
        ("Epr", "Fang.Equality.Epr.Certificate.checkProblem")
    } else {
        ("Named", "FullFof.Integration.checkProblem")
    };
    let sound = "(Roles.Bundle.V3.Depth.frameBundleHashed_sound Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit)";
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedReplay\n\nnamespace EprGeneratedFront\nopen Fang.TptpCandidate\nopen FullFof Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\nset_option cbv.maxSteps 2000000\n\ndef certificate : String := ")?;
        quoted(&mut out, certificate)?;
        writeln!(
            out,
            "\n\ntheorem certificate_checked : {check} prepared.problem prepared.functionArities\n    prepared.predicateArities certificate = .ok () := by cbv\n"
        )?;
        match selection {
            Selection::Inputs => writeln!(
                out,
                "theorem accepted : {entry}.acceptsInputs frame files Fang.NativeLimits.byteLimit certificate\n    Fang.NativeLimits.replayLimits 8#usize Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals =\n      .ok () := by\n  simp only [{entry}.acceptsInputs, prepared_eq, Except.mapError, Bind.bind, Except.bind, certificate_checked]\n\ntheorem original_unsat : ByteUnsatisfiable frame files Fang.NativeLimits.byteLimit bundleFuel :=\n  {entry}.acceptsInputs_unsat {sound} accepted\n\n#print axioms certificate_checked\n#print axioms accepted\n#print axioms original_unsat"
            )?,
            Selection::Goal(index) => writeln!(
                out,
                "theorem accepted : {entry}.acceptsGoal frame files Fang.NativeLimits.byteLimit {index} certificate\n    Fang.NativeLimits.replayLimits 8#usize Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals =\n      .ok front.item := by\n  simp only [{entry}.acceptsGoal, prepared_eq, Except.mapError, Bind.bind, Except.bind, certificate_checked,\n    Pure.pure, Except.pure]\n\ntheorem original_goal_entailed : GoalEntailed frame files Fang.NativeLimits.byteLimit bundleFuel front.item :=\n  {entry}.acceptsGoal_entails {sound} accepted\n\n#print axioms certificate_checked\n#print axioms accepted\n#print axioms original_goal_entailed"
            )?,
        }
        out.write_str("end EprGeneratedFront\n")
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
