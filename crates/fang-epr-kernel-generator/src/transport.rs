use crate::Output;
use fang_tptp_full_frontend_candidate::Encoded;
use std::collections::BTreeSet;
use std::fmt::Write as _;

fn vector(out: &mut Output, arities: &[usize]) -> std::fmt::Result {
    out.write_str("vector [")?;
    for (index, arity) in arities.iter().enumerate() {
        if index > 0 {
            out.write_str(", ")?;
        }
        write!(out, "{arity}#usize")?;
    }
    out.write_str("] (by simp")?;
    if !arities.is_empty() {
        out.write_str("; scalar_tac")?;
    }
    out.write_char(')')
}

pub(crate) fn generate(encoded: &Encoded) -> Result<String, String> {
    let functions: Vec<_> = encoded
        .functions
        .iter()
        .map(|symbol| symbol.arity)
        .collect();
    let predicates: Vec<_> = encoded
        .original_predicates
        .iter()
        .map(|symbol| symbol.arity)
        .collect();
    let mut extended = predicates.clone();
    extended.push(2);
    let equality = encoded.reservation.equality_id();
    let first = equality
        .checked_add(1)
        .ok_or("resource: predicate identifier")?;
    let mut bounds: BTreeSet<usize> = functions.iter().chain(&predicates).copied().collect();
    bounds.extend([functions.len(), predicates.len()]);
    bounds.remove(&0);
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedFront\nimport EqualityBridgeKernel\nimport QuantifiedKernelPrimitives\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen Fang.TptpCandidate FullFof Roles\nopen FangQuantifiedKernel (vector)\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\ndef tableDecoded := Integration.legacyInput (Signed.tables front.input)\n\ndef originalSignature : fang_skolem_core.fang_quantified_fof_core.Signature :=\n  ⟨")?;
        vector(&mut out, &functions)?;
        out.write_str(", ")?;
        vector(&mut out, &predicates)?;
        out.write_str(
            "⟩\n\ndef signature : fang_skolem_core.fang_quantified_fof_core.Signature :=\n  ⟨",
        )?;
        vector(&mut out, &functions)?;
        out.write_str(", ")?;
        vector(&mut out, &extended)?;
        out.write_str("⟩\n\ndef reservation : fang_fof_equality_bridge.Reservation := ⟨")?;
        vector(&mut out, &predicates)?;
        writeln!(out, ", {equality}#u32⟩\n")?;
        out.write_str("def declarations : Slice fang_skolem_core.Declaration := Slice.from [] (by simp)\n\ndef encoded : FangQuantifiedEqualityInput.Prepared := ⟨tableDecoded, declarations, signature, reservation⟩\n\ntheorem signature_eq : FangQuantifiedTransport.encodeSignature\n    (tableDecoded.functions.map Prod.snd) (tableDecoded.originalPredicates.map Prod.snd) = .ok originalSignature := by\n  change FangQuantifiedTransport.encodeSignature (front.input.functions.map Prod.snd) (front.input.predicates.map Prod.snd) = .ok originalSignature\n  rw [(Prod.mk.inj arities_eq).1, (Prod.mk.inj arities_eq).2]\n")?;
        for bound in &bounds {
            writeln!(
                out,
                "  have bound{bound} : {bound} ≤ Usize.max := by scalar_tac"
            )?;
        }
        out.write_str("  simp [")?;
        for bound in &bounds {
            write!(out, "bound{bound}, ")?;
        }
        out.write_str("observed, originalSignature, FangQuantifiedTransport.encodeSignature,\n    FangQuantifiedTransport.encodeArities, ")?;
        if !functions.is_empty() || !predicates.is_empty() {
            out.write_str("FangQuantifiedTransport.checkedUsize, ")?;
        }
        out.write_str("FangQuantifiedTransport.checkedVec,\n    vector, Bind.bind, Except.bind, Pure.pure, Except.pure]\n")?;
        if !functions.is_empty() || !predicates.is_empty() {
            out.write_str("  all_goals (repeat' constructor)\n")?;
        }
        out.write_char('\n')?;
        out.write_str("@[cbv_eval] theorem reservation_eq : fang_fof_equality_bridge.Reservation.new originalSignature.predicates\n    Fang.NativeLimits.maximumPredicates = .ok (.Ok reservation) := by\n  apply FangEqualityKernelGenerator.reservation_eq\n  · simp [originalSignature, vector, alloc.vec.Vec.val, Fang.NativeLimits.maximumPredicates]\n  · rfl\n\ntheorem extended_eq : fang_fof_equality_bridge.Reservation.extended_arities reservation = .ok signature.predicates := by\n  apply FangEqualityKernelGenerator.extended_arities_eq\n  · simp [reservation, vector, alloc.vec.Vec.val]; scalar_tac\n  · rfl\n\ntheorem axioms_eq : FangOriginalInput.encodeAxioms\n    (Fang.QuantifiedCertificate.formulas (FangQuantifiedEqualityInput.numericDeclarations tableDecoded.declarations)) = .ok [] := by rfl\n\n@[cbv_eval] theorem transport_eq : Integration.transport (Signed.tables front.input)\n    Fang.NativeLimits.maximumPredicates = .ok encoded := by\n  change FangQuantifiedEqualityInput.transport tableDecoded _ = .ok encoded\n  unfold FangQuantifiedEqualityInput.transport\n  rw [signature_eq]\n  simp only [FangQuantifiedEqualityInput.liftTransport, FangOriginalInput.liftWidth, Except.mapError,\n    Bind.bind, Except.bind, FangQuantifiedEqualityInput.reserve, reservation_eq,\n    FangQuantifiedEqualityInput.observe, Result.match.ok, extended_eq, axioms_eq,\n    FangOriginalInput.checkedSlice, List.length_nil, Nat.zero_le, ↓reduceDIte, Pure.pure, Except.pure]\n  rfl\n\n")?;
        writeln!(
            out,
            "theorem first_named_eq : Integration.Named.firstNamed reservation.equality = .ok {first}#u32 := by cbv\n"
        )?;
        out.write_str("#print axioms signature_eq\n#print axioms reservation_eq\n#print axioms extended_eq\n#print axioms axioms_eq\n#print axioms transport_eq\n#print axioms first_named_eq\nend EprGeneratedFront\n")?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
