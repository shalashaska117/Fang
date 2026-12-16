use crate::{Output, final_limits, skolem};
use fang_tptp_full_frontend_candidate::Encoded;
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn tail(out: &mut Output, start: usize, count: usize) -> std::fmt::Result {
    out.write_char('[')?;
    for index in start..count {
        if index != start {
            out.write_str(", ")?;
        }
        write!(out, "nnf{index}")?;
    }
    out.write_char(']')
}

pub(crate) fn generate(encoded: Encoded, signs: &BTreeMap<usize, bool>) -> Result<String, String> {
    let first = encoded
        .reservation
        .equality_id()
        .checked_add(1)
        .ok_or("resource: predicate identifier")?;
    let transformed = skolem::observe(encoded, signs)?;
    let limits = final_limits::replay_limits();
    let threshold = final_limits::NAMING_THRESHOLD;
    let count = transformed.formulas.len();
    let mut next = first;
    let mut starts = Vec::with_capacity(count);
    for formula in transformed.formulas {
        starts.push(next);
        let removed = fang_binder_removal_core::remove_universals(formula, &limits.removal)
            .map_err(|error| format!("removal observation: {error:?}"))?;
        let named = fang_fof_core::naming::name_then_clausify(
            &removed.formula,
            threshold,
            next,
            &limits.clausification,
            Default::default(),
        )
        .map_err(|error| format!("naming observation: {error:?}"))?;
        next = named.next;
    }
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedNaming\nimport EprNamedBlocks\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen Fang.TptpCandidate.FullFof.Integration.Named\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n")?;
        writeln!(
            out,
            "def blocksTail{count} : List Fang.Problem × U32 × List Usize := ([], {next}#u32, [])\n"
        )?;
        writeln!(
            out,
            "theorem blocks_tail{count}_eq : replayNamedBlocks Fang.NativeLimits.replayLimits {threshold}#usize {first} {next}#u32 [] = .ok blocksTail{count} := by rfl\n\n#print axioms blocks_tail{count}_eq\n"
        )?;
        for index in (0..count).rev() {
            let after = index + 1;
            let start = starts[index];
            writeln!(
                out,
                "def blocksTail{index} : List Fang.Problem × U32 × List Usize :=\n  (FangScopedFof.decodeClauses named{index}.clauses.val :: blocksTail{after}.1, blocksTail{after}.2.1,\n    named{index}.definitions.val.map (fun definition => alloc.vec.Vec.len definition.arguments) ++ blocksTail{after}.2.2)\n"
            )?;
            writeln!(
                out,
                "theorem predicate_bound{index} : nnfBelow {first} fofFormula{index} = true := by cbv\n"
            )?;
            write!(
                out,
                "theorem blocks_tail{index}_eq : replayNamedBlocks Fang.NativeLimits.replayLimits {threshold}#usize {first} {start}#u32 "
            )?;
            tail(&mut out, index, count)?;
            writeln!(
                out,
                " = .ok blocksTail{index} := by\n  exact FangEprBlocksGenerator.replay_cons _ _ _ _ _ _ removed{index} fofFormula{index} named{index} blocksTail{after}\n    (by rw [removal_source{index}_eq]; exact removal{index}_eq)\n    removed_formula{index}_eq predicate_bound{index} named{index}_eq\n    (by simpa only [named{index}] using blocks_tail{after}_eq)\n\n#print axioms predicate_bound{index}\n#print axioms blocks_tail{index}_eq\n"
            )?;
        }
        writeln!(
            out,
            "theorem blocks_eq : replayNamedBlocks Fang.NativeLimits.replayLimits {threshold}#usize {first} {first}#u32 skolemized.formulas.val = .ok blocksTail0 := by\n  simpa only [skolemized, FangQuantifiedKernel.vector, alloc.vec.Vec.val, Slice.from_val] using blocks_tail0_eq\n\n#print axioms blocks_eq\nend EprGeneratedFront"
        )?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
