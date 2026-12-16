use crate::{Output, declarations, final_limits, skolem};
use fang::syntax::Clause;
use fang_fof_core::naming::Definition;
use fang_tptp_full_frontend_candidate::Encoded;
use std::collections::BTreeMap;
use std::fmt::Write as _;

fn vector_end(out: &mut Output, empty: bool) -> std::fmt::Result {
    out.write_str(if empty {
        "] (by simp))"
    } else {
        "] (by simp; scalar_tac))"
    })
}

fn clauses(out: &mut Output, values: &[Clause]) -> std::fmt::Result {
    out.write_str("(vector [")?;
    for (index, clause) in values.iter().enumerate() {
        if index > 0 {
            out.write_str(", ")?;
        }
        out.write_str("(vector [")?;
        for (index, literal) in clause.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "⟨{}, {}#u32, ", literal.positive, literal.predicate)?;
            declarations::terms(out, &literal.arguments)?;
            out.write_str("⟩")?;
        }
        vector_end(out, clause.is_empty())?;
    }
    vector_end(out, values.is_empty())
}

fn definitions(out: &mut Output, values: &[Definition]) -> std::fmt::Result {
    out.write_str("(vector [")?;
    for (index, value) in values.iter().enumerate() {
        if index > 0 {
            out.write_str(", ")?;
        }
        write!(out, "⟨{}#u32, (vector [", value.predicate)?;
        for (index, id) in value.arguments.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "{id}#u32")?;
        }
        vector_end(out, value.arguments.is_empty())?;
        out.write_str("⟩")?;
    }
    vector_end(out, values.is_empty())
}

pub(crate) fn generate(encoded: Encoded, signs: &BTreeMap<usize, bool>) -> Result<String, String> {
    let mut next = encoded
        .reservation
        .equality_id()
        .checked_add(1)
        .ok_or("resource: predicate identifier")?;
    let transformed = skolem::observe(encoded, signs)?;
    let limits = final_limits::replay_limits();
    let mut out = Output::default();
    out.write_str("import GeneratedRemoval\nimport EprNamingPrimitives\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen FangQuantifiedKernel (vector)\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n")
        .map_err(|_| "resource: generated module bytes".to_owned())?;
    for (index, value) in transformed.formulas.into_iter().enumerate() {
        let removed = fang_binder_removal_core::remove_universals(value, &limits.removal)
            .map_err(|error| format!("removal observation: {error:?}"))?;
        let named = fang_fof_core::naming::name_then_clausify(
            &removed.formula,
            final_limits::NAMING_THRESHOLD,
            next,
            &limits.clausification,
            Default::default(),
        )
        .map_err(|error| format!("naming observation: {error:?}"))?;
        let result = (|| -> std::fmt::Result {
            write!(
                out,
                "def named{index} : fang_fof_core.naming.Named := {{\n  clauses := "
            )?;
            clauses(&mut out, &named.clauses)?;
            out.write_str("\n  definitions := ")?;
            definitions(&mut out, &named.definitions)?;
            let s = named.statistics;
            writeln!(
                out,
                "\n  next := {}#u32\n  statistics := ⟨{}#usize, {}#usize, {}#usize, {}#usize, {}#usize, {}#usize, {}#usize⟩ }}\n",
                named.next,
                s.operations,
                s.input_formula_nodes,
                s.input_term_nodes,
                s.allocated_nodes,
                s.output_clauses,
                s.output_literals,
                s.output_term_nodes
            )?;
            writeln!(
                out,
                "theorem named{index}_eq : fang_fof_core.naming.name_then_clausify fofFormula{index} {}#usize {next}#u32\n    Fang.NativeLimits.replayLimits.clausification FangOriginalReplay.initialStatistics = .ok (.Ok named{index}) := by\n  simp only [fofFormula{index}, Fang.NativeLimits.replayLimits, named{index}]\n  generated_epr_naming\n\n#print axioms named{index}_eq\n",
                final_limits::NAMING_THRESHOLD
            )?;
            Ok(())
        })();
        result.map_err(|_| "resource: generated module bytes".to_owned())?;
        next = named.next;
    }
    out.write_str("end EprGeneratedFront\n")
        .map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
