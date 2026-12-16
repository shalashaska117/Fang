use crate::{Output, declarations, final_limits, skolem};
use fang_fof_core::Nnf;
use fang_tptp_full_frontend_candidate::Encoded;
use std::collections::BTreeMap;
use std::fmt::Write as _;

enum Part<'a> {
    Text(&'static str),
    Formula(&'a Nnf),
}

pub(crate) fn nnf(out: &mut Output, value: &Nnf) -> std::fmt::Result {
    let mut pending = vec![Part::Formula(value)];
    while let Some(part) = pending.pop() {
        match part {
            Part::Text(text) => out.write_str(text)?,
            Part::Formula(value) => match value {
                Nnf::True => out.write_str(".True")?,
                Nnf::False => out.write_str(".False")?,
                Nnf::Literal(literal) => {
                    write!(
                        out,
                        "(.Literal ⟨{}, {}#u32, ",
                        literal.positive, literal.predicate
                    )?;
                    declarations::terms(out, &literal.arguments)?;
                    out.write_str("⟩)")?;
                }
                Nnf::And(left, right) | Nnf::Or(left, right) => {
                    let kind = if matches!(value, Nnf::And(..)) {
                        "And"
                    } else {
                        "Or"
                    };
                    write!(out, "(.{kind} ")?;
                    pending.push(Part::Text(")"));
                    pending.push(Part::Formula(right));
                    pending.push(Part::Text(" "));
                    pending.push(Part::Formula(left));
                }
            },
        }
    }
    Ok(())
}

pub(crate) fn generate(encoded: Encoded, signs: &BTreeMap<usize, bool>) -> Result<String, String> {
    let transformed = skolem::observe(encoded, signs)?;
    let mut out = Output::default();
    out.write_str("import GeneratedSkolem\nimport RemovalPrimitives\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen FangKernelGenerator\nopen FangQuantifiedKernel (vector)\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n")
        .map_err(|_| "resource: generated module bytes".to_owned())?;
    for (index, value) in transformed.formulas.into_iter().enumerate() {
        let result = (|| -> std::fmt::Result {
            writeln!(
                out,
                "def removalInput{index} : fang_binder_removal_core.fang_quantified_fof_core.Nnf :="
            )?;
            out.write_str("  ")?;
            skolem::nnf(&mut out, &value)?;
            out.write_str("\n\n")
        })();
        result.map_err(|_| "resource: generated module bytes".to_owned())?;
        let removed = fang_binder_removal_core::remove_universals(
            value,
            &final_limits::replay_limits().removal,
        )
        .map_err(|error| format!("removal observation: {error:?}"))?;
        let result = (|| -> std::fmt::Result {
            writeln!(
                out,
                "def removed{index} : fang_binder_removal_core.Removed := {{\n  formula := "
            )?;
            out.write_str("    ")?;
            nnf(&mut out, &removed.formula)?;
            writeln!(
                out,
                "\n  statistics := ⟨{}#usize, {}#usize⟩ }}\n",
                removed.statistics.operations, removed.statistics.output_nodes
            )?;
            writeln!(
                out,
                "theorem removal_source{index}_eq : FangQuantifiedPipeline.skolemNnf nnf{index} = removalInput{index} := by rfl\n"
            )?;
            writeln!(
                out,
                "theorem removal{index}_eq : fang_binder_removal_core.remove_universals removalInput{index} Fang.NativeLimits.replayLimits.removal = .ok (.Ok removed{index}) := by\n  simp only [removalInput{index}, removed{index}, Fang.NativeLimits.replayLimits]\n  generated_removal\n"
            )?;
            writeln!(out, "def fofFormula{index} : fang_fof_core.Nnf :=")?;
            out.write_str("  ")?;
            out.write_str("    ")?;
            nnf(&mut out, &removed.formula)?;
            writeln!(
                out,
                "\n\ntheorem removed_formula{index}_eq : FangQuantifiedPipeline.removedNnf removed{index}.formula = fofFormula{index} := by rfl\n\n#print axioms removal_source{index}_eq\n#print axioms removal{index}_eq\n#print axioms removed_formula{index}_eq\n"
            )?;
            Ok(())
        })();
        result.map_err(|_| "resource: generated module bytes".to_owned())?;
    }
    out.write_str("end EprGeneratedFront\n")
        .map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
