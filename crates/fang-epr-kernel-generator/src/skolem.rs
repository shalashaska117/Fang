use crate::{Output, declarations, final_limits};
use fang_quantified_fof_core::Nnf;
use fang_tptp_full_frontend_candidate::{Encoded, EncodedBody};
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
                Nnf::Forall(id, body) | Nnf::Exists(id, body) => {
                    let kind = if matches!(value, Nnf::Forall(..)) {
                        "Forall"
                    } else {
                        "Exists"
                    };
                    write!(out, "(.{kind} {id}#u32 ")?;
                    pending.push(Part::Text(")"));
                    pending.push(Part::Formula(body));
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

fn vector_end(out: &mut Output, empty: bool) -> std::fmt::Result {
    out.write_str(if empty {
        "] (by simp))"
    } else {
        "] (by simp; scalar_tac))"
    })
}

pub(crate) fn observe(
    encoded: Encoded,
    signs: &BTreeMap<usize, bool>,
) -> Result<fang_skolem_core::Skolemized, String> {
    let signature = encoded.signature();
    let mut source = Vec::new();
    for (index, declaration) in encoded.declarations.into_iter().enumerate() {
        if let Some(&positive) = signs.get(&index)
            && let EncodedBody::Fof(formula) = declaration.body
        {
            source.push(fang_skolem_core::Declaration { formula, positive });
        }
    }
    fang_skolem_core::skolemize_problem(&source, &signature, &final_limits::replay_limits().skolem)
        .map_err(|error| format!("skolem observation: {error:?}"))
}

pub(crate) fn generate(encoded: Encoded, signs: &BTreeMap<usize, bool>) -> Result<String, String> {
    let transformed = observe(encoded, signs)?;
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedDeclarations\nimport TransformPrimitives\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen FangKernelGenerator\nopen FangQuantifiedKernel (vector)\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n")?;
        for (index, value) in transformed.formulas.iter().enumerate() {
            writeln!(
                out,
                "def nnf{index} : fang_skolem_core.fang_quantified_fof_core.Nnf :="
            )?;
            out.write_str("  ")?;
            nnf(&mut out, value)?;
            out.write_str("\n\n")?;
        }
        out.write_str(
            "def skolemized : fang_skolem_core.Skolemized := {\n  formulas := (vector [",
        )?;
        for index in 0..transformed.formulas.len() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "nnf{index}")?;
        }
        vector_end(&mut out, transformed.formulas.is_empty())?;
        out.write_str("\n  signature := ⟨(vector [")?;
        for (index, arity) in transformed.signature.functions.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "{arity}#usize")?;
        }
        vector_end(&mut out, transformed.signature.functions.is_empty())?;
        out.write_str(", (vector [")?;
        for (index, arity) in transformed.signature.predicates.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "{arity}#usize")?;
        }
        vector_end(&mut out, transformed.signature.predicates.is_empty())?;
        out.write_str("⟩\n  introduced := (vector [")?;
        for (index, item) in transformed.introduced.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(
                out,
                "⟨{}#usize, {}#u32, {}#u32, (vector [",
                item.declaration, item.binder, item.function
            )?;
            for (index, id) in item.universals.iter().enumerate() {
                if index > 0 {
                    out.write_str(", ")?;
                }
                write!(out, "{id}#u32")?;
            }
            vector_end(&mut out, item.universals.is_empty())?;
            out.write_str("⟩")?;
        }
        vector_end(&mut out, transformed.introduced.is_empty())?;
        writeln!(
            out,
            "\n  statistics := ⟨{}#usize, {}#usize⟩ }}\n",
            transformed.statistics.operations, transformed.statistics.allocated_nodes
        )?;
        out.write_str("theorem skolem_eq : fang_skolem_core.skolemize_problem taskDeclarations signature Fang.NativeLimits.replayLimits.skolem = .ok (.Ok skolemized) := by\n  simp only [taskDeclarations, inputDeclarations, ")?;
        for index in 0..transformed.formulas.len() {
            write!(out, "formula{index}, ")?;
        }
        for index in 0..transformed.formulas.len() {
            write!(out, "nnf{index}, ")?;
        }
        out.write_str("signature, Fang.NativeLimits.replayLimits, skolemized, fang_skolem_core.skolemize_problem,\n    fang_skolem_core.Statistics.Insts.CoreDefaultDefault.default, FangOriginalKernelProbe.default_value]\n  generated_transform\n\n#print axioms skolem_eq\nend EprGeneratedFront\n")?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
