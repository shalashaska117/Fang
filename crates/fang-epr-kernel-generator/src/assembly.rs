use crate::{Output, Piece, expression, final_limits, skolem};
use fang::syntax::{Clause, deduplicate};
use fang_tptp_full_frontend_candidate::{Encoded, EncodedBody};
use std::collections::BTreeMap;
use std::fmt::Write as _;

enum SourceBlock {
    Clause(Clause),
    Formula,
}

pub(crate) fn generate(encoded: Encoded, signs: &BTreeMap<usize, bool>) -> Result<String, String> {
    let mut next = encoded
        .reservation
        .equality_id()
        .checked_add(1)
        .ok_or("resource: predicate identifier")?;
    let layout = encoded
        .declarations
        .iter()
        .enumerate()
        .filter(|(index, _)| signs.contains_key(index))
        .filter_map(|(_, declaration)| match &declaration.body {
            EncodedBody::Cnf(Some(clause)) => Some(SourceBlock::Clause(deduplicate(clause))),
            EncodedBody::Cnf(None) => None,
            EncodedBody::Fof(_) => Some(SourceBlock::Formula),
        })
        .collect::<Vec<_>>();
    let transformed = skolem::observe(encoded, signs)?;
    let limits = final_limits::replay_limits();
    let mut formulas = transformed.formulas.into_iter();
    let mut ordinary = Vec::new();
    for block in layout {
        match block {
            SourceBlock::Clause(clause) => ordinary.push(clause),
            SourceBlock::Formula => {
                let formula = formulas
                    .next()
                    .ok_or("assembly observation: missing block")?;
                let removed = fang_binder_removal_core::remove_universals(formula, &limits.removal)
                    .map_err(|error| format!("removal observation: {error:?}"))?;
                let named = fang_fof_core::naming::name_then_clausify(
                    &removed.formula,
                    final_limits::NAMING_THRESHOLD,
                    next,
                    &limits.clausification,
                    Default::default(),
                )
                .map_err(|error| format!("naming observation: {error:?}"))?;
                next = named.next;
                ordinary.extend(named.clauses.iter().map(deduplicate));
            }
        }
    }
    if formulas.next().is_some() {
        return Err("assembly observation: unused block".into());
    }
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedBlocks\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\nset_option cbv.maxSteps 2000000\n\ndef ordinary : Fang.Problem := [")?;
        for (index, clause) in ordinary.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            out.write_char('[')?;
            for (index, literal) in clause.iter().enumerate() {
                if index > 0 {
                    out.write_str(", ")?;
                }
                write!(out, "⟨{}, {}, ", literal.positive, literal.predicate)?;
                expression(&mut out, Piece::Terms(&literal.arguments))?;
                out.write_str("⟩")?;
            }
            out.write_char(']')?;
        }
        out.write_str("]\n\ntheorem assembly_eq : FangOriginalReplay.assemble\n    (Fang.TptpCandidate.Roles.Signed.taskDeclarations task) blocksTail0.1 = .ok ordinary := by\n  cbv\n\n#print axioms assembly_eq\nend EprGeneratedFront\n")?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
