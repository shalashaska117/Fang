use crate::Output;
use fang::syntax::Term;
use fang_quantified_fof_core::Formula;
use fang_tptp_full_frontend_candidate::{Encoded, EncodedBody};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

enum Part<'a> {
    Text(&'static str),
    Term(&'a Term),
    Terms(&'a [Term]),
    Formula(&'a Formula),
}

#[derive(Default)]
struct Bounds {
    widths: BTreeSet<usize>,
    identifiers: BTreeSet<u32>,
    terms: bool,
    vectors: bool,
    identifier_calls: bool,
}

fn emit(out: &mut Output, first: Part<'_>, bounds: &mut Bounds) -> std::fmt::Result {
    let mut pending = vec![first];
    while let Some(part) = pending.pop() {
        match part {
            Part::Text(text) => out.write_str(text)?,
            Part::Term(Term::Var(id)) => {
                bounds.terms = true;
                bounds.identifier_calls = true;
                bounds.identifiers.insert(*id);
                write!(out, "(.Var {id}#u32)")?;
            }
            Part::Term(Term::Fun(id, args)) => {
                bounds.terms = true;
                bounds.identifier_calls = true;
                bounds.identifiers.insert(*id);
                write!(out, "(.Fun {id}#u32 ")?;
                pending.push(Part::Text(")"));
                pending.push(Part::Terms(args));
            }
            Part::Terms(args) => {
                bounds.vectors = true;
                bounds.widths.insert(args.len());
                out.write_str("(vector [")?;
                pending.push(Part::Text(if args.is_empty() {
                    "] (by simp))"
                } else {
                    "] (by simp; scalar_tac))"
                }));
                for (index, arg) in args.iter().enumerate().rev() {
                    pending.push(Part::Term(arg));
                    if index > 0 {
                        pending.push(Part::Text(", "));
                    }
                }
            }
            Part::Formula(value) => match value {
                Formula::True => out.write_str(".True")?,
                Formula::False => out.write_str(".False")?,
                Formula::Atom(id, args) => {
                    bounds.identifier_calls = true;
                    bounds.identifiers.insert(*id);
                    write!(out, "(.Atom {id}#u32 ")?;
                    pending.push(Part::Text(")"));
                    pending.push(Part::Terms(args));
                }
                Formula::Not(body) => {
                    out.write_str("(.Not ")?;
                    pending.push(Part::Text(")"));
                    pending.push(Part::Formula(body));
                }
                Formula::Forall(id, body) | Formula::Exists(id, body) => {
                    bounds.identifier_calls = true;
                    bounds.identifiers.insert(*id);
                    let kind = if matches!(value, Formula::Forall(..)) {
                        "Forall"
                    } else {
                        "Exists"
                    };
                    write!(out, "(.{kind} {id}#u32 ")?;
                    pending.push(Part::Text(")"));
                    pending.push(Part::Formula(body));
                }
                Formula::And(left, right)
                | Formula::Or(left, right)
                | Formula::Implies(left, right) => {
                    let kind = match value {
                        Formula::And(..) => "And",
                        Formula::Or(..) => "Or",
                        _ => "Implies",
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

#[cfg(test)]
pub(crate) fn formula(out: &mut Output, value: &Formula) -> std::fmt::Result {
    emit(out, Part::Formula(value), &mut Bounds::default())
}

pub(crate) fn terms(out: &mut Output, values: &[Term]) -> std::fmt::Result {
    emit(out, Part::Terms(values), &mut Bounds::default())
}

pub(crate) fn term(out: &mut Output, value: &Term) -> std::fmt::Result {
    emit(out, Part::Term(value), &mut Bounds::default())
}

pub(crate) fn generate(encoded: &Encoded, signs: &BTreeMap<usize, bool>) -> Result<String, String> {
    let selected: Vec<_> = encoded
        .declarations
        .iter()
        .enumerate()
        .filter_map(
            |(index, declaration)| match (&declaration.body, signs.get(&index)) {
                (EncodedBody::Fof(value), Some(&positive)) => Some((value, positive)),
                _ => None,
            },
        )
        .collect();
    let mut out = Output::default();
    let mut bounds = Bounds::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedTransport\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen Fang.TptpCandidate\nopen FangQuantifiedKernel (vector)\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\n\n")?;
        for (index, (value, _)) in selected.iter().enumerate() {
            writeln!(
                out,
                "def formula{index} : fang_skolem_core.fang_quantified_fof_core.Formula :="
            )?;
            out.write_str("  ")?;
            emit(&mut out, Part::Formula(value), &mut bounds)?;
            out.write_str("\n\n")?;
        }
        out.write_str("def inputDeclarations : List fang_skolem_core.Declaration := [")?;
        for (index, (_, positive)) in selected.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "⟨formula{index}, {positive}⟩")?;
        }
        out.write_str("]\n\ndef taskDeclarations : Slice fang_skolem_core.Declaration :=\n  Slice.from inputDeclarations (by simp [inputDeclarations]")?;
        if !selected.is_empty() {
            out.write_str("; scalar_tac")?;
        }
        out.write_str(")\n\ntheorem declarations_eq : Roles.Numeric.encodeSigned (Roles.Numeric.signedFormulas task) = .ok inputDeclarations := by\n")?;
        if selected.is_empty() {
            out.write_str("  cbv\n\n")?;
        } else {
            bounds.widths.remove(&0);
            bounds.identifiers.remove(&0);
            for value in &bounds.widths {
                writeln!(
                    out,
                    "  have width{value} : {value} ≤ Usize.max := by scalar_tac"
                )?;
            }
            for value in &bounds.identifiers {
                writeln!(
                    out,
                    "  have identifier{value} : {value} ≤ U32.max := by scalar_tac"
                )?;
            }
            out.write_str("  simp [")?;
            for value in &bounds.widths {
                write!(out, "width{value}, ")?;
            }
            for value in &bounds.identifiers {
                write!(out, "identifier{value}, ")?;
            }
            for index in 0..selected.len() {
                write!(out, "formula{index}, ")?;
            }
            if bounds.vectors {
                out.write_str("vector, FangQuantifiedTransport.checkedVec, FangQuantifiedTransport.encodeTerms, ")?;
            }
            if bounds.terms {
                out.write_str("FangQuantifiedTransport.encodeTerm, ")?;
            }
            if bounds.identifier_calls {
                out.write_str("FangQuantifiedTransport.checkedU32, ")?;
            }
            out.write_str("task, inputDeclarations, Roles.Numeric.signedFormulas, Roles.Numeric.encodeSigned,\n    FangOriginalInput.liftWidth, FangQuantifiedTransport.encodeDeclaration, FangQuantifiedTransport.encodeFormula,\n    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]\n")?;
            if !bounds.widths.is_empty() || bounds.identifier_calls {
                out.write_str("  all_goals (repeat' constructor)\n")?;
            }
            out.write_char('\n')?;
        }
        out.write_str("theorem checked_declarations_eq : FangOriginalInput.checkedSlice inputDeclarations = .ok taskDeclarations := by\n")?;
        if !selected.is_empty() {
            writeln!(
                out,
                "  have room : {} ≤ Usize.max := by scalar_tac\n  simp [room, ",
                selected.len()
            )?;
        } else {
            out.write_str("  simp [")?;
        }
        out.write_str("FangOriginalInput.checkedSlice, inputDeclarations, taskDeclarations]\n\ntheorem original_declarations_eq : Roles.Numeric.encodeSigned (Roles.Numeric.signedFormulas front.task) = .ok inputDeclarations := by\n  rw [task_eq]\n  exact declarations_eq\n\n#print axioms declarations_eq\n#print axioms checked_declarations_eq\n#print axioms original_declarations_eq\nend EprGeneratedFront\n")?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
