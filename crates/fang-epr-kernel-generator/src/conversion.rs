use crate::{Output, Piece, declarations, expression};
use fang::syntax::{Clause, Literal};
use fang_equality_inference_core::{Atom, Clause as EqualityClause};
use fang_tptp_signed_roles::Prepared;
use std::collections::BTreeSet;
use std::fmt::Write as _;

fn vector_end(out: &mut Output, empty: bool) -> std::fmt::Result {
    out.write_str(if empty {
        "] (by simp)"
    } else {
        "] (by simp; scalar_tac)"
    })
}

fn encode_proof(clause: &Clause, index: usize) -> Result<String, std::fmt::Error> {
    let mut widths = BTreeSet::from([clause.len()]);
    let mut identifiers = BTreeSet::new();
    let mut pending = Vec::new();
    for literal in clause {
        identifiers.insert(literal.predicate);
        widths.insert(literal.arguments.len());
        pending.extend(literal.arguments.iter());
    }
    while let Some(term) = pending.pop() {
        match term {
            fang::syntax::Term::Var(id) => {
                identifiers.insert(*id);
            }
            fang::syntax::Term::Fun(id, arguments) => {
                identifiers.insert(*id);
                widths.insert(arguments.len());
                pending.extend(arguments.iter());
            }
        }
    }
    widths.remove(&0);
    identifiers.remove(&0);
    let mut out = Output::default();
    for width in widths {
        writeln!(
            out,
            "  have width{width} : {width} ≤ Usize.max := by scalar_tac"
        )?;
    }
    for id in identifiers {
        writeln!(
            out,
            "  have identifier{id} : {id} ≤ U32.max := by scalar_tac"
        )?;
    }
    // The strict check rejects unused simp arguments, so each definition is named
    // only when the clause reaches it: literals reach encodeLiteral and encodeTerms,
    // and only argument terms reach encodeTerm.
    let has_terms = clause.iter().any(|literal| !literal.arguments.is_empty());
    let mut names = vec![
        "FangQuantifiedEqualityReplay.Transport.encodeClause",
        "FangQuantifiedEqualityReplay.Transport.encodeLiterals",
    ];
    if !clause.is_empty() {
        names.push("FangQuantifiedEqualityReplay.Transport.encodeLiteral");
        names.push("FangQuantifiedEqualityReplay.Transport.encodeTerms");
    }
    if has_terms {
        names.push("FangQuantifiedEqualityReplay.Transport.encodeTerm");
    }
    names.push("FangQuantifiedTransport.checkedVec");
    if !clause.is_empty() {
        names.push("FangQuantifiedTransport.checkedU32");
    }
    // An empty clause binds only the empty literal list: no `pure` is reached and
    // simp_all closes the vector goal without a final rfl.
    let (monad, finish) = if clause.is_empty() {
        ("Bind.bind, Except.bind", "")
    } else {
        (
            "Bind.bind, Except.bind, Pure.pure, Except.pure",
            "  all_goals rfl\n",
        )
    };
    write!(
        out,
        "  simp only [numbered{index}, bridgeSource{index}, vector,\n    {},\n    {monad}]\n  all_goals simp_all\n{finish}",
        names.join(",\n    ")
    )?;
    Ok(out.0)
}

pub(crate) fn numeric(out: &mut Output, clause: &Clause, bridge: bool) -> std::fmt::Result {
    out.write_str(if bridge { "vector [" } else { "[" })?;
    for (i, literal) in clause.iter().enumerate() {
        if i != 0 {
            out.write_str(", ")?;
        }
        write!(
            out,
            "⟨{}, {}{}, ",
            literal.positive,
            literal.predicate,
            if bridge { "#u32" } else { "" }
        )?;
        if bridge {
            declarations::terms(out, &literal.arguments)?;
        } else {
            expression(out, Piece::Terms(&literal.arguments))?;
        }
        out.write_str("⟩")?;
    }
    if bridge {
        vector_end(out, clause.is_empty())
    } else {
        out.write_str("]")
    }
}

pub(crate) fn equality(
    out: &mut Output,
    clause: &EqualityClause,
    bridge: bool,
) -> std::fmt::Result {
    out.write_str(if bridge { "vector [" } else { "[" })?;
    for (i, literal) in clause.iter().enumerate() {
        if i != 0 {
            out.write_str(", ")?;
        }
        write!(out, "⟨{}, ", literal.positive)?;
        match &literal.atom {
            Atom::Equal(left, right) => {
                out.write_str(if bridge { "(.Equal " } else { "(.equal " })?;
                if bridge {
                    declarations::term(out, left)?;
                } else {
                    expression(out, Piece::Term(left))?;
                }
                out.write_char(' ')?;
                if bridge {
                    declarations::term(out, right)?;
                } else {
                    expression(out, Piece::Term(right))?;
                }
                out.write_char(')')?;
            }
            Atom::Predicate(id, arguments) => {
                if bridge {
                    write!(out, "(.Predicate {id}#u32 ")?;
                    declarations::terms(out, arguments)?;
                    out.write_char(')')?;
                } else {
                    write!(out, "(.predicate ⟨{id}, ")?;
                    expression(out, Piece::Terms(arguments))?;
                    out.write_str("⟩)")?;
                }
            }
        }
        out.write_char('⟩')?;
    }
    if bridge {
        vector_end(out, clause.is_empty())
    } else {
        out.write_str("]")
    }
}

pub(crate) fn generate(prepared: &Prepared, original_equality: u32) -> Result<String, String> {
    let equality_id = u32::try_from(prepared.predicate_arities.len())
        .map_err(|_| "resource: predicate identifier")?;
    let first = original_equality
        .checked_add(1)
        .ok_or("resource: predicate identifier")?;
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        out.write_str("import GeneratedAssembly\nimport EqualityBridgeKernel\n\nnamespace EprGeneratedFront\nopen Aeneas Aeneas.Std\nopen Fang.TptpCandidate FullFof Roles\nopen FangQuantifiedKernel (vector)\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\nset_option cbv.maxSteps 2000000\n\ndef finalPredicates : alloc.vec.Vec Usize := vector [")?;
        for (i, arity) in prepared.predicate_arities.iter().enumerate() {
            if i != 0 {
                out.write_str(", ")?;
            }
            write!(out, "{arity}#usize")?;
        }
        vector_end(&mut out, prepared.predicate_arities.is_empty())?;
        writeln!(
            out,
            "\n\ndef finalReservation : fang_fof_equality_bridge.Reservation := ⟨finalPredicates, {equality_id}#u32⟩\n"
        )?;
        out.write_str("theorem final_reservation_eq : fang_fof_equality_bridge.Reservation.new finalPredicates Fang.NativeLimits.maximumPredicates = .ok (.Ok finalReservation) := by\n  apply FangEqualityKernelGenerator.reservation_eq\n  · simp [finalPredicates, vector, alloc.vec.Vec.val, Fang.NativeLimits.maximumPredicates]\n  · rfl\n\n#print axioms final_reservation_eq\n\n")?;
        for (i, clause) in prepared.clauses.iter().enumerate() {
            let numeric_clause: Clause = clause
                .iter()
                .map(|literal| {
                    let (predicate, arguments) = match &literal.atom {
                        Atom::Predicate(id, args) => (*id, args.clone()),
                        Atom::Equal(left, right) => {
                            (equality_id, vec![left.clone(), right.clone()])
                        }
                    };
                    Literal {
                        positive: literal.positive,
                        predicate,
                        arguments,
                    }
                })
                .collect();
            write!(out, "def numbered{i} : Fang.Clause := ")?;
            numeric(&mut out, &numeric_clause, false)?;
            write!(
                out,
                "\ndef bridgeSource{i} : alloc.vec.Vec FangEqualityBridge.OutputLiteral := "
            )?;
            numeric(&mut out, &numeric_clause, true)?;
            write!(
                out,
                "\ndef bridgeTarget{i} : alloc.vec.Vec FangEqualityBridge.InputLiteral := "
            )?;
            equality(&mut out, clause, true)?;
            write!(out, "\ndef equality{i} : Fang.Equality.Clause := ")?;
            equality(&mut out, clause, false)?;
            let encoding = encode_proof(&numeric_clause, i)?;
            let relation = if clause.is_empty() {
                format!("  simp [bridgeTarget{i}, bridgeSource{i}, vector, alloc.vec.Vec.val]")
            } else {
                let extra = if clause
                    .iter()
                    .any(|literal| matches!(literal.atom, Atom::Predicate(..)))
                {
                    ", finalPredicates, FangEqualityBridge.LiteralValid, FangEqualityBridge.OrdinaryAnswer"
                } else {
                    ""
                };
                format!(
                    "  simp [bridgeTarget{i}, bridgeSource{i}, finalReservation, vector, alloc.vec.Vec.val, FangEqualityBridge.EncodesLiteral{extra}]"
                )
            };
            writeln!(
                out,
                "\n\ntheorem encode_clause{i}_eq : FangQuantifiedEqualityReplay.Transport.encodeClause numbered{i} = .ok bridgeSource{i} := by\n{encoding}\n\ntheorem clause_relation{i} : List.Forall₂ (FangEqualityBridge.EncodesLiteral finalReservation) bridgeTarget{i}.val bridgeSource{i}.val := by\n{relation}\n\ntheorem decode_clause{i}_eq : fang_fof_equality_bridge.Reservation.decode_clause finalReservation bridgeSource{i} Fang.NativeLimits.maximumLiterals = .ok (.Ok bridgeTarget{i}) := by\n  apply FangEqualityKernelGenerator.decode_clause_eq\n  · rfl\n  · simp [bridgeSource{i}, vector, alloc.vec.Vec.val, Fang.NativeLimits.maximumLiterals]\n  · exact clause_relation{i}\n\ntheorem conversion{i}_eq : FangQuantifiedEqualityReplay.Conversion.clause finalReservation Fang.NativeLimits.maximumLiterals numbered{i} = .ok equality{i} :=\n  FangEqualityKernelGenerator.conversion_clause_eq finalReservation Fang.NativeLimits.maximumLiterals numbered{i} bridgeSource{i} bridgeTarget{i} encode_clause{i}_eq decode_clause{i}_eq\n\n#print axioms encode_clause{i}_eq\n#print axioms clause_relation{i}\n#print axioms decode_clause{i}_eq\n#print axioms conversion{i}_eq\n"
            )?;
        }
        let numbered = (0..prepared.clauses.len())
            .map(|i| format!("numbered{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        let equalities = (0..prepared.clauses.len())
            .map(|i| format!("equality{i}"))
            .collect::<Vec<_>>()
            .join(", ");
        writeln!(
            out,
            "def equalityProblem : Fang.Equality.Problem := [{equalities}]\n\ntheorem numbered_eq : Integration.Named.renumberProblem reservation.equality.val (blocksTail0.2.1.val - ({first}#u32).val) ordinary = [{numbered}] := by cbv\n"
        )?;
        writeln!(
            out,
            "theorem finish_eq : Integration.Named.finishWith (Signed.taskDeclarations task) reservation {first}#u32 blocksTail0 ordinary Fang.NativeLimits.maximumPredicates Fang.NativeLimits.maximumLiterals = .ok equalityProblem := by\n  have checks : (Integration.Named.problemBelow ({first}#u32).val (Fang.QuantifiedCertificate.retained (Signed.taskDeclarations task)) && Integration.Named.problemBelow blocksTail0.2.1.val ordinary && (blocksTail0.2.2.length == blocksTail0.2.1.val - ({first}#u32).val)) = true := by cbv\n  have values : reservation.original_predicates.val ++ blocksTail0.2.2 = finalPredicates.val := by cbv\n  have table : Integration.Named.tableOf (reservation.original_predicates.val ++ blocksTail0.2.2) = .ok finalPredicates := by\n    rw [values, Integration.Named.tableOf, dite_eq_left finalPredicates.property, alloc.vec.Vec.val_from]\n  simp only [Integration.Named.finishWith, checks, ite_true]\n  rw [table]\n  simp only [Bind.bind, Except.bind]\n  rw [final_reservation_eq]\n  simp only [Integration.Named.observeReservation, Result.match.ok]\n  rw [numbered_eq]\n  simp only [equalityProblem, FangQuantifiedEqualityReplay.Conversion.problem,"
        )?;
        for i in 0..prepared.clauses.len() {
            writeln!(out, "    conversion{i}_eq,")?;
        }
        out.write_str("    Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]\n\n#print axioms numbered_eq\n#print axioms finish_eq\nend EprGeneratedFront\n")?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}
