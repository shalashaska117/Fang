// Untrusted Lean module generation. Successful emission is not proof acceptance.
#![forbid(unsafe_code)]

mod acceptance;
mod assembly;
mod blocks;
mod conversion;
mod declarations;
#[path = "../../fang-saturation/src/experimental/final_limits.rs"]
mod final_limits;
#[cfg(test)]
mod forms_tests;
mod kernel;
mod model;
mod naming;
mod removal;
mod replay;
mod skolem;
mod transport;

use fang::syntax::Term;
use fang_quantified_fof_core::Formula;
use fang_tptp_coverage_candidate::Root;
use fang_tptp_full_frontend_candidate::EncodedBody;
use fang_tptp_signed_roles::Selection;
use std::fmt::Write as _;
use std::io::{Read, Write as _};

const FILE_BYTES: usize = 1 << 20;
const BUNDLE_BYTES: usize = 4 << 20;
const OUTPUT_BYTES: usize = 16 << 20;
const MAX_FILES: usize = 4096;

#[derive(Default)]
pub(crate) struct Output(pub(crate) String);

impl std::fmt::Write for Output {
    fn write_str(&mut self, value: &str) -> std::fmt::Result {
        if value.len() > OUTPUT_BYTES.saturating_sub(self.0.len()) {
            return Err(std::fmt::Error);
        }
        self.0.push_str(value);
        Ok(())
    }
}

fn quoted(out: &mut Output, text: &str) -> std::fmt::Result {
    out.write_char('"')?;
    for ch in text.chars() {
        match ch {
            '"' => out.write_str("\\\"")?,
            '\\' => out.write_str("\\\\")?,
            ch if ch.is_control() => write!(out, "\\u{:04x}", ch as u32)?,
            ch => out.write_char(ch)?,
        }
    }
    out.write_char('"')
}

enum Piece<'a> {
    Text(&'static str),
    Term(&'a Term),
    Terms(&'a [Term]),
    Formula(&'a Formula),
}

fn expression(out: &mut Output, first: Piece<'_>) -> std::fmt::Result {
    let mut pending = vec![first];
    while let Some(piece) = pending.pop() {
        match piece {
            Piece::Text(text) => out.write_str(text)?,
            Piece::Term(Term::Var(id)) => write!(out, "(.var {id})")?,
            Piece::Term(Term::Fun(id, args)) => {
                write!(out, "(.app {id} ")?;
                pending.push(Piece::Text(")"));
                pending.push(Piece::Terms(args));
            }
            Piece::Terms(args) => {
                out.write_char('[')?;
                pending.push(Piece::Text("]"));
                for (index, arg) in args.iter().enumerate().rev() {
                    pending.push(Piece::Term(arg));
                    if index > 0 {
                        pending.push(Piece::Text(", "));
                    }
                }
            }
            Piece::Formula(formula) => match formula {
                Formula::True => out.write_str(".truth")?,
                Formula::False => out.write_str(".falsity")?,
                Formula::Atom(id, args) => {
                    write!(out, "(.atom ⟨{id}, ")?;
                    pending.push(Piece::Text("⟩)"));
                    pending.push(Piece::Terms(args));
                }
                Formula::Not(body) => {
                    out.write_str("(.neg ")?;
                    pending.push(Piece::Text(")"));
                    pending.push(Piece::Formula(body));
                }
                Formula::Forall(id, body) | Formula::Exists(id, body) => {
                    let constructor = if matches!(formula, Formula::Forall(..)) {
                        "all"
                    } else {
                        "ex"
                    };
                    write!(out, "(.{constructor} {id} ")?;
                    pending.push(Piece::Text(")"));
                    pending.push(Piece::Formula(body));
                }
                Formula::And(left, right)
                | Formula::Or(left, right)
                | Formula::Implies(left, right) => {
                    let constructor = match formula {
                        Formula::And(..) => "conj",
                        Formula::Or(..) => "disj",
                        _ => "implies",
                    };
                    write!(out, "(.{constructor} ")?;
                    pending.push(Piece::Text(")"));
                    pending.push(Piece::Formula(right));
                    pending.push(Piece::Text(" "));
                    pending.push(Piece::Formula(left));
                }
            },
        }
    }
    Ok(())
}

fn generate(
    files: Vec<(Root, String, Vec<u8>)>,
    selection: Selection,
    stage: &str,
    certificate: Option<&str>,
) -> Result<String, String> {
    let limits = final_limits::replay_limits();
    let bundle = fang_tptp_signed_bundle::sealed(files.clone());
    let (flat, prepared) = fang_tptp_signed_bundle::prepare_bundle_task_named(
        &bundle,
        selection,
        &limits,
        final_limits::NAMING_THRESHOLD,
    )
    .map_err(|error| format!("prepare: {error:?}"))?;
    // Match signed-bundle's flat_limits for this untrusted expansion observation.
    // The generated equations retain NativeLimits on the original sealed files.
    let mut flat_limits = limits.input.clone();
    flat_limits.input.max_input_bytes = flat.text.len();
    flat_limits.input.max_clauses = flat_limits
        .input
        .max_clauses
        .saturating_mul(files.len())
        .saturating_add(flat.distinct_clauses);
    flat_limits.input.max_term_nodes = flat_limits.input.max_term_nodes.saturating_mul(files.len());
    flat_limits.max_formula_nodes = flat_limits.max_formula_nodes.saturating_mul(files.len());
    flat_limits.max_binders = flat_limits.max_binders.saturating_mul(files.len());
    let parsed = fang_tptp_full_frontend_candidate::parse(flat.text.as_bytes(), &flat_limits)
        .map_err(|error| format!("parse expansion: {error:?}"))?;
    let encoded = parsed
        .encode(limits.max_predicates, limits.max_bridge_literals)
        .map_err(|error| format!("encode expansion: {error:?}"))?;
    let signs: std::collections::BTreeMap<_, _> = prepared
        .origins
        .iter()
        .map(|origin| (origin.source_index, origin.positive))
        .collect();
    let selected_item = match selection {
        Selection::Inputs => None,
        Selection::Goal(index) => Some(
            *flat
                .goals
                .get(index)
                .ok_or("missing original goal coordinates")?,
        ),
    };
    if stage == "transport" {
        return transport::generate(&encoded);
    }
    if stage == "declarations" {
        return declarations::generate(&encoded, &signs);
    }
    if stage == "skolem" {
        return skolem::generate(encoded, &signs);
    }
    if stage == "removal" {
        return removal::generate(encoded, &signs);
    }
    if stage == "naming" {
        return naming::generate(encoded, &signs);
    }
    if stage == "blocks" {
        return blocks::generate(encoded, &signs);
    }
    if stage == "assembly" {
        return assembly::generate(encoded, &signs);
    }
    if stage == "conversion" {
        return conversion::generate(&prepared, encoded.reservation.equality_id());
    }
    if stage == "replay" {
        return replay::generate(selection);
    }
    if stage == "acceptance" {
        return acceptance::generate(selection, certificate.ok_or("missing certificate")?);
    }
    if stage == "model" {
        return model::generate(
            selection,
            selected_item,
            certificate.ok_or("missing certificate")?,
        );
    }
    if stage == "whole" {
        let item = selected_item.ok_or("whole-file statements need a goal task")?;
        return model::whole(item, &flat.goals);
    }
    if stage == "kernel" {
        // The same stage texts as the separate modules, merged into one module.
        let certificate = certificate.ok_or("missing certificate")?;
        let mut stages = if certificate.starts_with("fang-model") {
            vec!["front", "model"]
        } else {
            vec![
                "front",
                "transport",
                "declarations",
                "skolem",
                "removal",
                "naming",
                "blocks",
                "assembly",
                "conversion",
                "replay",
                "acceptance",
            ]
        };
        if stages.len() > 2 && selected_item.is_some() && flat.goals.len() == 1 {
            stages.push("whole");
        }
        let mut texts = Vec::new();
        for name in stages {
            texts.push(generate(files.clone(), selection, name, Some(certificate))?);
        }
        return Ok(kernel::merge(&texts));
    }
    let mut out = Output::default();
    let result = (|| -> std::fmt::Result {
        writeln!(
            out,
            "-- Certificate byte limit for the later replay stages: {}.",
            final_limits::CERTIFICATE_BYTES
        )?;
        out.write_str("import FangEprKernelFront\n\nnamespace EprGeneratedFront\nopen Fang.TptpCandidate\nopen FullFof Roles Roles.Numeric Roles.Bundle Roles.Bundle.V3 Roles.Bundle.V3.Depth\nset_option autoImplicit false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 2000000\nset_option cbv.maxSteps 2000000\n\ndef frame := Roles.Bundle.V3.Depth.frameBundleHashed Fang.NativeLimits.declarationLimit Fang.NativeLimits.formulaDepthLimit\n\ndef files : List (Coverage.Key × List UInt8) := [\n")?;
        for (index, (root, path, bytes)) in files.iter().enumerate() {
            if index > 0 {
                out.write_str(",\n")?;
            }
            let root = match root {
                Root::Base => "base",
                Root::Tptp => "tptp",
            };
            write!(out, "  ({{ root := .{root}, path := [")?;
            for (index, component) in path.split('/').enumerate() {
                if index > 0 {
                    out.write_str(", ")?;
                }
                quoted(&mut out, component)?;
            }
            out.write_str("] }, [")?;
            for (index, byte) in bytes.iter().enumerate() {
                if index > 0 {
                    out.write_str(", ")?;
                }
                write!(out, "{byte}")?;
            }
            out.write_str("])")?;
        }
        out.write_str("]\n\ndef task : List SignedNumeric := [")?;
        let mut count = 0;
        for (index, declaration) in encoded.declarations.iter().enumerate() {
            let Some(&positive) = signs.get(&index) else {
                continue;
            };
            if matches!(declaration.body, EncodedBody::Cnf(None)) {
                continue;
            }
            if count > 0 {
                out.write_str(", ")?;
            }
            count += 1;
            match &declaration.body {
                EncodedBody::Fof(formula) => {
                    write!(out, ".fof {positive} ")?;
                    expression(&mut out, Piece::Formula(formula))?;
                }
                EncodedBody::Cnf(Some(clause)) => {
                    out.write_str(".cnf [")?;
                    for (index, literal) in clause.iter().enumerate() {
                        if index > 0 {
                            out.write_str(", ")?;
                        }
                        write!(out, "⟨{}, {}, ", literal.positive, literal.predicate)?;
                        expression(&mut out, Piece::Terms(&literal.arguments))?;
                        out.write_str("⟩")?;
                    }
                    out.write_str("]")?;
                }
                EncodedBody::Cnf(None) => {}
            }
        }
        out.write_str("]\n\n")?;
        let (kind, fallback) = match selection {
            Selection::Inputs => {
                out.write_str("def frontSource := FangEprKernelFront.inputs frame files Fang.NativeLimits.byteLimit\n")?;
                ("Inputs", "emptyInputs")
            }
            Selection::Goal(index) => {
                writeln!(
                    out,
                    "def frontSource := FangEprKernelFront.goal frame files Fang.NativeLimits.byteLimit {index}"
                )?;
                ("Goal", "emptyGoal")
            }
        };
        writeln!(
            out,
            "def front : FangEprKernelFront.{kind} := frontSource.toOption.getD FangEprKernelFront.{fallback}\n"
        )?;
        out.write_str("def observed : FangEprKernelFront.Observation := ⟨task, [")?;
        for (index, symbol) in encoded.functions.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "{}", symbol.arity)?;
        }
        out.write_str("], [")?;
        for (index, symbol) in encoded.original_predicates.iter().enumerate() {
            if index > 0 {
                out.write_str(", ")?;
            }
            write!(out, "{}", symbol.arity)?;
        }
        out.write_str("], ")?;
        if let Some(item) = selected_item {
            write!(out, "some ({}, {})", item.0, item.1)?;
        } else {
            out.write_str("none")?;
        }
        out.write_str("⟩\n\n")?;
        let observer = match selection {
            Selection::Inputs => "observeInputs",
            Selection::Goal(_) => "observeGoal",
        };
        writeln!(
            out,
            "theorem observation_eq : frontSource.map FangEprKernelFront.{observer} = .ok observed := by\n  unfold frontSource frame\n  rw [Roles.Bundle.V3.Depth.frameBundleHashed_eq]\n  cbv\n"
        )?;
        writeln!(
            out,
            "theorem front_checked : frontSource = .ok front ∧ FangEprKernelFront.{observer} front = observed :=\n  FangEprKernelFront.observed_getD frontSource FangEprKernelFront.{fallback} FangEprKernelFront.{observer} observed observation_eq\n"
        )?;
        out.write_str("theorem front_eq : frontSource = .ok front := front_checked.1\n\ntheorem task_eq : front.task = task := congrArg FangEprKernelFront.Observation.task front_checked.2\n\ntheorem arities_eq : (front.input.functions.map Prod.snd, front.input.predicates.map Prod.snd) = (observed.functions, observed.predicates) :=\n  congrArg (fun value : FangEprKernelFront.Observation => (value.functions, value.predicates)) front_checked.2\n\n")?;
        if let Some(item) = selected_item {
            writeln!(
                out,
                "theorem item_eq : front.item = ({}, {}) :=\n  Option.some.inj (congrArg FangEprKernelFront.Observation.item front_checked.2)\n\n#print axioms item_eq",
                item.0, item.1
            )?;
        }
        out.write_str("#print axioms observation_eq\n#print axioms front_checked\n#print axioms front_eq\n#print axioms task_eq\n#print axioms arities_eq\nend EprGeneratedFront\n")?;
        Ok(())
    })();
    result.map_err(|_| "resource: generated module bytes".to_owned())?;
    Ok(out.0)
}

fn run() -> Result<String, String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (stage, args) = match args.as_slice() {
        [flag, stage, rest @ ..] if flag == "--stage" && matches!(stage.as_str(), "front" | "transport" | "declarations" | "skolem" | "removal" | "naming" | "blocks" | "assembly" | "conversion" | "replay" | "acceptance" | "model" | "whole" | "kernel") => (stage.as_str(), rest),
        _ => return Err("usage: epr-kernel-generator --stage (front|transport|declarations|skolem|removal|naming|blocks|assembly|conversion|replay|acceptance|model|whole|kernel) [--certificate FILE] (--inputs | --goal N) ROOT PATH FILE...".into()),
    };
    // The acceptance and model stages read a certificate; it is untrusted text for Lean to check.
    let (certificate, args) = match (stage, args) {
        ("acceptance" | "model" | "kernel", [flag, path, rest @ ..]) if flag == "--certificate" => {
            let mut bytes = Vec::new();
            std::fs::File::open(path)
                .and_then(|file| {
                    file.take(final_limits::CERTIFICATE_BYTES as u64 + 1)
                        .read_to_end(&mut bytes)
                })
                .map_err(|error| error.to_string())?;
            if bytes.len() > final_limits::CERTIFICATE_BYTES {
                return Err("resource: certificate bytes".into());
            }
            let text = String::from_utf8(bytes).map_err(|_| "invalid certificate text")?;
            (Some(text), rest)
        }
        ("acceptance" | "model" | "kernel", _) => {
            return Err(format!(
                "usage: epr-kernel-generator --stage {stage} --certificate FILE (--inputs | --goal N) ROOT PATH FILE..."
            ));
        }
        _ => (None, args),
    };
    let (selection, args) = match args {
        [flag, rest @ ..] if flag == "--inputs" => (Selection::Inputs, rest),
        [flag, index, rest @ ..] if flag == "--goal" => (
            Selection::Goal(index.parse().map_err(|_| "invalid goal index")?),
            rest,
        ),
        _ => return Err("usage: epr-kernel-front (--inputs | --goal N) ROOT PATH FILE...".into()),
    };
    if args.is_empty() || !args.len().is_multiple_of(3) || args.len() / 3 > MAX_FILES {
        return Err("invalid bundle arguments".into());
    }
    let mut files = Vec::new();
    let mut total = 0usize;
    for triple in args.chunks_exact(3) {
        let root = match triple[0].as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return Err("invalid root".into()),
        };
        if triple[1].len() > 4096 {
            return Err("resource: path bytes".into());
        }
        let mut bytes = Vec::new();
        std::fs::File::open(&triple[2])
            .and_then(|file| file.take(FILE_BYTES as u64 + 1).read_to_end(&mut bytes))
            .map_err(|error| error.to_string())?;
        total = total
            .checked_add(bytes.len())
            .filter(|&value| value <= BUNDLE_BYTES)
            .ok_or("resource: bundle bytes")?;
        if bytes.len() > FILE_BYTES {
            return Err("resource: file bytes".into());
        }
        files.push((root, triple[1].clone(), bytes));
    }
    generate(files, selection, stage, certificate.as_deref())
}

fn main() -> std::process::ExitCode {
    match run() {
        Ok(text) => match std::io::stdout().lock().write_all(text.as_bytes()) {
            Ok(()) => std::process::ExitCode::SUCCESS,
            Err(_) => std::process::ExitCode::from(74),
        },
        Err(error) => {
            eprintln!("refused: {error}");
            std::process::ExitCode::from(2)
        }
    }
}
