// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The EPR step: the first step of a compiled run when the installation has the EPR producer and checker,
//! with status output, or with TSTP output when the EPR exporter is installed too; and of a --check none run
//! with status output when it has the EPR producer.
//!
//! The producer first classifies every task of the sealed input (`--classify`): an input is EPR when, after the
//! shared preparation, no function symbol of positive arity remains and it has at most 64 constants, or, when a
//! function of positive arity remains, when no clause has a variable (the 64-constant bound does not apply then).
//! Within the grounder's static instance and variable bounds the producer grounds a function-free input fully;
//! beyond them it adds only the instances its candidate models falsify. A variable-free input with functions of
//! positive arity goes through a lazy Ackermann reduction: each ground term becomes an element, and congruence
//! enters as lemmas that the refutation derives over the original clauses, so the same checkers apply. A task that
//! is not EPR, a producer refusal, or a stop at the step's share of the wall budget hands the rest of the budget
//! to the step order in `stages.rs` unchanged. On EPR input the producer's candidate goes to its checker at once:
//! a refutation to the compiled Lean EPR checker, which reads the signed checker's command line and prints its
//! acceptance lines, and a finite model to the installed model checker. Only an acceptance gives a status; a
//! rejected candidate is an Error and ends the run, as on the other paths.
//!
//! With TSTP output, every accepted refutation task is exported after the whole result is accepted. The EPR
//! exporter reads the same certificate and sealed files, checks the proof again from the original bytes and
//! prints the document. Declarations get document labels, so names repeated across files stay distinct, and
//! each source row cites its original file and name. An accepted model goes to the installed model exporter.
//! As on the other paths, an export failure removes the document and leaves the status unchanged. The step has
//! no kernel mode. With --check none (status output only) it runs the classification and the producer, and the
//! producer's candidates stand unchecked by the same task rules, with no checker or exporter.

use std::ffi::OsString;
use std::path::Path;
use std::time::{Duration, Instant};

use fang_json::{Object, Value};
use fang_supervisor::{Fault, Snapshot, Status};

use super::models;
use super::protocol;
use super::run::{
    NONE_REASON, Run, code_value, failure, first_line, model_status, record_object, route_answered,
    route_ran,
};
use super::signed::{self, BundleFile, Checked, Item};
use super::stages::EPR_STEP;

/// The producer's notice on a candidate.
pub const CANDIDATE: &[u8] = b"candidate-certificate: unchecked original bundle\n";
/// The headers of the refutation certificates the EPR checker reads: with and without equality theory lemmas.
pub const PROOF_HEADERS: [&[u8]; 2] = [b"(fang-epr-proof 1", b"(fang-proof 8"];
/// The header of a finite model, which the model checker reads.
pub const MODEL_HEADER: &[u8] = b"fang-model 1\n";
/// The most a classification prints.
const CLASSIFY_BYTES: u64 = 4096;

/// The producer's classification of one task.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Class {
    Epr,
    /// Not EPR, or refused, with the producer's reason.
    Other(String),
}

/// What one producer run gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Produced {
    Proof,
    Model,
    /// A refusal, with the producer's line; never a result.
    Refused(String),
}

fn one_line(bytes: &[u8], prefix: &[u8]) -> Option<String> {
    let body = bytes.strip_prefix(prefix)?.strip_suffix(b"\n")?;
    (!body.is_empty() && body.iter().all(|byte| (b' '..=b'~').contains(byte)))
        .then(|| String::from_utf8_lossy(body).into_owned())
}

/// The classification `--classify` printed, or the contract it broke.
pub fn classification(code: Option<i32>, stdout: &[u8], stderr: &[u8]) -> Result<Class, String> {
    if code == Some(0) && stderr.is_empty() {
        if stdout == b"epr\n" {
            return Ok(Class::Epr);
        }
        if let Some(reason) = one_line(stdout, b"not-epr: ") {
            return Ok(Class::Other(format!("not EPR: {reason}")));
        }
    }
    if code == Some(2)
        && stdout.is_empty()
        && let Some(reason) = one_line(stderr, b"refused: ")
    {
        return Ok(Class::Other(format!("refused: {reason}")));
    }
    Err("Unrecognized EPR classification contract".to_string())
}

/// The outcome of one producer run, or the contract it broke.
pub fn producer_outcome(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
) -> Result<Produced, String> {
    if code == Some(0) && stderr == CANDIDATE {
        if PROOF_HEADERS
            .iter()
            .any(|header| stdout.starts_with(header))
        {
            return Ok(Produced::Proof);
        }
        if stdout.starts_with(MODEL_HEADER) {
            return Ok(Produced::Model);
        }
    }
    if !stdout.is_empty() {
        return Err("An EPR producer that gave no candidate wrote output".to_string());
    }
    if code == Some(2)
        && let Some(reason) = one_line(stderr, b"refused: ")
    {
        return Ok(Produced::Refused(reason));
    }
    Err("Unrecognized EPR producer contract".to_string())
}

/// Whether a run takes the EPR step: compiled checking with status output, or with TSTP output when the EPR
/// exporter is installed; or --check none (status output only) when the EPR producer is installed.
pub fn applies(run: &Run) -> bool {
    let output = match run.args.output.as_str() {
        "status" => true,
        "tstp" => run.capability.section_record("epr", "exporter").is_some(),
        _ => false,
    };
    let producer = run.capability.section_record("epr", "producer").is_some();
    match run.args.check.as_str() {
        "compiled" => {
            output && producer && run.capability.section_record("epr", "checker").is_some()
        }
        "none" => run.args.output == "status" && producer,
        _ => false,
    }
}

/// The EPR exporter's command for one accepted task: the checker's arguments.
fn export_command(
    exporter: &Path,
    selection: &[OsString],
    certificate: &Snapshot,
    triples: &[OsString],
) -> Vec<OsString> {
    let mut command = vec![exporter.as_os_str().to_os_string()];
    command.extend(selection.iter().cloned());
    command.push(certificate.argument().as_os_str().to_os_string());
    command.extend(triples.iter().cloned());
    command
}

/// Export every accepted refutation task. The inputs task gives one document; conjectures give one document
/// each, in listing order, and the first task without a document leaves none for the run.
fn export_documents(
    run: &mut Run,
    tasks: &[Task],
    certificates: &[Snapshot],
    triples: &[OsString],
) -> Result<(), Fault> {
    let exporter = run.binary("epr", "exporter");
    let name = run.input_name();
    let mut records = Vec::new();
    for ((label, selection, index), certificate) in tasks.iter().zip(certificates) {
        let command = export_command(&exporter, selection, certificate, triples);
        run.export_document(
            &command,
            &format!("epr-export-{label}"),
            &format!("solution-epr-{label}.p"),
        )?;
        let Some(index) = index else {
            return Ok(());
        };
        let mut row = run
            .manifest
            .get("export")
            .and_then(Value::as_object)
            .cloned()
            .unwrap_or_default();
        row.set("goal", Value::from(*index as u64));
        let state = row.get("state").and_then(Value::as_str).map(str::to_string);
        records.push(Value::Object(row));
        if state.as_deref() != Some("document") {
            let mut record = Object::new();
            record.set("file_name", name.as_str());
            record.set("state", state.map(Value::from).unwrap_or(Value::Null));
            record.set("goals", Value::Array(records));
            run.manifest.set("export", Value::Object(record));
            return Ok(());
        }
    }
    let mut record = Object::new();
    record.set("file_name", name.as_str());
    record.set("state", "documents");
    record.set("documents", Value::Array(records));
    run.manifest.set("export", Value::Object(record));
    Ok(())
}

/// The end of the step: a status with its reason, or the reason the existing order runs.
enum Step {
    Result(String, String),
    Fallback(String),
}

/// One task: its label, its selection arguments and, for a goal, its index.
type Task = (String, Vec<OsString>, Option<usize>);

fn tasks(listed: Option<&[Item]>) -> Vec<Task> {
    match listed {
        Some(items) if !items.is_empty() => (0..items.len())
            .map(|index| {
                (
                    format!("goal-{index}"),
                    vec!["--goal".into(), index.to_string().into()],
                    Some(index),
                )
            })
            .collect(),
        _ => vec![("inputs".to_string(), vec!["--inputs".into()], None)],
    }
}

fn save(run: &mut Run, record: &Object) {
    run.manifest.set("epr", Value::Object(record.clone()));
}

fn push(run: &mut Run, record: &mut Object, key: &str, row: Object) {
    if let Some(Value::Array(rows)) = record.get_mut(key) {
        rows.push(Value::Object(row));
    }
    save(run, record);
}

/// The producer's own time limit, in whole seconds, when `left` seconds of the step's share remain: what is
/// left after the checker's reserve, and at least one second. Less than a second is left after the reserve
/// below about 31 s of wall budget, and at any budget for a later task of a multi-goal input that starts in the
/// last 3 s of the share; the producer then still runs, and the step's deadline stops whichever stage is
/// running when the share ends, as at every budget.
fn producer_seconds(left: f64) -> f64 {
    (left - EPR_STEP.check_reserve_seconds).floor().max(1.0)
}

/// Seconds left before the current deadline; negative once it has passed.
fn left(run: &Run) -> f64 {
    let deadline = run.supervisor.deadline();
    let now = Instant::now();
    if deadline >= now {
        (deadline - now).as_secs_f64()
    } else {
        -(now - deadline).as_secs_f64()
    }
}

/// The run-record fields the step sets after an acceptance: the export record and note, and the model
/// checker's acceptance. A fallback after an acceptance, for example when a confirmation after the export
/// stops at a resource limit, puts back what they held before the step, so the existing order never inherits
/// the step's documents or its model acceptance.
const STEP_FIELDS: [&str; 3] = ["export", "export_note", "model_check"];

fn restore(manifest: &mut Object, before: Vec<(&'static str, Option<Value>)>) {
    for (key, value) in before {
        match value {
            Some(value) => manifest.set(key, value),
            None => {
                manifest.remove(key);
            }
        }
    }
}

/// Run the EPR step on the sealed `files`. `listed` holds the signed checker's listing on the signed path and
/// is None on the axiom-only paths, whose only task is the inputs. `classified` holds the classification a first
/// producer call made (`run::first_call`), which then replaces the classification stages. Returns a status, or None
/// when the existing order is to run with what is left of the budget.
pub fn first_step(
    run: &mut Run,
    files: &[BundleFile],
    listed: Option<&[Item]>,
    classified: Option<&[(String, Class)]>,
) -> Result<Option<(String, String)>, Fault> {
    if !applies(run) {
        return Ok(None);
    }
    route_ran(run, "epr");
    let before: Vec<(&'static str, Option<Value>)> = STEP_FIELDS
        .iter()
        .map(|key| (*key, run.manifest.get(key).cloned()))
        .collect();
    let started = Instant::now();
    let saved = run.supervisor.deadline();
    let cap =
        run.supervisor.started + Duration::from_secs_f64(EPR_STEP.share * run.args.wall_seconds);
    let mut record = Object::new();
    record.set("share", Value::from(EPR_STEP.share));
    record.set("classified", Value::Array(Vec::new()));
    record.set("tasks", Value::Array(Vec::new()));
    record.set("outcome", "running");
    save(run, &record);
    run.supervisor.set_deadline(saved.min(cap));
    let result = steps(run, files, listed, classified, &mut record, saved);
    run.supervisor.set_deadline(saved);
    let (outcome, reason, value) = match result {
        Ok(Step::Result(status, reason)) => ("result", reason.clone(), Ok(Some((status, reason)))),
        Ok(Step::Fallback(reason)) => ("existing-order", reason, Ok(None)),
        Err(Fault::Failure(error))
            if matches!(error.status, Status::Timeout | Status::ResourceOut)
                && Instant::now() < saved =>
        {
            let reason = if error.status == Status::Timeout {
                "The EPR step reached its share of the wall budget".to_string()
            } else {
                error.reason.clone()
            };
            ("existing-order", reason, Ok(None))
        }
        Err(fault) => (fault.status().name(), fault.reason(), Err(fault)),
    };
    if outcome == "existing-order" {
        restore(&mut run.manifest, before);
    }
    if outcome == "result" {
        route_answered(run, "epr");
    }
    record.set("outcome", outcome);
    record.set("reason", reason);
    record.set(
        "seconds",
        Value::from((started.elapsed().as_secs_f64() * 1000.0).round() / 1000.0),
    );
    save(run, &record);
    value
}

fn steps(
    run: &mut Run,
    files: &[BundleFile],
    listed: Option<&[Item]>,
    classified: Option<&[(String, Class)]>,
    record: &mut Object,
    saved: Instant,
) -> Result<Step, Fault> {
    let tasks = tasks(listed);
    if let Some(classified) = classified {
        // The first producer call classified the tasks in order, up to the first that is not EPR.
        for (label, class) in classified {
            let mut row = Object::new();
            row.set("task", label.as_str());
            row.set(
                "class",
                match class {
                    Class::Epr => "epr".to_string(),
                    Class::Other(reason) => reason.clone(),
                },
            );
            row.set("by", "first producer call");
            push(run, record, "classified", row);
            if let Class::Other(reason) = class {
                return Ok(Step::Fallback(format!("Task {label}: {reason}")));
            }
        }
        if classified.len() != tasks.len() {
            return Err(failure(
                Status::Error,
                "The first producer call did not classify every task",
                "epr-classify",
            ));
        }
    }
    let producer = run.binary("epr", "producer");
    let checker = run.binary("epr", "checker");
    let mut snapshots = Vec::new();
    let mut triples: Vec<OsString> = Vec::new();
    for (index, file) in files.iter().enumerate() {
        let snapshot = run.seal(&run.root.join(format!("epr-input-{index}.p")), &file.data)?;
        triples.push(OsString::from(&file.root));
        triples.push(OsString::from(&file.path));
        triples.push(snapshot.argument().as_os_str().to_os_string());
        snapshots.push(snapshot);
    }
    for (label, selection, _) in tasks.iter().filter(|_| classified.is_none()) {
        let name = format!("epr-classify-{label}");
        let mut command = vec![producer.clone().into_os_string(), "--classify".into()];
        command.extend(selection.iter().cloned());
        command.extend(triples.iter().cloned());
        let output = run.stage(
            &name,
            &command,
            &run.root.join(&name),
            None,
            Some(CLASSIFY_BYTES),
        )?;
        let class = classification(output.record.exit_code, &output.stdout, &output.stderr)
            .map_err(|message| failure(Status::Error, message, &name))?;
        let mut row = Object::new();
        row.set("task", label.as_str());
        row.set(
            "class",
            match &class {
                Class::Epr => "epr".to_string(),
                Class::Other(reason) => reason.clone(),
            },
        );
        push(run, record, "classified", row);
        if let Class::Other(reason) = class {
            return Ok(Step::Fallback(format!("Task {label}: {reason}")));
        }
    }
    let mut outcomes: Vec<Checked> = Vec::new();
    let mut certificates: Vec<Snapshot> = Vec::new();
    for (label, selection, index) in &tasks {
        let left = left(run);
        if left <= 0.0 {
            return Ok(Step::Fallback(
                "No time was left in the EPR step's share for the producer".to_string(),
            ));
        }
        let seconds = producer_seconds(left);
        let produce = format!("epr-produce-{label}");
        let mut command = vec![
            producer.clone().into_os_string(),
            "--time-limit".into(),
            (seconds as i64).to_string().into(),
        ];
        command.extend(selection.iter().cloned());
        command.extend(triples.iter().cloned());
        let limit = Some(run.args.max_certificate_bytes);
        let output = run.stage(&produce, &command, &run.root.join(&produce), None, limit)?;
        let produced = producer_outcome(output.record.exit_code, &output.stdout, &output.stderr)
            .map_err(|message| failure(Status::Error, message, &produce))?;
        let mut row = Object::new();
        row.set("task", label.as_str());
        row.set("seconds", Value::from(seconds as i64));
        row.set(
            "producer",
            match &produced {
                Produced::Proof => "proof",
                Produced::Model => "model",
                Produced::Refused(_) => "refused",
            },
        );
        if let Produced::Refused(reason) = produced {
            push(run, record, "tasks", row);
            return Ok(Step::Fallback(format!(
                "The EPR producer refused task {label}: {reason}"
            )));
        }
        let certificate = run.seal(&run.root.join(format!("epr-{label}.fang")), &output.stdout)?;
        row.set("certificate_sha256", certificate.sha256.as_str());
        let mut arguments = selection.clone();
        arguments.push(certificate.argument().as_os_str().to_os_string());
        arguments.extend(triples.iter().cloned());
        let goal = match (index, listed) {
            (Some(index), Some(items)) => Some(items[*index]),
            _ => None,
        };
        if run.args.check == "none" {
            // --check none: no checker runs; a model stands for its task at once, and refutations stand once
            // every task has one, by the same rules as on the checked path.
            row.set("checker", "not run (--check none)");
            push(run, record, "tasks", row);
            if produced == Produced::Model {
                let status = model_status(if goal.is_some() { "goal" } else { "inputs" });
                run.supervisor.set_deadline(saved);
                let mut sealed: Vec<&Snapshot> = snapshots.iter().collect();
                sealed.push(&certificate);
                run.unchecked(&sealed, "epr")?;
                return Ok(Step::Result(status.to_string(), NONE_REASON.to_string()));
            }
            outcomes.push(goal.map_or(Checked::Inputs, Checked::Goal));
            certificates.push(certificate);
            continue;
        }
        if produced == Produced::Model {
            if run.capability.section_record("model", "checker").is_none() {
                push(run, record, "tasks", row);
                return Ok(Step::Fallback(
                    "A model candidate needs the model checker, which is not installed".to_string(),
                ));
            }
            let check = format!("epr-model-check-{label}");
            let mut command = vec![run.binary("model", "checker").into_os_string()];
            command.extend(arguments.iter().cloned());
            let output = run.stage(&check, &command, &run.root.join(&check), None, None)?;
            row.set("checker_exit", code_value(output.record.exit_code));
            push(run, record, "tasks", row);
            let (kind, item) = match (index, listed) {
                (Some(index), Some(items)) => (
                    "goal",
                    Some((*index as u64, items[*index].0, items[*index].1)),
                ),
                _ => ("inputs", None),
            };
            let status = models::checker_outcome(
                output.record.exit_code,
                &output.stdout,
                &output.stderr,
                kind,
                item,
            )?;
            run.supervisor.set_deadline(saved);
            let mut sealed: Vec<&Snapshot> = snapshots.iter().collect();
            sealed.push(&certificate);
            run.confirm(&sealed, "epr-checked")?;
            let mut accepted = Object::new();
            accepted.set("accepted", true);
            accepted.set("task", label.as_str());
            accepted.set("status", status);
            accepted.set("trust", "Lean compiler, runtime and operating system");
            run.manifest.set("model_check", Value::Object(accepted));
            if run.args.output == "tstp" {
                match run.capability.section_record("model", "exporter") {
                    None => run.manifest.set("export_note", models::TSTP_NOTE),
                    Some(exporter) => {
                        let mut command = vec![exporter.path.into_os_string()];
                        command.extend(arguments);
                        // The status is the checker's; the exporter's exit only decides whether a document is
                        // printed.
                        run.export_document(
                            &command,
                            &format!("epr-export-model-{label}"),
                            "solution-model.p",
                        )?;
                        // As after the other exports: the sealed files and executed binaries are still the ones
                        // checked.
                        run.confirm(&sealed, "epr-exported")?;
                    }
                }
            }
            let reason = if status == "Satisfiable" {
                "The compiled Lean model checker accepted the EPR step's finite model of the input"
            } else {
                "The compiled Lean model checker accepted the EPR step's finite countermodel of a listed conjecture"
            };
            return Ok(Step::Result(status.to_string(), reason.to_string()));
        }
        let check = format!("epr-check-{label}");
        let mut command = vec![checker.clone().into_os_string()];
        command.extend(arguments);
        let output = run.stage(&check, &command, &run.root.join(&check), None, None)?;
        let stage = record_object(&output);
        row.set("checker_exit", code_value(output.record.exit_code));
        let contract = |error: protocol::ContractError| failure(Status::Error, error.0, &check);
        let task = index.map(|index| index as u64);
        match signed::accepted(&stage, &output.stdout, &output.stderr, task).map_err(contract)? {
            Some(Checked::Goal(item)) => {
                if listed.and_then(|items| index.map(|index| items[index])) != Some(item) {
                    push(run, record, "tasks", row);
                    return Err(failure(
                        Status::Error,
                        "The EPR checker accepted another item than the listed one",
                        &check,
                    ));
                }
                row.set(
                    "checker",
                    Value::Array(vec![Value::from(item.0), Value::from(item.1)]),
                );
                outcomes.push(Checked::Goal(item));
            }
            Some(checked) => {
                row.set("checker", true);
                outcomes.push(checked);
            }
            None => {
                push(run, record, "tasks", row);
                let code = protocol::normal(&stage).map_err(contract)?;
                let status = signed::rejection(code, &output.stdout, &output.stderr, false)
                    .map_err(contract)?;
                if status == "ResourceOut" {
                    return Ok(Step::Fallback(format!(
                        "The EPR checker stopped at a resource limit: {}",
                        first_line(&output.stderr)
                    )));
                }
                return Err(failure(
                    Status::Error,
                    format!(
                        "The EPR checker rejected a candidate certificate: {}",
                        first_line(&output.stderr)
                    ),
                    &check,
                ));
            }
        }
        push(run, record, "tasks", row);
        certificates.push(certificate);
    }
    let status = signed::final_status(listed.unwrap_or(&[]), &outcomes);
    if status != "Theorem" && status != "Unsatisfiable" {
        return Err(failure(
            Status::Error,
            format!("The EPR step's accepted tasks give no status: {status}"),
            "epr",
        ));
    }
    run.supervisor.set_deadline(saved);
    let mut sealed: Vec<&Snapshot> = snapshots.iter().collect();
    sealed.extend(certificates.iter());
    if run.args.check == "none" {
        run.unchecked(&sealed, "epr")?;
        return Ok(Step::Result(status, NONE_REASON.to_string()));
    }
    run.confirm(&sealed, "epr-checked")?;
    if run.args.output == "tstp" {
        export_documents(run, &tasks, &certificates, &triples)?;
        // As on the single-file and signed paths, confirm the sealed files and executed binaries after export.
        run.confirm(&sealed, "epr-exported")?;
    }
    let reason = if status == "Theorem" {
        "The compiled Lean EPR checker accepted the EPR step's certificate for every listed conjecture"
    } else {
        "The compiled Lean EPR checker accepted the EPR step's refutation of the inputs"
    };
    Ok(Step::Result(status, reason.to_string()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classification_contract() {
        assert_eq!(classification(Some(0), b"epr\n", b""), Ok(Class::Epr));
        assert_eq!(
            classification(Some(0), b"not-epr: instances\n", b""),
            Ok(Class::Other("not EPR: instances".to_string()))
        );
        assert_eq!(
            classification(Some(2), b"", b"refused: prepare bundle: Limit\n"),
            Ok(Class::Other("refused: prepare bundle: Limit".to_string()))
        );
        for (code, stdout, stderr) in [
            (Some(0), &b"epr"[..], &b""[..]),
            (Some(0), b"epr\n", b"noise\n"),
            (Some(0), b"not-epr: \n", b""),
            (Some(1), b"", b"refused: x\n"),
            (Some(2), b"epr\n", b"refused: x\n"),
            (None, b"epr\n", b""),
        ] {
            assert!(classification(code, stdout, stderr).is_err());
        }
    }

    #[test]
    fn producer_contract() {
        assert_eq!(
            producer_outcome(Some(0), b"(fang-epr-proof 1\n)\n", CANDIDATE),
            Ok(Produced::Proof)
        );
        assert_eq!(
            producer_outcome(Some(0), b"(fang-proof 8\n)\n", CANDIDATE),
            Ok(Produced::Proof)
        );
        assert_eq!(
            producer_outcome(Some(0), b"fang-model 1\n(model)\n", CANDIDATE),
            Ok(Produced::Model)
        );
        assert_eq!(
            producer_outcome(Some(2), b"", b"refused: resource: deadline\n"),
            Ok(Produced::Refused("resource: deadline".to_string()))
        );
        assert!(producer_outcome(Some(0), b"(fang-proof 7\n)\n", CANDIDATE).is_err());
        assert!(producer_outcome(Some(0), b"(fang-epr-proof 1\n)\n", b"").is_err());
        assert!(producer_outcome(Some(2), b"x", b"refused: x\n").is_err());
        assert!(producer_outcome(Some(3), b"", b"refused: x\n").is_err());
    }

    #[test]
    fn the_producer_gets_at_least_one_second() {
        // 60 s default: the share is 6 s; after a classification the producer gets 3 s, as before.
        assert_eq!(producer_seconds(5.95), 3.0);
        assert_eq!(producer_seconds(3.0), 1.0);
        // Below about 31 s the reserve leaves less than a second; the producer still gets one.
        assert_eq!(producer_seconds(2.95), 1.0);
        assert_eq!(producer_seconds(0.95), 1.0);
        assert_eq!(producer_seconds(0.01), 1.0);
    }

    #[test]
    fn a_fallback_puts_back_the_fields_the_step_set() {
        let mut manifest = Object::new();
        manifest.set("export_note", "earlier note");
        manifest.set("status", "running");
        let before: Vec<(&'static str, Option<Value>)> = STEP_FIELDS
            .iter()
            .map(|key| (*key, manifest.get(key).cloned()))
            .collect();
        let mut export = Object::new();
        export.set("state", "documents");
        manifest.set("export", Value::Object(export));
        manifest.set("export_note", "step note");
        manifest.set("model_check", Value::Object(Object::new()));
        restore(&mut manifest, before);
        assert!(manifest.get("export").is_none());
        assert!(manifest.get("model_check").is_none());
        assert_eq!(
            manifest.get("export_note").and_then(Value::as_str),
            Some("earlier note")
        );
        assert_eq!(
            manifest.get("status").and_then(Value::as_str),
            Some("running")
        );
    }

    #[test]
    fn tasks_follow_the_listing() {
        let goals = tasks(Some(&[(0, 1), (1, 0)]));
        assert_eq!(
            goals.iter().map(|task| task.0.as_str()).collect::<Vec<_>>(),
            ["goal-0", "goal-1"]
        );
        assert_eq!(goals[1].2, Some(1));
        for listed in [None, Some(&[][..])] {
            let inputs = tasks(listed);
            assert_eq!(inputs.len(), 1);
            assert_eq!(inputs[0].0, "inputs");
            assert_eq!(inputs[0].2, None);
        }
    }
}
