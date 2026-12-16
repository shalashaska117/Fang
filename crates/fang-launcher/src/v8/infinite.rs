// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The native infinite-model step. It runs in the step order after model slice A (`models::around`), for the
//! slice `INFINITE_STEP` gives or the one `--infinite-model-seconds` names.
//! All tasks and both producer and checker stages share that slice, which never extends the command. In
//! compiled mode only the compiled Lean checker's acceptance of the original-byte task gives a status; with
//! --check none the producer's candidate is reported unchecked and no checker runs. Kernel mode has no
//! infinite step.

use super::run::{NONE_REASON, Run, code_value, failure, model_status, route_answered};
use super::signed::{BundleFile, Item};
use super::stages::INFINITE_STEP;
use fang_json::{Object, Value};
use fang_supervisor::{Fault, Snapshot, Status};
use std::ffi::OsString;
use std::time::{Duration, Instant};

/// The export note of an accepted infinite model with TSTP output.
pub const TSTP_NOTE: &str = "TSTP output prints a refutation or a finite model; an infinite-model result prints no document";
pub const ASSUMPTION: &str = "The infinite-model producer and checker refuse the assumption role";
pub const CERTIFICATE_BYTES: u64 = 65_536;
const TRUST: &str = " (native checker; compiler/runtime trusted)\n";

#[derive(Debug, PartialEq, Eq)]
pub enum Produced {
    Candidate,
    Refused(String),
}

fn line(bytes: &[u8]) -> Option<&str> {
    let body = bytes.strip_suffix(b"\n")?;
    if body.is_empty() || !body.iter().all(|byte| (b' '..=b'~').contains(byte)) {
        return None;
    }
    std::str::from_utf8(body).ok()
}

pub fn producer_outcome(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
) -> Result<Produced, String> {
    let notice = line(stderr).ok_or("Malformed infinite-model producer output")?;
    if code == Some(0)
        && stdout.starts_with(b"fang-infinite-model 1\ndomain nat\n")
        && notice
            .strip_prefix("candidate-infinite-model: unchecked domain nat; candidates ")
            .and_then(|number| number.parse::<u64>().ok())
            .is_some_and(|number| number > 0)
    {
        return Ok(Produced::Candidate);
    }
    if !stdout.is_empty() {
        return Err("Infinite-model producer wrote output without a valid candidate notice".into());
    }
    if code == Some(2) {
        if let Some(count) = notice
            .strip_prefix("no-model: exhausted ")
            .and_then(|tail| tail.strip_suffix(" templates; result unknown"))
            && count.parse::<u64>().is_ok()
        {
            return Ok(Produced::Refused(notice.into()));
        }
        if let Some(reason) = notice
            .strip_prefix("no-model: ")
            .and_then(|tail| tail.strip_suffix("; result unknown"))
            && matches!(
                reason,
                "Deadline" | "Work" | "Unsupported" | "Arithmetic" | "Symbols"
            )
        {
            return Ok(Produced::Refused(notice.into()));
        }
    }
    if code == Some(3)
        && (notice == "refused: input byte bound"
            || notice.starts_with("refused: input: ")
            || notice.starts_with("refused: role: ")
            || notice == "refused: modes: conjecture and negated conjecture")
    {
        return Ok(Produced::Refused(notice.into()));
    }
    Err("Unrecognized infinite-model producer contract".into())
}

pub fn checker_outcome(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
    kind: &str,
    goal: Option<(usize, Item)>,
) -> Result<&'static str, Fault> {
    let expected = match (kind, goal) {
        ("goal", Some((index, (file, statement)))) => {
            format!("accepted-infinite-countermodel-goal {index} item {file} {statement}{TRUST}")
        }
        ("single" | "bundle" | "inputs", None) => format!("accepted-infinite-model-{kind}{TRUST}"),
        _ => {
            return Err(failure(
                Status::Error,
                "Invalid infinite-model task contract",
                "infinite-check",
            ));
        }
    };
    if code == Some(0) && stderr.is_empty() && stdout == expected.as_bytes() {
        return Ok(if kind == "goal" {
            "CounterSatisfiable"
        } else {
            "Satisfiable"
        });
    }
    if code == Some(4)
        && stdout.is_empty()
        && line(stderr).is_some_and(|line| line.starts_with("resource."))
    {
        return Err(failure(
            Status::ResourceOut,
            "The infinite-model checker reached a resource limit",
            "infinite-check",
        ));
    }
    Err(failure(
        Status::Error,
        "The infinite-model checker rejected the candidate or returned an unexpected task/protocol",
        "infinite-check",
    ))
}

pub enum Outcome {
    Accepted(String, String),
    Unchecked(String),
    Fallback(String),
}

fn push(record: &mut Object, row: Object) {
    if let Some(Value::Array(rows)) = record.get_mut("tasks") {
        rows.push(Value::Object(row));
    }
}

/// Whether the run takes the infinite-model step: compiled mode with the producer and checker installed, or
/// --check none with the producer installed.
pub fn applies(run: &Run) -> bool {
    let installed = |name: &str| {
        run.capability
            .section_record("infinite_model", name)
            .is_some()
    };
    match run.args.check.as_str() {
        "compiled" => installed("producer") && installed("checker"),
        "none" => installed("producer"),
        _ => false,
    }
}

/// The step's slice in seconds and whether `--infinite-model-seconds` named it.
pub fn slice(run: &Run) -> (f64, bool) {
    match run.args.infinite_model_seconds {
        Some(seconds) => (seconds, true),
        None => (
            (INFINITE_STEP.share * run.args.wall_seconds).max(INFINITE_STEP.minimum_seconds),
            false,
        ),
    }
}

/// One slice covers every goal and includes snapshots, executable verification, production, checking and
/// the final identity and budget checks. It never extends the command. Returns a status, or None when the
/// step order goes on.
pub fn step(
    run: &mut Run,
    files: &[BundleFile],
    listed: Option<&[Item]>,
    route: &str,
) -> Result<Option<(String, String)>, Fault> {
    if !applies(run) {
        return Ok(None);
    }
    let (seconds, explicit) = slice(run);
    if !seconds.is_finite() || seconds <= 0.0 {
        return Err(failure(
            Status::Inappropriate,
            "Infinite models require a finite positive slice",
            "infinite-model",
        ));
    }
    let started = Instant::now();
    let saved = run.supervisor.deadline();
    let allowance = seconds.min(saved.saturating_duration_since(started).as_secs_f64());
    let mut record = Object::new();
    record.set("source", if explicit { "explicit" } else { "default" });
    record.set("requested_seconds", seconds);
    record.set("effective_seconds", allowance);
    record.set("tasks", Value::Array(vec![]));
    if run.has_assumptions() {
        record.set("outcome", "skipped");
        record.set("reason", ASSUMPTION);
        record.set("elapsed_seconds", 0.0);
        run.manifest.set("infinite_model", Value::Object(record));
        return Ok(None);
    }
    super::run::route_ran(run, "infinite");
    record.set("outcome", "running");
    run.manifest
        .set("infinite_model", Value::Object(record.clone()));
    run.supervisor
        .set_deadline(saved.min(started + Duration::from_secs_f64(allowance)));
    let result = steps(run, files, listed, route, &mut record);
    run.supervisor.set_deadline(saved);
    let (state, reason, result) = match result {
        Ok(Outcome::Accepted(status, reason)) => {
            ("accepted", reason.clone(), Ok(Some((status, reason))))
        }
        Ok(Outcome::Unchecked(status)) => (
            "unchecked",
            NONE_REASON.to_string(),
            Ok(Some((status, NONE_REASON.to_string()))),
        ),
        Ok(Outcome::Fallback(reason)) => ("existing-order", reason, Ok(None)),
        Err(Fault::Failure(error))
            if matches!(error.status, Status::Timeout | Status::ResourceOut)
                && Instant::now() < saved =>
        {
            let resumed = run.verifier.restart_cancelled().and_then(|()| {
                run.supervisor
                    .check("infinite-fallback", 0.0)
                    .map_err(Fault::Failure)
            });
            match resumed {
                Ok(()) => ("existing-order", error.reason, Ok(None)),
                Err(fault) => ("error", fault.reason(), Err(fault)),
            }
        }
        Err(error) => ("error", error.reason(), Err(error)),
    };
    record.set("outcome", state);
    record.set("reason", reason);
    record.set("elapsed_seconds", started.elapsed().as_secs_f64());
    run.manifest.set("infinite_model", Value::Object(record));
    if state == "accepted" || state == "unchecked" {
        route_answered(run, "infinite");
    }
    if state == "accepted" && run.args.output == "tstp" {
        run.manifest.set("export_note", TSTP_NOTE);
    }
    result
}

/// Why an input gets no infinite-model task.
pub const CAPS: &str = "Input exceeds the reviewed infinite-model byte/file limits";

/// The reviewed native driver and producer impose the same fixed input caps.
pub fn within_caps(files: &[BundleFile]) -> bool {
    !files.is_empty()
        && files.len() <= 128
        && files.iter().all(|file| file.data.len() <= 65_536)
        && files.iter().map(|file| file.data.len()).sum::<usize>() <= 4 * 65_536
}

/// The tasks of the step: one per listed goal, the inputs when none is listed, or the single file or bundle.
pub fn tasks(listed: Option<&[Item]>, route: &str) -> Vec<(&'static str, Option<(usize, Item)>)> {
    match listed {
        Some(items) if !items.is_empty() => items
            .iter()
            .copied()
            .enumerate()
            .map(|item| ("goal", Some(item)))
            .collect(),
        Some(_) => vec![("inputs", None)],
        None if route == "single" => vec![("single", None)],
        None => vec![("bundle", None)],
    }
}

fn steps(
    run: &mut Run,
    files: &[BundleFile],
    listed: Option<&[Item]>,
    route: &str,
    record: &mut Object,
) -> Result<Outcome, Fault> {
    if !within_caps(files) {
        return Ok(Outcome::Fallback(CAPS.into()));
    }
    let mut snapshots = Vec::new();
    let mut triples: Vec<OsString> = Vec::new();
    for (index, file) in files.iter().enumerate() {
        run.supervisor.check("infinite-snapshot", 0.0)?;
        let snapshot = run.seal(
            &run.root.join(format!("infinite-input-{index}.p")),
            &file.data,
        )?;
        triples.extend([
            file.root.clone().into(),
            file.path.clone().into(),
            snapshot.argument().as_os_str().to_owned(),
        ]);
        snapshots.push(snapshot);
    }
    let tasks = tasks(listed, route);
    let count = tasks.len();
    for (position, (kind, goal)) in tasks.into_iter().enumerate() {
        let label = goal.map_or_else(|| kind.to_string(), |(index, _)| format!("goal-{index}"));
        let seconds = run
            .supervisor
            .deadline()
            .saturating_duration_since(Instant::now())
            .as_secs_f64();
        if seconds <= 0.15 {
            return Ok(Outcome::Fallback(
                "Infinite-model slice has no time left".into(),
            ));
        }
        // Each remaining task's producer gets an equal share of what is left; checking runs under
        // the slice deadline itself.
        let share = seconds / (count - position) as f64;
        let mut selection: Vec<OsString> = vec![format!("--{kind}").into()];
        if let Some((index, _)) = goal {
            selection.push(index.to_string().into());
        }
        let produce = format!("infinite-produce-{label}");
        let mut command = vec![
            run.binary("infinite_model", "producer").into_os_string(),
            "--seconds".into(),
            share.to_string().into(),
        ];
        command.extend(selection.iter().cloned());
        command.extend(triples.iter().cloned());
        let output = run.stage(
            &produce,
            &command,
            &run.root.join(&produce),
            None,
            Some(CERTIFICATE_BYTES.min(run.args.max_certificate_bytes)),
        )?;
        let produced = producer_outcome(output.record.exit_code, &output.stdout, &output.stderr)
            .map_err(|reason| failure(Status::Error, reason, &produce))?;
        let mut row = Object::new();
        row.set("task", label.as_str());
        row.set("producer_seconds", share);
        row.set("producer_exit", code_value(output.record.exit_code));
        if let Produced::Refused(reason) = produced {
            row.set("outcome", "refused");
            row.set("reason", reason);
            push(record, row);
            run.manifest
                .set("infinite_model", Value::Object(record.clone()));
            continue;
        }
        let task = Candidate {
            label: &label,
            kind,
            goal,
            selection: &selection,
            snapshots: &snapshots,
            triples: &triples,
        };
        return candidate(run, &task, &output.stdout, row, record);
    }
    Ok(Outcome::Fallback(
        "Infinite-model search found no checked candidate".into(),
    ))
}

/// One produced candidate and the sealed inputs it was produced from.
pub struct Candidate<'a> {
    pub label: &'a str,
    pub kind: &'a str,
    pub goal: Option<(usize, Item)>,
    pub selection: &'a [OsString],
    pub snapshots: &'a [Snapshot],
    pub triples: &'a [OsString],
}

/// Seal a producer's candidate, then check it with the compiled Lean checker, or with --check none confirm the
/// sealed files and report it unchecked. `row` is the producer's task row; the checker's exit joins it.
pub fn candidate(
    run: &mut Run,
    task: &Candidate,
    stdout: &[u8],
    mut row: Object,
    record: &mut Object,
) -> Result<Outcome, Fault> {
    let label = task.label;
    let certificate = run.seal(&run.root.join(format!("infinite-{label}.fang")), stdout)?;
    row.set("certificate_sha256", certificate.sha256.as_str());
    if run.args.check == "none" {
        // --check none: the candidate stands unchecked; the sealed files and executed binaries are still
        // confirmed, as for an unchecked refutation.
        row.set("checker", "not run (--check none)");
        push(record, row);
        run.manifest
            .set("infinite_model", Value::Object(record.clone()));
        let status = model_status(task.kind);
        let mut sealed: Vec<&Snapshot> = task.snapshots.iter().collect();
        sealed.push(&certificate);
        run.unchecked(&sealed, "infinite")?;
        record.set("candidate_task", label);
        record.set("status", status);
        return Ok(Outcome::Unchecked(status.into()));
    }
    let check = format!("infinite-check-{label}");
    let mut command = vec![run.binary("infinite_model", "checker").into_os_string()];
    command.extend(task.selection.iter().cloned());
    command.push(certificate.argument().as_os_str().to_owned());
    if task.kind == "single" {
        command.push(task.snapshots[0].argument().as_os_str().to_owned());
    } else {
        command.extend(task.triples.iter().cloned());
    }
    let output = run.stage(&check, &command, &run.root.join(&check), None, Some(4096))?;
    row.set("checker_exit", code_value(output.record.exit_code));
    push(record, row);
    run.manifest
        .set("infinite_model", Value::Object(record.clone()));
    let status = checker_outcome(
        output.record.exit_code,
        &output.stdout,
        &output.stderr,
        task.kind,
        task.goal,
    )?;
    let mut sealed: Vec<&Snapshot> = task.snapshots.iter().collect();
    sealed.push(&certificate);
    run.confirm(&sealed, "infinite-checked")?;
    record.set("accepted_task", label);
    record.set("status", status);
    record.set("trust", "Lean compiler, runtime and operating system");
    Ok(Outcome::Accepted(
        status.into(),
        "The compiled Lean infinite-model checker accepted the exact original-input task".into(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn producer_requires_an_exact_bounded_protocol() {
        let cert = b"fang-infinite-model 1\ndomain nat\ntask inputs\n";
        let notice = b"candidate-infinite-model: unchecked domain nat; candidates 2\n";
        assert_eq!(
            producer_outcome(Some(0), cert, notice),
            Ok(Produced::Candidate)
        );
        for (code, out, err) in [
            (Some(1), cert.as_slice(), notice.as_slice()),
            (Some(0), cert, b"candidate\n"),
            (Some(2), cert, b"no-model: Work; result unknown\n"),
            (None, b"", b"no-model: Work; result unknown\n"),
            (Some(3), b"", b"refused: I/O failure\n"),
            (Some(2), b"", b"no-model: Task; result unknown\n"),
        ] {
            assert!(producer_outcome(code, out, err).is_err());
        }
        assert!(matches!(
            producer_outcome(Some(2), b"", b"no-model: Unsupported; result unknown\n"),
            Ok(Produced::Refused(_))
        ));
    }
    #[test]
    fn checker_accepts_only_the_exact_original_task() {
        let accepted = b"accepted-infinite-countermodel-goal 1 item 2 3 (native checker; compiler/runtime trusted)\n";
        assert_eq!(
            checker_outcome(Some(0), accepted, b"", "goal", Some((1, (2, 3)))).unwrap(),
            "CounterSatisfiable"
        );
        assert!(checker_outcome(Some(0), accepted, b"", "goal", Some((0, (2, 3)))).is_err());
        assert!(checker_outcome(Some(0), accepted, b"", "goal", Some((1, (3, 2)))).is_err());
        assert!(checker_outcome(Some(0), accepted, b"noise\n", "goal", Some((1, (2, 3)))).is_err());
        assert!(checker_outcome(Some(1), accepted, b"", "goal", Some((1, (2, 3)))).is_err());
        assert!(
            checker_outcome(
                Some(0),
                b"accepted-model-inputs (native checker; compiler/runtime trusted)\n",
                b"",
                "inputs",
                None
            )
            .is_err()
        );
    }
}
