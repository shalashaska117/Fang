// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The unit-equality completion step. It runs in the step order right after the infinite-model step, for the
//! slice `UEQ_STEP` gives. The producer runs Knuth-Bendix completion on the original input and writes a rule
//! list; in compiled mode only the compiled Lean checker's acceptance of the original-byte task gives a status;
//! with --check none the candidate is reported unchecked and no checker runs. Kernel mode has no completion step.

use super::run::{NONE_REASON, Run, code_value, failure, model_status, route_answered};
use super::signed::{BundleFile, Item};
use super::stages::UEQ_STEP;
use fang_json::{Object, Value};
use fang_supervisor::{Fault, Snapshot, Status};
use std::ffi::OsString;
use std::time::{Duration, Instant};

/// The export note of an accepted completion certificate with TSTP output.
pub const TSTP_NOTE: &str =
    "TSTP output prints a refutation or a finite model; a completion result prints no document";
const ASSUMPTION: &str = "The completion producer and checker refuse the assumption role";
const CERTIFICATE_BYTES: u64 = 4_194_304;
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
    let notice = line(stderr).ok_or("Malformed completion producer output")?;
    if code == Some(0)
        && stdout.starts_with(b"fang-ueq-completion 1\ntask ")
        && notice.starts_with("candidate-ueq-completion: unchecked rules=")
    {
        return Ok(Produced::Candidate);
    }
    if !stdout.is_empty() {
        return Err("Completion producer wrote output without a valid candidate notice".into());
    }
    if code == Some(2)
        && let Some(reason) = notice
            .strip_prefix("no-certificate: ")
            .and_then(|tail| tail.strip_suffix("; result unknown"))
        && matches!(
            reason,
            "Deadline"
                | "Work"
                | "Shape"
                | "Objects"
                | "Unorientable"
                | "Rules"
                | "Size"
                | "Joined"
                | "Unjoinable"
        )
    {
        return Ok(Produced::Refused(notice.into()));
    }
    if code == Some(3)
        && (notice == "refused: input byte bound"
            || notice.starts_with("refused: input: ")
            || notice.starts_with("refused: role: ")
            || notice == "refused: modes: conjecture and negated conjecture")
    {
        return Ok(Produced::Refused(notice.into()));
    }
    Err("Unrecognized completion producer contract".into())
}

/// The accepted line names the task and the work spent; the work is a decimal number.
fn accepted(stdout: &[u8], prefix: &str) -> bool {
    let Ok(text) = std::str::from_utf8(stdout) else {
        return false;
    };
    text.strip_prefix(prefix)
        .and_then(|tail| tail.strip_suffix(TRUST))
        .is_some_and(|work| !work.is_empty() && work.bytes().all(|byte| byte.is_ascii_digit()))
}

pub fn checker_outcome(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
    kind: &str,
    goal: Option<(usize, Item)>,
) -> Result<&'static str, Fault> {
    let prefix = match (kind, goal) {
        ("goal", Some((index, (file, statement)))) => {
            format!("accepted-ueq-countermodel-goal {index} item {file} {statement} work ")
        }
        ("single" | "bundle" | "inputs", None) => format!("accepted-ueq-completion-{kind} work "),
        _ => {
            return Err(failure(
                Status::Error,
                "Invalid completion task contract",
                "ueq-check",
            ));
        }
    };
    if code == Some(0) && stderr.is_empty() && accepted(stdout, &prefix) {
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
            "The completion checker reached a resource limit",
            "ueq-check",
        ));
    }
    Err(failure(
        Status::Error,
        "The completion checker rejected the candidate or returned an unexpected task/protocol",
        "ueq-check",
    ))
}

enum Outcome {
    Accepted(String, String),
    Unchecked(String),
    Fallback(String),
}

fn push(record: &mut Object, row: Object) {
    if let Some(Value::Array(rows)) = record.get_mut("tasks") {
        rows.push(Value::Object(row));
    }
}

/// Whether the run takes the completion step: compiled mode with the producer and checker installed, or
/// --check none with the producer installed.
pub fn applies(run: &Run) -> bool {
    let installed = |name: &str| {
        run.capability
            .section_record("ueq_completion", name)
            .is_some()
    };
    match run.args.check.as_str() {
        "compiled" => installed("producer") && installed("checker"),
        "none" => installed("producer"),
        _ => false,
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
    let seconds = (UEQ_STEP.share * run.args.wall_seconds).max(UEQ_STEP.minimum_seconds);
    let started = Instant::now();
    let saved = run.supervisor.deadline();
    let allowance = seconds.min(saved.saturating_duration_since(started).as_secs_f64());
    let mut record = Object::new();
    record.set("requested_seconds", seconds);
    record.set("effective_seconds", allowance);
    record.set("tasks", Value::Array(vec![]));
    if run.has_assumptions() {
        record.set("outcome", "skipped");
        record.set("reason", ASSUMPTION);
        record.set("elapsed_seconds", 0.0);
        run.manifest.set("ueq_completion", Value::Object(record));
        return Ok(None);
    }
    super::run::route_ran(run, "ueq");
    record.set("outcome", "running");
    run.manifest
        .set("ueq_completion", Value::Object(record.clone()));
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
                    .check("ueq-fallback", 0.0)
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
    run.manifest.set("ueq_completion", Value::Object(record));
    if state == "accepted" || state == "unchecked" {
        route_answered(run, "ueq");
    }
    if state == "accepted" && run.args.output == "tstp" {
        run.manifest.set("export_note", TSTP_NOTE);
    }
    result
}

fn steps(
    run: &mut Run,
    files: &[BundleFile],
    listed: Option<&[Item]>,
    route: &str,
    record: &mut Object,
) -> Result<Outcome, Fault> {
    // The native checker and the producer impose the same fixed input caps.
    if files.is_empty()
        || files.len() > 128
        || files.iter().any(|file| file.data.len() > 65_536)
        || files.iter().map(|file| file.data.len()).sum::<usize>() > 4 * 65_536
    {
        return Ok(Outcome::Fallback(
            "Input exceeds the completion byte/file limits".into(),
        ));
    }
    let mut snapshots = Vec::new();
    let mut triples: Vec<OsString> = Vec::new();
    for (index, file) in files.iter().enumerate() {
        run.supervisor.check("ueq-snapshot", 0.0)?;
        let snapshot = run.seal(&run.root.join(format!("ueq-input-{index}.p")), &file.data)?;
        triples.extend([
            file.root.clone().into(),
            file.path.clone().into(),
            snapshot.argument().as_os_str().to_owned(),
        ]);
        snapshots.push(snapshot);
    }
    let tasks: Vec<(&str, Option<(usize, Item)>)> = match listed {
        Some(items) if !items.is_empty() => items
            .iter()
            .copied()
            .enumerate()
            .map(|item| ("goal", Some(item)))
            .collect(),
        Some(_) => vec![("inputs", None)],
        None if route == "single" => vec![("single", None)],
        None => vec![("bundle", None)],
    };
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
                "Completion slice has no time left".into(),
            ));
        }
        // Each remaining task's producer gets an equal share of what is left, less the checker's reserve;
        // checking runs under the slice deadline itself.
        let share = (seconds / (count - position) as f64 - UEQ_STEP.check_reserve_seconds).max(0.1);
        let mut selection: Vec<OsString> = vec![format!("--{kind}").into()];
        if let Some((index, _)) = goal {
            selection.push(index.to_string().into());
        }
        let produce = format!("ueq-produce-{label}");
        let mut command = vec![
            run.binary("ueq_completion", "producer").into_os_string(),
            "--seconds".into(),
            share.to_string().into(),
            "--checker-work".into(),
            UEQ_STEP.checker_work.to_string().into(),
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
                .set("ueq_completion", Value::Object(record.clone()));
            continue;
        }
        let certificate = run.seal(&run.root.join(format!("ueq-{label}.fang")), &output.stdout)?;
        row.set("certificate_sha256", certificate.sha256.as_str());
        if run.args.check == "none" {
            row.set("checker", "not run (--check none)");
            push(record, row);
            run.manifest
                .set("ueq_completion", Value::Object(record.clone()));
            let status = model_status(kind);
            let mut sealed: Vec<&Snapshot> = snapshots.iter().collect();
            sealed.push(&certificate);
            run.unchecked(&sealed, "ueq")?;
            record.set("candidate_task", label);
            record.set("status", status);
            return Ok(Outcome::Unchecked(status.into()));
        }
        let check = format!("ueq-check-{label}");
        let mut command = vec![run.binary("ueq_completion", "checker").into_os_string()];
        command.extend(selection);
        command.push(certificate.argument().as_os_str().to_owned());
        if kind == "single" {
            command.push(snapshots[0].argument().as_os_str().to_owned());
        } else {
            command.extend(triples.iter().cloned());
        }
        let output = run.stage(&check, &command, &run.root.join(&check), None, Some(4096))?;
        row.set("checker_exit", code_value(output.record.exit_code));
        push(record, row);
        run.manifest
            .set("ueq_completion", Value::Object(record.clone()));
        let status = checker_outcome(
            output.record.exit_code,
            &output.stdout,
            &output.stderr,
            kind,
            goal,
        )?;
        let mut sealed: Vec<&Snapshot> = snapshots.iter().collect();
        sealed.push(&certificate);
        run.confirm(&sealed, "ueq-checked")?;
        record.set("accepted_task", label);
        record.set("status", status);
        record.set("trust", "Lean compiler, runtime and operating system");
        return Ok(Outcome::Accepted(
            status.into(),
            "The compiled Lean completion checker accepted the exact original-input task".into(),
        ));
    }
    Ok(Outcome::Fallback(
        "Completion found no checked certificate".into(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn producer_requires_an_exact_bounded_protocol() {
        let cert = b"fang-ueq-completion 1\ntask inputs\nend\n";
        let notice = b"candidate-ueq-completion: unchecked rules=1 symbols=1\n";
        assert_eq!(
            producer_outcome(Some(0), cert, notice),
            Ok(Produced::Candidate)
        );
        for (code, out, err) in [
            (Some(1), cert.as_slice(), notice.as_slice()),
            (Some(0), cert, b"candidate\n"),
            (Some(0), b"fang-infinite-model 1\n", notice),
            (Some(2), cert, b"no-certificate: Work; result unknown\n"),
            (None, b"", b"no-certificate: Work; result unknown\n"),
            (Some(3), b"", b"refused: I/O failure\n"),
            (Some(2), b"", b"no-certificate: Task; result unknown\n"),
        ] {
            assert!(producer_outcome(code, out, err).is_err());
        }
        assert!(matches!(
            producer_outcome(
                Some(2),
                b"",
                b"no-certificate: Unorientable; result unknown\n"
            ),
            Ok(Produced::Refused(_))
        ));
    }
    #[test]
    fn checker_accepts_only_the_exact_original_task() {
        let accepted =
            b"accepted-ueq-countermodel-goal 1 item 2 3 work 38 (native checker; compiler/runtime trusted)\n";
        assert_eq!(
            checker_outcome(Some(0), accepted, b"", "goal", Some((1, (2, 3)))).unwrap(),
            "CounterSatisfiable"
        );
        assert!(checker_outcome(Some(0), accepted, b"", "goal", Some((0, (2, 3)))).is_err());
        assert!(checker_outcome(Some(0), accepted, b"", "goal", Some((1, (3, 2)))).is_err());
        assert!(checker_outcome(Some(0), accepted, b"noise\n", "goal", Some((1, (2, 3)))).is_err());
        assert!(checker_outcome(Some(1), accepted, b"", "goal", Some((1, (2, 3)))).is_err());
        let inputs = b"accepted-ueq-completion-inputs work 9212957 (native checker; compiler/runtime trusted)\n";
        assert_eq!(
            checker_outcome(Some(0), inputs, b"", "inputs", None).unwrap(),
            "Satisfiable"
        );
        for wrong in [
            b"accepted-ueq-completion-inputs work  (native checker; compiler/runtime trusted)\n"
                .as_slice(),
            b"accepted-ueq-completion-inputs work 1x (native checker; compiler/runtime trusted)\n",
            b"accepted-ueq-completion-bundle work 5 (native checker; compiler/runtime trusted)\n",
            b"accepted-infinite-model-inputs (native checker; compiler/runtime trusted)\n",
        ] {
            assert!(checker_outcome(Some(0), wrong, b"", "inputs", None).is_err());
        }
    }
}
