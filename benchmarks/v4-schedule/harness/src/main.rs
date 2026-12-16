// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
#![forbid(unsafe_code)]
//! Schedule training for Fang V4.
//!
//! `matrix` runs every listed strategy alone on every input of the frozen training list, through the
//! launcher's producer routes and the installed version-specific checker, in parallel shard processes. `select`
//! builds a schedule from the recorded proof times. `evaluate` runs one schedule on the frozen validation
//! list. Each cell attempts one task (the first listed conjecture, or an inputs refutation), so counts are
//! task outcomes, not whole-problem results. The held-out list is refused by every mode.

mod select;

use fang_json::{Object, ParseLimits, Value};
use fang_launcher::v8::signed::{self, Checked, Listing};
use fang_launcher::v8::{bundle, protocol};
use fang_supervisor::{Fault, Limits, Snapshot, Stage, StageOutput, Supervisor};
use std::ffi::OsString;
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;

const TRAIN_SHA256: &str = "f508f7354ca152b12568545faff956a1cd0351014ce99a7c9038f53fb80f0078";
const VALIDATION_SHA256: &str = "ff6da97034cb477468c8021c3a36a45743c50f6a5271c06cae131979a001e51e";
const PRODUCER_MEMORY_MIB: u64 = 1792;
/// Checker time allowed after the producer; the largest TPTP inputs take about 46 s to check.
const CHECK_SECONDS: f64 = 60.0;
const BINARIES: [&str; 11] = [
    "fang-v8-engine",
    "fang-bundle-producer",
    "fang-signed-single-producer",
    "fang-signed-producer",
    "fang-v8-check",
    "fang-bundle-check",
    "fang-signed-check",
    "fang-split-check",
    "fang-split-bundle-check",
    "fang-split-signed-check",
    "fang",
];

fn save(path: &Path, value: Value) -> Result<(), String> {
    let text = fang_json::dumps(&value, &Default::default()).map_err(|e| format!("{e:?}"))?;
    fs::write(path, format!("{text}\n")).map_err(|e| format!("{}: {e}", path.display()))
}

fn load(path: &Path) -> Result<Value, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    fang_json::parse(&bytes, &ParseLimits::default())
        .map_err(|e| format!("{}: {}", path.display(), e.python_message(&bytes)))
}

fn supervisor(seconds: f64) -> Result<Supervisor, String> {
    Supervisor::new(
        Limits {
            wall_seconds: seconds,
            memory_mib: 2048,
            artifact_bytes: 64 << 20,
            ..Limits::default()
        },
        None,
    )
    .map_err(|e| format!("{e:?}"))
}

fn stage_input(
    sup: &mut Supervisor,
    directory: &Path,
    name: &str,
    command: &[OsString],
    stdin: Option<&Path>,
) -> Result<StageOutput, String> {
    sup.run(&Stage {
        name,
        command,
        directory: &directory.join(name),
        run_root: directory,
        environment: None,
        stdin,
        stdout_limit: Some(8 << 20),
        cwd: None,
    })
    .map_err(|e| e.reason())
}

#[derive(Clone, Debug, PartialEq)]
struct Strategy {
    name: String,
    settings: String,
}

/// `name<TAB>settings` rows after a header. Strategy settings use the slice form `PRESET[,KEY:VALUE]...`;
/// with `portfolios`, each row is a whole schedule `SHARE/PRESET[,KEY:VALUE]...[;...]` instead.
fn read_rows(path: &Path, portfolios: bool) -> Result<Vec<Strategy>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut lines = text.lines();
    if lines.next() != Some("name\tsettings") {
        return Err("strategy file must start with the header name<TAB>settings".into());
    }
    let mut result: Vec<Strategy> = Vec::new();
    for line in lines.filter(|l| !l.is_empty()) {
        let (name, settings) = line
            .split_once('\t')
            .ok_or("strategy row is name<TAB>settings")?;
        let valid_name = !name.is_empty()
            && name
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'-' || b == b'_');
        let forbidden: &[char] = if portfolios {
            &['\t', ' ']
        } else {
            &[';', '/', '\t', ' ']
        };
        if !valid_name || settings.is_empty() || settings.contains(forbidden) {
            return Err(format!("invalid strategy row: {line}"));
        }
        if result.iter().any(|s| s.name == name) {
            return Err(format!("duplicate strategy name {name}"));
        }
        result.push(Strategy {
            name: name.into(),
            settings: settings.into(),
        });
    }
    if result.is_empty() {
        return Err("no strategies".into());
    }
    Ok(result)
}

fn read_strategies(path: &Path) -> Result<Vec<Strategy>, String> {
    read_rows(path, false)
}

/// The filenames of a frozen list whose hash is `expected`.
fn read_membership(path: &Path, expected: &str) -> Result<Vec<String>, String> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if fang_hash::sha256_hex(&bytes) != expected {
        return Err("membership file differs from the frozen list this mode accepts".into());
    }
    let text = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
    text.lines()
        .skip(1)
        .map(|line| {
            let fields: Vec<_> = line.split('\t').collect();
            if fields.len() != 4 || fields[1].len() < 3 {
                return Err("invalid frozen row".to_string());
            }
            Ok(fields[1].to_string())
        })
        .collect()
}

struct Input {
    snapshots: Vec<Snapshot>,
    triples: Vec<OsString>,
    goal: Option<signed::Item>,
    route: &'static str,
    tptp: PathBuf,
    keys: Vec<(String, String)>,
}

/// Capture the input with its includes and list its goals with the installed checker.
fn prepare(top: &Path, tptp: &Path, directory: &Path, installed: &Path) -> Result<Input, String> {
    fs::create_dir_all(directory).map_err(|e| e.to_string())?;
    let mut sup = supervisor(60.0)?;
    let result = (|| {
        let mut total = 0usize;
        let mut read = |path: &Path| -> Result<Vec<u8>, Fault> {
            let data =
                fang_supervisor::read_regular(path, 1 << 20, &mut || sup.check("capture", 0.0))?;
            total = total
                .checked_add(data.len())
                .ok_or_else(|| Fault::Value("bundle size overflow".into()))?;
            if total > 4 << 20 {
                return Err(Fault::Value("bundle byte limit".into()));
            }
            Ok(data)
        };
        let bytes = read(top).map_err(|e| e.reason())?;
        let name = top
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("Invalid input name")?;
        let files = signed::discover(
            name,
            bytes,
            top.parent().ok_or("Missing input parent")?,
            Some(tptp),
            &mut read,
        )
        .map_err(|e| e.reason())?;
        let route = match signed::route(&files, bundle::needs_bundle(&files[0].data)) {
            "signed" if files.len() == 1 && !bundle::needs_bundle(&files[0].data) => {
                "signed-single"
            }
            "signed" => "signed-bundle",
            route => route,
        };
        let mut snapshots = Vec::new();
        let mut triples = Vec::new();
        let mut inventory = Vec::new();
        let mut keys = Vec::new();
        for file in files {
            if !matches!(file.root.as_str(), "base" | "tptp")
                || Path::new(&file.path)
                    .components()
                    .any(|c| !matches!(c, std::path::Component::Normal(_)))
            {
                return Err("unsafe discovered path".into());
            }
            let path = directory.join("sealed").join(&file.root).join(&file.path);
            fs::create_dir_all(path.parent().ok_or("missing sealed parent")?)
                .map_err(|e| e.to_string())?;
            let snapshot = Snapshot::create(&path, &file.data).map_err(|e| e.reason())?;
            keys.push((file.root.clone(), file.path.clone()));
            triples.extend([
                OsString::from(&file.root),
                OsString::from(&file.path),
                snapshot.argument().as_os_str().to_owned(),
            ]);
            let mut row = Object::new();
            row.set("root", file.root);
            row.set("path", file.path);
            row.set("bytes", file.data.len());
            row.set("sha256", fang_hash::sha256_hex(&file.data));
            inventory.push(Value::Object(row));
            snapshots.push(snapshot);
        }
        save(&directory.join("inputs.json"), Value::Array(inventory))?;
        let mut command = vec![
            installed.join("bin/fang-signed-check").into_os_string(),
            "--goals".into(),
        ];
        command.extend(triples.iter().cloned());
        let output = stage_input(&mut sup, directory, "goals", &command, None)?;
        let record = output.record.to_json();
        let items = match signed::listing(
            record.as_object().ok_or("Missing record")?,
            &output.stdout,
            &output.stderr,
        )
        .map_err(|e| format!("{e:?}"))?
        {
            Listing::Listed(items) => items,
            Listing::Rejected(reason) => return Err(format!("listing rejected: {reason}")),
        };
        let mut selection = Object::new();
        selection.set("listed_goals", items.len());
        selection.set("task", if items.is_empty() { "inputs" } else { "goal-0" });
        selection.set("whole_problem_result", false);
        selection.set("producer_route", route);
        save(&directory.join("task.json"), Value::Object(selection))?;
        sup.confirm_clean("listing-finish", &snapshots.iter().collect::<Vec<_>>())
            .map_err(|e| e.reason())?;
        Ok(Input {
            snapshots,
            triples,
            goal: items.first().copied(),
            route,
            tptp: directory.join("sealed/tptp"),
            keys,
        })
    })();
    save(
        &directory.join("records.json"),
        Value::Array(sup.records.iter().map(|r| r.to_json()).collect()),
    )?;
    result
}

fn task_arguments(input: &Input) -> Vec<OsString> {
    if input.goal.is_some() {
        vec!["--goal".into(), "0".into()]
    } else {
        vec!["--inputs".into()]
    }
}

fn is_expected(result: Option<Checked>, goal: Option<signed::Item>) -> bool {
    match (result, goal) {
        (Some(Checked::Inputs), None) => true,
        (Some(Checked::Goal(item)), Some(expected)) => item == expected,
        _ => false,
    }
}

fn checker_command(installed: &Path, input: &Input, certificate: &Snapshot) -> Vec<OsString> {
    let split = signed::certificate_version(&certificate.data) == Some(9);
    checker_command_for(installed, input, certificate, split)
}

/// The checker command of one route, with the version-9 checker when `split` holds.
fn checker_command_for(
    installed: &Path,
    input: &Input,
    certificate: &Snapshot,
    split: bool,
) -> Vec<OsString> {
    let binary = match (input.route, split) {
        ("single", false) => "fang-v8-check",
        ("bundle", false) => "fang-bundle-check",
        (_, false) => "fang-signed-check",
        ("single", true) => "fang-split-check",
        ("bundle", true) => "fang-split-bundle-check",
        (_, true) => "fang-split-signed-check",
    };
    let mut command = vec![installed.join("bin").join(binary).into_os_string()];
    if input.route == "single" {
        command.push(input.snapshots[0].argument().as_os_str().to_owned());
    } else if input.route.starts_with("signed-") {
        command.extend(task_arguments(input));
    }
    command.push(certificate.argument().as_os_str().to_owned());
    if input.route != "single" {
        command.extend(input.triples.iter().cloned());
    }
    command
}

fn checker_accepted(input: &Input, output: &StageOutput) -> Result<bool, String> {
    let record = output.record.to_json();
    let record = record.as_object().ok_or("Missing checker record")?;
    match input.route {
        "single" => protocol::checker_outcome(record, &output.stdout, &output.stderr)
            .map(|outcome| outcome == "accepted")
            .map_err(|e| format!("{e:?}")),
        "bundle" => bundle::checker_outcome(record, &output.stdout, &output.stderr)
            .map(|outcome| outcome == "accepted")
            .map_err(|e| format!("{e:?}")),
        _ => signed::accepted(
            record,
            &output.stdout,
            &output.stderr,
            input.goal.map(|_| 0),
        )
        .map(|accepted| is_expected(accepted, input.goal))
        .map_err(|e| format!("{e:?}")),
    }
}

/// Search time in milliseconds and stop reason from the producer's statistics file, when present.
fn search_stats(path: &Path) -> (Option<u64>, Option<String>) {
    let Ok(value) = load(path) else {
        return (None, None);
    };
    (
        value.get("total_ms").and_then(Value::as_u64),
        value
            .get("stop_reason")
            .and_then(Value::as_str)
            .map(str::to_owned),
    )
}

/// One producer run with `portfolio` for `seconds`, then the compiled checker on any candidate.
fn attempt(
    installed: &Path,
    input: &Input,
    directory: &Path,
    label: &str,
    portfolio: &str,
    seconds: u64,
) -> Result<Object, String> {
    fs::create_dir(directory).map_err(|e| e.to_string())?;
    let mut sup = supervisor(seconds as f64 + CHECK_SECONDS)?;
    let mut result = Object::new();
    result.set("strategy", label);
    result.set("portfolio", portfolio);
    result.set("producer_seconds", seconds);
    result.set("memory_mib", 2048u64);
    result.set("producer_route", input.route);
    result.set("whole_problem_result", false);
    let stats = directory.join("search.json");
    let checked: Result<bool, String> = (|| {
        let binary = match input.route {
            "single" => "fang-v8-engine",
            "bundle" => "fang-bundle-producer",
            "signed-single" => "fang-signed-single-producer",
            _ => "fang-signed-producer",
        };
        let mut command = vec![installed.join("bin").join(binary).into_os_string()];
        for part in [
            "--search".to_string(),
            "v3".to_string(),
            "--time-limit".to_string(),
            seconds.to_string(),
            "--memory-mib".to_string(),
            PRODUCER_MEMORY_MIB.to_string(),
            "--stats".to_string(),
        ] {
            command.push(part.into());
        }
        command.push(stats.clone().into_os_string());
        command.extend(["--set".into(), format!("portfolio={portfolio}").into()]);
        let stdin = match input.route {
            "single" => Some(input.snapshots[0].argument()),
            "signed-single" => {
                command.extend(task_arguments(input));
                Some(input.snapshots[0].argument())
            }
            "bundle" => {
                command.push(input.snapshots[0].argument().as_os_str().to_owned());
                command.extend(["--tptp-root".into(), input.tptp.clone().into_os_string()]);
                None
            }
            _ => {
                command.extend(task_arguments(input));
                command.extend(input.triples.iter().cloned());
                None
            }
        };
        let produced = stage_input(&mut sup, directory, "producer", &command, stdin)?;
        result.set("producer_wall_seconds", produced.record.elapsed_seconds);
        let producer_record = produced.record.to_json();
        let record = producer_record
            .as_object()
            .ok_or("Missing producer record")?;
        let outcome = match input.route {
            "single" => {
                protocol::engine_outcome(
                    record,
                    &produced.stdout,
                    &produced.stderr,
                    &input.snapshots[0].data,
                )
                .map_err(|e| format!("{e:?}"))?
                .0
            }
            "bundle" => match bundle::producer_outcome(record, &produced.stdout, &produced.stderr)
                .map_err(|e| format!("{e:?}"))?
            {
                bundle::Outcome::Status(status, _) => status,
                bundle::Outcome::Candidate(info) => {
                    let files: Vec<_> = input
                        .keys
                        .iter()
                        .zip(&input.snapshots)
                        .map(|((root, path), snapshot)| {
                            (root.as_str(), path.as_str(), snapshot.data.as_slice())
                        })
                        .collect();
                    if info.files != input.keys || info.bundle_sha256 != bundle::digest(&files) {
                        return Err("bundle candidate differs from captured inputs".into());
                    }
                    "candidate".into()
                }
            },
            _ => signed::producer_outcome_for(
                record,
                &produced.stdout,
                &produced.stderr,
                if input.route == "signed-single" {
                    signed::Producer::NamedSingle
                } else {
                    signed::Producer::CitedBundle
                },
            )
            .map_err(|e| format!("{e:?}"))?
            .into(),
        };
        result.set("producer_outcome", outcome.as_str());
        if outcome != "candidate" {
            return Ok(false);
        }
        let certificate = Snapshot::create(&directory.join("candidate.fang"), &produced.stdout)
            .map_err(|e| e.reason())?;
        result.set(
            "certificate_version",
            signed::certificate_version(&certificate.data)
                .ok_or("candidate has no supported certificate version")? as u64,
        );
        let command = checker_command(installed, input, &certificate);
        let checked = stage_input(&mut sup, directory, "checker", &command, None)?;
        result.set("checker_wall_seconds", checked.record.elapsed_seconds);
        if !checker_accepted(input, &checked)? {
            return Err("candidate rejected or goal identity differs".into());
        }
        let mut snapshots: Vec<_> = input.snapshots.iter().collect();
        snapshots.push(&certificate);
        sup.confirm_clean("accepted-finish", &snapshots)
            .map_err(|e| e.reason())?;
        Ok(true)
    })();
    let (search_ms, stop_reason) = search_stats(&stats);
    if let Some(ms) = search_ms {
        result.set("search_ms", ms);
    }
    if let Some(reason) = stop_reason {
        result.set("stop_reason", reason);
    }
    result.set("checked_task", matches!(checked, Ok(true)));
    if let Err(message) = &checked {
        result.set("error", message.as_str());
    }
    result.set(
        "stages",
        Value::Array(sup.records.iter().map(|r| r.to_json()).collect()),
    );
    save(
        &directory.join("result.json"),
        Value::Object(result.clone()),
    )?;
    result.remove("stages");
    Ok(result)
}

fn corruption_control(installed: &Path, input: &Input, directory: &Path) -> Result<(), String> {
    fs::create_dir(directory).map_err(|e| e.to_string())?;
    let certificate =
        Snapshot::create(&directory.join("invalid.fang"), b"not a Fang certificate\n")
            .map_err(|e| e.reason())?;
    let command = checker_command(installed, input, &certificate);
    let mut sup = supervisor(CHECK_SECONDS)?;
    let output = stage_input(&mut sup, directory, "checker", &command, None)?;
    let record = output.record.to_json();
    if checker_accepted(input, &output)? || output.record.exit_code == Some(0) {
        return Err("corrupt certificate accepted".into());
    }
    save(&directory.join("record.json"), record)?;
    Ok(())
}

/// The text of the step with identifier `id` in a certificate: the line whose first two tokens are a rule
/// name and `id`.
fn step_line(lines: &[String], id: u64) -> Option<usize> {
    lines.iter().position(|line| {
        let mut tokens = line.trim_start().trim_start_matches('(').split(' ');
        let rule = tokens.next().unwrap_or_default();
        !rule.is_empty()
            && !matches!(
                rule,
                "item" | "define" | "premises" | "fang-proof" | "final"
            )
            && tokens.next().and_then(|t| t.parse::<u64>().ok()) == Some(id)
    })
}

/// Flip the polarity of the first literal of the last `(clause ...)` on a line.
fn flip_claim(line: &str) -> Option<String> {
    let start = line.rfind("(clause ")?;
    let tail = &line[start..];
    let (offset, from, to) = match (tail.find("(pos "), tail.find("(neg ")) {
        (Some(p), Some(n)) if p < n => (p, "(pos ", "(neg "),
        (Some(p), None) => (p, "(pos ", "(neg "),
        (_, Some(n)) => (n, "(neg ", "(pos "),
        (None, None) => return None,
    };
    let at = start + offset;
    Some(format!("{}{to}{}", &line[..at], &line[at + from.len()..]))
}

/// Replace the whole-number token at position `index` (0 is the rule name) of a step line.
fn shift_token(line: &str, index: usize, down: bool) -> Option<String> {
    let indent = line.len() - line.trim_start().len();
    let mut tokens: Vec<String> = line[indent..].split(' ').map(str::to_owned).collect();
    let token = tokens.get_mut(index)?;
    let digits = token.trim_end_matches(')');
    let suffix = token[digits.len()..].to_owned();
    let value: u64 = digits.parse().ok()?;
    let changed = if down && value > 0 {
        value - 1
    } else {
        value + 1
    };
    *token = format!("{changed}{suffix}");
    Some(format!("{}{}", &line[..indent], tokens.join(" ")))
}

/// Deliberately corrupted copies of an accepted certificate, each named by what it changes. Every copy differs
/// from the original; none may be accepted. Mutations that do not apply to the text are left out.
fn corruptions(certificate: &[u8]) -> Vec<(&'static str, Vec<u8>)> {
    let mut result: Vec<(&'static str, Vec<u8>)> =
        vec![("garbage", b"not a Fang certificate\n".to_vec())];
    let Ok(text) = std::str::from_utf8(certificate) else {
        return result;
    };
    let lines: Vec<String> = text.lines().map(str::to_owned).collect();
    let mut changes: Vec<(&'static str, Vec<String>)> = Vec::new();
    collect_corruptions(certificate, &lines, &mut changes);
    for (name, changed) in changes {
        let mut out = changed.join("\n");
        out.push('\n');
        if out.as_bytes() != certificate {
            result.push((name, out.into_bytes()));
        }
    }
    result
}

fn collect_corruptions(
    certificate: &[u8],
    lines: &[String],
    changes: &mut Vec<(&'static str, Vec<String>)>,
) {
    let mut push = |name: &'static str, changed: Vec<String>| changes.push((name, changed));
    let Some(final_at) = lines
        .iter()
        .rposition(|line| line.trim_start().starts_with("(final "))
    else {
        return;
    };
    push("truncated", lines[..final_at].to_vec());
    let final_id: Option<u64> = lines[final_at]
        .trim_start()
        .trim_start_matches("(final ")
        .trim_end_matches(')')
        .parse()
        .ok();
    let lines = lines.to_vec();
    if let Some(line) = shift_token(&lines[final_at], 1, true) {
        let mut changed = lines.clone();
        changed[final_at] = line;
        push("final-step", changed);
    }
    let final_step = final_id.and_then(|id| step_line(&lines, id));
    if let Some(at) = final_step {
        if let Some(line) = shift_token(&lines[at], 2, true) {
            let mut changed = lines.clone();
            changed[at] = line;
            push("final-parent", changed);
        }
        let parent: Option<u64> = lines[at]
            .trim_start()
            .split(' ')
            .nth(2)
            .and_then(|t| t.parse().ok());
        if let Some(parent_at) = parent.and_then(|id| step_line(&lines, id))
            && let Some(line) = flip_claim(&lines[parent_at])
        {
            let mut changed = lines.clone();
            changed[parent_at] = line;
            push("parent-claim", changed);
        }
    }
    if let Some(at) = lines
        .iter()
        .position(|line| line.trim_start().starts_with("(eq-factor "))
        && let Some(line) = flip_claim(&lines[at])
    {
        let mut changed = lines.clone();
        changed[at] = line;
        push("eq-factor-claim", changed);
    }
    if signed::certificate_version(certificate) == Some(9) {
        if let Some(at) = lines
            .iter()
            .position(|line| line.trim_start().starts_with("(define "))
            && let Some(line) = flip_claim(&lines[at])
        {
            let mut changed = lines.clone();
            changed[at] = line;
            push("definition", changed);
        }
        if let Some(at) = lines
            .iter()
            .position(|line| line.trim_start().starts_with("(component "))
            && let Some(line) = shift_token(&lines[at], 2, false)
        {
            let mut changed = lines.clone();
            changed[at] = line;
            push("component-definition", changed);
        }
        if let Some(at) = lines
            .iter()
            .position(|line| line.trim_start().starts_with("(split "))
        {
            let line = &lines[at];
            if let Some(open) = line.find("((") {
                let digits: String = line[open + 2..]
                    .chars()
                    .take_while(char::is_ascii_digit)
                    .collect();
                if let Ok(value) = digits.parse::<u64>() {
                    let mut changed = lines.clone();
                    changed[at] = format!(
                        "{}(({}{}",
                        &line[..open],
                        value + 1,
                        &line[open + 2 + digits.len()..]
                    );
                    push("split-part", changed);
                }
            }
        }
        // The last derived step before the final one that carries a split dependency loses it.
        let derived = |line: &str| {
            let rule = line.trim_start().split(' ').next().unwrap_or_default();
            !matches!(
                rule,
                "(component" | "(split" | "(input" | "(define" | "(final" | "(premises"
            ) && line.contains("(clause ")
        };
        if let Some(at) = lines[..final_at]
            .iter()
            .rposition(|line| derived(line) && line.contains("(pred "))
        {
            let line = &lines[at];
            let start = line.rfind("(clause ").unwrap_or(0);
            let claim = &line[start..];
            if let Some(offset) = claim
                .find(" (neg (pred ")
                .or_else(|| claim.find(" (pos (pred "))
            {
                let from = start + offset;
                let end = line[from..].find("))").map(|e| from + e + 2);
                if let Some(end) = end {
                    let mut changed = lines.clone();
                    changed[at] = format!("{}{}", &line[..from], &line[end..]);
                    push("dropped-dependency", changed);
                }
            }
        }
    }
}

/// Re-check accepted certificates of a finished matrix or evaluation run: the original must be accepted
/// again, and every deliberately corrupted copy must be refused. A version-9 certificate is also given to
/// the version-8 checker of its route, which must refuse it.
fn corrupt_mode(
    installed: &Path,
    library: &Path,
    membership: &Path,
    run_dir: &Path,
    labels: &[String],
    limit: usize,
    out: &Path,
) -> Result<(), String> {
    let bytes = fs::read(membership).map_err(|e| e.to_string())?;
    let digest = fang_hash::sha256_hex(&bytes);
    let expected = if digest == TRAIN_SHA256 {
        TRAIN_SHA256
    } else {
        VALIDATION_SHA256
    };
    let filenames = read_membership(membership, expected)?;
    fs::create_dir(out).map_err(|e| e.to_string())?;
    let mut rows = Vec::new();
    let mut failures = Vec::new();
    let (mut originals, mut refused, mut version8_refusals) = (0usize, 0usize, 0usize);
    for label in labels {
        let mut taken = 0usize;
        for filename in &filenames {
            if taken >= limit {
                break;
            }
            let cell = run_dir.join("cells").join(filename).join(label);
            let Ok(result) = load(&cell.join("result.json")) else {
                continue;
            };
            if result.get("checked_task").and_then(Value::as_bool) != Some(true) {
                continue;
            }
            taken += 1;
            let original = fs::read(cell.join("candidate.fang")).map_err(|e| e.to_string())?;
            let base = out.join(format!("{label}-{filename}"));
            fs::create_dir(&base).map_err(|e| e.to_string())?;
            let top = library.join("Problems").join(&filename[..3]).join(filename);
            let input = prepare(&top, library, &base.join("capture"), installed)?;
            let version = signed::certificate_version(&original);
            let mut cases: Vec<(String, Vec<u8>, bool, bool)> = vec![(
                "original".into(),
                original.clone(),
                true,
                version == Some(9),
            )];
            for (name, data) in corruptions(&original) {
                cases.push((name.into(), data, false, version == Some(9)));
            }
            if version == Some(9) {
                cases.push(("version-8-checker".into(), original.clone(), false, false));
            }
            for (name, data, expect_accept, split) in cases {
                let directory = base.join(&name);
                fs::create_dir(&directory).map_err(|e| e.to_string())?;
                let certificate = Snapshot::create(&directory.join("certificate.fang"), &data)
                    .map_err(|e| e.reason())?;
                let command = checker_command_for(installed, &input, &certificate, split);
                let mut sup = supervisor(CHECK_SECONDS)?;
                let output = stage_input(&mut sup, &directory, "checker", &command, None)?;
                let accepted = checker_accepted(&input, &output).unwrap_or(false)
                    && output.record.exit_code == Some(0);
                let mut row = Object::new();
                row.set("strategy", label.as_str());
                row.set("filename", filename.as_str());
                row.set("route", input.route);
                row.set("certificate_version", version.unwrap_or(0));
                row.set("case", name.as_str());
                row.set("checker_split", split);
                row.set("certificate_sha256", certificate.sha256.as_str());
                row.set("exit_code", code_number(output.record.exit_code));
                row.set(
                    "stderr_first_line",
                    String::from_utf8_lossy(&output.stderr)
                        .lines()
                        .next()
                        .unwrap_or_default(),
                );
                row.set("accepted", accepted);
                row.set("expected_accepted", expect_accept);
                if accepted != expect_accept {
                    failures.push(format!("{label}/{filename}/{name}"));
                } else if expect_accept {
                    originals += 1;
                } else if name == "version-8-checker" {
                    version8_refusals += 1;
                } else {
                    refused += 1;
                }
                rows.push(Value::Object(row));
            }
        }
    }
    save(&out.join("results.json"), Value::Array(rows))?;
    let summary = format!(
        "originals_accepted\t{originals}\ncorrupted_refused\t{refused}\nversion8_checker_refusals\t{version8_refusals}\nunexpected\t{}\n",
        failures.len()
    );
    fs::write(out.join("summary.tsv"), &summary).map_err(|e| e.to_string())?;
    print!("{summary}");
    if failures.is_empty() {
        Ok(())
    } else {
        Err(format!("unexpected checker outcomes: {failures:?}"))
    }
}

fn code_number(code: Option<i32>) -> i64 {
    code.map(i64::from).unwrap_or(-1)
}

fn single_slice(strategy: &Strategy) -> String {
    format!("1/{}", strategy.settings)
}

/// A retained certificate that uses splitting and equality factoring, checked on every route.
fn split_self_test(installed: &Path, out: &Path) -> Result<(), String> {
    fs::create_dir(out).map_err(|error| error.to_string())?;
    fs::create_dir(out.join("Axioms")).map_err(|error| error.to_string())?;
    let premises = concat!(
        "cnf(factor,axiom,(f(X)=a | f(Y)=b | r(X,Y))).\n",
        "cnf(equal,axiom,a=b).\ncnf(negative,axiom,f(c)!=b).\n",
        "cnf(q,axiom,~q(d)).\ncnf(r,axiom,(~r(U,V)|q(Z))).\n"
    );
    fs::write(out.join("Axioms/split.ax"), premises).map_err(|error| error.to_string())?;
    for (name, body, route) in [
        ("single", premises.to_owned(), "single"),
        (
            "bundle",
            "include('Axioms/split.ax').\n".to_owned(),
            "bundle",
        ),
        (
            "goal",
            format!("{premises}fof(goal,conjecture,$false).\n"),
            "signed-single",
        ),
        (
            "cited",
            "include('Axioms/split.ax').\nfof(goal,conjecture,$false).\n".to_owned(),
            "signed-bundle",
        ),
    ] {
        let top = out.join(format!("{name}.p"));
        fs::write(&top, body).map_err(|error| error.to_string())?;
        let input = prepare(&top, out, &out.join(format!("{name}-capture")), installed)?;
        if input.route != route {
            return Err(format!("wrong split control route: {name}"));
        }
        let row = attempt(
            installed,
            &input,
            &out.join(format!("{name}-split")),
            "split-ef",
            "1/step1,avatar:on,equality_factoring:on,given_limit:500",
            5,
        )?;
        if row.get("checked_task").and_then(Value::as_bool) != Some(true)
            || row.get("certificate_version").and_then(Value::as_u64) != Some(9)
        {
            return Err(format!("split control failed: {name}"));
        }
        let proof = fs::read_to_string(out.join(format!("{name}-split/candidate.fang")))
            .map_err(|error| error.to_string())?;
        if !proof.contains("(eq-factor ") || !proof.contains("(split ") {
            return Err(format!("split control lost the required rules: {name}"));
        }
    }
    println!(
        "PASS: four version-9 routes retain splitting and equality factoring and pass checking"
    );
    Ok(())
}

/// Every strategy must check a small task on each of the four producer routes, and the checker must refuse
/// a corrupted certificate on each route.
fn self_test(installed: &Path, strategies: &[Strategy], out: &Path) -> Result<(), String> {
    fs::create_dir(out).map_err(|e| e.to_string())?;
    fs::create_dir(out.join("Axioms")).map_err(|e| e.to_string())?;
    fs::write(out.join("Axioms/control.ax"), "fof(a,axiom,p(a)).\n").map_err(|e| e.to_string())?;
    let mut checked = 0;
    for (name, text, expected_route) in [
        (
            "inputs",
            "cnf(a,axiom,p(a)).\ncnf(b,axiom,~p(a)).\n",
            "single",
        ),
        (
            "goal",
            "fof(a,axiom,p(a)).\nfof(g,conjecture,p(a)).\n",
            "signed-single",
        ),
        (
            "bundle",
            "include('Axioms/control.ax').\nfof(b,axiom,~p(a)).\n",
            "bundle",
        ),
        (
            "signed-bundle",
            "include('Axioms/control.ax').\nfof(g,conjecture,p(a)).\n",
            "signed-bundle",
        ),
        ("objects", "fof(a,axiom,\"one\" = \"two\").\n", "bundle"),
    ] {
        let top = out.join(format!("{name}.p"));
        fs::write(&top, text).map_err(|e| e.to_string())?;
        let input = prepare(&top, out, &out.join(format!("{name}-capture")), installed)?;
        if input.route != expected_route {
            return Err(format!("wrong route: {name}: {}", input.route));
        }
        for strategy in strategies {
            let row = attempt(
                installed,
                &input,
                &out.join(format!("{name}-{}", strategy.name)),
                &strategy.name,
                &single_slice(strategy),
                2,
            )?;
            if row.get("checked_task").and_then(Value::as_bool) != Some(true) {
                return Err(format!("positive control failed: {name}/{}", strategy.name));
            }
            checked += 1;
        }
        corruption_control(installed, &input, &out.join(format!("{name}-corruption")))?;
    }
    println!(
        "PASS: {checked} checked task controls across four routes and five corrupted-certificate rejections"
    );
    Ok(())
}

/// The plan written by the parent and compared on resume: inputs, binaries and parameters.
fn plan(mode: &str, run: &Run, filenames: &[String]) -> Result<Value, String> {
    let mut binaries = Object::new();
    for name in BINARIES {
        let bytes =
            fs::read(run.installed.join("bin").join(name)).map_err(|e| format!("{name}: {e}"))?;
        binaries.set(name, fang_hash::sha256_hex(&bytes));
    }
    let membership_bytes = fs::read(&run.membership).map_err(|e| e.to_string())?;
    let mut object = Object::new();
    object.set("schema", "fang-v4-schedule-plan-v2");
    let executable = std::env::current_exe().map_err(|error| error.to_string())?;
    let executable_bytes = fs::read(&executable).map_err(|error| error.to_string())?;
    object.set("harness_sha256", fang_hash::sha256_hex(&executable_bytes));
    object.set("mode", mode);
    object.set("installation", run.installed.display().to_string());
    object.set("binaries", Value::Object(binaries));
    object.set("library", run.library.display().to_string());
    object.set(
        "membership_sha256",
        fang_hash::sha256_hex(&membership_bytes),
    );
    object.set("inputs", filenames.len());
    object.set(
        "strategies",
        Value::Array(
            run.strategies
                .iter()
                .map(|s| {
                    let mut row = Object::new();
                    row.set("name", s.name.as_str());
                    row.set("settings", s.settings.as_str());
                    Value::Object(row)
                })
                .collect(),
        ),
    );
    object.set("producer_seconds", run.seconds);
    object.set("check_seconds", CHECK_SECONDS);
    object.set("producer_memory_mib", PRODUCER_MEMORY_MIB);
    object.set("shards", run.shards);
    object.set("whole_problem_result", false);
    Ok(Value::Object(object))
}

struct Run {
    installed: PathBuf,
    library: PathBuf,
    membership: PathBuf,
    strategies: Vec<Strategy>,
    seconds: u64,
    shards: usize,
    out: PathBuf,
    /// Rows are whole schedules (evaluation), not single strategies (training matrix).
    portfolios: bool,
}

/// Run one shard: the inputs at positions `index`, `index + shards`, ... Finished inputs are skipped; an
/// unfinished input directory is kept under a new name and the input is run again.
fn shard(run: &Run, filenames: &[String], index: usize) -> Result<(), String> {
    let cells = run.out.join("cells");
    fs::create_dir_all(&cells).map_err(|e| e.to_string())?;
    for (position, filename) in filenames.iter().enumerate() {
        if position % run.shards != index {
            continue;
        }
        let directory = cells.join(filename);
        if directory.join("done.json").exists() {
            continue;
        }
        if directory.exists() {
            let mut attempt_number = 1;
            let kept = loop {
                let candidate = cells.join(format!("{filename}.unfinished-{attempt_number}"));
                if !candidate.exists() {
                    break candidate;
                }
                attempt_number += 1;
            };
            fs::rename(&directory, &kept).map_err(|e| e.to_string())?;
        }
        fs::create_dir(&directory).map_err(|e| e.to_string())?;
        let top = run
            .library
            .join("Problems")
            .join(&filename[..3])
            .join(filename);
        let input = prepare(
            &top,
            &run.library,
            &directory.join("capture"),
            &run.installed,
        );
        let mut rows = Vec::new();
        for strategy in &run.strategies {
            let row = match &input {
                Ok(input) => attempt(
                    &run.installed,
                    input,
                    &directory.join(&strategy.name),
                    &strategy.name,
                    &if run.portfolios {
                        strategy.settings.clone()
                    } else {
                        single_slice(strategy)
                    },
                    run.seconds,
                )?,
                Err(reason) => {
                    let mut row = Object::new();
                    row.set("strategy", strategy.name.as_str());
                    row.set("checked_task", false);
                    row.set("capture_error", reason.as_str());
                    row
                }
            };
            let mut row = row;
            row.set("filename", filename.as_str());
            rows.push(Value::Object(row));
        }
        save(&directory.join("done.json"), Value::Array(rows))?;
        println!("shard {index}: completed {filename}");
    }
    Ok(())
}

fn spawn_shards(arguments: &[String], shards: usize, out: &Path) -> Result<(), String> {
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut children = Vec::new();
    for index in 0..shards {
        let log =
            fs::File::create(out.join(format!("shard-{index}.log"))).map_err(|e| e.to_string())?;
        let errors = log.try_clone().map_err(|e| e.to_string())?;
        // Each shard leads its own process group, so its supervisor sees only its own stages.
        let child = Command::new(&exe)
            .arg("shard")
            .args(arguments)
            .arg(index.to_string())
            .stdout(log)
            .stderr(errors)
            .process_group(0)
            .spawn()
            .map_err(|e| e.to_string())?;
        children.push((index, child));
    }
    let mut failed = Vec::new();
    for (index, mut child) in children {
        let status = child.wait().map_err(|e| e.to_string())?;
        if !status.success() {
            failed.push(index);
        }
    }
    if failed.is_empty() {
        Ok(())
    } else {
        Err(format!(
            "shards failed: {failed:?}; rerun the same command to resume"
        ))
    }
}

/// Merge the finished inputs into `results.json` and per-strategy counts into `summary.tsv`.
fn merge(run: &Run, filenames: &[String]) -> Result<(), String> {
    let mut rows = Vec::new();
    for filename in filenames {
        let done = load(&run.out.join("cells").join(filename).join("done.json"))?;
        rows.extend(
            done.as_array()
                .ok_or("done.json is not an array")?
                .iter()
                .cloned(),
        );
    }
    let mut summary = String::from("strategy\tchecked_tasks\n");
    for strategy in &run.strategies {
        let count = rows
            .iter()
            .filter(|row| {
                row.get("strategy").and_then(Value::as_str) == Some(strategy.name.as_str())
                    && row.get("checked_task").and_then(Value::as_bool) == Some(true)
            })
            .count();
        summary.push_str(&format!("{}\t{count}\n", strategy.name));
    }
    let union = filenames
        .iter()
        .filter(|f| {
            rows.iter().any(|row| {
                row.get("filename").and_then(Value::as_str) == Some(f.as_str())
                    && row.get("checked_task").and_then(Value::as_bool) == Some(true)
            })
        })
        .count();
    summary.push_str(&format!("union\t{union}\n"));
    fs::write(run.out.join("summary.tsv"), &summary).map_err(|e| e.to_string())?;
    save(&run.out.join("results.json"), Value::Array(rows))?;
    print!("{summary}");
    Ok(())
}

/// Start or resume a sharded run. A new run needs a missing output directory; a resumed run needs the
/// same plan as the one recorded.
fn sharded(mode: &str, run: &Run, expected: &str, arguments: &[String]) -> Result<(), String> {
    let filenames = read_membership(&run.membership, expected)?;
    let plan = plan(mode, run, &filenames)?;
    let plan_path = run.out.join("plan.json");
    if run.out.exists() {
        let recorded = load(&plan_path)?;
        let same = fang_json::dumps(&recorded, &Default::default())
            == fang_json::dumps(&plan, &Default::default());
        if !same {
            return Err(
                "output exists with a different plan; choose a new output directory".into(),
            );
        }
    } else {
        fs::create_dir(&run.out).map_err(|e| e.to_string())?;
        save(&plan_path, plan)?;
    }
    spawn_shards(arguments, run.shards, &run.out)?;
    merge(run, &filenames)
}

/// Proof times from a matrix's `results.json`, in the strategy file's order.
fn read_matrix(results: &Path, strategies: &[Strategy]) -> Result<select::Matrix, String> {
    let rows = load(results)?;
    let rows = rows.as_array().ok_or("results.json is not an array")?;
    let mut problems: Vec<String> = Vec::new();
    for row in rows {
        let name = row
            .get("filename")
            .and_then(Value::as_str)
            .ok_or("row without filename")?;
        if !problems.iter().any(|p| p == name) {
            problems.push(name.to_owned());
        }
    }
    let mut times = vec![vec![None; strategies.len()]; problems.len()];
    for row in rows {
        let name = row
            .get("filename")
            .and_then(Value::as_str)
            .unwrap_or_default();
        let strategy = row
            .get("strategy")
            .and_then(Value::as_str)
            .unwrap_or_default();
        let (Some(p), Some(s)) = (
            problems.iter().position(|x| x == name),
            strategies.iter().position(|x| x.name == strategy),
        ) else {
            continue;
        };
        if row.get("checked_task").and_then(Value::as_bool) == Some(true) {
            let ms = row
                .get("search_ms")
                .and_then(Value::as_u64)
                .ok_or_else(|| format!("checked row without search_ms: {name}/{strategy}"))?;
            times[p][s] = Some(ms as f64 / 1000.0);
        }
    }
    Ok(select::Matrix {
        problems,
        strategies: strategies.iter().map(|s| s.name.clone()).collect(),
        times,
    })
}

fn number(text: &str, what: &str) -> Result<f64, String> {
    text.parse::<f64>()
        .ok()
        .filter(|x| x.is_finite() && *x > 0.0)
        .ok_or_else(|| format!("{what} must be a positive number"))
}

/// Select a schedule on the training matrix and write it with its simulated training outcome.
/// Paired comparison of measured rows (matrix or evaluation): for each row label, checked tasks, and on the
/// tasks that label and the first label both check, the summed search and producer wall seconds of each.
fn compare_mode(results: &Path) -> Result<(), String> {
    let rows = load(results)?;
    let rows = rows.as_array().ok_or("results.json is not an array")?;
    let mut labels: Vec<String> = Vec::new();
    let mut cells: Vec<(String, String, f64, f64)> = Vec::new();
    for row in rows {
        let label = row
            .get("strategy")
            .and_then(Value::as_str)
            .ok_or("row without strategy")?;
        if !labels.iter().any(|l| l == label) {
            labels.push(label.to_owned());
        }
        if row.get("checked_task").and_then(Value::as_bool) != Some(true) {
            continue;
        }
        let file = row
            .get("filename")
            .and_then(Value::as_str)
            .ok_or("row without filename")?;
        let search = row
            .get("search_ms")
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("checked row without search_ms: {file}/{label}"))?
            as f64
            / 1000.0;
        let wall = row
            .get("producer_wall_seconds")
            .and_then(Value::as_f64)
            .ok_or_else(|| format!("checked row without producer wall time: {file}/{label}"))?;
        cells.push((label.to_owned(), file.to_owned(), search, wall));
    }
    let Some(reference) = labels.first().cloned() else {
        return Err("no rows".into());
    };
    let find = |label: &str, file: &str| {
        cells
            .iter()
            .find(|(l, f, _, _)| l == label && f == file)
            .map(|(_, _, s, w)| (*s, *w))
    };
    println!("label\tchecked\tcommon_with_first\tsearch_s\tfirst_search_s\twall_s\tfirst_wall_s");
    for label in &labels {
        let checked = cells.iter().filter(|(l, _, _, _)| l == label).count();
        let (mut n, mut s, mut s0, mut w, mut w0) = (0, 0.0, 0.0, 0.0, 0.0);
        for (l, file, search, wall) in &cells {
            if l != label {
                continue;
            }
            if let Some((search0, wall0)) = find(&reference, file) {
                n += 1;
                s += search;
                s0 += search0;
                w += wall;
                w0 += wall0;
            }
        }
        println!("{label}\t{checked}\t{n}\t{s:.2}\t{s0:.2}\t{w:.2}\t{w0:.2}");
    }
    Ok(())
}

/// Map a portfolio string onto the matrix's strategies: each slice's settings must equal one strategy's.
fn parse_schedule(
    portfolio: &str,
    strategies: &[Strategy],
    budget: f64,
) -> Result<Vec<select::Slice>, String> {
    let mut parts = Vec::new();
    for slice in portfolio.split(';') {
        let (share, settings) = slice
            .split_once('/')
            .ok_or_else(|| format!("slice without a share: {slice}"))?;
        let share: f64 = share.parse().map_err(|_| format!("bad share in {slice}"))?;
        let strategy = strategies
            .iter()
            .position(|s| s.settings == settings)
            .ok_or_else(|| format!("no strategy in the matrix has the settings {settings}"))?;
        parts.push((strategy, share));
    }
    let total: f64 = parts.iter().map(|(_, share)| share).sum();
    if total <= 0.0 {
        return Err("schedule has no shares".into());
    }
    Ok(parts
        .into_iter()
        .map(|(strategy, share)| select::Slice {
            strategy,
            seconds: budget * share / total,
        })
        .collect())
}

/// Replay each listed schedule on the recorded matrix: tasks proved and total time on proved tasks.
fn simulate_mode(
    results: &Path,
    strategies: &[Strategy],
    schedules: &[Strategy],
    budget: f64,
    margin: f64,
) -> Result<(), String> {
    let matrix = read_matrix(results, strategies)?;
    println!("schedule\tproved\tseconds_on_proved\tproved_by_both_with_first");
    let mut first: Option<Vec<Option<f64>>> = None;
    for schedule in schedules {
        let slices = parse_schedule(&schedule.settings, strategies, budget)?;
        let simulated = select::simulate(&matrix, &slices, margin);
        let proved = simulated.iter().filter(|t| t.is_some()).count();
        let seconds: f64 = simulated.iter().flatten().sum();
        let shared = match &first {
            Some(reference) => {
                let both: Vec<(f64, f64)> = reference
                    .iter()
                    .zip(&simulated)
                    .filter_map(|(a, b)| Some(((*a)?, (*b)?)))
                    .collect();
                format!(
                    "{} tasks: {:.1} s against {:.1} s",
                    both.len(),
                    both.iter().map(|(_, b)| b).sum::<f64>(),
                    both.iter().map(|(a, _)| a).sum::<f64>()
                )
            }
            None => "reference".to_string(),
        };
        println!("{}\t{proved}\t{seconds:.1}\t{shared}", schedule.name);
        if first.is_none() {
            first = Some(simulated);
        }
    }
    Ok(())
}

fn select_mode(
    results: &Path,
    strategies: &[Strategy],
    budget: f64,
    margin: f64,
    min_slice: f64,
    total_shares: u32,
    out: &Path,
) -> Result<(), String> {
    let matrix = read_matrix(results, strategies)?;
    let chosen = select::greedy(&matrix, budget, margin, min_slice);
    let stretched = select::stretch(&chosen, budget);
    let shares = select::shares(&stretched, total_shares);
    let portfolio = stretched
        .iter()
        .zip(&shares)
        .map(|(slice, share)| format!("{share}/{}", strategies[slice.strategy].settings))
        .collect::<Vec<_>>()
        .join(";");
    let simulated = select::simulate(&matrix, &stretched, margin);
    let solved = simulated.iter().filter(|t| t.is_some()).count();
    let seconds: f64 = simulated.iter().flatten().sum();
    let mut object = Object::new();
    object.set("schema", "fang-v4-schedule-selection-v1");
    object.set(
        "results_sha256",
        fang_hash::sha256_hex(&fs::read(results).map_err(|e| e.to_string())?),
    );
    object.set("budget_seconds", budget);
    object.set("margin", margin);
    object.set("min_slice_seconds", min_slice);
    object.set("total_shares", total_shares);
    object.set(
        "slices",
        Value::Array(
            stretched
                .iter()
                .zip(&chosen)
                .zip(&shares)
                .map(|((slice, raw), share)| {
                    let mut row = Object::new();
                    row.set("strategy", strategies[slice.strategy].name.as_str());
                    row.set("selected_seconds", raw.seconds);
                    row.set("stretched_seconds", slice.seconds);
                    row.set("share", *share);
                    Value::Object(row)
                })
                .collect(),
        ),
    );
    object.set("portfolio", portfolio.as_str());
    object.set("training_problems", matrix.problems.len());
    object.set("training_tasks_proved_in_replay", solved);
    object.set("training_replay_seconds_on_proved", seconds);
    object.set(
        "note",
        "Replay of recorded single-strategy times on the training list; not a measured schedule run.",
    );
    fs::create_dir(out).map_err(|e| e.to_string())?;
    save(&out.join("selection.json"), Value::Object(object))?;
    println!("{portfolio}");
    println!(
        "replayed training tasks proved: {solved} of {}",
        matrix.problems.len()
    );
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let parse_run = |a: &[String], portfolios: bool| -> Result<Run, String> {
        Ok(Run {
            installed: a[0].clone().into(),
            library: a[1].clone().into(),
            membership: a[2].clone().into(),
            strategies: read_rows(Path::new(&a[3]), portfolios)?,
            seconds: a[4].parse().map_err(|_| "SECONDS must be a whole number")?,
            shards: a[5]
                .parse()
                .ok()
                .filter(|n| (1..=32).contains(n))
                .ok_or("SHARDS must be 1 to 32")?,
            out: a[6].clone().into(),
            portfolios,
        })
    };
    match args.as_slice() {
        [mode, installed, out] if mode == "split-self-test" => {
            split_self_test(Path::new(installed), Path::new(out))
        }
        [mode, installed, strategies, out] if mode == "self-test" => self_test(
            Path::new(installed),
            &read_strategies(Path::new(strategies))?,
            Path::new(out),
        ),
        [mode, rest @ ..] if mode == "matrix" && rest.len() == 7 => {
            sharded("matrix", &parse_run(rest, false)?, TRAIN_SHA256, rest)
        }
        [mode, rest @ ..] if mode == "evaluate" && rest.len() == 7 => {
            // The schedules file holds the schedules to compare, one portfolio per row.
            sharded("evaluate", &parse_run(rest, true)?, VALIDATION_SHA256, rest)
        }
        [mode, rest @ ..] if mode == "shard" && rest.len() == 8 => {
            let evaluate = load(&Path::new(&rest[6]).join("plan.json"))?
                .get("mode")
                .and_then(Value::as_str)
                == Some("evaluate");
            let run = parse_run(&rest[..7], evaluate)?;
            let expected = if evaluate {
                VALIDATION_SHA256
            } else {
                TRAIN_SHA256
            };
            let filenames = read_membership(&run.membership, expected)?;
            let index: usize = rest[7].parse().map_err(|_| "bad shard index")?;
            shard(&run, &filenames, index)
        }
        [
            mode,
            results,
            strategies,
            budget,
            margin,
            min_slice,
            shares,
            out,
        ] if mode == "select" => select_mode(
            Path::new(results),
            &read_strategies(Path::new(strategies))?,
            number(budget, "BUDGET")?,
            number(margin, "MARGIN")?,
            number(min_slice, "MIN_SLICE")?,
            shares
                .parse()
                .ok()
                .filter(|n| *n >= 1)
                .ok_or("SHARES must be positive")?,
            Path::new(out),
        ),
        [mode, results, strategies, schedules, budget, margin] if mode == "simulate" => {
            simulate_mode(
                Path::new(results),
                &read_strategies(Path::new(strategies))?,
                &read_rows(Path::new(schedules), true)?,
                number(budget, "BUDGET")?,
                number(margin, "MARGIN")?,
            )
        }
        [mode, results] if mode == "compare" => compare_mode(Path::new(results)),
        [
            mode,
            installed,
            library,
            membership,
            run_dir,
            labels,
            limit,
            out,
        ] if mode == "corrupt" => corrupt_mode(
            Path::new(installed),
            Path::new(library),
            Path::new(membership),
            Path::new(run_dir),
            &labels.split(',').map(str::to_owned).collect::<Vec<_>>(),
            limit.parse().map_err(|_| "LIMIT must be a whole number")?,
            Path::new(out),
        ),
        _ => Err(concat!(
            "usage:\n",
            "  split-self-test INSTALL OUT\n",
            "  self-test INSTALL STRATEGIES OUT\n",
            "  matrix INSTALL LIBRARY TRAIN_TSV STRATEGIES SECONDS SHARDS OUT\n",
            "  evaluate INSTALL LIBRARY VALIDATION_TSV SCHEDULES SECONDS SHARDS OUT\n",
            "  select RESULTS_JSON STRATEGIES BUDGET MARGIN MIN_SLICE SHARES OUT\n",
            "  simulate RESULTS_JSON STRATEGIES SCHEDULES BUDGET MARGIN\n",
            "  compare RESULTS_JSON\n",
            "  corrupt INSTALL LIBRARY MEMBERSHIP_TSV RUN_DIR LABELS LIMIT OUT"
        )
        .into()),
    }
}

fn main() {
    if let Err(error) = run() {
        eprintln!("{error}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SPLIT_TEXT: &str = concat!(
        "(fang-proof 9\n",
        "  (preprocessing expanded-fof-equality-skolem-distributive-v1)\n",
        "  (definitions\n",
        "    (define 0 (clause (pos (pred 5)))))\n",
        "  (input 0 0)\n",
        "  (component 1 0 pos (clause (pos (pred 5)) (neg (pred 0))))\n",
        "  (split 2 0 ((0 pos (lits 0))) (clause (pos (pred 0))))\n",
        "  (resolve 3 2 0 1 1 (subst) (clause (pos (pred 5))))\n",
        "  (eq-factor 4 3 (clause (pos (eq (f 0) (f 1)))))\n",
        "  (resolve 5 3 0 0 0 (subst) (clause))\n",
        "  (final 5))\n"
    );

    #[test]
    fn every_corruption_changes_the_text_where_intended() {
        let all = corruptions(SPLIT_TEXT.as_bytes());
        let names: Vec<&str> = all.iter().map(|(name, _)| *name).collect();
        assert_eq!(
            names,
            [
                "garbage",
                "truncated",
                "final-step",
                "final-parent",
                "parent-claim",
                "eq-factor-claim",
                "definition",
                "component-definition",
                "split-part",
                "dropped-dependency"
            ]
        );
        let text = |name: &str| {
            String::from_utf8(all.iter().find(|(n, _)| *n == name).unwrap().1.clone()).unwrap()
        };
        assert!(text("final-step").contains("  (final 4))\n"));
        assert!(text("final-parent").contains("  (resolve 5 2 0 0 0 (subst) (clause))\n"));
        assert!(
            text("parent-claim")
                .contains("  (resolve 3 2 0 1 1 (subst) (clause (neg (pred 5))))\n")
        );
        assert!(text("eq-factor-claim").contains("(eq-factor 4 3 (clause (neg (eq"));
        assert!(text("definition").contains("(define 0 (clause (neg (pred 5)))))"));
        assert!(text("component-definition").contains("(component 1 1 pos"));
        assert!(text("split-part").contains("(split 2 0 ((1 pos (lits 0)))"));
        assert!(text("dropped-dependency").contains("  (resolve 3 2 0 1 1 (subst) (clause))\n"));
        assert!(!text("truncated").contains("(final"));
        for (_, bytes) in &all {
            assert_ne!(bytes.as_slice(), SPLIT_TEXT.as_bytes());
        }
        let version8 = SPLIT_TEXT.replace("(fang-proof 9", "(fang-proof 8");
        let names: Vec<&str> = corruptions(version8.as_bytes())
            .iter()
            .map(|(name, _)| *name)
            .collect();
        assert_eq!(
            names,
            [
                "garbage",
                "truncated",
                "final-step",
                "final-parent",
                "parent-claim",
                "eq-factor-claim"
            ]
        );
    }

    #[test]
    fn a_checked_task_must_match_the_selected_goal_identity() {
        assert!(is_expected(Some(Checked::Inputs), None));
        assert!(is_expected(Some(Checked::Goal((2, 4))), Some((2, 4))));
        assert!(!is_expected(Some(Checked::Inputs), Some((2, 4))));
        assert!(!is_expected(Some(Checked::Goal((2, 5))), Some((2, 4))));
        assert!(!is_expected(Some(Checked::Rejected("no".into())), None));
        assert!(!is_expected(None, None));
    }

    #[test]
    fn strategy_rows_are_validated() {
        let dir = std::env::temp_dir().join(format!("fang-schedule-test-{}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        let good = dir.join("good.tsv");
        fs::write(
            &good,
            "name\tsettings\nL\tstep5,index:on\nN\tstep5,selection:none\n",
        )
        .unwrap();
        assert_eq!(read_strategies(&good).unwrap().len(), 2);
        for bad in [
            "name\tsettings\nL\tstep5;index:on\n",
            "name\tsettings\nL\t1/step5\n",
            "name\tsettings\nL\tstep5\nL\tstep5\n",
            "wrong\theader\nL\tstep5\n",
            "name\tsettings\n",
        ] {
            let path = dir.join("bad.tsv");
            fs::write(&path, bad).unwrap();
            assert!(read_strategies(&path).is_err(), "{bad}");
        }
        fs::remove_dir_all(&dir).unwrap();
    }
}
