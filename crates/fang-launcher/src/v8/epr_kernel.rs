// Preparatory EPR kernel boundary. Routing is enabled only after installed policy qualification.
use super::run::{Run, failure, record_object};
use super::signed::{self, BundleFile, Listing};
use fang_json::{Object, Value};
use fang_supervisor::{Fault, Snapshot, Status};
use std::ffi::OsString;
use std::path::Path;

pub fn installation_records(
    section: &Object,
) -> Result<fang_epr_runtime::installation::Records, String> {
    crate::capability::check_epr_kernel_section(section)?;
    section
        .iter()
        .map(|(name, value)| {
            let pin = value.as_object().ok_or("EPR record is not an object")?;
            let path = pin
                .get("path")
                .and_then(Value::as_str)
                .ok_or("missing EPR path")?;
            let sha = pin
                .get("sha256")
                .and_then(Value::as_str)
                .ok_or("missing EPR sha256")?;
            Ok((name.to_owned(), (path.into(), sha.to_owned())))
        })
        .collect()
}

/// The producer flag that keeps the kernel route on full groundings within the static bounds. Its
/// generator and checking budget are qualified only on such certificates; an input over the bounds
/// is classified as not EPR, as before model-guided instantiation existed.
pub const STATIC_BOUNDS: &str = "--static-bounds";

/// A wrapper refusal that reports a limit in one of the forms of `fang_epr_runtime::outcome`: the
/// command budget, a stage's time limit, a limit Lean or the generator stopped at, or a size limit
/// of a file a stage writes or the wrapper reads. The kernel check stopped and rejected nothing. Exactly
/// one stderr line, exit 1 and no stdout; anything else, every rejection included, is not a limit.
pub fn budget_stop(code: Option<i32>, stdout: &[u8], stderr: &[u8]) -> Option<(Status, String)> {
    if code != Some(1) || !stdout.is_empty() {
        return None;
    }
    let line = std::str::from_utf8(stderr.strip_suffix(b"\n")?).ok()?;
    if line.contains(['\n', '\r']) || !line.chars().all(|c| (' '..='~').contains(&c)) {
        return None;
    }
    let reason = line.strip_prefix("refused: ")?;
    let status = match fang_epr_runtime::outcome::limit(reason)? {
        fang_epr_runtime::outcome::Limit::Time => Status::Timeout,
        fang_epr_runtime::outcome::Limit::Resource => Status::ResourceOut,
    };
    Some((status, reason.to_string()))
}

/// Memory of the command budget kept for the launcher's own processes, the outer guard and the
/// worker, which share the command cgroup with the wrapper's slice. The wrapper's slice is limited
/// to the rest, so the wrapper's stages reach their limits before the command cgroup does. On the
/// four positive kernel cases the launcher's scope held at most 32.1 MiB while a wrapper stage ran
/// (24.4 MiB anonymous) and 59.0 MiB over a whole run, page cache included.
pub const LAUNCHER_RESERVE_MIB: u64 = 64;

/// The listing selects work only. A positive SZS status always comes from the wrapper's verified claim.
pub fn pipeline(
    run: &mut Run,
    files: &[BundleFile],
    signed_route: bool,
) -> Result<Option<(String, String)>, Fault> {
    let reject = |message: String| failure(Status::Error, message, "epr-kernel");
    if signed::assumption_count(files) > 0 {
        return Err(failure(
            Status::Inappropriate,
            "EPR kernel checking does not support assumption roles; no fallback was performed",
            "epr-kernel",
        ));
    }
    let section = run
        .capability
        .section("epr_kernel")
        .ok_or_else(|| reject("missing EPR kernel installation".into()))?;
    let pins = installation_records(section).map_err(reject)?;
    let paths: Vec<_> = pins.values().map(|p| p.0.clone()).collect();
    run.verify(&paths.iter().map(|p| p.as_path()).collect::<Vec<_>>())?;
    // The same admission as the installer: a fixture's synthetic review is refused here too.
    fang_epr_runtime::installation::admit(&pins).map_err(reject)?;
    let owner = run
        .command_lifetime
        .as_ref()
        .ok_or_else(|| reject("EPR kernel needs the aggregate command cgroup".into()))?
        .owner();
    let mut snapshots = Vec::new();
    let mut triples = Vec::new();
    let mut inputs = Vec::new();
    for (index, file) in files.iter().enumerate() {
        let snapshot = Snapshot::create(
            &run.root.join(format!("epr-kernel-input-{index}.p")),
            &file.data,
        )?;
        triples.extend([
            OsString::from(&file.root),
            OsString::from(&file.path),
            snapshot.argument().as_os_str().to_owned(),
        ]);
        let mut input = Object::new();
        input.set("root", file.root.as_str());
        input.set("path", file.path.as_str());
        input.set("sha256", snapshot.sha256.as_str());
        inputs.push(Value::Object(input));
        snapshots.push(snapshot);
    }
    let mut provenance = Object::new();
    provenance.set("inputs", Value::Array(inputs));
    provenance.set("tasks", Value::Array(Vec::new()));
    provenance.set("policy_sha256", pins["policy"].1.as_str());
    provenance.set("inventory_sha256", pins["inventory"].1.as_str());
    provenance.set("owner_scope", owner.scope.as_str());
    provenance.set("owner_slice", owner.slice.as_str());
    run.manifest
        .set("epr_kernel", Value::Object(provenance.clone()));
    let listed = if signed_route {
        let lister = run.binary("signed", "producer");
        if lister.as_os_str().is_empty() {
            return Err(failure(
                Status::Inappropriate,
                "EPR kernel goal listing is not installed",
                "epr-kernel",
            ));
        }
        let mut args = vec![lister.into_os_string(), "--goals".into()];
        args.extend(triples.iter().cloned());
        let out = run.stage(
            "epr-kernel-goals",
            &args,
            &run.root.join("epr-kernel-goals"),
            None,
            Some(4096),
        )?;
        match signed::producer_listing(&record_object(&out), &out.stdout, &out.stderr)
            .map_err(|e| reject(e.0))?
        {
            Listing::Listed(items) => items,
            Listing::Rejected(status) => {
                return Err(failure(
                    Status::Inappropriate,
                    format!("EPR goal listing refused: {status}; no compiled fallback"),
                    "epr-kernel",
                ));
            }
        }
    } else {
        Vec::new()
    };
    let selections: Vec<_> = if listed.is_empty() {
        vec![(None, vec![OsString::from("--inputs")])]
    } else {
        (0..listed.len())
            .map(|i| (Some(i), vec!["--goal".into(), i.to_string().into()]))
            .collect()
    };
    for (at, (index, selection)) in selections.iter().enumerate() {
        let mut args = vec![
            pins["producer"].0.clone().into_os_string(),
            "--classify".into(),
            STATIC_BOUNDS.into(),
        ];
        args.extend(selection.iter().cloned());
        args.extend(triples.iter().cloned());
        let name = format!("epr-kernel-classify-{at}");
        let out = run.stage(&name, &args, &run.root.join(&name), None, Some(4096))?;
        match super::epr::classification(out.record.exit_code, &out.stdout, &out.stderr)
            .map_err(reject)?
        {
            super::epr::Class::Epr => {}
            super::epr::Class::Other(reason) => {
                provenance.set("outcome", "not-epr");
                provenance.set("reason", reason);
                run.manifest.set("epr_kernel", Value::Object(provenance));
                return Ok(None);
            }
        }
        let seconds = run
            .supervisor
            .deadline()
            .saturating_duration_since(std::time::Instant::now())
            .as_secs_f64();
        if seconds < 10.0 {
            return Err(failure(
                Status::Timeout,
                "No EPR kernel budget remains",
                "epr-kernel",
            ));
        }
        let mut args = vec![
            pins["producer"].0.clone().into_os_string(),
            "--time-limit".into(),
            ((seconds - 5.0).floor() as u64).to_string().into(),
            STATIC_BOUNDS.into(),
        ];
        args.extend(selection.iter().cloned());
        args.extend(triples.iter().cloned());
        let name = format!("epr-kernel-produce-{at}");
        let out = run.stage(
            &name,
            &args,
            &run.root.join(&name),
            None,
            Some(run.args.max_certificate_bytes),
        )?;
        let produced = super::epr::producer_outcome(out.record.exit_code, &out.stdout, &out.stderr)
            .map_err(reject)?;
        if let super::epr::Produced::Refused(reason) = produced {
            return Err(failure(
                Status::GaveUp,
                format!("EPR producer refused: {reason}; no compiled fallback"),
                "epr-kernel",
            ));
        }
        if out.stdout.starts_with(b"(fang-proof 9") {
            return Err(reject(
                "Version-9 certificates are not supported by the EPR kernel".into(),
            ));
        }
        let request = match index {
            None => Request::Inputs,
            Some(_) if listed.len() == 1 && produced == super::epr::Produced::Proof => {
                Request::Theorem
            }
            Some(i) => Request::Goal(*i as u64),
        };
        let certificate = Snapshot::create(
            &run.root.join(format!("epr-kernel-certificate-{at}")),
            &out.stdout,
        )?;
        // The certificate is in its snapshot; the launcher does not hold it while the wrapper runs.
        drop(out);
        let left = run
            .supervisor
            .deadline()
            .saturating_duration_since(std::time::Instant::now())
            .as_secs_f64();
        let budget = Budget::remaining(left, run.args.memory_mib, LAUNCHER_RESERVE_MIB)
            .map_err(|(status, e)| failure(status, e, "epr-kernel"))?;
        let work = run.root.join(format!("epr-kernel-work-{at}"));
        let mut args = command(&CommandInput {
            wrapper: &pins["wrapper"].0,
            generator: &pins["generator"].0,
            inventory: &pins["inventory"].0,
            inventory_sha256: &pins["inventory"].1,
            certificate: certificate.argument(),
            work: &work,
            triples: &triples,
            request,
            budget,
        })
        .map_err(reject)?;
        args.splice(
            2..2,
            [
                "--owner-scope".into(),
                owner.scope.clone().into(),
                "--owner-slice".into(),
                owner.slice.clone().into(),
            ],
        );
        let name = format!("epr-kernel-check-{at}");
        // The wrapper reports its own outcome, its budget stops included. The command cgroup's
        // event counters also count the wrapper's events, so they are read only where the wrapper
        // reported nothing (it was killed) and before an acceptance is used (`run.confirm`): a
        // budget event never takes the place of a rejection the wrapper reported.
        let out = run.stage_own_outcome(&name, &args, &run.root.join(&name), None, Some(8192))?;
        if let Some((status, line)) = budget_stop(out.record.exit_code, &out.stdout, &out.stderr) {
            return Err(failure(
                status,
                format!("The EPR kernel stopped at its budget: {line}; no compiled fallback"),
                "epr-kernel",
            ));
        }
        if let Some(signal) = out
            .record
            .exit_code
            .filter(|code| *code < 0)
            .map(|code| -code)
        {
            // Killed with no report of its own: the command budget if a counter moved, then the
            // wrapper's deadline, else an error.
            run.command_budget_check()?;
            if fang_epr_runtime::outcome::deadline_stop(
                signal,
                out.stdout.is_empty(),
                out.record.elapsed_seconds,
                budget.wall_seconds,
            ) {
                return Err(failure(
                    Status::Timeout,
                    format!(
                        "The EPR kernel stopped at its budget: its {} s wall time ended (signal {signal}); no compiled fallback",
                        budget.wall_seconds
                    ),
                    "epr-kernel",
                ));
            }
            return Err(reject(format!(
                "the EPR kernel wrapper was killed by signal {signal}"
            )));
        }
        let accepted = accepted(out.record.exit_code, &out.stdout, &out.stderr, request)
            .map_err(|e| reject(format!("{e}: {}", super::run::first_line(&out.stderr))))?;
        match (&accepted.claim, index) {
            (
                Claim::GoalEntailed { file, item, .. } | Claim::GoalCountermodel { file, item, .. },
                Some(i),
            ) if listed[*i] != (*file, *item) => {
                return Err(reject("EPR kernel accepted another listed item".into()));
            }
            _ => {}
        }
        let mut sealed: Vec<_> = snapshots.iter().collect();
        sealed.push(&certificate);
        run.confirm(&sealed, "epr-kernel-accepted")?;
        let mut row = Object::new();
        row.set("certificate_sha256", certificate.sha256.as_str());
        row.set("verified_claim", format!("{:?}", accepted.claim));
        row.set(
            "axioms",
            Value::Array(
                accepted
                    .axioms
                    .iter()
                    .map(|s| Value::from(s.as_str()))
                    .collect(),
            ),
        );
        row.set("wrapper_sha256", pins["wrapper"].1.as_str());
        row.set("work", work.display().to_string());
        if let Some(Value::Array(rows)) = provenance.get_mut("tasks") {
            rows.push(Value::Object(row));
        }
        run.manifest
            .set("epr_kernel", Value::Object(provenance.clone()));
        if let Some(status) = accepted.claim.status() {
            return Ok(Some((status.into(),"The protected Lean kernel verifier accepted the claim over the captured input bytes".into())));
        }
    }
    Err(failure(
        Status::Inappropriate,
        "The EPR kernel verified individual goals but has no whole-file theorem for this bundle; no compiled fallback was performed",
        "epr-kernel",
    ))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Request {
    Inputs,
    Theorem,
    Goal(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    Unsatisfiable,
    Satisfiable,
    Theorem,
    GoalEntailed { index: u64, file: u64, item: u64 },
    GoalCountermodel { index: u64, file: u64, item: u64 },
}

impl Claim {
    pub fn status(&self) -> Option<&'static str> {
        match self {
            Self::Unsatisfiable => Some("Unsatisfiable"),
            Self::Satisfiable => Some("Satisfiable"),
            Self::Theorem => Some("Theorem"),
            Self::GoalCountermodel { .. } => Some("CounterSatisfiable"),
            Self::GoalEntailed { .. } => None,
        }
    }
}

#[derive(Debug, PartialEq)]
pub struct Accepted {
    pub claim: Claim,
    pub axioms: Vec<String>,
    pub seconds: [f64; 7],
}

fn natural(value: &str) -> Result<u64, String> {
    let parsed = value.parse::<u64>().map_err(|_| "invalid claim index")?;
    if parsed.to_string() != value {
        return Err("noncanonical claim index".into());
    }
    Ok(parsed)
}

pub fn accepted(
    code: Option<i32>,
    stdout: &[u8],
    stderr: &[u8],
    request: Request,
) -> Result<Accepted, String> {
    if code != Some(0) || !stderr.is_empty() || stdout.len() > 8192 {
        return Err("EPR kernel process did not accept cleanly".into());
    }
    let text = std::str::from_utf8(stdout).map_err(|_| "EPR kernel output is not UTF-8")?;
    let line = text
        .strip_suffix('\n')
        .filter(|s| !s.contains(['\n', '\r']))
        .ok_or("EPR kernel output is not one complete line")?;
    let fields: Vec<_> = line.split('\t').collect();
    if fields.len() != 11 || fields[0] != "accepted" {
        return Err("invalid EPR kernel acceptance fields".into());
    }
    let words: Vec<_> = fields[1].split(' ').collect();
    let claim = match (request, words.as_slice()) {
        (Request::Inputs, ["ByteUnsatisfiable"]) => Claim::Unsatisfiable,
        (Request::Inputs, ["ByteInputsSatisfiable"]) => Claim::Satisfiable,
        (Request::Theorem, ["ByteTheorem"]) => Claim::Theorem,
        (Request::Goal(expected), [kind, "goal", index, "item", file, item])
            if matches!(*kind, "GoalEntailed" | "GoalCountermodel") =>
        {
            let index = natural(index)?;
            if index != expected {
                return Err("EPR kernel accepted another goal".into());
            }
            let file = natural(file)?;
            let item = natural(item)?;
            if *kind == "GoalEntailed" {
                Claim::GoalEntailed { index, file, item }
            } else {
                Claim::GoalCountermodel { index, file, item }
            }
        }
        _ => return Err("EPR kernel claim differs from the requested task".into()),
    };
    if fields[2] != format!("szs {}", claim.status().unwrap_or("none")) {
        return Err("EPR kernel claim and SZS status disagree".into());
    }
    let axioms: Vec<String> = if fields[3].is_empty() {
        Vec::new()
    } else {
        fields[3].split(',').map(str::to_owned).collect()
    };
    let unique: std::collections::BTreeSet<_> = axioms.iter().collect();
    if unique.len() != axioms.len()
        || axioms
            .iter()
            .any(|a| !["propext", "Classical.choice", "Quot.sound"].contains(&a.as_str()))
    {
        return Err("EPR kernel acceptance names unexpected axioms".into());
    }
    let mut seconds = [0.0; 7];
    for (at, field) in fields[4..].iter().enumerate() {
        let value = field
            .parse::<f64>()
            .map_err(|_| "invalid EPR kernel duration")?;
        if !value.is_finite() || value.is_sign_negative() {
            return Err("invalid EPR kernel duration".into());
        }
        seconds[at] = value;
    }
    Ok(Accepted {
        claim,
        axioms,
        seconds,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    pub wall_seconds: u64,
    pub memory_mib: u64,
    pub tasks: u64,
}

impl Budget {
    /// `reserved_mib` must include the launcher and every other concurrent process. The caller
    /// still needs a command-wide cgroup; this subtraction alone is not an aggregate guarantee.
    /// Too little time left is a Timeout, too little memory a ResourceOut.
    pub fn remaining(
        seconds: f64,
        total_mib: u64,
        reserved_mib: u64,
    ) -> Result<Self, (Status, String)> {
        if !seconds.is_finite() || !(5.0..=86400.0).contains(&seconds) {
            return Err((
                Status::Timeout,
                "remaining time is below the EPR kernel bounds".into(),
            ));
        }
        let memory = total_mib
            .checked_sub(reserved_mib)
            .filter(|memory| (32..=1_048_576).contains(memory))
            .ok_or_else(|| {
                (
                    Status::ResourceOut,
                    format!(
                        "a memory budget of {total_mib} MiB is outside the EPR kernel bounds after the launcher's {reserved_mib} MiB"
                    ),
                )
            })?;
        Ok(Self {
            wall_seconds: seconds.floor() as u64,
            memory_mib: memory,
            tasks: 512,
        })
    }
}

pub struct CommandInput<'a> {
    pub wrapper: &'a Path,
    pub generator: &'a Path,
    pub inventory: &'a Path,
    pub inventory_sha256: &'a str,
    pub certificate: &'a Path,
    pub work: &'a Path,
    pub triples: &'a [OsString],
    pub request: Request,
    pub budget: Budget,
}

pub fn command(input: &CommandInput<'_>) -> Result<Vec<OsString>, String> {
    if fang_hash::parse_hex32(input.inventory_sha256).is_none()
        || input.triples.is_empty()
        || !input.triples.len().is_multiple_of(3)
    {
        return Err("invalid EPR kernel captured inputs or inventory pin".into());
    }
    let b = input.budget;
    if !(5..=86400).contains(&b.wall_seconds)
        || !(32..=1_048_576).contains(&b.memory_mib)
        || !(8..=65536).contains(&b.tasks)
    {
        return Err("invalid EPR kernel budget".into());
    }
    let mut args = vec![
        input.wrapper.as_os_str().to_owned(),
        "run".into(),
        "--inventory".into(),
        input.inventory.as_os_str().to_owned(),
        "--inventory-sha256".into(),
        input.inventory_sha256.into(),
        "--generator".into(),
        input.generator.as_os_str().to_owned(),
        "--work".into(),
        input.work.as_os_str().to_owned(),
        "--certificate".into(),
        input.certificate.as_os_str().to_owned(),
        "--wall-seconds".into(),
        b.wall_seconds.to_string().into(),
        "--memory-mib".into(),
        b.memory_mib.to_string().into(),
        "--tasks-max".into(),
        b.tasks.to_string().into(),
    ];
    match input.request {
        Request::Inputs => args.push("--inputs".into()),
        Request::Theorem => args.push("--theorem".into()),
        Request::Goal(i) => args.extend(["--goal".into(), i.to_string().into()]),
    }
    args.extend_from_slice(input.triples);
    Ok(args)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn line(claim: &str, status: &str) -> Vec<u8> {
        format!("accepted\t{claim}\tszs {status}\tpropext,Quot.sound\t1.0\t2.0\t3.0\t4.0\t5.0\t6.0\t7.0\n").into_bytes()
    }
    #[test]
    fn budget_stops_are_resource_outcomes_and_nothing_else_is() {
        // Lines the frozen wrapper printed on development-set certificates (2026-11-29).
        let oom = b"refused: global resource budget exhausted: memory.events/oom=1\n";
        let (status, reason) = budget_stop(Some(1), b"", oom).unwrap();
        assert_eq!(status, Status::ResourceOut);
        assert_eq!(
            reason,
            "global resource budget exhausted: memory.events/oom=1"
        );
        let wall = b"refused: global wall-time budget exhausted\n";
        assert_eq!(budget_stop(Some(1), b"", wall).unwrap().0, Status::Timeout);
        for other in [
            &b"refused: lean: stage failed before a successful exit was recorded\n"[..],
            b"refused: line 22: .tptp is outside the generated forms\n",
            b"refused: global resource budget exhausted: \n",
            b"refused: global wall-time budget exhausted",
            b"refused: global wall-time budget exhausted\nsecond line\n",
            b"global wall-time budget exhausted\n",
        ] {
            assert!(budget_stop(Some(1), b"", other).is_none());
        }
        assert!(budget_stop(Some(2), b"", wall).is_none());
        assert!(budget_stop(None, b"", wall).is_none());
        assert!(budget_stop(Some(1), b"accepted\n", wall).is_none());
    }
    #[test]
    fn wrapper_v11_limits_are_resource_outcomes_and_rejections_stay_errors() {
        // Every limit form the v11 wrapper prints, with its status.
        for (line, status) in [
            (
                "time limit: lean stage reached its 240.0 s limit",
                Status::Timeout,
            ),
            (
                "resource limit: lean stopped at the maximum recursion depth",
                Status::ResourceOut,
            ),
            (
                "resource limit: lean stopped at the heartbeat limit",
                Status::ResourceOut,
            ),
            (
                "resource limit: lean could not write the compiled module within the 67108864-byte file size limit",
                Status::ResourceOut,
            ),
            (
                "resource limit: generator: generated module bytes",
                Status::ResourceOut,
            ),
            (
                "resource limit: the certificate exceeds 16777216 bytes",
                Status::ResourceOut,
            ),
            (
                "resource limit: a memory budget of 100 MiB leaves less than 32 MiB for a stage after the wrapper's 128 MiB",
                Status::ResourceOut,
            ),
        ] {
            let stderr = format!("refused: {line}\n");
            assert_eq!(
                budget_stop(Some(1), b"", stderr.as_bytes()),
                Some((status, line.to_string())),
                "{line}"
            );
        }
        // Rejections and failures of every stage stay errors.
        for line in [
            "Lean rejected the module (exit 1): /w/EprKernelInput.lean:6:21: error: type mismatch",
            "leanchecker exit 1: uncaught exception: (kernel) declaration type mismatch",
            "verifier: refused: the kernel rejected the claim: type mismatch",
            "generator exit 2: refused: invalid certificate",
            "lean: stage failed before a successful exit was recorded",
            "lean: stage did not exit normally",
            "a stage input changed: /w/inputs/certificate",
        ] {
            let stderr = format!("refused: {line}\n");
            assert!(
                budget_stop(Some(1), b"", stderr.as_bytes()).is_none(),
                "{line}"
            );
        }
    }
    #[test]
    fn whole_file_status_requires_its_actual_claim() {
        let good = line("ByteTheorem", "Theorem");
        assert_eq!(
            accepted(Some(0), &good, b"", Request::Theorem)
                .unwrap()
                .claim
                .status(),
            Some("Theorem")
        );
        let goal = line("GoalEntailed goal 1 item 0 2", "none");
        assert_eq!(
            accepted(Some(0), &goal, b"", Request::Goal(1))
                .unwrap()
                .claim
                .status(),
            None
        );
        assert!(accepted(Some(0), &goal, b"", Request::Theorem).is_err());
        assert!(
            accepted(
                Some(0),
                &line("GoalEntailed goal 1 item 0 2", "Theorem"),
                b"",
                Request::Goal(1)
            )
            .is_err()
        );
        assert!(accepted(Some(0), &goal, b"", Request::Goal(0)).is_err());
        assert_eq!(
            accepted(
                Some(0),
                &line("GoalCountermodel goal 0 item 0 1", "CounterSatisfiable"),
                b"",
                Request::Goal(0)
            )
            .unwrap()
            .claim
            .status(),
            Some("CounterSatisfiable")
        );
    }
    #[test]
    fn forged_or_malformed_acceptance_is_refused() {
        let good = line("ByteUnsatisfiable", "Unsatisfiable");
        assert!(accepted(Some(1), &good, b"", Request::Inputs).is_err());
        assert!(accepted(None, &good, b"", Request::Inputs).is_err());
        assert!(accepted(Some(0), &good, b"warning", Request::Inputs).is_err());
        for changed in [
            String::from_utf8(good.clone()).unwrap() + "extra\n",
            String::from_utf8(good.clone())
                .unwrap()
                .replace("1.0", "NaN"),
            String::from_utf8(good.clone())
                .unwrap()
                .replace("1.0", "-1"),
            String::from_utf8(good.clone())
                .unwrap()
                .replace("propext", "sorryAx"),
            String::from_utf8(good)
                .unwrap()
                .replace("Quot.sound", "propext"),
        ] {
            assert!(accepted(Some(0), changed.as_bytes(), b"", Request::Inputs).is_err());
        }
    }
    #[test]
    fn remaining_limits_never_round_up_or_underflow() {
        assert_eq!(
            Budget::remaining(5.9, 4096, 128).unwrap(),
            Budget {
                wall_seconds: 5,
                memory_mib: 3968,
                tasks: 512
            }
        );
        assert_eq!(
            Budget::remaining(4.99, 4096, 128).unwrap_err().0,
            Status::Timeout
        );
        assert_eq!(
            Budget::remaining(60.0, 32, 64).unwrap_err().0,
            Status::ResourceOut
        );
        assert_eq!(
            Budget::remaining(60.0, 64 + 31, LAUNCHER_RESERVE_MIB)
                .unwrap_err()
                .0,
            Status::ResourceOut
        );
        assert_eq!(
            Budget::remaining(f64::INFINITY, 4096, 0).unwrap_err().0,
            Status::Timeout
        );
    }
    #[test]
    fn a_wrapper_killed_at_its_deadline_is_a_timeout_and_earlier_is_not() {
        use fang_epr_runtime::outcome::deadline_stop;
        let budget = Budget::remaining(600.4, 4096, LAUNCHER_RESERVE_MIB).unwrap();
        assert!(deadline_stop(15, true, 597.1, budget.wall_seconds));
        assert!(deadline_stop(9, true, 598.2, budget.wall_seconds));
        assert!(!deadline_stop(15, true, 120.0, budget.wall_seconds));
        assert!(!deadline_stop(15, false, 599.0, budget.wall_seconds));
    }
    #[test]
    fn the_wrapper_never_gets_the_launchers_reserve() {
        // At the route's usual 4,096 MiB the wrapper's slice is 4,032 MiB and its stages 3,904 MiB.
        let budget = Budget::remaining(600.0, 4096, LAUNCHER_RESERVE_MIB).unwrap();
        assert_eq!(budget.memory_mib, 4096 - LAUNCHER_RESERVE_MIB);
        assert!(budget.memory_mib < 4096);
    }
    #[test]
    fn command_keeps_capture_paths_and_limits_as_distinct_arguments() {
        let triples = vec![
            "base".into(),
            "source.p".into(),
            "/captured/input with space".into(),
        ];
        let pin = "ab".repeat(32);
        let args = command(&CommandInput {
            wrapper: Path::new("/opt/wrapper"),
            generator: Path::new("/opt/generator"),
            inventory: Path::new("/opt/inventory.tsv"),
            inventory_sha256: &pin,
            certificate: Path::new("/captured/certificate"),
            work: Path::new("/run/new/work"),
            triples: &triples,
            request: Request::Theorem,
            budget: Budget::remaining(5.9, 4096, 128).unwrap(),
        })
        .unwrap();
        assert_eq!(&args[args.len() - 3..], triples);
        assert!(
            args.windows(2)
                .any(|p| p == [OsString::from("--wall-seconds"), OsString::from("5")])
        );
        assert!(args.contains(&OsString::from("--theorem")));
        assert!(!args.contains(&OsString::from("--goal")));
    }
}
