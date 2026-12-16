#![forbid(unsafe_code)]
use fang_json::{Object, Value};
use fang_launcher::v8::signed::{self, Checked, Listing};
use fang_saturation::learned::{FEATURE_NAMES, FEATURES, Features, Model};
use fang_saturation::options::Options;
use fang_saturation::search::{Limits as SearchLimits, Search, Stop};
use fang_supervisor::{Fault, Limits, Snapshot, Stage, StageOutput, Supervisor, guard};
use fang_tptp_coverage_candidate::Root;
use fang_tptp_signed_roles::Selection;
use std::ffi::OsString;
use std::fs;
use std::path::{Component, Path};
use std::time::{Duration, Instant};

#[path = "../../../crates/fang-saturation/src/experimental/final_limits.rs"]
mod final_limits;

const MEMBERSHIP_SHA: &str = "f508f7354ca152b12568545faff956a1cd0351014ce99a7c9038f53fb80f0078";
const HEADER: &str = "clause\tselection\tin_proof\tlog2_weight_plus_one\tdepth\tliterals\tnegative_literals\tequalities\tvariables\tgoal_ancestor\tinput_clause\n";
type Result<T> = std::result::Result<T, String>;

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}
fn sha(path: &Path) -> Result<String> {
    Ok(fang_hash::sha256_hex(&read(path)?))
}
fn save(path: &Path, value: Value) -> Result<()> {
    let text = fang_json::dumps(
        &value,
        &fang_json::DumpOptions {
            indent: Some(2),
            sort_keys: true,
        },
    )
    .map_err(|e| e.to_string())?;
    fs::write(path, format!("{text}\n")).map_err(|e| e.to_string())
}
fn load(path: &Path) -> Result<Value> {
    fang_json::parse(&read(path)?, &Default::default()).map_err(|e| e.to_string())
}
fn text<'a>(value: &'a Value, key: &str) -> Result<&'a str> {
    value
        .get(key)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing {key}"))
}
fn require(test: bool, detail: &str) -> Result<()> {
    if test { Ok(()) } else { Err(detail.into()) }
}
fn fresh(path: &Path) -> Result<()> {
    fs::create_dir(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn supervisor(worker: &guard::Worker) -> Result<Supervisor> {
    let mut sup = Supervisor::new(
        Limits {
            wall_seconds: 15.0,
            memory_mib: 2048,
            artifact_bytes: 64 << 20,
            ..Limits::default()
        },
        None,
    )
    .map_err(|e| e.reason)?;
    sup.set_cancel_token(worker.cancel_token());
    Ok(sup)
}
fn stage(
    sup: &mut Supervisor,
    directory: &Path,
    name: &str,
    command: &[OsString],
) -> Result<StageOutput> {
    sup.run(&Stage {
        name,
        command,
        directory: &directory.join(name),
        run_root: directory,
        environment: None,
        stdin: None,
        stdout_limit: Some(8 << 20),
        cwd: None,
    })
    .map_err(|e| e.reason())
}

fn membership(path: &Path) -> Result<Vec<(String, String)>> {
    require(
        sha(path)? == MEMBERSHIP_SHA,
        "refusing a membership other than the frozen training split",
    )?;
    let bytes = read(path)?;
    let text = std::str::from_utf8(&bytes).map_err(|e| e.to_string())?;
    let mut result = Vec::new();
    for line in text.lines().skip(1) {
        let fields: Vec<_> = line.split('\t').collect();
        require(
            fields.len() == 4 && fields[3].starts_with("TPTP-v9.3.1/Problems/"),
            "bad membership row",
        )?;
        require(
            Path::new(fields[3])
                .components()
                .all(|c| matches!(c, Component::Normal(_))),
            "unsafe membership path",
        )?;
        result.push((
            fields[1].into(),
            fields[3].strip_prefix("TPTP-v9.3.1/").unwrap().into(),
        ));
    }
    require(result.len() == 256, "expected all 256 training rows")?;
    Ok(result)
}

fn attempt(
    top: &Path,
    tptp: &Path,
    install: &Path,
    out: &Path,
    model: &str,
    worker: &guard::Worker,
) -> Result<bool> {
    fresh(out)?;
    let mut sup = supervisor(worker)?;
    let mut result = Object::new();
    result.set(
        "input_name",
        top.file_name()
            .and_then(|s| s.to_str())
            .ok_or("invalid filename")?,
    );
    result.set("model", model);
    let outcome: Result<bool> = (|| {
        let mut total = 0usize;
        let mut capture = |path: &Path| -> std::result::Result<Vec<u8>, Fault> {
            let bytes =
                fang_supervisor::read_regular(path, 1 << 20, &mut || sup.check("capture", 0.0))?;
            total = total
                .checked_add(bytes.len())
                .ok_or_else(|| Fault::Value("capture overflow".into()))?;
            if total > 4 << 20 {
                return Err(Fault::Value("bundle byte limit".into()));
            }
            Ok(bytes)
        };
        let bytes = match capture(top) {
            Ok(bytes) => bytes,
            Err(Fault::Failure(failure))
                if matches!(
                    failure.status,
                    fang_supervisor::Status::ResourceOut
                        | fang_supervisor::Status::InputError
                        | fang_supervisor::Status::Timeout
                        | fang_supervisor::Status::MemoryOut
                        | fang_supervisor::Status::Inappropriate
                ) =>
            {
                result.set("refusal_status", failure.status.name());
                result.set("refusal", failure.reason);
                return Ok(false);
            }
            Err(error) => return Err(error.reason()),
        };
        let name = top
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or("invalid filename")?;
        let discovered = signed::discover(
            name,
            bytes,
            top.parent().ok_or("missing parent")?,
            Some(tptp),
            &mut capture,
        );
        let files = match discovered {
            Ok(files) => files,
            Err(Fault::Failure(failure))
                if matches!(
                    failure.status,
                    fang_supervisor::Status::ResourceOut
                        | fang_supervisor::Status::InputError
                        | fang_supervisor::Status::Timeout
                        | fang_supervisor::Status::MemoryOut
                        | fang_supervisor::Status::Inappropriate
                ) =>
            {
                result.set("refusal_status", failure.status.name());
                result.set("refusal", failure.reason);
                return Ok(false);
            }
            Err(error) => return Err(error.reason()),
        };
        let mut snapshots = Vec::new();
        let mut triples = Vec::new();
        let mut inventory = Vec::new();
        for (index, file) in files.iter().enumerate() {
            require(
                matches!(file.root.as_str(), "base" | "tptp")
                    && signed::components(&file.path).is_some(),
                "invalid captured key",
            )?;
            let filename = format!("source-{index}.p");
            let snapshot =
                Snapshot::create(&out.join(&filename), &file.data).map_err(|e| e.reason())?;
            let mut row = Object::new();
            row.set("root", file.root.as_str());
            row.set("path", file.path.as_str());
            row.set("file", filename);
            row.set("sha256", fang_hash::sha256_hex(&file.data));
            inventory.push(Value::Object(row));
            triples.extend([
                file.root.clone().into(),
                file.path.clone().into(),
                snapshot.argument().as_os_str().to_owned(),
            ]);
            snapshots.push(snapshot);
        }
        save(&out.join("inventory.json"), Value::Array(inventory))?;
        let mut goals = vec![
            install.join("bin/fang-signed-check").into_os_string(),
            "--goals".into(),
        ];
        goals.extend(triples.iter().cloned());
        let listing = stage(&mut sup, out, "listing", &goals)?;
        let listing_record = listing.record.to_json();
        let items = match signed::listing(
            listing_record.as_object().ok_or("record")?,
            &listing.stdout,
            &listing.stderr,
        )
        .map_err(|e| format!("{e:?}"))?
        {
            Listing::Listed(items) => items,
            Listing::Rejected(reason) => {
                result.set("refusal", reason);
                return Ok(false);
            }
        };
        let item = items.first().copied();
        let task = if item.is_some() { "goal-0" } else { "inputs" };
        result.set("task", task);
        fs::write(out.join("task.txt"), task).map_err(|e| e.to_string())?;
        let search = stage(
            &mut sup,
            out,
            "search",
            &[
                std::env::current_exe()
                    .map_err(|e| e.to_string())?
                    .into_os_string(),
                "worker".into(),
                out.into(),
                model.into(),
            ],
        )?;
        result.set(
            "worker_exit",
            search.record.exit_code.map_or(Value::Null, Value::from),
        );
        if search.record.exit_code == Some(6) {
            return Err("worker reported an internal error".into());
        }
        if search.record.exit_code != Some(0) {
            return Ok(false);
        }
        require(
            search.stdout == b"candidate\n" && search.stderr.is_empty(),
            "unexpected worker protocol",
        )?;
        let bytes =
            fang_supervisor::read_regular(&out.join("candidate.fang"), 5_081_233, &mut || {
                sup.check("certificate", 0.0)
            })
            .map_err(|e| e.reason())?;
        let certificate = Snapshot::create(&out.join("checked-candidate.fang"), &bytes)
            .map_err(|e| e.reason())?;
        let mut check = vec![install.join("bin/fang-signed-check").into_os_string()];
        if item.is_some() {
            check.extend(["--goal".into(), "0".into()]);
        } else {
            check.push("--inputs".into());
        }
        check.push(certificate.argument().as_os_str().to_owned());
        check.extend(triples);
        let checked = stage(&mut sup, out, "checker", &check)?;
        let record = checked.record.to_json();
        let accepted = signed::accepted(
            record.as_object().ok_or("record")?,
            &checked.stdout,
            &checked.stderr,
            item.map(|_| 0),
        )
        .map_err(|e| format!("{e:?}"))?;
        let good = matches!((&accepted, item), (Some(Checked::Inputs), None))
            || matches!((&accepted,item), (Some(Checked::Goal(actual)),Some(expected)) if *actual == expected);
        require(
            good,
            "candidate was not accepted for the selected original-input task",
        )?;
        let mut pinned: Vec<_> = snapshots.iter().collect();
        pinned.push(&certificate);
        sup.confirm_clean("checked-finish", &pinned)
            .map_err(|e| e.reason())?;
        result.set("certificate_sha256", sha(&out.join("candidate.fang"))?);
        result.set("rows_sha256", sha(&out.join("rows.tsv"))?);
        result.set("inventory_sha256", sha(&out.join("inventory.json"))?);
        Ok(true)
    })();
    result.set("checked_task", matches!(outcome, Ok(true)));
    if let Err(error) = &outcome {
        result.set("error", error.as_str());
    }
    result.set(
        "stages",
        Value::Array(sup.records.iter().map(|r| r.to_json()).collect()),
    );
    save(&out.join("result.json"), Value::Object(result))?;
    outcome
}

fn worker(out: &Path, model: &str) -> Result<bool> {
    let started = Instant::now();
    let inventory = load(&out.join("inventory.json"))?;
    let mut files = Vec::new();
    for row in inventory.as_array().ok_or("inventory array")? {
        let filename = text(row, "file")?;
        require(
            Path::new(filename).components().count() == 1 && filename.starts_with("source-"),
            "bad source path",
        )?;
        let path = out.join(filename);
        require(
            sha(&path)? == text(row, "sha256")?,
            "captured bytes changed",
        )?;
        let root = match text(row, "root")? {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return Err("bad root".into()),
        };
        files.push((root, text(row, "path")?.into(), read(&path)?));
    }
    let task = fs::read_to_string(out.join("task.txt")).map_err(|e| e.to_string())?;
    let selection = match task.as_str() {
        "goal-0" => Selection::Goal(0),
        "inputs" => Selection::Inputs,
        _ => return Err("invalid task".into()),
    };
    let bundle = fang_tptp_signed_bundle::sealed(files);
    let (_, prepared) = match fang_tptp_signed_bundle::prepare_bundle_task_named(
        &bundle,
        selection,
        &final_limits::replay_limits(),
        final_limits::NAMING_THRESHOLD,
    ) {
        Ok(prepared) => prepared,
        Err(error) => {
            fs::write(out.join("stop.txt"), format!("preparation: {error:?}\n"))
                .map_err(|e| e.to_string())?;
            return Ok(false);
        }
    };
    let mut options = Options::from_settings(&[
        ("preset".into(), "step5".into()),
        ("index".into(), "on".into()),
        ("filter".into(), "on".into()),
        ("simplify_new".into(), "on".into()),
    ])?;
    if model != "off" {
        options.learned = Some(model.parse()?);
    }
    options.max_stored = Some(100_000);
    options.max_certificate_bytes = final_limits::CERTIFICATE_BYTES;
    let mut goals = vec![false; prepared.clauses.len()];
    for origin in &prepared.origins {
        if !origin.positive
            || origin.role == fang_tptp_full_frontend_candidate::Role::NegatedConjecture
        {
            for index in origin.clauses.clone() {
                goals[index] = true;
            }
        }
    }
    let mut search = Search::with_inputs(
        &prepared.clauses,
        &prepared.function_arities,
        &prepared.predicate_arities,
        &options,
        SearchLimits {
            deadline: Some(started + Duration::from_secs(2)),
            memory_kib: Some(1536 * 1024),
        },
        None,
        Some(&goals),
    )
    .map_err(|e| format!("invalid prepared: {e:?}"))?;
    search.enable_learning_trace()?;
    let stop = search.run();
    search.finish_stats();
    fs::write(out.join("stats.json"), search.stats.json()).map_err(|e| e.to_string())?;
    let Stop::Proof(empty) = stop else {
        fs::write(out.join("stop.txt"), format!("{stop:?}\n")).map_err(|e| e.to_string())?;
        return Ok(false);
    };
    let certificate = search
        .certificate(empty, final_limits::CERTIFICATE_BYTES)
        .map_err(|e| format!("certificate: {e:?}"))?;
    let rows = search.learned_examples(empty)?;
    let mut output = String::from(HEADER);
    for row in rows {
        output.push_str(&format!(
            "{}\t{}\t{}",
            row.clause,
            row.selection,
            u8::from(row.in_proof)
        ));
        for value in row.features.values() {
            output.push_str(&format!("\t{value}"));
        }
        output.push('\n');
    }
    fs::write(out.join("rows.tsv"), output).map_err(|e| e.to_string())?;
    fs::write(out.join("candidate.fang"), certificate.text).map_err(|e| e.to_string())?;
    Ok(true)
}

fn collect(
    tptp: &Path,
    membership_file: &Path,
    install: &Path,
    out: &Path,
    model: &str,
    worker: &guard::Worker,
) -> Result<()> {
    if model != "off" {
        let _: Model = model.parse()?;
    }
    let cases = membership(membership_file)?;
    fresh(out)?;
    fs::copy(membership_file, out.join("train.tsv")).map_err(|e| e.to_string())?;
    let executable = std::env::current_exe().map_err(|e| e.to_string())?;
    let checker = install.join("bin/fang-signed-check");
    let executable_sha = sha(&executable)?;
    let checker_sha = sha(&checker)?;
    let mut rows = Vec::new();
    for (name, relative) in cases {
        let case = out.join(&name);
        let outcome = attempt(&tptp.join(relative), tptp, install, &case, model, worker);
        let mut row = Object::new();
        row.set("name", name.as_str());
        row.set("checked_task", matches!(outcome, Ok(true)));
        row.set("result_sha256", sha(&case.join("result.json"))?);
        if let Err(error) = outcome {
            row.set("error", error);
        }
        println!(
            "{name}: checked={}",
            row.get("checked_task")
                .and_then(Value::as_bool)
                .unwrap_or(false)
        );
        rows.push(Value::Object(row));
        save(&out.join("progress.json"), Value::Array(rows.clone()))?;
    }
    require(
        sha(&executable)? == executable_sha && sha(&checker)? == checker_sha,
        "binary changed during collection",
    )?;
    let mut manifest = Object::new();
    manifest.set("schema", "fang-clause-learning-corpus-v1");
    manifest.set("membership_sha256", MEMBERSHIP_SHA);
    manifest.set("model", model);
    manifest.set("worker_sha256", executable_sha);
    manifest.set("checker_sha256", checker_sha);
    manifest.set("whole_problem_solves_claimed", false);
    manifest.set("cases", Value::Array(rows));
    manifest.set("status", "collected");
    save(&out.join("manifest.json"), Value::Object(manifest))
}

#[derive(Clone)]
struct TaskRows {
    positive: Vec<Features>,
    negative: Vec<Features>,
}

fn parse_rows(bytes: &[u8]) -> Result<TaskRows> {
    let text = std::str::from_utf8(bytes).map_err(|e| e.to_string())?;
    require(text.starts_with(HEADER), "feature schema differs")?;
    let mut task = TaskRows {
        positive: vec![],
        negative: vec![],
    };
    for (index, line) in text.lines().skip(1).enumerate() {
        let fields: Vec<_> = line.split('\t').collect();
        require(fields.len() == 11, "row field count")?;
        let _: u32 = fields[0].parse().map_err(|_| "invalid clause")?;
        let selection: usize = fields[1].parse().map_err(|_| "invalid selection")?;
        require(selection == index + 1, "selection order differs")?;
        let mut values = [0; FEATURES];
        for (slot, field) in values.iter_mut().zip(&fields[3..]) {
            *slot = field.parse().map_err(|_| "invalid feature")?;
        }
        let features = Features::from_values(values)?;
        match fields[2] {
            "0" => task.negative.push(features),
            "1" => task.positive.push(features),
            _ => return Err("invalid label".into()),
        }
        require(
            task.positive.len() + task.negative.len() <= 100_000,
            "row cap",
        )?;
    }
    Ok(task)
}

/// Sixteen fixed epochs, at most 256 cyclic positive/negative pairs per task per epoch.
/// The averaged integer perceptron clips updates to [-1024,1024]; no random generator is used.
fn train(tasks: &[TaskRows]) -> Result<(Model, u64)> {
    let mut weights = [0i32; FEATURES];
    let mut sum = [0i64; FEATURES];
    let mut steps = 0u64;
    for _ in 0..16 {
        for task in tasks {
            if task.positive.is_empty() || task.negative.is_empty() {
                continue;
            }
            let pairs = task.positive.len().max(task.negative.len()).min(256);
            for i in 0..pairs {
                let positive = task.positive[i % task.positive.len()].values();
                let negative = task.negative[i % task.negative.len()].values();
                let mut difference = [0; FEATURES];
                for j in 0..FEATURES {
                    difference[j] = i32::from(positive[j]) - i32::from(negative[j]);
                }
                let margin: i32 = weights.iter().zip(difference).map(|(w, x)| w * x).sum();
                if margin <= 0 {
                    for j in 0..FEATURES {
                        weights[j] = (weights[j] + difference[j]).clamp(-1024, 1024);
                    }
                }
                for j in 0..FEATURES {
                    sum[j] += i64::from(weights[j]);
                }
                steps += 1;
            }
        }
    }
    require(steps > 0, "no task has both positive and negative labels")?;
    let mut averaged = [0; FEATURES];
    for j in 0..FEATURES {
        averaged[j] = (sum[j] / steps as i64) as i32;
    }
    Ok((Model::new(averaged)?, steps))
}

fn reviewed_resource_refusal(receipt: &Value, review: &Value) -> Result<()> {
    require(
        receipt.get("checked_task").and_then(Value::as_bool) == Some(false),
        "review cannot exclude accepted labels",
    )?;
    let error = text(receipt, "error")?;
    require(text(review, "error")? == error, "reviewed error differs")?;
    let stages = receipt
        .get("stages")
        .and_then(Value::as_array)
        .ok_or("stages")?;
    match text(review, "disposition")? {
        "bundle-limit-before-search" => require(
            error == "Adapter input, installation or I/O failure: bundle byte limit"
                && stages.is_empty()
                && review.get("bundle_limit_bytes").and_then(Value::as_u64) == Some(4 << 20),
            "not the recorded pre-search bundle cap",
        ),
        "search-deadline-without-candidate" => require(
            error == "Whole-pipeline deadline reached"
                && review.get("pipeline_limit_seconds").and_then(Value::as_u64) == Some(15)
                && stages
                    .iter()
                    .all(|stage| stage.get("stage").and_then(Value::as_str) != Some("checker"))
                && stages.last().is_some_and(|stage| {
                    stage.get("stage").and_then(Value::as_str) == Some("search")
                        && stage.get("classification").and_then(Value::as_str) == Some("Timeout")
                        && stage.get("exit_code").and_then(Value::as_i64) == Some(-9)
                }),
            "not the recorded search deadline",
        ),
        _ => Err("unknown refusal disposition".into()),
    }
}

fn fit(corpus: &Path, review_path: Option<&Path>, output: &Path) -> Result<()> {
    let members = membership(&corpus.join("train.tsv"))?;
    let manifest = load(&corpus.join("manifest.json"))?;
    require(
        text(&manifest, "membership_sha256")? == MEMBERSHIP_SHA
            && text(&manifest, "status")? == "collected"
            && text(&manifest, "model")? == "off",
        "not a baseline training collection",
    )?;
    let cases = manifest
        .get("cases")
        .and_then(Value::as_array)
        .ok_or("cases")?;
    require(cases.len() == members.len(), "incomplete corpus")?;
    let review = review_path.map(load).transpose()?;
    if let Some(review) = &review {
        require(
            text(review, "schema")? == "fang-clause-learning-refusals-v1",
            "review schema",
        )?;
        require(
            text(review, "training_manifest_sha256")? == sha(&corpus.join("manifest.json"))?,
            "review belongs to a different collection",
        )?;
    }
    let reviewed_cases = review
        .as_ref()
        .map(|review| {
            review
                .get("cases")
                .and_then(Value::as_object)
                .ok_or("review cases")
        })
        .transpose()?;
    let mut reviewed_count = 0;
    let mut tasks = Vec::new();
    let mut pins = Object::new();
    let mut positive = 0;
    let mut negative = 0;
    for ((name, _), entry) in members.iter().zip(cases) {
        require(text(entry, "name")? == name, "membership order differs")?;
        let directory = corpus.join(name);
        let receipt_path = directory.join("result.json");
        require(
            sha(&receipt_path)? == text(entry, "result_sha256")?,
            "case receipt changed",
        )?;
        let receipt = load(&receipt_path)?;
        if receipt.get("error").is_some() {
            let reviewed = reviewed_cases
                .and_then(|cases| cases.get(name))
                .ok_or("training collection contains an error without a pinned refusal review")?;
            require(
                text(reviewed, "result_sha256")? == sha(&receipt_path)?,
                "reviewed receipt changed",
            )?;
            reviewed_resource_refusal(&receipt, reviewed)?;
            require(
                !directory.join("candidate.fang").exists() && !directory.join("rows.tsv").exists(),
                "reviewed refusal has candidate or label artifacts",
            )?;
            reviewed_count += 1;
            continue;
        }
        if receipt.get("checked_task").and_then(Value::as_bool) != Some(true) {
            continue;
        }
        for (file, key) in [
            ("candidate.fang", "certificate_sha256"),
            ("rows.tsv", "rows_sha256"),
            ("inventory.json", "inventory_sha256"),
        ] {
            require(
                sha(&directory.join(file))? == text(&receipt, key)?,
                "training artifact changed",
            )?;
        }
        let task = parse_rows(&read(&directory.join("rows.tsv"))?)?;
        positive += task.positive.len();
        negative += task.negative.len();
        pins.set(name.clone(), text(&receipt, "rows_sha256")?);
        tasks.push(task);
    }
    require(
        reviewed_cases.is_none_or(|cases| cases.len() == reviewed_count),
        "review includes cases without matching errors",
    )?;
    let (model, steps) = train(&tasks)?;
    let mut paired_tasks = 0usize;
    let mut margins = [0usize; 3];
    for task in &tasks {
        if task.positive.is_empty() || task.negative.is_empty() {
            continue;
        }
        paired_tasks += 1;
        for i in 0..task.positive.len().max(task.negative.len()).min(256) {
            let margin = model.utility(task.positive[i % task.positive.len()])
                - model.utility(task.negative[i % task.negative.len()]);
            margins[if margin < 0 {
                0
            } else if margin == 0 {
                1
            } else {
                2
            }] += 1;
        }
    }
    let mut record = Object::new();
    record.set("schema", "fang-clause-ranker-v1");
    record.set("weights", model.to_string());
    record.set(
        "features",
        Value::Array(FEATURE_NAMES.into_iter().map(Value::from).collect()),
    );
    record.set("feature_bound", 31);
    record.set("coefficient_bound", 4096);
    record.set("training_clip", 1024);
    record.set("epochs", 16);
    record.set("pairs_per_task_cap", 256);
    record.set("update_steps", steps);
    record.set("positive_rows", positive);
    record.set("negative_rows", negative);
    record.set("checked_tasks", tasks.len());
    record.set("paired_tasks", paired_tasks);
    record.set("training_pairs_negative_margin", margins[0]);
    record.set("training_pairs_zero_margin", margins[1]);
    record.set("training_pairs_positive_margin", margins[2]);
    record.set("reviewed_resource_refusals", reviewed_count);
    if let Some(path) = review_path {
        record.set("refusal_review_sha256", sha(path)?);
    }
    record.set(
        "training_manifest_sha256",
        sha(&corpus.join("manifest.json"))?,
    );
    record.set("membership_sha256", MEMBERSHIP_SHA);
    record.set("row_pins", Value::Object(pins));
    record.set(
        "arithmetic",
        "integer, averaged with truncation toward zero",
    );
    record.set("scope","Proof-ancestry ranking from successful training tasks only. No held-out outcomes used. No generalization or performance claim.");
    require(!output.exists(), "model output exists")?;
    save(output, Value::Object(record))?;
    println!("{model}");
    Ok(())
}

fn run(worker: &guard::Worker) -> Result<i32> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [mode,out,model] if mode=="worker" => match self::worker(Path::new(out),model) { Ok(true)=>{println!("candidate");Ok(0)},Ok(false)=>Ok(2),Err(error)=>{eprintln!("{error}");Ok(6)} },
        [mode,tptp,membership,install,out,model] if mode=="collect" => { collect(Path::new(tptp),Path::new(membership),Path::new(install),Path::new(out),model,worker)?;Ok(0) },
        [mode,corpus,out] if mode=="fit" => { fit(Path::new(corpus),None,Path::new(out))?;Ok(0) },
        [mode,corpus,review,out] if mode=="fit-reviewed" => { fit(Path::new(corpus),Some(Path::new(review)),Path::new(out))?;Ok(0) },
        [mode,input,install,out,model] if mode=="probe" => { require(attempt(Path::new(input),Path::new(input).parent().ok_or("parent")?,Path::new(install),Path::new(out),model,worker)?,"probe not accepted")?;Ok(0) },
        _=>Err("usage: collect TPTP MEMBERSHIP INSTALL NEW_OUTPUT MODEL|off | fit CORPUS NEW_MODEL | fit-reviewed CORPUS REFUSALS NEW_MODEL | probe INPUT INSTALL NEW_OUTPUT MODEL|off".into())
    }
}

fn main() {
    let worker = match guard::start() {
        Ok(guard::Role::Outer) => guard::run_outer(),
        Ok(guard::Role::Worker(worker)) => worker,
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(6)
        }
    };
    let code = match run(&worker) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("{error}");
            6
        }
    };
    std::process::exit(code);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn refusal_review_requires_exact_unaccepted_resource_evidence() {
        let json = |text: &str| fang_json::parse(text.as_bytes(), &Default::default()).unwrap();
        let receipt = json(
            r#"{"checked_task":false,"error":"Adapter input, installation or I/O failure: bundle byte limit","stages":[]}"#,
        );
        let review = json(
            r#"{"error":"Adapter input, installation or I/O failure: bundle byte limit","disposition":"bundle-limit-before-search","bundle_limit_bytes":4194304}"#,
        );
        assert!(reviewed_resource_refusal(&receipt, &review).is_ok());
        let mut accepted = receipt.clone();
        accepted.as_object_mut().unwrap().set("checked_task", true);
        assert!(reviewed_resource_refusal(&accepted, &review).is_err());
        let mut changed_cap = review.clone();
        changed_cap
            .as_object_mut()
            .unwrap()
            .set("bundle_limit_bytes", 8388608);
        assert!(reviewed_resource_refusal(&receipt, &changed_cap).is_err());
        let timeout = json(
            r#"{"checked_task":false,"error":"Whole-pipeline deadline reached","stages":[{"stage":"search","classification":"Timeout","exit_code":-9}]}"#,
        );
        let timeout_review = json(
            r#"{"error":"Whole-pipeline deadline reached","disposition":"search-deadline-without-candidate","pipeline_limit_seconds":15}"#,
        );
        assert!(reviewed_resource_refusal(&timeout, &timeout_review).is_ok());
        assert!(reviewed_resource_refusal(&timeout, &review).is_err());
        let checker_timeout = json(
            r#"{"checked_task":false,"error":"Whole-pipeline deadline reached","stages":[{"stage":"checker","classification":"Timeout","exit_code":-9}]}"#,
        );
        assert!(reviewed_resource_refusal(&checker_timeout, &timeout_review).is_err());
    }

    #[test]
    fn perceptron_is_deterministic_and_ranks_the_labelled_direction() {
        let positive = Features::from_values([0, 0, 1, 0, 0, 0, 1, 1]).unwrap();
        let negative = Features::from_values([8, 8, 5, 0, 0, 0, 0, 0]).unwrap();
        let tasks = vec![TaskRows {
            positive: vec![positive],
            negative: vec![negative],
        }];
        let (first, steps) = train(&tasks).unwrap();
        let (second, again) = train(&tasks).unwrap();
        assert_eq!(first, second);
        assert_eq!(steps, again);
        assert_eq!(steps, 16);
        assert!(first.utility(positive) > first.utility(negative));
        assert!(train(&[]).is_err());
    }
    #[test]
    fn rows_reject_invalid_schema_labels_and_ranges() {
        assert!(parse_rows(b"no schema").is_err());
        for tail in [
            "0\t0\t1\t0\t0\t0\t0\t0\t0\t0\t0\n",
            "0\t1\t2\t0\t0\t0\t0\t0\t0\t0\t0\n",
            "0\t1\t1\t32\t0\t0\t0\t0\t0\t0\t0\n",
        ] {
            assert!(parse_rows(format!("{HEADER}{tail}").as_bytes()).is_err());
        }
    }
}
