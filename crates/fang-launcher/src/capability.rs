// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The installed version-8 capability, schema v8: the launcher, the pinned binaries of every path, the older
//! profiles' pinned configuration files and the provenance records.
//!
//! An absent feature is a null section. The `bundle` section pins the bundle producer and checker for
//! axiom-only inputs with include directives, distinct objects or annotations; `signed` pins the signed
//! producer and checker for inputs with roles other than axiom; `tstp` pins the single-file exporter and,
//! when installed, the bundle exporter (`bundle_exporter`), the conjecture exporter (`goal_exporter`) and a
//! conjecture exporter with an inputs mode (`inputs_exporter`), for a signed single file with no conjecture to
//! prove. `cited_exporter` pins a build with both cited bundle modes, for goals and input refutations;
//! `model` pins the model producer, the model checker and, when installed, the model exporter; `kernel` pins
//! kernel mode. The optional `epr` section, present only when installed, pins the EPR producer and the EPR
//! checker of the EPR step and, when installed, its TSTP exporter (`exporter`). `cnf` and `ground_fof` pin the
//! older profiles' own configuration files, whose schemas belong to those profiles. Every record pins a file's
//! SHA-256; a binary's record also pins its chunked SHA-256
//! (`chunked_sha256`, in fang-hash's tagged text form), which each run verifies. Verification is split by when
//! it runs; `PER_RUN` says how and is written into every capability.

use std::path::{Path, PathBuf};

use fang_json::{Number, Object, Value};
use fang_supervisor::Fault;

pub const SCHEMA: &str = "fang-v8-capability-v8";
pub const LANGUAGE: &str = "expanded-fof-equality-skolem-distributive-v1";
pub const MAX_BYTES: u64 = 1 << 20;
/// The final limits record's certificateLimit; the refutation checkers read a certificate up to it. It is the
/// producers' own bound (`fang_saturation::final_limits`, tested against `NativeLimits.lean`), so a certificate the
/// producer writes is never cut off here.
pub const MAX_CERTIFICATE_BYTES: u64 = fang_saturation::final_limits::CERTIFICATE_BYTES as u64;
/// The model checker reads a model certificate up to the byte limit.
pub const MAX_MODEL_BYTES: u64 = MAX_BYTES;
pub const DEFAULT_CHECK: &str = "compiled";
/// Optional protected EPR kernel installation. File records and executable records stay distinct.
pub const EPR_KERNEL_FIELDS: [&str; 8] = [
    "producer",
    "generator",
    "wrapper",
    "inventory",
    "policy",
    "verifier",
    "lean",
    "leanchecker",
];

pub fn check_epr_kernel_section(section: &Object) -> Result<(), String> {
    let mut expected = EPR_KERNEL_FIELDS.to_vec();
    expected.sort_unstable();
    if keys(section) != expected {
        return Err("Unexpected epr_kernel capability fields".into());
    }
    for (key, value) in section.iter() {
        let executable = matches!(
            key,
            "producer" | "generator" | "wrapper" | "lean" | "leanchecker"
        );
        if !is_record(Some(value), executable) {
            return Err(format!("Unexpected epr_kernel {key} pin"));
        }
    }
    Ok(())
}
/// Optional version-9 checkers and exporters, installed as one pinned set.
pub const SPLIT_FIELDS: [&str; 6] = [
    "checker",
    "bundle_checker",
    "signed_checker",
    "exporter",
    "bundle_exporter",
    "goal_exporter",
];
/// Limits that --check kernel needs: (option, minimum).
pub const KERNEL_MINIMUMS: [(&str, u64); 3] = [
    ("--wall-seconds", 600),
    ("--memory-mib", 4096),
    ("--max-artifact-bytes", 1 << 30),
];
/// Byte bound of the capability file itself.
pub const CAPABILITY_BYTES: u64 = 32 << 20;

const REQUIRED: [&str; 18] = [
    "bundle",
    "certificate_version",
    "checker",
    "cnf",
    "default_check",
    "engine",
    "ground_fof",
    "kernel",
    "language",
    "launcher",
    "max_certificate_bytes",
    "max_input_bytes",
    "model",
    "per_run_verification",
    "provenance",
    "schema",
    "signed",
    "tstp",
];
const KERNEL_FIELDS: [&str; 4] = ["entry", "installation", "output_root", "witness"];

/// The `first_call` value of an installation whose signed producers take the first call: listing, EPR classification
/// and the first search in one process (`v8::first`). Installations without the field run the listing and the
/// classification as stages of their own.
pub const FIRST_CALL: &str = "signed-listing-classification-v1";

/// The per-run verification policy, written into every capability as `per_run_verification`.
pub const PER_RUN: [(&str, &str); 5] = [
    (
        "after_execution",
        "Before a positive status, each file verified before execution must keep its device, inode, size, mtime_ns \
      and ctime_ns. ctime cannot be set by a user, so an in-place rewrite that restores mtime is still seen.",
    ),
    (
        "before_execution",
        "A pinned file is verified by its identity alone when the installation's identity record \
      (v8-identity-record.json beside the capability) holds an entry for its path with the digests of its pin and \
      its current device, inode, size, mtime_ns and ctime_ns, and the run's mode admits the entry: with --check \
      none (--casc) always; in the default and kernel modes only when the file system of the file's device, read \
      from /proc/self/mountinfo, is ext4, xfs, btrfs or tmpfs, whose ctime the kernel maintains itself, and the \
      entry was hashed less than 24 hours before and not more than a minute after the run's clock. Where the \
      record cannot be owner-only (a DrvFs mount without metadata shows every file writable by all), it is never \
      read, so every run hashes there, --casc included. The record is written at install time and by fang \
      --self-check, which hash every pinned file, and a run that hashes a file adds or renews its entry, for \
      files whose ctime is at least two seconds older than the start of their hash. Every other file is hashed \
      as follows. SHA-256 of the launcher at start. Once the input is routed, the binaries the route's refutation \
      passes may run are hashed in the background, one file after another in the order they first run, each as the \
      chunked SHA-256 its record pins (1 MiB chunks hashed in parallel), and each must match before its first \
      execution; a file needed before its turn starts at once. Single file: engine and checker, plus the \
      exporter when TSTP is requested; with --check kernel, engine, witness, kernel entry and its installation \
      record instead of the checker. Bundle: bundle producer and checker, plus the bundle exporter when TSTP is \
      requested. Signed: signed checker, which lists the conjectures, and producer, plus the conjecture \
      exporters when TSTP is requested. With --check none, the producer of the path and, on the signed path, \
      the Rust producer that lists the conjectures. In compiled mode the checkers of the later steps the run may \
      execute (the EPR checker when the EPR step applies, the model checker, the infinite-model checker, the \
      unit-equality completion checker, and the route checker's version-9 variant when the schedule may \
      produce version 9) are hashed in a second background line with two threads once refutation pass 1 has \
      ended without an answer and a model or completion step follows, in the order the run may first need \
      them; one the run needs earlier, or waits for, is hashed with the full thread count. With two or more \
      search workers and model stages, the infinite-model producer and the finite model producer are hashed in \
      the first line right after the route's search producer, since the model lane starts them beside \
      refutation pass 2; otherwise the finite model producer is hashed when the model step first runs it. When \
      TSTP is requested, the model exporter is hashed when the model step first runs it. Each is hashed before \
      its first execution. In compiled mode with status output, or with TSTP output when the EPR exporter is \
      installed, and with --check none, when the installation has the EPR step, the EPR producer is hashed \
      from the start of the run beside the launcher, since the step runs it before the refutation passes, and \
      the EPR exporter is hashed when the step first runs it. With --check none the signed producer, which \
      lists the conjectures on the signed path, is hashed from the start of the run too, since most inputs \
      take that path and run it first. When the capability has first_call, the signed path runs its task \
      producer first in both modes (the first producer call lists the goals with --check none, classifies the \
      tasks for the EPR step and runs refutation pass 1 on the first task), so the single-file and cited \
      signed producers are hashed from the start of the run in place of the lister, and the EPR producer comes \
      right after the route's task producer. When the capability has casc_in_process and the run has --check \
      none, the producers run as threads of the launcher's own process: their code is the launcher's, so only \
      the launcher is verified and no producer binary is hashed or executed.",
    ),
    (
        "full",
        "Install time and fang --self-check hash the launcher, every pinned file and the older profiles' pinned \
      configuration files, check both digests of every binary, and rewrite the identity record.",
    ),
    (
        "not_per_run",
        "Provenance records and the binaries of other routes and modes. A change to them cannot affect the run's \
      result; it is found when a run executes them, by fang --self-check, or at install time.",
    ),
    (
        "why",
        "Hashes detect artifact changes; they do not prove correct execution, and artifact identity is trusted \
      (docs/DESIGN.md). Each binary is hashed before it first runs, the refutation binaries from launch in the \
      order they run and the model binaries when the model step starts, so every executed byte is checked while \
      the hashing overlaps the run. A file keeps its recorded identity only if it was not written, renamed, \
      linked or changed in mode since its hash, since a user cannot set ctime, so the identity record stands for \
      the hash.",
    ),
];

/// One pinned file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub path: PathBuf,
    pub sha256: String,
}

/// A loaded capability: the checked JSON value.
#[derive(Clone, Debug)]
pub struct Capability {
    value: Object,
    /// SHA-256 of the capability file's bytes.
    pub sha256: String,
    pub path: PathBuf,
}

impl Capability {
    /// Read, parse and check the capability at `path`; no pinned file is read. A schema mismatch is a
    /// `Fault::Value`, as the Python ValueError was.
    pub fn load(path: &Path) -> Result<Capability, Fault> {
        let mut check = || -> Result<(), fang_supervisor::Failure> { Ok(()) };
        let bytes = fang_supervisor::read_regular(path, CAPABILITY_BYTES, &mut check)?;
        let value = fang_supervisor::strict_json(&bytes)?;
        let Value::Object(object) = value else {
            return Err(Fault::Value(
                "Unexpected version-8 capability fields".to_string(),
            ));
        };
        check_fields(&object).map_err(Fault::Value)?;
        Ok(Capability {
            value: object,
            sha256: fang_hash::sha256_hex(&bytes),
            path: path.to_path_buf(),
        })
    }

    /// The JSON value, for the run record.
    pub fn value(&self) -> &Object {
        &self.value
    }

    /// Whether the signed producers take the first call (`first_call`, see `v8::first`).
    pub fn first_call(&self) -> bool {
        self.value.get("first_call").and_then(Value::as_str) == Some(FIRST_CALL)
    }

    pub fn section(&self, name: &str) -> Option<&Object> {
        match self.value.get(name) {
            Some(Value::Object(section)) => Some(section),
            _ => None,
        }
    }

    pub fn record(&self, name: &str) -> Record {
        record_of(self.value.get(name)).expect("checked by check_fields")
    }

    pub fn section_record(&self, section: &str, name: &str) -> Option<Record> {
        self.section(section)
            .and_then(|object| record_of(object.get(name)))
    }

    pub fn launcher(&self) -> Record {
        self.record("launcher")
    }

    /// The pinned configuration file of the CNF profile, when installed.
    pub fn cnf(&self) -> Option<Record> {
        self.section_record("cnf", "installation")
    }

    /// The pinned configuration file of the ground-FOF profile, when installed.
    pub fn ground_fof(&self) -> Option<Record> {
        self.section_record("ground_fof", "capability")
    }

    /// The JSON value of every pinned record, in the order install time and self-check report them.
    fn pinned_values(&self) -> Vec<&Value> {
        let mut values: Vec<&Value> = ["launcher", "engine", "checker"]
            .iter()
            .filter_map(|name| self.value.get(name))
            .collect();
        if let Some(Value::Array(items)) = self.value.get("provenance") {
            values.extend(items.iter());
        }
        for (section, names) in [
            ("bundle", &["producer", "checker"][..]),
            ("signed", &["producer", "checker", "single_producer"][..]),
            (
                "tstp",
                &[
                    "exporter",
                    "bundle_exporter",
                    "goal_exporter",
                    "inputs_exporter",
                    "cited_exporter",
                ][..],
            ),
            ("model", &["producer", "checker", "exporter"][..]),
            ("epr", &["producer", "checker", "exporter"][..]),
            ("infinite_model", &["producer", "checker"][..]),
            ("ueq_completion", &["producer", "checker"][..]),
            ("epr_kernel", &EPR_KERNEL_FIELDS[..]),
            ("split", &SPLIT_FIELDS[..]),
            (
                "kernel",
                &["witness", "entry", "installation", "producer"][..],
            ),
            ("cnf", &["installation"][..]),
            ("ground_fof", &["capability"][..]),
        ] {
            for name in names {
                if let Some(value) = self.section(section).and_then(|object| object.get(name)) {
                    values.push(value);
                }
            }
        }
        values
    }

    /// Every pinned record, for install time and `fang --self-check`.
    pub fn pinned_records(&self) -> Vec<Record> {
        self.pinned_values()
            .into_iter()
            .filter_map(|value| record_of(Some(value)))
            .collect()
    }

    /// Every pinned file with both of its digests; only binaries have the chunked one.
    pub fn pins(&self) -> Vec<Pin> {
        self.pinned_values()
            .into_iter()
            .filter_map(|value| {
                let record = record_of(Some(value))?;
                Some(Pin {
                    path: record.path,
                    sha256: record.sha256,
                    chunked_sha256: chunked_of(Some(value)),
                })
            })
            .collect()
    }
}

/// A pinned file with the digests its record holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pin {
    pub path: PathBuf,
    pub sha256: String,
    /// The chunked SHA-256 of a binary, in its tagged text form; None for other files.
    pub chunked_sha256: Option<String>,
}

/// The tag of the chunked SHA-256 the records hold, which names its chunk size; fang-hash defines it.
pub const CHUNKED_TAG: &str = fang_hash::CHUNKED_TAG;

/// Whether `text` is a chunked SHA-256 in the tagged form this launcher verifies.
pub fn is_chunked(text: &str) -> bool {
    fang_hash::parse_chunked(text).is_some()
}

fn record_of(value: Option<&Value>) -> Option<Record> {
    let Some(Value::Object(object)) = value else {
        return None;
    };
    let size = if object.contains_key("chunked_sha256") {
        3
    } else {
        2
    };
    match (object.get("path"), object.get("sha256")) {
        (Some(Value::String(path)), Some(Value::String(sha256))) if object.len() == size => {
            Some(Record {
                path: PathBuf::from(path),
                sha256: sha256.clone(),
            })
        }
        _ => None,
    }
}

fn chunked_of(value: Option<&Value>) -> Option<String> {
    match value {
        Some(Value::Object(object)) => text(object.get("chunked_sha256")).map(str::to_string),
        _ => None,
    }
}

/// A well-formed record: a binary's carries both digests, any other file's only the plain one.
fn is_record(value: Option<&Value>, binary: bool) -> bool {
    let plain = record_of(value).is_some_and(|record| {
        record.sha256.len() == 64 && fang_hash::parse_hex32(&record.sha256).is_some()
    });
    plain
        && match chunked_of(value) {
            Some(chunked) => binary && is_chunked(&chunked),
            None => !binary,
        }
}

fn keys(object: &Object) -> Vec<&str> {
    let mut names: Vec<&str> = object.iter().map(|(key, _)| key).collect();
    names.sort_unstable();
    names
}

fn integer(value: Option<&Value>) -> Option<u64> {
    match value {
        Some(Value::Number(Number::Integer(integer))) => integer.as_u64(),
        _ => None,
    }
}

fn text(value: Option<&Value>) -> Option<&str> {
    match value {
        Some(Value::String(text)) => Some(text.as_str()),
        _ => None,
    }
}

/// The `per_run_verification` value every capability carries.
pub fn per_run_value() -> Value {
    let mut object = Object::new();
    for (key, text) in PER_RUN {
        object.set(key, Value::String(text.to_string()));
    }
    Value::Object(object)
}

/// Schema and structure only; no file is read.
pub fn check_fields(object: &Object) -> Result<(), String> {
    let mut required = REQUIRED.to_vec();
    if let Some(preparation) = object.get("engine_preparation") {
        if preparation.as_str() != Some("named") {
            return Err("Unexpected engine preparation contract".to_string());
        }
        required.push("engine_preparation");
    }
    if let Some(inproc) = object.get("casc_in_process") {
        if inproc.as_str() != Some(crate::v8::inproc::CASC_IN_PROCESS) {
            return Err("Unexpected in-process contract".to_string());
        }
        required.push("casc_in_process");
    }
    if let Some(first) = object.get("first_call") {
        if first.as_str() != Some(FIRST_CALL) {
            return Err("Unexpected first-call contract".to_string());
        }
        required.push("first_call");
    }
    // The EPR section is optional: an installation without the EPR producer and checker writes none. A capability
    // written by an earlier installer is still refused when its per-run verification text differs.
    if object.contains_key("epr") {
        required.push("epr");
    }
    if object.contains_key("infinite_model") {
        required.push("infinite_model");
    }
    if object.contains_key("ueq_completion") {
        required.push("ueq_completion");
    }
    if object.contains_key("epr_kernel") {
        required.push("epr_kernel");
    }
    if object.contains_key("split") {
        required.push("split");
    }
    required.sort_unstable();
    if keys(object) != required {
        return Err("Unexpected version-8 capability fields".to_string());
    }
    if text(object.get("schema")) != Some(SCHEMA)
        || text(object.get("language")) != Some(LANGUAGE)
        || integer(object.get("certificate_version")) != Some(8)
        || integer(object.get("max_input_bytes")) != Some(MAX_BYTES)
        || integer(object.get("max_certificate_bytes")) != Some(MAX_CERTIFICATE_BYTES)
        || object.get("per_run_verification") != Some(&per_run_value())
        || text(object.get("default_check")) != Some(DEFAULT_CHECK)
    {
        return Err("Unsupported version-8 capability".to_string());
    }
    for name in ["launcher", "engine", "checker"] {
        if !is_record(object.get(name), true) {
            return Err("Unexpected pinned record fields".to_string());
        }
    }
    match object.get("provenance") {
        Some(Value::Array(items)) if items.iter().all(|item| is_record(Some(item), false)) => {}
        _ => return Err("Unexpected pinned record fields".to_string()),
    }
    let section = |name: &str| -> Result<Option<&Object>, String> {
        match object.get(name) {
            Some(Value::Null) => Ok(None),
            Some(Value::Object(section)) => Ok(Some(section)),
            _ => Err(format!("Unexpected {name} capability fields")),
        }
    };
    let exact = |section: &Object, allowed: &[&[&str]], name: &str| -> Result<(), String> {
        let present = keys(section);
        if !allowed.iter().any(|fields| {
            let mut fields = fields.to_vec();
            fields.sort_unstable();
            fields == present
        }) {
            return Err(format!("Unexpected {name} capability fields"));
        }
        // Every record of a section pins a binary except the configuration files of the kernel and the older
        // profiles.
        let binary = !matches!(name, "cnf" | "ground_fof");
        for (key, value) in section.iter() {
            if key != "output_root" && !is_record(Some(value), binary && key != "installation") {
                return Err("Unexpected pinned record fields".to_string());
            }
        }
        Ok(())
    };
    if let Some(kernel) = section("kernel")? {
        exact(
            kernel,
            &[
                &KERNEL_FIELDS,
                &[
                    "entry",
                    "installation",
                    "output_root",
                    "witness",
                    "producer",
                ],
            ],
            "kernel",
        )?;
        if text(kernel.get("output_root")).is_none() {
            return Err("Unexpected kernel capability fields".to_string());
        }
    }
    if let Some(value) = section("bundle")? {
        exact(value, &[&["producer", "checker"]], "bundle")?;
    }
    if let Some(value) = section("signed")? {
        exact(
            value,
            &[
                &["producer", "checker"],
                &["producer", "checker", "single_producer"],
            ],
            "signed",
        )?;
    }
    if let Some(model) = section("model")? {
        exact(
            model,
            &[
                &["producer", "checker"],
                &["producer", "checker", "exporter"],
            ],
            "model",
        )?;
    }
    if object.contains_key("epr")
        && let Some(epr) = section("epr")?
    {
        exact(
            epr,
            &[
                &["producer", "checker"],
                &["producer", "checker", "exporter"],
            ],
            "epr",
        )?;
    }
    if object.contains_key("infinite_model")
        && let Some(infinite) = section("infinite_model")?
    {
        exact(infinite, &[&["producer", "checker"]], "infinite_model")?;
    }
    if object.contains_key("ueq_completion")
        && let Some(ueq) = section("ueq_completion")?
    {
        exact(ueq, &[&["producer", "checker"]], "ueq_completion")?;
    }
    if object.contains_key("epr_kernel")
        && let Some(kernel) = section("epr_kernel")?
    {
        check_epr_kernel_section(kernel)?;
    }
    if object.contains_key("split")
        && let Some(split) = section("split")?
    {
        exact(split, &[&SPLIT_FIELDS], "split")?;
    }
    if let Some(tstp) = section("tstp")? {
        // The single-file exporter, and any of the others.
        let optional = [
            "bundle_exporter",
            "goal_exporter",
            "inputs_exporter",
            "cited_exporter",
        ];
        let present = keys(tstp);
        if !present.contains(&"exporter")
            || present
                .iter()
                .any(|key| *key != "exporter" && !optional.contains(key))
        {
            return Err("Unexpected tstp capability fields".to_string());
        }
        exact(tstp, &[&present], "tstp")?;
    }
    if let Some(cnf) = section("cnf")? {
        exact(cnf, &[&["installation"]], "cnf")?;
    }
    if let Some(ground_fof) = section("ground_fof")? {
        exact(ground_fof, &[&["capability"]], "ground_fof")?;
    }
    Ok(())
}

/// The running launcher must be the pinned one. The executable's path comes from the /proc/self/exe link;
/// the file it names is hashed without following further links and compared with the pin.
pub fn check_launcher(capability: &Capability) -> Result<(), String> {
    let pinned = capability.launcher();
    let running =
        std::env::current_exe().map_err(|_| "Cannot locate the running launcher".to_string())?;
    let mut check = || Ok::<(), ()>(());
    match fang_hash::hash_file(&running, fang_hash::DEFAULT_FILE_LIMIT, &mut check) {
        Ok((digest, _)) if digest == pinned.sha256 => Ok(()),
        _ => Err("The running launcher differs from the installation".to_string()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn per_run_keys_are_sorted_and_complete() {
        let names: Vec<&str> = PER_RUN.iter().map(|(key, _)| *key).collect();
        assert_eq!(
            names,
            [
                "after_execution",
                "before_execution",
                "full",
                "not_per_run",
                "why"
            ]
        );
        assert!(
            PER_RUN
                .iter()
                .all(|(_, text)| !text.contains("  ") && text.is_ascii())
        );
    }

    #[test]
    fn binaries_carry_both_digests_and_other_files_one() {
        let plain = "ab".repeat(32);
        let chunked = format!("{CHUNKED_TAG}{}", "cd".repeat(32));
        let mut binary = Object::new();
        binary.set("path", "/bin/x");
        binary.set("sha256", plain.as_str());
        let file = Value::Object(binary.clone());
        binary.set("chunked_sha256", chunked.as_str());
        let pinned = Value::Object(binary.clone());
        assert!(is_record(Some(&pinned), true));
        assert!(!is_record(Some(&pinned), false));
        assert!(is_record(Some(&file), false));
        assert!(!is_record(Some(&file), true));
        for tag in ["csha256-1m:", "csha256-4m:", "csha256-8m:"] {
            binary.set("chunked_sha256", format!("{tag}{}", "cd".repeat(32)));
            assert_eq!(
                is_record(Some(&Value::Object(binary.clone())), true),
                tag == CHUNKED_TAG
            );
        }
        binary.set("chunked_sha256", plain.as_str());
        assert!(!is_record(Some(&Value::Object(binary)), true));
        assert!(is_chunked(&chunked) && !is_chunked(&plain));
    }

    #[test]
    fn required_fields_are_unique() {
        let mut fields = REQUIRED.to_vec();
        fields.sort_unstable();
        fields.dedup();
        assert_eq!(fields.len(), REQUIRED.len());
    }

    #[test]
    fn epr_kernel_requires_all_pins_with_correct_record_kinds() {
        let mut section = Object::new();
        for field in EPR_KERNEL_FIELDS {
            let mut pin = Object::new();
            pin.set("path", format!("/opt/fang/{field}"));
            pin.set("sha256", "ab".repeat(32));
            if matches!(
                field,
                "producer" | "generator" | "wrapper" | "lean" | "leanchecker"
            ) {
                pin.set(
                    "chunked_sha256",
                    format!("{CHUNKED_TAG}{}", "cd".repeat(32)),
                );
            }
            section.set(field, Value::Object(pin));
        }
        assert!(check_epr_kernel_section(&section).is_ok());
        for field in EPR_KERNEL_FIELDS {
            let mut missing = section.clone();
            missing.remove(field);
            assert!(check_epr_kernel_section(&missing).is_err(), "{field}");
        }
        let mut bad = section.clone();
        bad.get_mut("inventory")
            .unwrap()
            .as_object_mut()
            .unwrap()
            .set(
                "chunked_sha256",
                format!("{CHUNKED_TAG}{}", "cd".repeat(32)),
            );
        assert!(check_epr_kernel_section(&bad).is_err());
    }
}
