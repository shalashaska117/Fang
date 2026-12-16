// Trusted wrapper of the kernel-mode EPR route, seventh design. The generator is untrusted. This
// program reads the input files itself and never decides anything from generated text or from a
// Lean log:
// - it hashes its own running binary, and a run needs the inventory whose SHA-256 the caller pins
//   and which that same binary wrote;
// - every file of the toolchain and of the pinned module tree is checked before the generator,
//   after it and after the verifier (`pins.rs`);
// - the generator, the compile, leanchecker and the verifier each run as a transient systemd user
//   service whose sandbox properties, executable and namespaces are confirmed before the program
//   starts (`unit.rs`); each stage reads only files this program wrote and hashed, writes at most
//   one directory, and leaves nothing in its root;
// - the generated text must keep to the forms the generator emits (`forms.rs`);
// - the trusted verifier (`EprKernelVerify.lean`) builds the claim from the input bytes and the goal
//   index, prints the claim constants it used, which must equal their pinned renderings, and names
//   the SZS status the claim gives the whole file.
// A run that stops at a limit says so: the command budget and a stage's time limit (`unit.rs`), a
// limit a failed stage reported (`stops.rs`) and the size limits of the files this program reads
// are refusals in the forms of `outcome.rs`; every other refusal is an error. The budget is named
// only as the cause of what it caused: a stage that ends with an exit status of its own is judged
// by that status even if an event counter moved meanwhile, and the run stops with the budget
// refusal only when a stage was stopped without one, before the next stage, or before acceptance.
#![forbid(unsafe_code)]

mod forms;
use fang_epr_runtime::{lifetime, outcome};
mod pins;
mod protected;
mod stops;
mod unit;

use std::collections::BTreeMap;
use std::fs;
use std::io::Read as _;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const FILE_BYTES: u64 = 1 << 20;
const CERTIFICATE_BYTES: u64 = 16 << 20;
const MODULE_BYTES: u64 = 16 << 20;
const OUTPUT_BYTES: u64 = 64 << 20;
const SYSTEM_PATH: &str = "/usr/bin:/bin";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Task {
    Inputs,
    Goal(usize),
    /// The whole-file theorem, the only claim that gives SZS Theorem.
    Theorem,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Proof,
    Model,
}

struct Input {
    root: String,
    path: String,
    bytes: Vec<u8>,
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn read_bounded(path: &Path, limit: u64) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|file| file.take(limit + 1).read_to_end(&mut bytes))
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if bytes.len() as u64 > limit {
        return Err(format!("{}: more than {limit} bytes", path.display()));
    }
    Ok(bytes)
}

/// `read_bounded` for a file whose size the run's limits bound: more bytes is a limit refusal.
fn read_capped(path: &Path, limit: u64, what: &str) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|file| file.take(limit + 1).read_to_end(&mut bytes))
        .map_err(|error| format!("{}: {error}", path.display()))?;
    if bytes.len() as u64 > limit {
        return Err(format!("{}{what} exceeds {limit} bytes", outcome::RESOURCE));
    }
    Ok(bytes)
}

/// `read_capped` as UTF-8 text.
fn text_capped(path: &Path, limit: u64, what: &str) -> Result<String, String> {
    String::from_utf8(read_capped(path, limit, what)?)
        .map_err(|_| format!("{}: not UTF-8", path.display()))
}

/// The first line of a stage's standard output, for the record of a rejection.
fn first_output_line(path: &Path) -> String {
    let mut bytes = Vec::new();
    let _ = fs::File::open(path).and_then(|file| file.take(1024).read_to_end(&mut bytes));
    let line = String::from_utf8_lossy(&bytes);
    let line = line.lines().next().unwrap_or("").trim();
    if line.is_empty() {
        "no diagnostic".into()
    } else {
        line.chars()
            .map(|c| if c.is_control() { ' ' } else { c })
            .collect()
    }
}

fn create(directory: &Path) -> Result<(), String> {
    fs::create_dir(directory).map_err(|error| format!("{}: {error}", directory.display()))
}

fn mode(path: &Path, bits: u32) -> Result<(), String> {
    fs::set_permissions(path, fs::Permissions::from_mode(bits))
        .map_err(|error| format!("{}: {error}", path.display()))
}

fn text(path: &Path, limit: u64) -> Result<String, String> {
    String::from_utf8(read_bounded(path, limit)?)
        .map_err(|_| format!("{}: not UTF-8", path.display()))
}

/// A path that must not exist yet, under a canonical parent.
fn fresh(path: &str) -> Result<PathBuf, String> {
    let path = PathBuf::from(path);
    let (Some(parent), Some(name)) = (path.parent(), path.file_name()) else {
        return Err(format!("not a path to create: {}", path.display()));
    };
    pins::canonical(parent)?;
    if fs::symlink_metadata(&path).is_ok() {
        return Err(format!("{} exists", path.display()));
    }
    Ok(parent.join(name))
}

/// The SHA-256 of the binary this process runs, read through its own inode.
fn self_sha256() -> Result<String, String> {
    let bytes = fs::read("/proc/self/exe").map_err(|error| format!("/proc/self/exe: {error}"))?;
    Ok(fang_hash::sha256_hex(&bytes))
}

/// Files this program wrote for a stage, with their hashes; checked again after each stage.
#[derive(Default)]
struct Sealed {
    files: Vec<(PathBuf, String)>,
}

impl Sealed {
    fn write(&mut self, path: &Path, bytes: &[u8]) -> Result<(), String> {
        fs::write(path, bytes).map_err(|error| format!("{}: {error}", path.display()))?;
        mode(path, 0o444)?;
        self.files
            .push((path.to_path_buf(), fang_hash::sha256_hex(bytes)));
        Ok(())
    }

    fn check(&self) -> Result<(), String> {
        for (path, sha256) in &self.files {
            if pins::digest(path)? != *sha256 {
                return Err(format!("a stage input changed: {}", path.display()));
            }
        }
        Ok(())
    }
}

/// Flag values by flag.
type Flags = BTreeMap<String, Vec<String>>;

/// `--flag value` pairs up to the first argument that is not a known flag.
fn flags<'a>(
    args: &'a [String],
    known: &[&str],
    repeated: &[&str],
) -> Result<(Flags, &'a [String]), String> {
    let mut found = Flags::new();
    let mut index = 0;
    while let Some(flag) = args.get(index)
        && (known.contains(&flag.as_str()) || repeated.contains(&flag.as_str()))
    {
        let value = args
            .get(index + 1)
            .ok_or_else(|| format!("{flag} needs a value"))?;
        let values = found.entry(flag.clone()).or_default();
        if !values.is_empty() && !repeated.contains(&flag.as_str()) {
            return Err(format!("{flag} given twice"));
        }
        values.push(value.clone());
        index += 2;
    }
    Ok((found, &args[index..]))
}

fn single(found: &Flags, flag: &str) -> Result<String, String> {
    found
        .get(flag)
        .and_then(|values| values.first())
        .cloned()
        .ok_or_else(|| format!("missing {flag}"))
}

fn limits(found: &Flags) -> Result<lifetime::Limits, String> {
    let mut limits = lifetime::Limits::default();
    for (flag, value) in [
        ("--wall-seconds", &mut limits.wall_seconds),
        ("--memory-mib", &mut limits.memory_mib),
        ("--tasks-max", &mut limits.tasks),
    ] {
        if let Some(values) = found.get(flag) {
            *value = values[0].parse().map_err(|_| format!("invalid {flag}"))?;
        }
    }
    limits.validate()
}

/// A regular file, by its canonical path.
fn regular(value: &str) -> Result<PathBuf, String> {
    let path = fs::canonicalize(value).map_err(|error| format!("{value}: {error}"))?;
    if !fs::symlink_metadata(&path).is_ok_and(|info| info.is_file()) {
        return Err(format!("not a regular file: {}", path.display()));
    }
    Ok(path)
}

struct Options {
    inventory: PathBuf,
    inventory_sha256: String,
    generator: PathBuf,
    work: PathBuf,
    certificate: PathBuf,
    readable: Vec<PathBuf>,
    task: Task,
    triples: Vec<String>,
    limits: lifetime::Limits,
    owner: Option<lifetime::Owner>,
}

fn run_options(args: &[String]) -> Result<Options, String> {
    let (found, rest) = flags(
        args,
        &[
            "--inventory",
            "--inventory-sha256",
            "--generator",
            "--work",
            "--certificate",
            "--wall-seconds",
            "--memory-mib",
            "--tasks-max",
            "--owner-scope",
            "--owner-slice",
        ],
        &["--readable"],
    )?;
    let (task, rest) = match rest {
        [flag, rest @ ..] if flag == "--inputs" => (Task::Inputs, rest),
        [flag, rest @ ..] if flag == "--theorem" => (Task::Theorem, rest),
        [flag, goal, rest @ ..] if flag == "--goal" => (
            Task::Goal(goal.parse().map_err(|_| "invalid goal index")?),
            rest,
        ),
        _ => return Err("expected --inputs, --theorem or --goal N".into()),
    };
    if rest.is_empty() || rest.len() % 3 != 0 {
        return Err("expected ROOT PATH FILE triples".into());
    }
    Ok(Options {
        inventory: PathBuf::from(single(&found, "--inventory")?),
        inventory_sha256: single(&found, "--inventory-sha256")?,
        generator: regular(&single(&found, "--generator")?)?,
        work: fresh(&single(&found, "--work")?)?,
        certificate: PathBuf::from(single(&found, "--certificate")?),
        readable: found
            .get("--readable")
            .cloned()
            .unwrap_or_default()
            .iter()
            .map(|value| regular(value))
            .collect::<Result<_, _>>()?,
        task,
        triples: rest.to_vec(),
        limits: limits(&found)?,
        owner: match (found.get("--owner-scope"), found.get("--owner-slice")) {
            (None, None) => None,
            (Some(scope), Some(slice)) => Some(lifetime::Owner {
                scope: scope[0].clone(),
                slice: slice[0].clone(),
            }),
            _ => return Err("owner-scope and owner-slice must be given together".into()),
        },
    })
}

fn base_env() -> Vec<(String, String)> {
    vec![
        ("PATH".into(), SYSTEM_PATH.into()),
        ("HOME".into(), "/tmp".into()),
        ("LANG".into(), "C.UTF-8".into()),
    ]
}

/// The verifier's output, checked against the inventory: every loaded module from its pinned
/// path, every claim constant equal to its pinned rendering, then the acceptance line.
fn verified_claim(
    output: &str,
    inventory: &pins::Inventory,
) -> Result<(String, String, String), String> {
    let modules: BTreeMap<&str, PathBuf> = inventory
        .modules
        .iter()
        .map(|module| (module.name.as_str(), inventory.olean(module)))
        .collect();
    let lines: Vec<&str> = output.lines().collect();
    let Some((accepted, rest)) = lines.split_last() else {
        return Err("the verifier printed nothing".into());
    };
    let mut constants = 0;
    for line in rest {
        let fields: Vec<&str> = line.splitn(3, '\t').collect();
        match fields.as_slice() {
            ["module", name, file] => {
                if modules.get(name).map(|path| path.as_os_str())
                    != Some(std::ffi::OsStr::new(file))
                {
                    return Err(format!(
                        "the verifier loaded {name} from outside the inventory"
                    ));
                }
            }
            ["constant", name, rendering] => {
                if inventory.constants.get(*name)
                    != Some(&fang_hash::sha256_hex(rendering.as_bytes()))
                {
                    return Err(format!(
                        "claim constant differs from the pinned build: {name}"
                    ));
                }
                constants += 1;
            }
            _ => return Err("unexpected verifier output".into()),
        }
    }
    if constants == 0 {
        return Err("the verifier printed no claim constant".into());
    }
    let fields: Vec<&str> = accepted.split('\t').collect();
    let ["accepted", claim, szs, axioms] = fields.as_slice() else {
        return Err("unexpected verifier acceptance".into());
    };
    Ok(((*claim).to_owned(), (*szs).to_owned(), (*axioms).to_owned()))
}

/// The directory holds exactly the files named.
fn holds_only(directory: &Path, names: &[&str]) -> Result<(), String> {
    let mut found: Vec<String> = fs::read_dir(directory)
        .map_err(|error| format!("{}: {error}", directory.display()))?
        .flatten()
        .map(|entry| entry.file_name().to_string_lossy().into_owned())
        .collect();
    found.sort();
    if found != names {
        return Err(format!("{} holds {found:?}", directory.display()));
    }
    Ok(())
}

/// A stage directory under the work directory, and the stage's own subdirectories.
fn stage_dir(work: &Path, name: &str) -> Result<PathBuf, String> {
    let directory = work.join(name);
    create(&directory)?;
    Ok(directory)
}

fn run(args: &[String], own: &str) -> Result<String, String> {
    let started = std::time::Instant::now();
    let options = run_options(args)?;
    let life = lifetime::Lifetime::start_owned(options.limits, started, options.owner.clone())?;
    protected::runtime()?;
    let protected_wrapper = protected::executable()?;
    protected::file(&options.inventory)?;
    let inventory = pins::Inventory::load_pinned(&options.inventory, &options.inventory_sha256)?;
    if inventory.wrapper != own {
        return Err("this wrapper binary is not the one the inventory pins".into());
    }
    protected::file(&inventory.verifier)?;
    let protected_toolchain =
        protected::tree(&inventory.toolchain, &inventory.toolchain_tree, true)?;
    let protected_modules =
        protected::tree(&inventory.modules_dir, &inventory.modules_tree, false)?;
    pins::check_layout(
        &inventory.toolchain,
        &[&inventory.modules_dir, &inventory.verifier],
    )?;
    let work = options.work.clone();
    for path in [
        &inventory.toolchain,
        &inventory.modules_dir,
        &inventory.verifier,
        &options.generator,
        &options.certificate,
    ]
    .into_iter()
    .chain(&options.readable)
    {
        if pins::overlaps(&work, path) {
            return Err(format!("the work directory overlaps {}", path.display()));
        }
    }
    create(&work)?;
    mode(&work, 0o700)?;
    life.write_record(&work.join("lifetime.properties"))?;
    fs::write(work.join("protected-install.properties"), format!("policy=root-owned-ancestors-and-tree-v1\nwrapper={}\ntoolchain_entries={protected_toolchain}\nmodule_entries={protected_modules}\n", protected_wrapper.display())).map_err(|e|e.to_string())?;
    let mut sealed = Sealed::default();
    let gate = work.join("gate");
    fs::copy("/proc/self/exe", &gate).map_err(|error| format!("{}: {error}", gate.display()))?;
    mode(&gate, 0o555)?;
    if pins::digest(&gate)? != own {
        return Err("the gate copy differs from this binary".into());
    }
    sealed.files.push((gate.clone(), own.to_owned()));
    // The generator reads copies of exactly the bytes the claim is about.
    let inputs_dir = work.join("inputs");
    create(&inputs_dir)?;
    let certificate = read_capped(&options.certificate, CERTIFICATE_BYTES, "the certificate")?;
    let certificate_copy = inputs_dir.join("certificate");
    sealed.write(&certificate_copy, &certificate)?;
    let mut generator_args = vec![
        "--stage".to_owned(),
        "kernel".into(),
        "--certificate".into(),
        certificate_copy.display().to_string(),
    ];
    // The whole-file theorem of a file with one conjecture is in the generator's goal-0 module.
    match options.task {
        Task::Inputs => generator_args.push("--inputs".into()),
        Task::Goal(index) => generator_args.extend(["--goal".to_owned(), index.to_string()]),
        Task::Theorem => generator_args.extend(["--goal".to_owned(), "0".to_owned()]),
    }
    let mut inputs = Vec::new();
    for (index, triple) in options.triples.chunks_exact(3).enumerate() {
        if triple[0] != "base" && triple[0] != "tptp" {
            return Err(format!("invalid root {}", triple[0]));
        }
        if triple[1].contains(['\t', '\n']) {
            return Err("invalid path".into());
        }
        let bytes = read_capped(
            Path::new(&triple[2]),
            FILE_BYTES,
            &format!("input file {index}"),
        )?;
        let copy = inputs_dir.join(format!("input-{index}"));
        sealed.write(&copy, &bytes)?;
        generator_args.extend([
            triple[0].clone(),
            triple[1].clone(),
            copy.display().to_string(),
        ]);
        inputs.push(Input {
            root: triple[0].clone(),
            path: triple[1].clone(),
            bytes,
        });
    }
    mode(&inputs_dir, 0o555)?;
    let kind = if certificate.starts_with(b"(fang-proof ")
        || certificate.starts_with(b"(fang-epr-proof ")
    {
        Kind::Proof
    } else if certificate.starts_with(b"fang-model ") {
        Kind::Model
    } else {
        return Err("unknown certificate kind".into());
    };
    if options.task == Task::Theorem && kind == Kind::Model {
        return Err("a countermodel gives no theorem".into());
    }
    let first = pins::check(&inventory)?;
    let mut readable = vec![inputs_dir.clone(), options.generator.clone()];
    readable.extend(options.readable.iter().cloned());
    let generated = unit::run(
        &unit::Stage {
            name: "generator",
            directory: &stage_dir(&work, "generator")?,
            gate: &gate,
            gate_sha256: own,
            program: &options.generator,
            args: generator_args,
            env: base_env(),
            readable,
            writable: Vec::new(),
            stdin: None,
            minutes: 1,
        },
        &life,
    )?;
    sealed.check()?;
    if generated.code != 0 {
        if let Some(stop) = stops::generator(generated.code, &generated.stdout, &generated.stderr)?
        {
            return Err(stop);
        }
        return Err(format!(
            "generator exit {}: {}",
            generated.code,
            generated.reason()
        ));
    }
    let module = text_capped(&generated.stdout, MODULE_BYTES, "the generated module")?;
    // The text gets a directory the generator never saw, created after its unit was gone.
    let compile_in = work.join("compile-in");
    let compile_out = work.join("compile-out");
    create(&compile_in)?;
    create(&compile_out)?;
    let source = compile_in.join(format!("{}.lean", pins::MODULE));
    sealed.write(&source, module.as_bytes())?;
    mode(&compile_in, 0o555)?;
    forms::check(&module)?;
    let second = pins::check(&inventory)?;
    let lean_readable = vec![inventory.toolchain.clone(), inventory.modules_dir.clone()];
    let olean = compile_out.join(format!("{}.olean", pins::MODULE));
    let mut lean_env = base_env();
    lean_env.push((
        "LEAN_PATH".into(),
        inventory.modules_dir.display().to_string(),
    ));
    let mut compile_readable = lean_readable.clone();
    compile_readable.push(compile_in.clone());
    let compiled = unit::run(
        &unit::Stage {
            name: "lean",
            directory: &stage_dir(&work, "lean")?,
            gate: &gate,
            gate_sha256: own,
            program: &inventory.lean(),
            args: vec![
                "-j1".into(),
                "-M7168".into(),
                "-DwarningAsError=true".into(),
                "-R".into(),
                compile_in.display().to_string(),
                "-o".into(),
                olean.display().to_string(),
                source.display().to_string(),
            ],
            env: lean_env,
            readable: compile_readable,
            writable: vec![compile_out.clone()],
            stdin: None,
            minutes: 4,
        },
        &life,
    )?;
    sealed.check()?;
    if compiled.code != 0 {
        if compiled.code == 1 {
            if let Some(stop) =
                stops::compile(&source, &module, &compiled.stdout, &compiled.stderr)?
            {
                return Err(stop);
            }
            // Lean removes its partial module file when it cannot write it.
            if holds_only(&compile_out, &[]).is_ok()
                && let Some(stop) =
                    stops::olean_limit(&source, &olean, &compiled.stdout, &compiled.stderr)?
            {
                return Err(stop);
            }
        }
        return Err(format!(
            "Lean rejected the module (exit {}): {}",
            compiled.code,
            first_output_line(&compiled.stdout)
        ));
    }
    if !fs::symlink_metadata(&olean).is_ok_and(|info| info.is_file()) {
        return Err("Lean wrote no module file".into());
    }
    // The compile's only writable directory holds its module and nothing else.
    holds_only(&compile_out, &[&format!("{}.olean", pins::MODULE)])?;
    // The compiled module gets a directory of its own, created after the compile's unit was gone.
    let checked = work.join("module");
    create(&checked)?;
    let copied = checked.join(format!("{}.olean", pins::MODULE));
    sealed.write(
        &copied,
        &fs::read(&olean).map_err(|error| error.to_string())?,
    )?;
    mode(&checked, 0o555)?;
    let module_file = format!("{}.olean", pins::MODULE);
    holds_only(&checked, &[&module_file])?;
    let mut checker_readable = lean_readable.clone();
    checker_readable.push(checked.clone());
    // leanchecker finds its toolchain by running `lean`; the module directory comes first on its
    // search path, and the module tree holds nothing named like the module.
    let mut checker_env = base_env();
    checker_env[0].1 = format!("{}/bin:{SYSTEM_PATH}", inventory.toolchain.display());
    checker_env.push((
        "LEAN_PATH".into(),
        format!("{}:{}", checked.display(), inventory.modules_dir.display()),
    ));
    let replayed = unit::run(
        &unit::Stage {
            name: "leanchecker",
            directory: &stage_dir(&work, "leanchecker")?,
            gate: &gate,
            gate_sha256: own,
            program: &inventory.leanchecker(),
            args: vec![pins::MODULE.to_owned()],
            env: checker_env,
            readable: checker_readable.clone(),
            writable: Vec::new(),
            stdin: None,
            minutes: 4,
        },
        &life,
    )?;
    sealed.check()?;
    if replayed.code != 0 {
        return Err(format!(
            "leanchecker exit {}: {}",
            replayed.code,
            replayed.reason()
        ));
    }
    let verifier_in = work.join("verifier-in");
    create(&verifier_in)?;
    let stdin: String = inputs
        .iter()
        .map(|input| format!("{}\t{}\t{}\n", input.root, input.path, hex(&input.bytes)))
        .collect();
    let stdin_file = verifier_in.join("stdin");
    sealed.write(&stdin_file, stdin.as_bytes())?;
    mode(&verifier_in, 0o555)?;
    let mut verify_args = vec![
        "-j1".to_owned(),
        "--run".into(),
        inventory.verifier.display().to_string(),
        "--search".into(),
        inventory.modules_dir.display().to_string(),
        "--olean".into(),
        copied.display().to_string(),
        "--kind".into(),
        match kind {
            Kind::Proof => "proof".into(),
            Kind::Model => "model".into(),
        },
    ];
    match options.task {
        Task::Inputs => verify_args.push("--inputs".into()),
        Task::Goal(index) => verify_args.extend(["--goal".to_owned(), index.to_string()]),
        Task::Theorem => verify_args.push("--theorem".into()),
    }
    let mut verifier_readable = checker_readable;
    verifier_readable.extend([verifier_in.clone(), inventory.verifier.clone()]);
    let verified = unit::run(
        &unit::Stage {
            name: "verifier",
            directory: &stage_dir(&work, "verifier")?,
            gate: &gate,
            gate_sha256: own,
            program: &inventory.lean(),
            args: verify_args,
            env: base_env(),
            readable: verifier_readable,
            writable: Vec::new(),
            stdin: Some(stdin_file),
            minutes: 4,
        },
        &life,
    )?;
    sealed.check()?;
    if verified.code != 0 {
        return Err(format!("verifier: {}", verified.reason()));
    }
    let (claim, szs, axioms) = verified_claim(
        &text_capped(&verified.stdout, OUTPUT_BYTES, "the verifier output")?,
        &inventory,
    )?;
    let third = pins::check(&inventory)?;
    holds_only(&checked, &[&module_file])?;
    if self_sha256()? != own {
        return Err("the wrapper binary changed during the run".into());
    }
    life.check()?;
    Ok(format!(
        "accepted\t{claim}\tszs {szs}\t{axioms}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}\t{:.1}",
        generated.seconds,
        compiled.seconds,
        replayed.seconds,
        verified.seconds,
        first.seconds,
        second.seconds,
        third.seconds
    ))
}

/// The verifier's `--inventory` listing: loaded modules with their files, and constant renderings.
type Listing = (Vec<(String, PathBuf)>, BTreeMap<String, String>);

#[allow(clippy::too_many_arguments)]
fn listing(
    life: &lifetime::Lifetime,
    out: &Path,
    name: &str,
    gate: &Path,
    gate_sha256: &str,
    toolchain: &Path,
    verifier: &Path,
    search: &[PathBuf],
) -> Result<Listing, String> {
    let mut readable = vec![toolchain.to_path_buf(), verifier.to_path_buf()];
    readable.extend(search.iter().cloned());
    let search_path = search
        .iter()
        .map(|directory| directory.display().to_string())
        .collect::<Vec<_>>()
        .join(":");
    let listed = unit::run(
        &unit::Stage {
            name,
            directory: &stage_dir(out, name)?,
            gate,
            gate_sha256,
            program: &toolchain.join("bin/lean"),
            args: vec![
                "-j1".into(),
                "--run".into(),
                verifier.display().to_string(),
                "--inventory".into(),
                "--search".into(),
                search_path,
            ],
            env: base_env(),
            readable,
            writable: Vec::new(),
            stdin: None,
            minutes: 10,
        },
        life,
    )?;
    if listed.code != 0 {
        return Err(format!("verifier --inventory: {}", listed.reason()));
    }
    let output = text(&listed.stdout, OUTPUT_BYTES)?;
    let mut loaded = Vec::new();
    let mut constants = BTreeMap::new();
    for line in output.lines() {
        let fields: Vec<&str> = line.splitn(3, '\t').collect();
        match fields.as_slice() {
            ["module", name, path] => loaded.push(((*name).to_owned(), PathBuf::from(path))),
            ["constant", name, rendering] => {
                constants.insert(
                    (*name).to_owned(),
                    fang_hash::sha256_hex(rendering.as_bytes()),
                );
            }
            ["inventory", _] => {}
            _ => return Err("unexpected verifier output".into()),
        }
    }
    Ok((loaded, constants))
}

fn seal_tree(directory: &Path) -> Result<(), String> {
    for entry in fs::read_dir(directory).map_err(|error| error.to_string())? {
        let path = entry.map_err(|error| error.to_string())?.path();
        if fs::symlink_metadata(&path).is_ok_and(|info| info.is_dir()) {
            seal_tree(&path)?;
        } else {
            mode(&path, 0o444)?;
        }
    }
    mode(directory, 0o555)
}

/// `inventory --toolchain DIR --search DIR:... --verifier FILE --out DIR`: freezes the verifier,
/// copies every file of every module the allowed imports load from outside the toolchain into a
/// module tree of its own, records the toolchain and that tree whole, and checks the result once.
fn inventory(args: &[String], own: &str) -> Result<String, String> {
    let started = std::time::Instant::now();
    let (found, rest) = flags(
        args,
        &[
            "--toolchain",
            "--search",
            "--verifier",
            "--out",
            "--reuse",
            "--wall-seconds",
            "--memory-mib",
            "--tasks-max",
        ],
        &[],
    )?;
    if !rest.is_empty() {
        return Err("unexpected arguments".into());
    }
    // An earlier module tree whose byte-identical files are hard-linked instead of copied.
    let reuse = found
        .get("--reuse")
        .and_then(|values| values.first())
        .map(PathBuf::from);
    let toolchain = PathBuf::from(single(&found, "--toolchain")?);
    let search: Vec<PathBuf> = single(&found, "--search")?
        .split(':')
        .map(PathBuf::from)
        .collect();
    let out = fresh(&single(&found, "--out")?)?;
    let life = lifetime::Lifetime::start(limits(&found)?, started, None)?;
    let search_refs: Vec<&Path> = search.iter().map(PathBuf::as_path).collect();
    pins::check_layout(&toolchain, &search_refs)?;
    create(&out)?;
    life.write_record(&out.join("lifetime.properties"))?;
    let toolchain_tree = pins::toolchain_tree(&toolchain)?;
    let verifier = out.join("EprKernelVerify.lean");
    fs::copy(single(&found, "--verifier")?, &verifier)
        .map_err(|error| format!("{}: {error}", verifier.display()))?;
    mode(&verifier, 0o444)?;
    let gate = out.join("gate");
    fs::copy("/proc/self/exe", &gate).map_err(|error| format!("{}: {error}", gate.display()))?;
    mode(&gate, 0o555)?;
    if pins::digest(&gate)? != own {
        return Err("the gate copy differs from this binary".into());
    }
    let (loaded, constants) = listing(
        &life, &out, "listing", &gate, own, &toolchain, &verifier, &search,
    )?;
    let library = toolchain.join("lib/lean");
    let modules_dir = out.join("modules");
    create(&modules_dir)?;
    let mut modules = Vec::new();
    for (name, path) in &loaded {
        let relative = name.replace('.', "/");
        if *path == library.join(format!("{relative}.olean")) {
            modules.push(pins::Module {
                name: name.clone(),
                origin: pins::Origin::Toolchain,
                relative,
            });
            continue;
        }
        let directory = search
            .iter()
            .find(|directory| *path == directory.join(format!("{relative}.olean")))
            .ok_or_else(|| format!("module {name} read from outside the given directories"))?;
        for file in pins::module_files(directory, &relative)? {
            let target = modules_dir.join(
                file.strip_prefix(directory)
                    .map_err(|_| "module file outside its directory")?,
            );
            if let Some(parent) = target.parent() {
                fs::create_dir_all(parent).map_err(|error| error.to_string())?;
            }
            if fs::symlink_metadata(&target).is_ok() {
                return Err(format!("two modules write {}", target.display()));
            }
            let earlier = reuse
                .as_ref()
                .map(|tree| tree.join(file.strip_prefix(directory).unwrap_or(Path::new(""))));
            let same = match &earlier {
                Some(earlier) if fs::symlink_metadata(earlier).is_ok_and(|info| info.is_file()) => {
                    pins::digest(earlier)? == pins::digest(&file)?
                }
                _ => false,
            };
            match earlier {
                Some(earlier) if same => fs::hard_link(&earlier, &target),
                _ => fs::copy(&file, &target).map(drop),
            }
            .map_err(|error| format!("{}: {error}", target.display()))?;
        }
        modules.push(pins::Module {
            name: name.clone(),
            origin: pins::Origin::Modules,
            relative,
        });
    }
    seal_tree(&modules_dir)?;
    // The same listing again, now from the module tree alone.
    let (again, constants_again) = listing(
        &life,
        &out,
        "relisting",
        &gate,
        own,
        &toolchain,
        &verifier,
        std::slice::from_ref(&modules_dir),
    )?;
    let pinned = pins::Inventory {
        wrapper: own.to_owned(),
        toolchain: toolchain.clone(),
        toolchain_tree,
        modules_dir: modules_dir.clone(),
        modules_tree: pins::tree(&modules_dir, false)?,
        verifier_sha256: pins::digest(&verifier)?,
        verifier: verifier.clone(),
        modules,
        constants,
    };
    if again.len() != pinned.modules.len()
        || again
            .iter()
            .zip(&pinned.modules)
            .any(|((name, path), module)| *name != module.name || *path != pinned.olean(module))
        || constants_again != pinned.constants
    {
        return Err("the module tree does not reproduce the listing".into());
    }
    let file = out.join("inventory.tsv");
    let written = pinned.write();
    fs::write(&file, &written).map_err(|error| format!("{}: {error}", file.display()))?;
    mode(&file, 0o444)?;
    let report = pins::check(&pins::Inventory::load(&file)?)?;
    let copied = pinned
        .modules_tree
        .values()
        .filter(|value| *value != "directory")
        .count();
    life.check()?;
    Ok(format!(
        "inventory\t{}\t{} modules\t{copied} module files\t{} toolchain entries\t{} constants\t{} entries checked in {:.1} s",
        fang_hash::sha256_hex(written.as_bytes()),
        pinned.modules.len(),
        pinned.toolchain_tree.len(),
        pinned.constants.len(),
        report.entries,
        report.seconds
    ))
}

/// `pins --inventory FILE`: one check pass, as the wrapper runs it.
fn pins_command(args: &[String]) -> Result<String, String> {
    let (found, rest) = flags(args, &["--inventory"], &[])?;
    if !rest.is_empty() {
        return Err("unexpected arguments".into());
    }
    let inventory = pins::Inventory::load(Path::new(&single(&found, "--inventory")?))?;
    let report = pins::check(&inventory)?;
    Ok(format!(
        "pins\t{} entries\t{:.1} s",
        report.entries, report.seconds
    ))
}

/// `forms FILE`: the allow-list check alone.
fn forms_command(args: &[String]) -> Result<String, String> {
    let [file] = args else {
        return Err("usage: forms FILE".into());
    };
    forms::check(&text(Path::new(file), MODULE_BYTES)?)?;
    Ok("forms\tok".into())
}

/// `vocabulary FILE...`: the vocabulary of the given modules, in the form of `forms.tsv`.
fn vocabulary(args: &[String]) -> Result<String, String> {
    let modules = args
        .iter()
        .map(|file| text(Path::new(file), MODULE_BYTES))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(forms::derive(&modules)?.write().trim_end().to_owned())
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rest = args.get(1..).unwrap_or_default();
    if args.first().map(String::as_str) == Some("stage-gate") {
        let Err(error) = unit::gate(rest);
        eprintln!("{error}");
        return ExitCode::from(125);
    }
    let result = self_sha256().and_then(|own| match args.first().map(String::as_str) {
        Some("run") => run(rest, &own),
        Some("inventory") => inventory(rest, &own),
        Some("pins") => pins_command(rest),
        Some("forms") => forms_command(rest),
        Some("vocabulary") => vocabulary(rest),
        Some("self") => Ok(format!("wrapper\t{own}")),
        _ => Err("usage: run | inventory | pins | forms | vocabulary | self".into()),
    });
    match result {
        Ok(line) => {
            println!("{line}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("refused: {error}");
            ExitCode::FAILURE
        }
    }
}
