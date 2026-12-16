// Runs one stage (the generator, the compile, leanchecker or the verifier) as a transient systemd
// user service. The service is forked by the user manager, so it inherits no descriptor of this
// process: standard input is null and output goes to files opened by the manager. It gets a cgroup
// in the command's slice and binds to the wrapper's scope. Its root holds only symbolic links to
// usr/; /usr and /etc and the paths the stage needs are bound into it, read-only except the
// stage's output directory. /tmp and /var/tmp are private tmpfs mounts, /home and /root an empty
// read-only tmpfs, /dev a private set of pseudo devices with /dev/pts, /dev/mqueue and
// /dev/hugepages masked and /dev/shm private, and the journal sockets are not bound in. Every
// other sandbox property below is set too.
//
// The program does not start until the properties are confirmed: the unit runs the gate (a copy of
// this binary the wrapper wrote and hashed), which waits for a read-only go file. The
// wrapper reads the unit's effective properties with `systemctl --user show` and compares every
// one with the value it asked for (with Type=exec, the unit is active only once the gate runs),
// hashes the executable of the unit's main process through
// /proc/<pid>/exe, and requires its namespaces to differ from this process's; only then does it
// send `go`, and otherwise it kills the unit and refuses. After the stage exits, the unit must
// be gone, and the stage's root may hold only the mount points systemd made; it is then removed.
//
// How a stage ended is read from systemd, never from the program's output. Every exit status counts
// as a successful termination (`SuccessExitStatus`), so the unit stays loaded in state `exited` and
// its exit status can be read; `--collect` unloads a unit as soon as it fails, so a failed unit
// leaves no record to read. An exit status is the stage's own ending and is returned even if an
// event counter of the command cgroup moved meanwhile, so a budget event never hides a rejection;
// the counters were zero when the program started. Any other ending is a failure: it is reported
// as the command budget if a counter moved, as the stage's time limit if that much time has passed
// since the unit was started (the unit's own clock starts later, so its limit cannot have been
// reached earlier), and otherwise as a stage failure. The program is the init process of its PID
// namespace, which the kernel does not stop with SIGXFSZ: a write past the file-size limit fails
// with EFBIG and the program reports it (`stops.rs` reads Lean's report). The stage's memory limit
// leaves the wrapper `WRAPPER_RESERVE_MIB` of the command budget, so a stage that exhausts its
// memory is stopped in its own cgroup and the wrapper survives to report it.

use fang_epr_runtime::outcome;
use std::collections::BTreeMap;
use std::fs;
use std::io::Read as _;
use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
use std::os::unix::process::CommandExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const SYSTEMD_RUN: &str = "/usr/bin/systemd-run";
const SYSTEMCTL: &str = "/usr/bin/systemctl";
/// System calls the stage's filter must not allow.
const FORBIDDEN_CALLS: [&str; 20] = [
    "mount",
    "umount2",
    "pivot_root",
    "chroot",
    "ptrace",
    "bpf",
    "init_module",
    "finit_module",
    "kexec_load",
    "open_by_handle_at",
    "setns",
    "unshare",
    "perf_event_open",
    "process_vm_writev",
    "swapon",
    "reboot",
    "fsopen",
    "move_mount",
    "open_tree",
    "userfaultfd",
];
/// Device directories replaced by empty tmpfs mounts (read-only) or a private one (`/dev/shm`).
const MASKED: &str = "/dev/pts:ro /dev/mqueue:ro /dev/hugepages:ro /dev/shm:mode=1777";
/// Namespaces the stage's main process must not share with this process.
const NAMESPACES: [&str; 6] = ["mnt", "pid", "net", "ipc", "uts", "user"];
/// Host aliases mounted read-only into ordinary root directories. No symlink enters the artifact tree.
const SYSTEM_ALIASES: [&str; 5] = ["bin", "lib", "lib64", "lib32", "sbin"];
/// The most memory a stage may use, as before; less when the command budget is smaller.
pub const STAGE_MEMORY_BYTES: u64 = 4 << 30;
/// Memory of the command budget kept for the wrapper and its short-lived systemctl, busctl and
/// timeout children while a stage runs. On the four positive kernel cases the wrapper's scope held
/// at most 98.1 MiB while a stage ran, 39.2 MiB of it anonymous and the rest page cache; its
/// larger peaks (139 MiB anonymous) come between stages, from the pin checks. Beyond that it holds
/// the certificate and the module text (16 MiB each at most) and the inputs (1 MiB each).
pub const WRAPPER_RESERVE_MIB: u64 = 128;
/// Every file a stage writes, its standard output and error included, is limited to this size.
pub const FILE_SIZE_BYTES: u64 = 64 << 20;

/// The memory limit of every stage of a command with this budget.
pub fn stage_memory(budget_mib: u64) -> Result<u64, String> {
    let left = budget_mib
        .checked_sub(WRAPPER_RESERVE_MIB)
        .filter(|mib| *mib >= 32)
        .ok_or_else(|| {
            format!(
                "{}a memory budget of {budget_mib} MiB leaves less than 32 MiB for a stage after the wrapper's {WRAPPER_RESERVE_MIB} MiB",
                outcome::RESOURCE
            )
        })?;
    Ok((left << 20).min(STAGE_MEMORY_BYTES))
}

/// Exit statuses 1 to 255, as `systemctl show` lists them.
fn success_exit_status() -> String {
    (1..=255)
        .map(|code: u32| code.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

pub struct Stage<'a> {
    pub name: &'a str,
    /// The stage's own directory: its root, standard output and error go here.
    pub directory: &'a Path,
    /// The copy of this binary that runs as the gate.
    pub gate: &'a Path,
    /// The SHA-256 the gate's executable must have when the unit runs it.
    pub gate_sha256: &'a str,
    pub program: &'a Path,
    pub args: Vec<String>,
    pub env: Vec<(String, String)>,
    pub readable: Vec<PathBuf>,
    pub writable: Vec<PathBuf>,
    pub stdin: Option<PathBuf>,
    /// Wall-clock limit, a whole number of minutes.
    pub minutes: u32,
}

pub struct Ran {
    pub code: i32,
    pub seconds: f64,
    pub stdout: PathBuf,
    pub stderr: PathBuf,
}

impl Ran {
    /// The first line of the program's standard error.
    pub fn reason(&self) -> String {
        fs::read_to_string(&self.stderr)
            .ok()
            .and_then(|text| text.lines().next().map(str::to_owned))
            .unwrap_or_else(|| "no diagnostic".into())
    }
}

fn systemctl(runtime: &str, args: &[&str]) -> Result<String, String> {
    let mut arguments = vec!["--user".to_string()];
    arguments.extend(args.iter().map(|s| (*s).to_string()));
    crate::lifetime::command(runtime, SYSTEMCTL, &arguments)
}

fn properties(text: &str) -> BTreeMap<String, String> {
    text.lines()
        .filter_map(|line| line.split_once('='))
        .map(|(key, value)| (key.to_owned(), value.to_owned()))
        .collect()
}

fn binds(paths: &[PathBuf]) -> String {
    paths
        .iter()
        .map(|path| format!("{0}:{0}:rbind", path.display()))
        .collect::<Vec<_>>()
        .join(" ")
}

/// The properties asked for, as `systemctl show` reports them.
fn expected(
    stage: &Stage,
    root: &Path,
    readable: &[PathBuf],
    memory: u64,
) -> Vec<(&'static str, String)> {
    let fixed = [
        ("MountAPIVFS", "yes"),
        ("PrivateTmp", "yes"),
        ("PrivateTmpEx", "disconnected"),
        ("PrivateDevices", "yes"),
        ("PrivateNetwork", "yes"),
        ("PrivateIPC", "yes"),
        ("PrivatePIDs", "yes"),
        ("PrivateUsersEx", "self"),
        ("ProtectSystem", "strict"),
        ("ProtectHome", "tmpfs"),
        ("ProtectControlGroups", "yes"),
        ("ProtectKernelTunables", "yes"),
        ("ProtectKernelModules", "yes"),
        ("ProtectKernelLogs", "yes"),
        ("ProtectClock", "yes"),
        ("ProtectHostname", "yes"),
        ("ProtectProc", "invisible"),
        ("ProcSubset", "pid"),
        ("BindLogSockets", "no"),
        ("TemporaryFileSystem", MASKED),
        ("NoNewPrivileges", "yes"),
        ("RestrictNamespaces", "yes"),
        ("RestrictSUIDSGID", "yes"),
        ("LockPersonality", "yes"),
        ("RestrictRealtime", "yes"),
        ("RestrictAddressFamilies", "AF_UNIX"),
        ("SystemCallArchitectures", "native"),
        ("SystemCallErrorNumber", "1"),
        ("CapabilityBoundingSet", ""),
        ("KillMode", "control-group"),
        ("MemorySwapMax", "0"),
        ("TasksMax", "512"),
        ("TimeoutStopUSec", "1s"),
        ("DynamicUser", "no"),
        ("Type", "exec"),
        ("RemainAfterExit", "yes"),
    ];
    let mut expected: Vec<(&'static str, String)> = fixed
        .iter()
        .map(|(key, value)| (*key, (*value).to_owned()))
        .collect();
    expected.push(("MemoryMax", memory.to_string()));
    expected.push(("LimitFSIZE", FILE_SIZE_BYTES.to_string()));
    expected.push(("LimitFSIZESoft", FILE_SIZE_BYTES.to_string()));
    expected.push(("SuccessExitStatus", success_exit_status()));
    expected.push(("RootDirectory", root.display().to_string()));
    expected.push(("BindReadOnlyPaths", binds(readable)));
    expected.push(("BindPaths", binds(&stage.writable)));
    expected
}

/// The unit-file assignments that produce `expected`.
fn assignments(
    stage: &Stage,
    root: &Path,
    readable: &[PathBuf],
    micros: u64,
    memory: u64,
) -> Vec<String> {
    let mut args = vec![format!("RootDirectory={}", root.display())];
    for path in readable {
        args.push(format!("BindReadOnlyPaths={}", path.display()));
    }
    for path in &stage.writable {
        args.push(format!("BindPaths={}", path.display()));
    }
    for (key, value) in expected(stage, root, readable, memory) {
        if !matches!(
            key,
            "RootDirectory"
                | "BindReadOnlyPaths"
                | "BindPaths"
                | "RuntimeMaxUSec"
                | "TimeoutStopUSec"
                | "PrivateTmp"
                | "PrivateTmpEx"
                | "PrivateUsersEx"
                | "DynamicUser"
                | "SystemCallErrorNumber"
                | "LimitFSIZESoft"
        ) {
            args.push(format!("{key}={value}"));
        }
    }
    args.extend([
        "PrivateTmp=disconnected".to_owned(),
        "PrivateUsers=self".to_owned(),
        format!("RuntimeMaxSec={micros}us"),
        "TimeoutStopSec=1s".to_owned(),
        "SystemCallFilter=@system-service".to_owned(),
        format!("SystemCallFilter=~{}", FORBIDDEN_CALLS.join(" ")),
        "SystemCallErrorNumber=EPERM".to_owned(),
        "UMask=0077".to_owned(),
    ]);
    args
}

fn verify(
    stage: &Stage,
    unit: &str,
    shown: &BTreeMap<String, String>,
    root: &Path,
    readable: &[PathBuf],
    memory: u64,
) -> Result<(), String> {
    for (key, value) in expected(stage, root, readable, memory) {
        if shown.get(key) != Some(&value) {
            return Err(format!(
                "the {} unit has {key}={}, not {value}",
                stage.name,
                shown.get(key).map_or("(missing)", String::as_str)
            ));
        }
    }
    let filter = shown.get("SystemCallFilter").map_or("", String::as_str);
    let allowed: Vec<&str> = filter.split_whitespace().collect();
    if allowed.len() < 50 {
        return Err(format!("the {} unit has no system call filter", stage.name));
    }
    if let Some(call) = FORBIDDEN_CALLS.iter().find(|call| allowed.contains(call)) {
        return Err(format!("the {} unit allows {call}", stage.name));
    }
    let group = shown.get("ControlGroup").map_or("", String::as_str);
    if !group.ends_with(&format!("/{unit}.service")) {
        return Err(format!("the {} unit has no cgroup of its own", stage.name));
    }
    Ok(())
}

/// The unit's main process runs the hashed gate, in namespaces of its own. Returns the record.
fn inspect(stage: &Stage, pid: &str, root: &Path) -> Result<String, String> {
    let exe = format!("/proc/{pid}/exe");
    let bytes = fs::read(&exe).map_err(|error| format!("{exe}: {error}"))?;
    if fang_hash::sha256_hex(&bytes) != stage.gate_sha256 {
        return Err(format!(
            "the {} unit runs another program than the gate",
            stage.name
        ));
    }
    let mut record = format!("exe={}\n", stage.gate_sha256);
    let process_root = format!("/proc/{pid}/root");
    let actual = fs::metadata(&process_root).map_err(|error| format!("{process_root}: {error}"))?;
    let expected = fs::metadata(root).map_err(|error| format!("{}: {error}", root.display()))?;
    if !actual.is_dir() || actual.dev() != expected.dev() || actual.ino() != expected.ino() {
        return Err(format!(
            "the {} unit has a different filesystem root",
            stage.name
        ));
    }
    record.push_str(&format!(
        "root={} dev={} ino={}\n",
        root.display(),
        actual.dev(),
        actual.ino()
    ));
    for kind in NAMESPACES {
        let theirs = fs::read_link(format!("/proc/{pid}/ns/{kind}"))
            .map_err(|error| format!("{kind} namespace of {pid}: {error}"))?;
        let ours = fs::read_link(format!("/proc/self/ns/{kind}"))
            .map_err(|error| format!("{kind} namespace: {error}"))?;
        if theirs == ours {
            return Err(format!(
                "the {} unit shares the {kind} namespace with the wrapper",
                stage.name
            ));
        }
        record.push_str(&format!(
            "namespace.{kind}={} (wrapper {})\n",
            theirs.display(),
            ours.display()
        ));
    }
    Ok(record)
}

struct UnitGuard<'a> {
    runtime: &'a str,
    service: String,
}

impl Drop for UnitGuard<'_> {
    fn drop(&mut self) {
        let _ = systemctl(self.runtime, &["stop", "--no-block", &self.service]);
    }
}

/// The stage's root holds only directories and empty files used as mount points.
fn sweep(stage: &str, root: &Path, directory: &Path) -> Result<(), String> {
    let entries =
        fs::read_dir(directory).map_err(|error| format!("{}: {error}", directory.display()))?;
    for entry in entries {
        let path = entry.map_err(|error| error.to_string())?.path();
        let info =
            fs::symlink_metadata(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        if info.is_dir() {
            sweep(stage, root, &path)?;
        } else if !(info.is_file() && info.len() == 0) {
            return Err(format!(
                "the {stage} stage left {} behind",
                path.strip_prefix(root).unwrap_or(&path).display()
            ));
        }
    }
    Ok(())
}

fn writable_tree(directory: &Path) {
    let _ = fs::set_permissions(directory, fs::Permissions::from_mode(0o755));
    if let Ok(entries) = fs::read_dir(directory) {
        for entry in entries.flatten() {
            let path = entry.path();
            if fs::symlink_metadata(&path).is_ok_and(|info| info.is_dir()) {
                writable_tree(&path);
            }
        }
    }
}

fn stage_failure(stage: &Stage, stderr: &Path, reason: &str) -> String {
    // Diagnostics never decide an outcome. A bounded first line preserves the cause after the
    // manager has rejected the stage, including when --collect has already unloaded the unit.
    let mut bytes = Vec::new();
    let _ = fs::File::open(stderr).and_then(|file| file.take(1024).read_to_end(&mut bytes));
    let end = bytes
        .iter()
        .position(|byte| *byte == b'\n')
        .unwrap_or(bytes.len());
    let line = String::from_utf8_lossy(&bytes[..end]);
    let line: String = line
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    if line.trim().is_empty() {
        format!("{}: {reason}", stage.name)
    } else {
        format!("{}: {reason}: {}", stage.name, line.trim())
    }
}

/// Runs the stage and returns once its unit is gone and its root is removed.
pub fn run(stage: &Stage, life: &crate::lifetime::Lifetime) -> Result<Ran, String> {
    life.check()?;
    let runtime = &life.runtime;
    let root = stage.directory.join("root");
    fs::create_dir(&root).map_err(|error| format!("{}: {error}", root.display()))?;
    let go = stage.directory.join("go");
    let stdout = stage.directory.join("stdout");
    let stderr = stage.directory.join("stderr");
    for path in [&go, &stdout, &stderr] {
        fs::write(path, []).map_err(|e| e.to_string())?;
        fs::set_permissions(path, fs::Permissions::from_mode(0o600)).map_err(|e| e.to_string())?;
    }
    let mut readable = vec![
        PathBuf::from("/usr"),
        PathBuf::from("/etc"),
        stage.gate.to_path_buf(),
        go.clone(),
    ];
    for name in SYSTEM_ALIASES {
        let alias = Path::new("/").join(name);
        if alias.is_dir() {
            readable.push(alias);
        }
    }
    readable.extend(stage.readable.iter().cloned());
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let unit = format!(
        "fang-epr-kernel-{}-{nanos}-{}",
        std::process::id(),
        stage.name
    );
    let service = format!("{unit}.service");
    let micros = life.stage_micros(stage.minutes)?;
    let memory = stage_memory(life.limits.memory_mib)?;
    let mut args: Vec<String> = ["--user", "--no-block", "--collect", "--quiet"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    args.push(format!("--unit={unit}"));
    for assignment in assignments(stage, &root, &readable, micros, memory)
        .into_iter()
        .chain([
            format!("Slice={}", life.slice),
            format!("BindsTo={}", life.scope),
            format!("After={}", life.scope),
            "StandardInput=null".into(),
            format!("StandardOutput=file:{}", stdout.display()),
            format!("StandardError=file:{}", stderr.display()),
        ])
    {
        args.push(format!("--property={assignment}"));
    }
    args.extend([
        "--".into(),
        stage.gate.display().to_string(),
        "stage-gate".into(),
        "--go-file".into(),
        go.display().to_string(),
    ]);
    if let Some(input) = &stage.stdin {
        args.extend(["--stdin".into(), input.display().to_string()]);
    }
    for (key, value) in &stage.env {
        args.extend(["--env".into(), format!("{key}={value}")]);
    }
    args.extend(["--".into(), stage.program.display().to_string()]);
    args.extend(stage.args.iter().cloned());
    let start = Instant::now();
    let guard = UnitGuard {
        runtime,
        service: service.clone(),
    };
    crate::lifetime::command(runtime, SYSTEMD_RUN, &args)?;
    let mut asked: Vec<&str> = expected(stage, &root, &readable, memory)
        .iter()
        .map(|(key, _)| *key)
        .collect();
    asked.extend([
        "SystemCallFilter",
        "ControlGroup",
        "ActiveState",
        "SubState",
        "MainPID",
        "Id",
        "Slice",
        "BindsTo",
        "After",
    ]);
    let asked = format!("--property={}", asked.join(","));
    let deadline = Instant::now() + Duration::from_secs(30);
    let shown = loop {
        life.check()?;
        let shown = properties(&systemctl(runtime, &["show", &service, &asked])?);
        if shown.get("ActiveState").map(String::as_str) == Some("active")
            && shown.get("MainPID").is_some_and(|p| p != "0")
        {
            break shown;
        }
        // Before `go` the gate cannot have run the program, so an exit here is the gate's.
        if Instant::now() > deadline
            || shown
                .get("ActiveState")
                .is_some_and(|s| s == "failed" || s == "inactive")
            || shown.get("SubState").is_some_and(|s| s == "exited")
        {
            return Err(stage_failure(stage, &stderr, "unit did not start"));
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let pid = shown.get("MainPID").ok_or("stage has no PID")?;
    verify(stage, &unit, &shown, &root, &readable, memory)?;
    let inspected = inspect(stage, pid, &root)?;
    life.verify_stage(&shown, pid)?;
    life.verify_stage_runtime(&service, micros)?;
    for (fd, path) in [("1", &stdout), ("2", &stderr)] {
        let actual = fs::metadata(format!("/proc/{pid}/fd/{fd}")).map_err(|e| e.to_string())?;
        let expected = fs::metadata(path).map_err(|e| e.to_string())?;
        if !actual.is_file() || actual.dev() != expected.dev() || actual.ino() != expected.ino() {
            return Err("stage output descriptor mismatch".into());
        }
    }
    let group = shown.get("ControlGroup").ok_or("stage has no cgroup")?;
    let group_path = Path::new("/sys/fs/cgroup").join(group.trim_start_matches('/'));
    let mut record: String = shown.iter().map(|(k, v)| format!("{k}={v}\n")).collect();
    record.push_str(&inspected);
    fs::write(stage.directory.join("properties"), record).map_err(|e| e.to_string())?;
    life.check()?;
    fs::write(&go, b"go\n").map_err(|e| e.to_string())?;
    let limit = Duration::from_micros(micros);
    // The counters were zero before `go`. From here on the stage's own ending comes first: a
    // counter that moves is the cause only of an ending the stage did not record itself.
    let code = loop {
        let shown = properties(&systemctl(
            runtime,
            &[
                "show",
                &service,
                "--property=SubState,ExecMainCode,ExecMainStatus,LoadState",
            ],
        )?);
        let exited = shown.get("SubState").map(String::as_str) == Some("exited");
        if exited && shown.get("ExecMainCode").map(String::as_str) == Some("1") {
            break shown
                .get("ExecMainStatus")
                .and_then(|s| s.parse::<i32>().ok())
                .ok_or("missing stage exit status")?;
        }
        if exited
            || shown
                .get("SubState")
                .is_some_and(|s| s == "failed" || s == "dead")
            || shown.get("LoadState").map(String::as_str) == Some("not-found")
        {
            // The program was stopped without an exit status of its own: first the command
            // budget, then the deadline and the other command checks, then the stage's own limit.
            if let Some(refusal) = life.event()? {
                return Err(refusal);
            }
            life.check_running()?;
            if start.elapsed() >= limit {
                return Err(format!(
                    "{}{} stage reached its {:.1} s limit",
                    outcome::TIME,
                    stage.name,
                    limit.as_secs_f64()
                ));
            }
            return Err(stage_failure(
                stage,
                &stderr,
                if exited {
                    "stage did not exit normally"
                } else {
                    "stage failed before a successful exit was recorded"
                },
            ));
        }
        life.check_running()?;
        std::thread::sleep(Duration::from_millis(25));
    };
    // The stage ended on its own: its exit status is the outcome, whatever the counters say.
    systemctl(runtime, &["stop", "--no-block", &service])?;
    let stop_deadline = Instant::now() + Duration::from_secs(3);
    loop {
        life.check_running()?;
        let gone = match fs::read_to_string(group_path.join("cgroup.events")) {
            Ok(events) => events.lines().any(|l| l == "populated 0"),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => true,
            Err(e) => return Err(e.to_string()),
        };
        let state = properties(&systemctl(
            runtime,
            &["show", &service, "--property=ActiveState,MainPID"],
        )?);
        if gone
            && state.get("ActiveState").map(String::as_str) == Some("inactive")
            && state.get("MainPID").is_none_or(|s| s == "0")
        {
            break;
        }
        if Instant::now() > stop_deadline {
            return Err("stage cgroup did not empty after stop".into());
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    drop(guard);
    sweep(stage.name, &root, &root)?;
    writable_tree(&root);
    fs::remove_dir_all(&root).map_err(|e| e.to_string())?;
    life.check_running()?;
    Ok(Ran {
        code,
        seconds: start.elapsed().as_secs_f64(),
        stdout,
        stderr,
    })
}

/// `stage-gate --go-file FILE [--stdin FILE] [--env KEY=VALUE]... -- PROGRAM ARGS...`.
/// Waits for `go` in a read-only file, checks that it has no capabilities, no new privileges and a
/// seccomp filter, then executes the program with a cleared environment.
pub fn gate(args: &[String]) -> Result<std::convert::Infallible, String> {
    let mut input: Option<PathBuf> = None;
    let mut go: Option<PathBuf> = None;
    let mut env: Vec<(String, String)> = Vec::new();
    let mut index = 0;
    while let Some(flag) = args.get(index) {
        match flag.as_str() {
            "--" => break,
            "--go-file" => go = args.get(index + 1).map(PathBuf::from),
            "--stdin" => input = args.get(index + 1).map(PathBuf::from),
            "--env" => {
                let pair = args.get(index + 1).ok_or("--env needs a value")?;
                let (key, value) = pair.split_once('=').ok_or("--env needs KEY=VALUE")?;
                env.push((key.to_owned(), value.to_owned()));
            }
            _ => return Err(format!("unknown gate option {flag}")),
        }
        index += 2;
    }
    let program = args.get(index + 1).ok_or("gate without a program")?;
    let go = go.ok_or("gate requires --go-file")?;
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let mut bytes = Vec::new();
        fs::File::open(&go)
            .and_then(|file| file.take(4).read_to_end(&mut bytes))
            .map_err(|e| e.to_string())?;
        if bytes == b"go\n" {
            break;
        }
        if !bytes.is_empty() || Instant::now() > deadline {
            return Err("gate: no go-ahead".into());
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    let status = fs::read_to_string("/proc/self/status").map_err(|error| error.to_string())?;
    for required in ["CapEff:\t0000000000000000", "NoNewPrivs:\t1", "Seccomp:\t2"] {
        if !status.lines().any(|line| line == required) {
            return Err(format!("gate: the unit lacks {required}"));
        }
    }
    let stdin = match &input {
        Some(path) => {
            fs::File::open(path).map_err(|error| format!("{}: {error}", path.display()))?
        }
        None => fs::File::open("/dev/null").map_err(|error| format!("/dev/null: {error}"))?,
    };
    let error = Command::new(program)
        .args(&args[index + 2..])
        .env_clear()
        .envs(env)
        .stdin(stdin)
        .exec();
    Err(format!("{program}: {error}"))
}

#[cfg(test)]
mod root_tests {
    use super::*;

    #[test]
    fn stage_memory_leaves_the_wrapper_reserve_and_never_exceeds_four_gib() {
        assert_eq!(stage_memory(4096 - 64), Ok((4096 - 64 - 128) << 20));
        assert_eq!(stage_memory(4096 + 128), Ok(4 << 30));
        assert_eq!(stage_memory(65_536), Ok(4 << 30));
        assert_eq!(stage_memory(128 + 32), Ok(32 << 20));
        for budget in [32, 128, 128 + 31] {
            let refused = stage_memory(budget).unwrap_err();
            assert_eq!(
                fang_epr_runtime::outcome::limit(&refused),
                Some(fang_epr_runtime::outcome::Limit::Resource)
            );
        }
    }

    #[test]
    fn every_exit_status_and_no_signal_succeeds() {
        let listed = success_exit_status();
        let words: Vec<&str> = listed.split(' ').collect();
        assert_eq!(words.len(), 255);
        assert_eq!(words[0], "1");
        assert_eq!(words[254], "255");
        assert!(words.iter().all(|word| word.parse::<u8>().is_ok()));
    }
    #[test]
    fn stage_root_rejects_system_alias_links_and_nonempty_files() {
        let token = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("fang-epr-root-test-{}-{token}", std::process::id()));
        fs::create_dir(&root).unwrap();
        fs::create_dir(root.join("usr")).unwrap();
        fs::write(root.join("empty"), []).unwrap();
        assert!(sweep("test", &root, &root).is_ok());
        std::os::unix::fs::symlink("usr/bin", root.join("bin")).unwrap();
        assert!(sweep("test", &root, &root).is_err());
        fs::remove_file(root.join("bin")).unwrap();
        fs::write(root.join("empty"), b"x").unwrap();
        assert!(sweep("test", &root, &root).is_err());
        fs::remove_dir_all(&root).unwrap();
    }
}
