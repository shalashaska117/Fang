// One command's scope and aggregate cgroup budget. The scope contains this process; each stage
// binds to it. No long-running manager client remains in the scope to keep it alive after its
// caller dies. The slice and scope are created in one StartTransientUnit transaction.
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const MANAGER: &str = "org.freedesktop.systemd1";
const STOP_RESERVE: Duration = Duration::from_secs(crate::outcome::STOP_RESERVE_SECONDS);
pub const STOP_MICROS: u64 = 1_000_000;

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub wall_seconds: u64,
    pub memory_mib: u64,
    pub tasks: u64,
}

#[derive(Clone, Debug)]
pub struct Owner {
    pub scope: String,
    pub slice: String,
}

impl Owner {
    fn validate(&self, runtime: &str) -> Result<String, String> {
        let valid = |s: &str, suffix: &str| {
            s.strip_suffix(suffix).is_some_and(|stem| {
                !stem.is_empty() && stem.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            })
        };
        if !valid(&self.scope, ".scope") || !valid(&self.slice, ".slice") {
            return Err("invalid command owner unit names".into());
        }
        let props = properties(
            runtime,
            &self.scope,
            &["ActiveState", "Slice", "ControlGroup"],
        )?;
        equal(&props, "ActiveState", "active")?;
        equal(&props, "Slice", &self.slice)?;
        let group = props
            .get("ControlGroup")
            .ok_or("owner scope has no cgroup")?;
        if !group.starts_with('/')
            || group.contains("..")
            || !group.ends_with(&format!("/{}", self.scope))
        {
            return Err("invalid command owner cgroup".into());
        }
        Ok(group.clone())
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            wall_seconds: 600,
            memory_mib: 4096,
            tasks: 512,
        }
    }
}

impl Limits {
    pub fn validate(self) -> Result<Self, String> {
        if !(5..=86_400).contains(&self.wall_seconds)
            || !(32..=1_048_576).contains(&self.memory_mib)
            || !(8..=65_536).contains(&self.tasks)
        {
            return Err("global limits require wall-seconds 5..86400, memory-mib 32..1048576 and tasks-max 8..65536".into());
        }
        Ok(self)
    }
    pub fn memory_bytes(self) -> u64 {
        self.memory_mib * 1024 * 1024
    }
}

pub fn runtime_directory() -> Result<String, String> {
    let uid = fs::metadata("/proc/self").map_err(|e| e.to_string())?.uid();
    let path = format!("/run/user/{uid}");
    let info = fs::metadata(&path).map_err(|e| format!("{path}: {e}"))?;
    if !info.is_dir() || info.uid() != uid {
        return Err("invalid user runtime directory".into());
    }
    Ok(path)
}

/// Both the client and its enclosing process have finite timeouts. If the caller dies, a
/// short-lived client can delay scope teardown for at most this three-second bound.
pub fn command(runtime: &str, program: &str, args: &[String]) -> Result<String, String> {
    let output = Command::new("/usr/bin/timeout")
        .env_clear()
        .env("XDG_RUNTIME_DIR", runtime)
        .args(["--signal=KILL", "3s", program])
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("{program}: {e}"))?;
    if !output.status.success() {
        return Err(format!(
            "{program}: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    String::from_utf8(output.stdout).map_err(|_| "manager output is not UTF-8".into())
}

fn bus(runtime: &str, method: &str, signature: &str, args: Vec<String>) -> Result<String, String> {
    let mut call: Vec<String> = [
        "--user",
        "--timeout=2s",
        "call",
        MANAGER,
        "/org/freedesktop/systemd1",
        "org.freedesktop.systemd1.Manager",
        method,
        signature,
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    call.extend(args);
    command(runtime, "/usr/bin/busctl", &call)
}

pub fn properties(
    runtime: &str,
    name: &str,
    names: &[&str],
) -> Result<BTreeMap<String, String>, String> {
    let output = command(
        runtime,
        "/usr/bin/systemctl",
        &[
            "--user".into(),
            "show".into(),
            name.into(),
            format!("--property={}", names.join(",")),
        ],
    )?;
    Ok(output
        .lines()
        .filter_map(|l| l.split_once('='))
        .map(|(k, v)| (k.to_owned(), v.to_owned()))
        .collect())
}

fn equal(found: &BTreeMap<String, String>, key: &str, value: &str) -> Result<(), String> {
    if found.get(key).map(String::as_str) != Some(value) {
        return Err(format!(
            "command lifetime {key}={:?}, expected {value}",
            found.get(key)
        ));
    }
    Ok(())
}

fn numeric_property(
    runtime: &str,
    unit: &str,
    interface: &str,
    property: &str,
) -> Result<u64, String> {
    let path = bus(runtime, "GetUnit", "s", vec![unit.into()])?;
    let path = path
        .trim()
        .strip_prefix("o \"")
        .and_then(|s| s.strip_suffix('"'))
        .filter(|s| {
            s.starts_with("/org/freedesktop/systemd1/unit/") && !s.contains(['"', '\\', '\n'])
        })
        .ok_or("invalid unit object path")?;
    let value = command(
        runtime,
        "/usr/bin/busctl",
        &[
            "--user".into(),
            "--timeout=2s".into(),
            "get-property".into(),
            MANAGER.into(),
            path.into(),
            format!("{MANAGER}.{interface}"),
            property.into(),
        ],
    )?;
    value
        .trim()
        .strip_prefix("t ")
        .and_then(|s| s.parse().ok())
        .ok_or_else(|| format!("invalid {property}"))
}

pub struct Lifetime {
    pub runtime: String,
    pub scope: String,
    pub slice: String,
    pub slice_group: String,
    scope_group: String,
    pub limits: Limits,
    deadline: Instant,
    record: String,
    owner: Option<Owner>,
}

impl Lifetime {
    pub fn start(limits: Limits, started: Instant, record: Option<&Path>) -> Result<Self, String> {
        Self::start_inner(limits, started, record, None, None)
    }

    /// Put both the guard and worker in the command scope; stages inherit this budget.
    pub fn start_command(limits: Limits, started: Instant, outer: u32) -> Result<Self, String> {
        if std::os::unix::process::parent_id() != outer
            || fs::metadata(format!("/proc/{outer}"))
                .map_err(|e| e.to_string())?
                .uid()
                != fs::metadata("/proc/self").map_err(|e| e.to_string())?.uid()
            || fs::read_link(format!("/proc/{outer}/exe")).map_err(|e| e.to_string())?
                != fs::read_link("/proc/self/exe").map_err(|e| e.to_string())?
        {
            return Err(
                "command guard is not the same executable and user as its direct worker".into(),
            );
        }
        Self::start_inner(limits, started, None, None, Some(outer))
    }

    pub fn start_owned(
        limits: Limits,
        started: Instant,
        owner: Option<Owner>,
    ) -> Result<Self, String> {
        Self::start_inner(limits, started, None, owner, None)
    }

    fn start_inner(
        limits: Limits,
        started: Instant,
        record: Option<&Path>,
        owner: Option<Owner>,
        outer: Option<u32>,
    ) -> Result<Self, String> {
        let limits = limits.validate()?;
        let deadline = started + Duration::from_secs(limits.wall_seconds);
        let remaining = deadline.saturating_duration_since(Instant::now());
        let runtime_micros: u64 = remaining
            .checked_sub(STOP_RESERVE)
            .ok_or("command deadline reached during setup")?
            .as_micros()
            .try_into()
            .map_err(|_| "command duration overflow")?;
        let runtime = runtime_directory()?;
        let owner_group = owner.as_ref().map(|o| o.validate(&runtime)).transpose()?;
        if let Some(group) = &owner_group
            && fs::read_to_string("/proc/self/cgroup")
                .map_err(|e| e.to_string())?
                .trim()
                != format!("0::{group}")
        {
            return Err("wrapper did not inherit the command owner's cgroup".into());
        }
        let token = format!(
            "{}x{}",
            std::process::id(),
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| e.to_string())?
                .as_nanos()
        );
        let scope = format!("fangkw7{token}.scope");
        let prefix = owner
            .as_ref()
            .map_or("app", |o| o.slice.trim_end_matches(".slice"));
        let slice = format!("{prefix}-fangkw7{token}.slice");
        let mut values = vec![
            scope.clone(),
            "fail".into(),
            if owner.is_some() { "9" } else { "7" }.into(),
            "PIDs".into(),
            "au".into(),
            "1".into(),
            std::process::id().to_string(),
            "Slice".into(),
            "s".into(),
            slice.clone(),
            "RuntimeMaxUSec".into(),
            "t".into(),
            runtime_micros.to_string(),
            "TimeoutStopUSec".into(),
            "t".into(),
            STOP_MICROS.to_string(),
            "KillMode".into(),
            "s".into(),
            "control-group".into(),
            "CollectMode".into(),
            "s".into(),
            "inactive-or-failed".into(),
            "OOMPolicy".into(),
            "s".into(),
            "kill".into(),
            "1".into(),
            slice.clone(),
            "5".into(),
            "StopWhenUnneeded".into(),
            "b".into(),
            "true".into(),
            "MemoryMax".into(),
            "t".into(),
            limits.memory_bytes().to_string(),
            "MemorySwapMax".into(),
            "t".into(),
            "0".into(),
            "TasksMax".into(),
            "t".into(),
            limits.tasks.to_string(),
            "CollectMode".into(),
            "s".into(),
            "inactive-or-failed".into(),
        ];
        if let Some(pid) = outer {
            values[5] = "2".into();
            values.insert(7, pid.to_string());
        }
        if let Some(parent) = &owner {
            let at = values
                .iter()
                .position(|s| s == "OOMPolicy")
                .ok_or("missing scope property")?
                + 3;
            values.splice(
                at..at,
                [
                    "BindsTo",
                    "as",
                    "1",
                    &parent.scope,
                    "After",
                    "as",
                    "1",
                    &parent.scope,
                ]
                .into_iter()
                .map(str::to_owned),
            );
        }
        bus(&runtime, "StartTransientUnit", "ssa(sv)a(sa(sv))", values)?;
        let shared = properties(
            &runtime,
            &slice,
            &[
                "Id",
                "ActiveState",
                "ControlGroup",
                "MemoryMax",
                "MemorySwapMax",
                "TasksMax",
                "StopWhenUnneeded",
                "CollectMode",
            ],
        )?;
        for (key, value) in [
            ("Id", slice.clone()),
            ("ActiveState", "active".into()),
            ("MemoryMax", limits.memory_bytes().to_string()),
            ("MemorySwapMax", "0".into()),
            ("TasksMax", limits.tasks.to_string()),
            ("StopWhenUnneeded", "yes".into()),
            ("CollectMode", "inactive-or-failed".into()),
        ] {
            equal(&shared, key, &value)?;
        }
        let owned = properties(
            &runtime,
            &scope,
            &[
                "Id",
                "ActiveState",
                "ControlGroup",
                "Slice",
                "KillMode",
                "CollectMode",
                "OOMPolicy",
                "BindsTo",
                "After",
            ],
        )?;
        for (key, value) in [
            ("Id", scope.as_str()),
            ("ActiveState", "active"),
            ("Slice", slice.as_str()),
            ("KillMode", "control-group"),
            ("CollectMode", "inactive-or-failed"),
            ("OOMPolicy", "kill"),
        ] {
            equal(&owned, key, value)?;
        }
        if numeric_property(&runtime, &scope, "Scope", "RuntimeMaxUSec")? != runtime_micros
            || numeric_property(&runtime, &scope, "Scope", "TimeoutStopUSec")? != STOP_MICROS
        {
            return Err("command scope has different time limits".into());
        }
        let slice_group = shared
            .get("ControlGroup")
            .cloned()
            .ok_or("slice has no cgroup")?;
        if !slice_group.starts_with('/')
            || !slice_group.ends_with(&format!("/{slice}"))
            || slice_group.contains("..")
        {
            return Err("invalid slice cgroup".into());
        }
        let scope_group = format!("{slice_group}/{scope}");
        equal(&owned, "ControlGroup", &scope_group)?;
        if let Some(parent) = &owner {
            for property in ["BindsTo", "After"] {
                if !owned
                    .get(property)
                    .is_some_and(|v| v.split_whitespace().any(|s| s == parent.scope))
                {
                    return Err(format!("child scope lacks {property} on the command owner"));
                }
            }
            let parent_group = parent.validate(&runtime)?;
            if Path::new(&slice_group).parent() != Path::new(&parent_group).parent() {
                return Err("wrapper slice is not a child of the command slice".into());
            }
        }
        if let Some(pid) = outer
            && fs::read_to_string(format!("/proc/{pid}/cgroup"))
                .map_err(|e| e.to_string())?
                .trim()
                != format!("0::{scope_group}")
        {
            return Err("command guard is outside the aggregate cgroup".into());
        }
        let mut life = Self {
            runtime,
            scope,
            slice,
            slice_group,
            scope_group,
            limits,
            deadline,
            record: String::new(),
            owner,
        };
        life.check()?;
        let mut text = format!(
            "scope={}\nslice={}\nwall_seconds={}\n",
            life.scope, life.slice, limits.wall_seconds
        );
        for (prefix, values) in [("scope", owned), ("slice", shared)] {
            for (key, value) in values {
                text.push_str(&format!("{prefix}.{key}={value}\n"));
            }
        }
        life.record = text;
        if let Some(path) = record {
            life.write_record(path)?;
        }
        Ok(life)
    }

    pub fn write_record(&self, path: &Path) -> Result<(), String> {
        fs::write(path, &self.record).map_err(|e| e.to_string())
    }

    pub fn owner(&self) -> Owner {
        Owner {
            scope: self.scope.clone(),
            slice: self.slice.clone(),
        }
    }

    pub fn usage(&self) -> Result<BTreeMap<String, String>, String> {
        let mut found = BTreeMap::new();
        for key in [
            "memory.current",
            "memory.peak",
            "memory.events",
            "pids.current",
            "pids.events",
        ] {
            found.insert(
                key.into(),
                fs::read_to_string(self.group_file(key))
                    .map_err(|e| e.to_string())?
                    .trim()
                    .into(),
            );
        }
        Ok(found)
    }

    fn group_file(&self, name: &str) -> PathBuf {
        Path::new("/sys/fs/cgroup")
            .join(self.slice_group.trim_start_matches('/'))
            .join(name)
    }

    /// `check_running`, then the event counters: any nonzero counter is a budget refusal.
    pub fn check(&self) -> Result<(), String> {
        self.check_running()?;
        match self.event()? {
            Some(refusal) => Err(refusal),
            None => Ok(()),
        }
    }

    /// The owner, the deadline, this process's membership and the cgroup's limits, without the
    /// event counters. A caller that waits for a process to end uses this while it runs, so that
    /// a counter that moved does not take the place of the process's own ending.
    pub fn check_running(&self) -> Result<(), String> {
        if let Some(owner) = &self.owner {
            owner.validate(&self.runtime)?;
        }
        if self.deadline.saturating_duration_since(Instant::now()) <= STOP_RESERVE {
            return Err("global wall-time budget exhausted".into());
        }
        let membership = fs::read_to_string("/proc/self/cgroup").map_err(|e| e.to_string())?;
        if membership.trim() != format!("0::{}", self.scope_group) {
            return Err("wrapper left its command cgroup".into());
        }
        for (name, value) in [
            ("memory.max", self.limits.memory_bytes()),
            ("memory.swap.max", 0),
            ("pids.max", self.limits.tasks),
        ] {
            if fs::read_to_string(self.group_file(name))
                .map_err(|e| e.to_string())?
                .trim()
                != value.to_string()
            {
                return Err(format!("command cgroup {name} changed"));
            }
        }
        Ok(())
    }

    /// The budget refusal for the first nonzero event counter of the command cgroup, if any. The
    /// counters count events anywhere below the cgroup and never go back to zero.
    pub fn event(&self) -> Result<Option<String>, String> {
        for (name, keys) in [
            ("memory.events", &["oom", "oom_kill"][..]),
            ("pids.events", &["max"][..]),
        ] {
            let text = fs::read_to_string(self.group_file(name)).map_err(|e| e.to_string())?;
            for key in keys {
                let count = text
                    .lines()
                    .find_map(|l| l.split_once(' ').filter(|(k, _)| k == key).map(|(_, v)| v))
                    .and_then(|v| v.parse::<u64>().ok())
                    .ok_or("missing cgroup event counter")?;
                if count != 0 {
                    return Ok(Some(format!(
                        "global resource budget exhausted: {name}/{key}={count}"
                    )));
                }
            }
        }
        Ok(None)
    }

    pub fn stage_micros(&self, minutes: u32) -> Result<u64, String> {
        self.check()?;
        let remaining = self
            .deadline
            .saturating_duration_since(Instant::now())
            .saturating_sub(STOP_RESERVE);
        Ok(remaining
            .min(Duration::from_secs(u64::from(minutes) * 60))
            .as_micros() as u64)
    }

    pub fn verify_stage_runtime(&self, unit: &str, micros: u64) -> Result<(), String> {
        if numeric_property(&self.runtime, unit, "Service", "RuntimeMaxUSec")? != micros {
            return Err("stage has a different runtime limit".into());
        }
        Ok(())
    }

    pub fn verify_stage(&self, shown: &BTreeMap<String, String>, pid: &str) -> Result<(), String> {
        self.check()?;
        equal(shown, "Slice", &self.slice)?;
        for key in ["BindsTo", "After"] {
            if !shown
                .get(key)
                .is_some_and(|s| s.split_whitespace().any(|u| u == self.scope))
            {
                return Err(format!("stage lacks {key} on its owner scope"));
            }
        }
        let group = shown.get("ControlGroup").ok_or("stage has no cgroup")?;
        if Path::new(group).parent() != Some(Path::new(&self.slice_group)) {
            return Err("stage is outside the command slice".into());
        }
        let actual =
            fs::read_to_string(format!("/proc/{pid}/cgroup")).map_err(|e| e.to_string())?;
        if actual.trim() != format!("0::{group}") {
            return Err("stage process is outside its reported cgroup".into());
        }
        equal(
            &properties(&self.runtime, &self.scope, &["ActiveState"])?,
            "ActiveState",
            "active",
        )
    }
}
