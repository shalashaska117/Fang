// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! An opt-in timing trace for measuring the launcher's fixed cost.
//!
//! When `FANG_TIMING_TRACE` names a file, every `mark` appends one line to it: the process ID, the wall clock
//! in nanoseconds since the Unix epoch, and the label, separated by tabs. The guard's outer process and its
//! worker write to the same file, so a caller that records its own clock around the command sees the whole
//! run. Nothing reads the file back, a failed write is ignored, and the variable never reaches a stage child,
//! whose environment holds only the approved keys. Without the variable `mark` does nothing.

use std::fs::{File, OpenOptions};
use std::io::Write;
use std::sync::{Mutex, OnceLock};
use std::time::{SystemTime, UNIX_EPOCH};

/// The variable that names the trace file.
pub const VARIABLE: &str = "FANG_TIMING_TRACE";

fn file() -> Option<&'static Mutex<File>> {
    static TRACE: OnceLock<Option<Mutex<File>>> = OnceLock::new();
    TRACE
        .get_or_init(|| {
            let path = std::env::var_os(VARIABLE).filter(|path| !path.is_empty())?;
            OpenOptions::new()
                .append(true)
                .create(true)
                .open(path)
                .ok()
                .map(Mutex::new)
        })
        .as_ref()
}

/// Whether this process writes a trace.
pub fn enabled() -> bool {
    file().is_some()
}

/// Append `label` with the current time, when the trace is on.
pub fn mark(label: &str) {
    mark_with(label, "");
}

/// Append `label` and `detail`, separated by a space, when the trace is on.
pub fn mark_with(label: &str, detail: &str) {
    let Some(file) = file() else {
        return;
    };
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    let separator = if detail.is_empty() { "" } else { " " };
    let line = format!(
        "{}\t{nanos}\t{label}{separator}{detail}\n",
        std::process::id()
    );
    let mut file = file
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let _ = file.write_all(line.as_bytes());
}
