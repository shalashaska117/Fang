// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The streams and file reads of a producer's command line. A producer's `run(arguments, io)` reads and writes only
//! through [`Io`], so the same code serves the installed binary ([`process_main`]: the process's own streams and file
//! system) and the launcher's single-process `--casc`, which runs producers on threads with in-memory streams and
//! files (`fang-launcher/src/v8/inproc.rs`).

use std::io::{Read, Write};
use std::process::ExitCode;

/// Read the named input file: at most `limit` bytes when a limit is given, as `take(limit)` reads.
pub type ReadFile<'a> = dyn Fn(&str, Option<u64>) -> std::io::Result<Vec<u8>> + 'a;

/// Write a side file the producer was asked for (its statistics record).
pub type WriteFile<'a> = dyn Fn(&std::path::Path, &[u8]) -> std::io::Result<()> + 'a;

/// A producer's standard streams and its file reads.
pub struct Io<'a> {
    pub stdin: &'a mut dyn Read,
    pub stdout: &'a mut dyn Write,
    pub stderr: &'a mut dyn Write,
    pub read: &'a ReadFile<'a>,
    pub write: &'a WriteFile<'a>,
}

/// Read a regular file of the process's file system: `File::open` and `take(limit)`.
pub fn read_file(path: &str, limit: Option<u64>) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let file = std::fs::File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "input must be a regular file",
        ));
    }
    match limit {
        Some(limit) => file.take(limit).read_to_end(&mut bytes)?,
        None => (&file).read_to_end(&mut bytes)?,
    };
    Ok(bytes)
}

/// A binary's `main`: run `run` on the command line's arguments with the process's own streams and file system.
pub fn process_main(run: impl FnOnce(Vec<String>, &mut Io) -> u8) -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let mut stdin = std::io::stdin().lock();
    let mut stdout = std::io::stdout().lock();
    let mut stderr = std::io::stderr().lock();
    let mut io = Io {
        stdin: &mut stdin,
        stdout: &mut stdout,
        stderr: &mut stderr,
        read: &read_file,
        write: &|path, bytes| std::fs::write(path, bytes),
    };
    let code = run(arguments, &mut io);
    let _ = io.stdout.flush();
    ExitCode::from(code)
}

thread_local! {
    /// The stop a caller that runs this producer on a thread of its own process set for it (`with_stop`).
    static STOP: std::cell::RefCell<Option<std::sync::Arc<std::sync::atomic::AtomicBool>>> =
        const { std::cell::RefCell::new(None) };
}

/// Run `call` with `stop` as this thread's stop: the producers' deadline tests (`past`) also end when it is set. The
/// launcher's single-process --casc sets it when it stops waiting for a producer; a binary of its own has none.
pub fn with_stop<T>(
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    call: impl FnOnce() -> T,
) -> T {
    let old = STOP.with(|slot| slot.replace(Some(stop)));
    let result = call();
    STOP.with(|slot| *slot.borrow_mut() = old);
    result
}

/// Whether the caller asked the producer on this thread to stop.
pub fn stopped() -> bool {
    STOP.with(|slot| {
        slot.borrow()
            .as_ref()
            .is_some_and(|stop| stop.load(std::sync::atomic::Ordering::Acquire))
    })
}

thread_local! {
    /// The meter a caller that runs this producer on a thread of its own process set for it (`with_meter`).
    static METER: std::cell::RefCell<Option<std::sync::Arc<std::sync::atomic::AtomicU64>>> =
        const { std::cell::RefCell::new(None) };
}

/// Run `call` with `meter` as this thread's memory meter, where the producer publishes the bytes it counts (`count`).
/// The launcher's single-process --casc reads it, since a thread has no resident size of its own.
pub fn with_meter<T>(
    meter: std::sync::Arc<std::sync::atomic::AtomicU64>,
    call: impl FnOnce() -> T,
) -> T {
    let old = METER.with(|slot| slot.replace(Some(meter)));
    let result = call();
    METER.with(|slot| *slot.borrow_mut() = old);
    result
}

/// Publish the bytes the producer on this thread holds by its own count; nothing happens without a meter.
pub fn count(bytes: u64) {
    METER.with(|slot| {
        if let Some(meter) = slot.borrow().as_ref() {
            meter.store(bytes, std::sync::atomic::Ordering::Release);
        }
    });
}

/// The producers' deadline test: `deadline` has passed, or the caller asked this thread to stop.
pub fn past(deadline: std::time::Instant) -> bool {
    std::time::Instant::now() >= deadline || stopped()
}
