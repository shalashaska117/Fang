// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Per-run verification. A file the installation's identity record vouches for (`identity.rs`: an entry with the
//! pin's digests and the file's current device, inode, size, mtime_ns and ctime_ns) is verified at once, without a
//! hash. For the others, once a run knows which binaries it may execute, `start` hashes them in background
//! threads, one file after another in the order given, each by the chunked SHA-256 its pin holds (the chunks in
//! parallel), or by the plain SHA-256 when the pin has no chunked digest. One file at a time lets the binary a
//! run needs first finish before the later ones compete for the processors. `start_beside` keeps a second line
//! of its own, for the large checkers, so they do not hold back the producers. `verify` waits for a file's hash
//! before its first execution and fails unless it matches; a file it needs that is still waiting for its turn
//! starts at once, beside the file in front of it. Before a positive status every file verified must keep
//! its identity (device, inode, size, mtime_ns, ctime_ns); ctime cannot be set by a user, so an in-place rewrite
//! that restores mtime is still seen.
//!
//! A hash that was started and never waited for decides nothing: the file did not run.

use std::collections::{BTreeMap, HashMap};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, SystemTime};

use fang_supervisor::Fault;

use super::identity::Record;
use crate::capability::{CHUNKED_TAG, Pin};

/// A file's identity as the after-run check compares it.
pub type Identity = [i128; 5];

fn identity(metadata: &std::fs::Metadata) -> Identity {
    [
        i128::from(metadata.dev()),
        i128::from(metadata.ino()),
        i128::from(metadata.size()),
        i128::from(metadata.mtime()) * 1_000_000_000 + i128::from(metadata.mtime_nsec()),
        i128::from(metadata.ctime()) * 1_000_000_000 + i128::from(metadata.ctime_nsec()),
    ]
}

/// The texts of a profile's verification failures.
#[derive(Clone, Copy, Debug)]
pub struct Messages {
    /// A pinned file whose hash differs from its pin, or that changed while it was hashed.
    pub changed: fn(&Path) -> String,
    /// A file that is about to run without a pin.
    pub unpinned: fn(&Path) -> String,
    /// A hashed file whose identity changed by the end of the run.
    pub executed_changed: fn(&str) -> String,
}

/// The version-8 profile's texts.
pub const V8_MESSAGES: Messages = Messages {
    changed: |path| format!("Pinned version-8 dependency changed: {}", path.display()),
    unpinned: |path| {
        format!(
            "Executable is not pinned by the installation: {}",
            path.display()
        )
    },
    executed_changed: |path| {
        format!("Executed version-8 dependency changed during the run: {path}")
    },
};

/// A hash thread: the identity of the file it matched and the instant its hash started.
type Hashing = JoinHandle<Result<(Identity, SystemTime), Fault>>;

/// Set when a hashing thread has finished, whatever its result, so the next file in line may start.
type Finished = Arc<(Mutex<bool>, Condvar)>;

/// Marks its thread finished when dropped, also when the hash fails or the thread panics.
struct FinishOnDrop(Finished);

impl Drop for FinishOnDrop {
    fn drop(&mut self) {
        let (flag, signal) = &*self.0;
        *flag
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = true;
        signal.notify_all();
    }
}

/// Wait until the previous file in line has finished, the file is needed now (`urgent`), or the run stops.
fn wait_for(previous: &Finished, stop: &AtomicBool, urgent: &AtomicBool) -> bool {
    let (flag, signal) = &**previous;
    let mut finished = flag
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    while !*finished && !urgent.load(Ordering::Relaxed) {
        if stop.load(Ordering::Relaxed) {
            return false;
        }
        finished = signal
            .wait_timeout(finished, Duration::from_millis(20))
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .0;
    }
    true
}

/// Whether `finished` is set, waiting at most `timeout` for it.
fn wait_finished(finished: &Finished, timeout: Duration) -> bool {
    let (flag, signal) = &**finished;
    let done = flag
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if *done {
        return true;
    }
    *signal
        .wait_timeout(done, timeout)
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .0
}

/// One file being hashed, or waiting in line for its turn.
#[derive(Debug)]
struct Pending {
    hashing: Hashing,
    finished: Finished,
    /// The file in front of it in line, if any.
    previous: Option<Finished>,
    /// Set when the run needs the file: it stops waiting for the file in front of it.
    urgent: Arc<AtomicBool>,
    /// Set by its thread, under this lock and after reading `urgent`, when it hashes with the second line's
    /// reduced thread count.
    reduced: Arc<Mutex<bool>>,
    /// Ends this hash at its next chunk.
    cancel: Arc<AtomicBool>,
}

/// The chunk threads of a file in the second line while the run does not wait for it; a file the run waits for
/// is hashed with the automatic count.
pub const BESIDE_THREADS: usize = 2;

impl Pending {
    /// Let the file start now. The flag is set under the lock `wait_for` checks it under, so the wake-up is
    /// not lost.
    fn hurry(&self) {
        let Some(previous) = &self.previous else {
            self.urgent.store(true, Ordering::Relaxed);
            return;
        };
        let (flag, signal) = &**previous;
        let _held = flag
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        self.urgent.store(true, Ordering::Relaxed);
        signal.notify_all();
    }
}

/// The pinned files of a run, the hashes started and the identities of the files verified.
#[derive(Debug)]
pub struct Verifier {
    pins: HashMap<PathBuf, Pin>,
    pending: HashMap<PathBuf, Pending>,
    identities: BTreeMap<String, Identity>,
    messages: Messages,
    stop: Arc<AtomicBool>,
    /// The last file put in the main line, which the next one waits for.
    last: Option<Finished>,
    /// The last file put in the second line (`start_beside`).
    beside: Option<Finished>,
    /// The installation's identity record (`identity.rs`), when the run uses one.
    record: Option<Record>,
    /// The files verified by their identity against the record, without a hash.
    by_record: Vec<String>,
    /// Files kept for the second line and not started yet (`defer_beside`).
    deferred: Vec<PathBuf>,
}

/// Hash one pinned file with `threads` chunk threads (0: automatic, up to the hash crate's cap): its digest must
/// equal the pin and its identity must not change while it is read. `stop` ends every hash of the run, `cancel`
/// this one.
fn hash_one(
    pin: &Pin,
    messages: Messages,
    stop: &AtomicBool,
    cancel: &AtomicBool,
    threads: usize,
) -> Result<(Identity, SystemTime), Fault> {
    let path = pin.path.as_path();
    let begun = SystemTime::now();
    let changed = || Fault::Value((messages.changed)(path));
    let mut check = || {
        if stop.load(Ordering::Relaxed) || cancel.load(Ordering::Relaxed) {
            Err(())
        } else {
            Ok(())
        }
    };
    let limit = fang_hash::DEFAULT_FILE_LIMIT;
    let (matches, opened) = match &pin.chunked_sha256 {
        Some(chunked) => {
            let (digest, opened) = fang_hash::hash_file_chunked(path, limit, threads, &mut check)
                .map_err(|_| changed())?;
            (format!("{CHUNKED_TAG}{digest}") == *chunked, opened)
        }
        None => {
            let (digest, opened) =
                fang_hash::hash_file(path, limit, &mut check).map_err(|_| changed())?;
            (digest == pin.sha256, opened)
        }
    };
    let after = identity(&std::fs::symlink_metadata(path).map_err(|_| changed())?);
    if !matches || after != opened.as_array() {
        return Err(changed());
    }
    Ok((after, begun))
}

impl Verifier {
    /// A verifier for the given pins.
    pub fn new(pins: impl IntoIterator<Item = Pin>, messages: Messages) -> Verifier {
        Verifier {
            pins: pins
                .into_iter()
                .map(|pin| (pin.path.clone(), pin))
                .collect(),
            pending: HashMap::new(),
            identities: BTreeMap::new(),
            messages,
            stop: Arc::new(AtomicBool::new(false)),
            last: None,
            beside: None,
            record: None,
            by_record: Vec::new(),
            deferred: Vec::new(),
        }
    }

    /// Start hashing every pinned path not hashed or started yet, each in its own background thread that
    /// begins once the file put in line before it has finished, so the files are hashed in the order given. A
    /// path without a pin is left for `verify` to refuse.
    pub fn start(&mut self, paths: &[&Path]) {
        let mut last = self.last.take();
        self.enqueue(paths, &mut last, 0);
        self.last = last;
    }

    /// `start` in a second line, which runs beside the main one with `BESIDE_THREADS` chunk threads: for large
    /// files the run may need later, such as the checkers of its later steps, so the main line's files are not
    /// held back behind them and the background hashing stays small beside the producers.
    pub fn start_beside(&mut self, paths: &[&Path]) {
        let mut last = self.beside.take();
        self.enqueue(paths, &mut last, BESIDE_THREADS);
        self.beside = last;
    }

    /// Keep `paths` for the second line without hashing them yet. `start_deferred` puts them in it; a file the
    /// run needs before that is hashed by `verify` at once, with the automatic thread count.
    pub fn defer_beside(&mut self, paths: &[&Path]) {
        self.deferred
            .extend(paths.iter().map(|path| path.to_path_buf()));
    }

    /// Put the deferred files in the second line, except those already hashed or being hashed.
    pub fn start_deferred(&mut self) {
        let deferred = std::mem::take(&mut self.deferred);
        let paths: Vec<&Path> = deferred.iter().map(PathBuf::as_path).collect();
        self.start_beside(&paths);
    }

    /// The run waits for `path`: let it start now and, when its thread already hashes with the reduced count,
    /// hash it again with the automatic count and cancel the slower hash, whose result is then never read.
    fn hurry(&mut self, path: &Path) {
        let Some(pending) = self.pending.get(path) else {
            return;
        };
        pending.hurry();
        let reduced = *pending
            .reduced
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if !reduced || wait_finished(&pending.finished, Duration::ZERO) {
            return;
        }
        let Some(pin) = self.pins.get(path).cloned() else {
            return;
        };
        pending.cancel.store(true, Ordering::Relaxed);
        let (messages, stop) = (self.messages, self.stop.clone());
        let finished: Finished = Arc::new((Mutex::new(false), Condvar::new()));
        let cancel = Arc::new(AtomicBool::new(false));
        let (done, cancelled) = (finished.clone(), cancel.clone());
        let hashing = thread::spawn(move || {
            let _finish = FinishOnDrop(done);
            hash_one(&pin, messages, &stop, &cancelled, 0)
        });
        // The slower thread is left to end at its next chunk; the file behind it in line waits for that.
        self.pending.insert(
            path.to_path_buf(),
            Pending {
                hashing,
                finished,
                previous: None,
                urgent: Arc::new(AtomicBool::new(true)),
                reduced: Arc::new(Mutex::new(false)),
                cancel,
            },
        );
    }

    /// Whether the identity record vouches for `path` as it is now; its identity then.
    fn vouched(&self, path: &Path) -> Option<Identity> {
        let pin = self.pins.get(path)?;
        let now = super::identity::current(path)?;
        self.record
            .as_ref()
            .is_some_and(|record| record.vouches(pin, &now))
            .then_some(now)
    }

    fn enqueue(&mut self, paths: &[&Path], last: &mut Option<Finished>, threads: usize) {
        for path in paths {
            if self.identities.contains_key(&path.display().to_string())
                || self.pending.contains_key(*path)
            {
                continue;
            }
            let Some(pin) = self.pins.get(*path).cloned() else {
                continue;
            };
            // A file the identity record vouches for needs no hash; `wait_checked` compares its identity again when
            // the run needs the file, and hashes it then if it changed.
            if self.vouched(path).is_some() {
                continue;
            }
            let messages = self.messages;
            let stop = self.stop.clone();
            let previous = last.take();
            let finished: Finished = Arc::new((Mutex::new(false), Condvar::new()));
            *last = Some(finished.clone());
            let urgent = Arc::new(AtomicBool::new(false));
            let reduced = Arc::new(Mutex::new(false));
            let cancel = Arc::new(AtomicBool::new(false));
            let (waiting, ahead, done) = (urgent.clone(), previous.clone(), finished.clone());
            let (mode, cancelled) = (reduced.clone(), cancel.clone());
            let hashing = thread::spawn(move || {
                let _finish = FinishOnDrop(done);
                if let Some(previous) = ahead
                    && !wait_for(&previous, &stop, &waiting)
                {
                    return Err(Fault::Value((messages.changed)(&pin.path)));
                }
                let threads = {
                    let mut reduced = mode
                        .lock()
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                    *reduced = threads != 0 && !waiting.load(Ordering::Relaxed);
                    if *reduced { threads } else { 0 }
                };
                hash_one(&pin, messages, &stop, &cancelled, threads)
            });
            self.pending.insert(
                path.to_path_buf(),
                Pending {
                    hashing,
                    finished,
                    previous,
                    urgent,
                    reduced,
                    cancel,
                },
            );
        }
    }

    /// Before the first execution of `paths`: each must be pinned, and its hash, started now unless it already
    /// was, must match.
    pub fn verify(&mut self, paths: &[&Path]) -> Result<(), Fault> {
        self.verify_checked(paths, &mut || Ok(()))
    }

    /// Wait under the caller's deadline and cancellation checks. A stopped wait cannot authorize an
    /// execution; background workers stop at their next hash block without delaying the refusal.
    /// A caller that recovered from a stopped wait (a slice deadline) restarts the verifier here, so
    /// files whose hashing was cancelled are hashed again instead of failing.
    pub fn verify_checked(
        &mut self,
        paths: &[&Path],
        check: &mut dyn FnMut() -> Result<(), Fault>,
    ) -> Result<(), Fault> {
        if self.stop.load(Ordering::Relaxed) {
            self.restart_cancelled()?;
        }
        let result = self.wait_checked(paths, check);
        if result.is_err() {
            self.stop.store(true, Ordering::Relaxed);
        }
        result
    }

    /// Resume after a recoverable slice deadline. Cancelled workers can never authorize
    /// execution: pending files are hashed again; completed identities remain checked.
    pub fn restart_cancelled(&mut self) -> Result<(), Fault> {
        if self.stop.load(Ordering::Relaxed) {
            let mut panicked = false;
            for (_, pending) in self.pending.drain() {
                panicked |= pending.hashing.join().is_err();
            }
            if panicked {
                return Err(Fault::Value("A cancelled hashing thread failed".into()));
            }
            self.last = None;
            self.beside = None;
            self.stop = Arc::new(AtomicBool::new(false));
        }
        self.check_identities()
    }

    fn wait_checked(
        &mut self,
        paths: &[&Path],
        check: &mut dyn FnMut() -> Result<(), Fault>,
    ) -> Result<(), Fault> {
        check()?;
        if let Some(path) = paths.iter().find(|path| !self.pins.contains_key(**path)) {
            return Err(Fault::Value((self.messages.unpinned)(path)));
        }
        self.start(paths);
        for path in paths {
            let key = path.display().to_string();
            if !self.pending.contains_key(*path) && !self.identities.contains_key(&key) {
                // Left without a hash because the record vouched for it: verified by its identity now, or, if it
                // changed since, hashed now without the record.
                if let Some(now) = self.vouched(path) {
                    self.identities.insert(key.clone(), now);
                    self.by_record.push(key);
                    continue;
                }
                let record = self.record.take();
                self.enqueue(&[path], &mut None, 0);
                self.record = record;
            }
            if self.pending.contains_key(*path) {
                let shown = path
                    .file_name()
                    .map(|name| name.to_string_lossy())
                    .unwrap_or_default();
                fang_supervisor::trace::mark_with("hash-wait", &shown);
                self.hurry(path);
                let finished = self.pending[*path].finished.clone();
                loop {
                    check()?;
                    if wait_finished(&finished, Duration::from_millis(5)) {
                        break;
                    }
                }
                check()?;
                let pending = self
                    .pending
                    .remove(*path)
                    .expect("pending hash retained while waiting");
                let result = pending
                    .hashing
                    .join()
                    .unwrap_or_else(|_| Err(Fault::Value("A hashing thread failed".to_string())));
                let (identity, begun) = result?;
                self.identities.insert(path.display().to_string(), identity);
                // First verified use: the record learns the file, unless it cannot be written.
                if let (Some(record), Some(pin)) = (self.record.as_mut(), self.pins.get(*path)) {
                    record.add(pin, identity, begun);
                    let _ = record.save();
                }
                fang_supervisor::trace::mark_with("hash-done", &shown);
            }
        }
        Ok(())
    }

    /// Before a positive status: every file verified in this run must still be the same inode, unmodified.
    pub fn check_identities(&self) -> Result<(), Fault> {
        for (path, expected) in &self.identities {
            let current = std::fs::symlink_metadata(path).map(|metadata| identity(&metadata));
            if current.ok().as_ref() != Some(expected) {
                return Err(Fault::Value((self.messages.executed_changed)(path)));
            }
        }
        Ok(())
    }

    /// Verify by identity against `record` (`identity.rs`) the files it vouches for, and add the files this verifier
    /// hashes to it.
    pub fn use_record(&mut self, record: Record) {
        self.record = Some(record);
    }

    /// The files verified by their identity against the record, sorted, for the run record.
    pub fn by_record(&self) -> Vec<String> {
        let mut files = self.by_record.clone();
        files.sort();
        files
    }

    /// The files verified so far, sorted, for the run record's `verified_before_run`.
    pub fn listed(&self) -> Vec<String> {
        self.identities.keys().cloned().collect()
    }
}

impl Drop for Verifier {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pin(path: &Path, data: &[u8], chunked: bool) -> Pin {
        Pin {
            path: path.to_path_buf(),
            sha256: fang_hash::sha256_hex(data),
            chunked_sha256: chunked
                .then(|| format!("{CHUNKED_TAG}{}", fang_hash::chunked_digest(data))),
        }
    }

    #[test]
    fn a_recorded_identity_replaces_the_hash_and_a_changed_file_is_hashed_again() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-record-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let capability = directory.join("v8-capability.json");
        std::fs::write(&capability, b"{}").unwrap();
        let binary = directory.join("producer");
        std::fs::write(&binary, b"abc").unwrap();
        let pins = [pin(&binary, b"abc", true)];
        // First verified use: the file is hashed and recorded.
        let mut verifier = Verifier::new(pins.clone(), V8_MESSAGES);
        verifier.use_record(Record::load(&capability).with_settled(0));
        verifier.verify(&[&binary]).unwrap();
        assert!(verifier.by_record().is_empty());
        // The next run verifies it by its identity, and still checks that identity before a positive status.
        let mut verifier = Verifier::new(pins.clone(), V8_MESSAGES);
        verifier.use_record(Record::load(&capability).with_settled(0));
        verifier.verify(&[&binary]).unwrap();
        assert_eq!(verifier.by_record(), vec![binary.display().to_string()]);
        verifier.check_identities().unwrap();
        std::thread::sleep(Duration::from_millis(20));
        std::fs::write(&binary, b"abd").unwrap();
        assert!(verifier.check_identities().is_err());
        // A changed file is hashed again and refused.
        let mut verifier = Verifier::new(pins, V8_MESSAGES);
        verifier.use_record(Record::load(&capability).with_settled(0));
        let error = verifier.verify(&[&binary]).unwrap_err();
        assert!(
            error
                .python_str()
                .starts_with("Pinned version-8 dependency changed")
        );
        assert!(verifier.by_record().is_empty());
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn hashes_once_refuses_changes_and_unpinned_files() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let first = directory.join("a");
        let second = directory.join("b");
        let third = directory.join("c");
        std::fs::write(&first, b"abc").unwrap();
        std::fs::write(&second, b"def").unwrap();
        std::fs::write(&third, vec![7u8; (9 << 20) + 5]).unwrap();
        let pins = [
            pin(&first, b"abc", true),
            pin(&second, b"xyz", true),
            pin(&third, &vec![7u8; (9 << 20) + 5], true),
        ];
        let mut verifier = Verifier::new(pins, V8_MESSAGES);
        verifier.start(&[&first, &third]);
        verifier.verify(&[&first]).unwrap();
        assert_eq!(verifier.listed(), vec![first.display().to_string()]);
        verifier.verify(&[&third]).unwrap();
        let error = verifier.verify(&[&second]).unwrap_err();
        assert!(
            error
                .python_str()
                .starts_with("Pinned version-8 dependency changed")
        );
        let error = verifier.verify(&[Path::new("/bin/sh")]).unwrap_err();
        assert!(error.python_str().starts_with("Executable is not pinned"));
        verifier.check_identities().unwrap();
        std::fs::write(&first, b"abd").unwrap();
        assert!(verifier.check_identities().is_err());
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn files_are_hashed_in_line_and_a_stop_releases_the_files_waiting() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-line-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let big = directory.join("big");
        let small = directory.join("small");
        let late = directory.join("late");
        let big_data = vec![3u8; (6 << 20) + 1];
        std::fs::write(&big, &big_data).unwrap();
        std::fs::write(&small, b"small").unwrap();
        std::fs::write(&late, b"late").unwrap();
        let pins = [
            pin(&big, &big_data, true),
            pin(&small, b"small", true),
            pin(&late, b"late", false),
        ];
        let mut verifier = Verifier::new(pins.clone(), V8_MESSAGES);
        verifier.start(&[&big, &small]);
        // The small file, needed now, starts beside the big one in front of it and verifies.
        verifier.verify(&[&small]).unwrap();
        assert_eq!(verifier.listed(), vec![small.display().to_string()]);
        // A file started later queues behind the rest and verifies too.
        verifier.verify(&[&late, &big]).unwrap();
        assert_eq!(verifier.listed().len(), 3);
        // A stopped run releases the files still in line without hashing them.
        let mut stopped = Verifier::new(pins, V8_MESSAGES);
        stopped.stop.store(true, Ordering::Relaxed);
        stopped.start(&[&big, &small]);
        for (_, pending) in stopped.pending.drain() {
            assert!(pending.hashing.join().unwrap().is_err());
        }
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn a_plain_pin_is_checked_by_the_plain_digest() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-plain-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("installation.json");
        std::fs::write(&file, b"{}").unwrap();
        let mut verifier = Verifier::new([pin(&file, b"{}", false)], V8_MESSAGES);
        verifier.verify(&[&file]).unwrap();
        let mut wrong = Verifier::new([pin(&file, b"[]", false)], V8_MESSAGES);
        assert!(wrong.verify(&[&file]).is_err());
        let _ = std::fs::remove_dir_all(&directory);
    }

    /// A file in front that never finishes, as a stand-in for a long hash.
    fn never_finished() -> Finished {
        Arc::new((Mutex::new(false), Condvar::new()))
    }

    #[test]
    fn a_needed_file_does_not_wait_for_the_file_in_front_of_it() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-urgent-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("needed");
        std::fs::write(&file, b"needed").unwrap();
        let mut verifier = Verifier::new([pin(&file, b"needed", true)], V8_MESSAGES);
        verifier.last = Some(never_finished());
        verifier.start(&[&file]);
        verifier.verify(&[&file]).unwrap();
        assert_eq!(verifier.listed(), vec![file.display().to_string()]);
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn a_needed_file_hashed_with_reduced_threads_is_hashed_again_at_full_count() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-reduced-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("checker");
        let data = vec![5u8; (24 << 20) + 3];
        std::fs::write(&file, &data).unwrap();
        let mut verifier = Verifier::new([pin(&file, &data, true)], V8_MESSAGES);
        verifier.start_beside(&[&file]);
        let limit = std::time::Instant::now() + Duration::from_secs(10);
        loop {
            let pending = &verifier.pending[&file];
            if *pending.reduced.lock().unwrap() || pending.hashing.is_finished() {
                break;
            }
            assert!(std::time::Instant::now() < limit, "the hash did not start");
            thread::sleep(Duration::from_millis(1));
        }
        verifier.verify(&[&file]).unwrap();
        // Either the reduced hash had already finished, or it was cancelled and replaced.
        assert_eq!(verifier.listed(), vec![file.display().to_string()]);
        assert!(verifier.pending.is_empty());
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn deferred_files_wait_for_their_start_and_a_needed_one_is_hashed_at_once() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-deferred-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let early = directory.join("early");
        let later = directory.join("later");
        std::fs::write(&early, b"early").unwrap();
        std::fs::write(&later, b"later").unwrap();
        let pins = [pin(&early, b"early", true), pin(&later, b"later", true)];
        let mut verifier = Verifier::new(pins, V8_MESSAGES);
        verifier.defer_beside(&[&early, &later]);
        // Nothing is hashed until the deferred files start.
        assert!(verifier.pending.is_empty());
        // A deferred file the run needs first is hashed at once, with the automatic thread count.
        verifier.verify(&[&early]).unwrap();
        assert_eq!(verifier.listed(), vec![early.display().to_string()]);
        assert!(verifier.pending.is_empty());
        // Starting the deferred files hashes only the one not verified yet, in the second line.
        verifier.start_deferred();
        assert_eq!(verifier.pending.len(), 1);
        assert!(verifier.pending.contains_key(&later));
        assert!(verifier.beside.is_some());
        assert!(verifier.deferred.is_empty());
        verifier.verify(&[&later]).unwrap();
        assert_eq!(verifier.listed().len(), 2);
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn the_second_line_does_not_wait_for_the_main_one() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-beside-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let file = directory.join("checker");
        std::fs::write(&file, b"checker").unwrap();
        let mut verifier = Verifier::new([pin(&file, b"checker", true)], V8_MESSAGES);
        verifier.last = Some(never_finished());
        verifier.start_beside(&[&file]);
        let limit = std::time::Instant::now() + Duration::from_secs(10);
        while !verifier.pending[&file].hashing.is_finished() {
            assert!(std::time::Instant::now() < limit, "the second line waited");
            thread::sleep(Duration::from_millis(1));
        }
        verifier.verify(&[&file]).unwrap();
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn waiting_for_a_hash_observes_timeout_and_cancellation() {
        use fang_supervisor::{Failure, Status};
        use std::sync::mpsc;
        use std::time::Instant;

        for status in [Status::Timeout, Status::Forced] {
            let path = Path::new("/pending-review-hash");
            let mut verifier = Verifier::new([pin(path, b"", false)], V8_MESSAGES);
            let (release, wait) = mpsc::channel();
            let hashing = thread::spawn(move || {
                wait.recv().unwrap();
                Ok(([0; 5], SystemTime::UNIX_EPOCH))
            });
            verifier.pending.insert(
                path.to_path_buf(),
                Pending {
                    hashing,
                    finished: Arc::new((Mutex::new(false), Condvar::new())),
                    previous: None,
                    urgent: Arc::new(AtomicBool::new(false)),
                    reduced: Arc::new(Mutex::new(false)),
                    cancel: Arc::new(AtomicBool::new(false)),
                },
            );
            let started = Instant::now();
            let mut checks = 0;
            let result = verifier.verify_checked(&[path], &mut || {
                checks += 1;
                if checks >= 3 {
                    Err(Fault::Failure(Failure::new(status, "test stop", "adapter")))
                } else {
                    Ok(())
                }
            });
            release.send(()).unwrap();
            assert!(matches!(result, Err(Fault::Failure(error)) if error.status == status));
            assert!(started.elapsed() < Duration::from_secs(1));
            assert!(verifier.listed().is_empty());
            assert!(verifier.stop.load(Ordering::Relaxed));
        }
    }

    #[test]
    fn restarting_a_slice_rehashes_pending_files_and_retains_verified_identities() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-restart-{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let first = directory.join("first");
        let pending = directory.join("pending");
        std::fs::write(&first, b"first").unwrap();
        std::fs::write(&pending, b"pending").unwrap();
        let pins = [pin(&first, b"first", true), pin(&pending, b"pending", true)];
        let mut verifier = Verifier::new(pins, V8_MESSAGES);
        verifier.verify(&[&first]).unwrap();
        std::fs::write(&pending, b"changed").unwrap();
        verifier.start(&[&pending]);
        while !verifier
            .pending
            .get(&pending)
            .unwrap()
            .hashing
            .is_finished()
        {
            thread::sleep(Duration::from_millis(1));
        }
        // The mismatching result exists but the slice expires before it is consumed.
        assert!(
            verifier
                .verify_checked(&[&pending], &mut || Err(Fault::Value(
                    "slice deadline".into()
                )))
                .is_err()
        );
        let cancelled = verifier.stop.clone();
        verifier.restart_cancelled().unwrap();
        assert!(cancelled.load(Ordering::Relaxed));
        assert!(!verifier.stop.load(Ordering::Relaxed));
        assert_eq!(verifier.listed(), vec![first.display().to_string()]);
        assert!(verifier.verify(&[&pending]).is_err());
        verifier.restart_cancelled().unwrap();
        std::fs::write(&pending, b"pending").unwrap();
        verifier.verify(&[&pending]).unwrap();
        assert_eq!(verifier.listed().len(), 2);
        std::fs::write(&first, b"changed").unwrap();
        assert!(verifier.check_identities().is_err());
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn a_recovered_stop_does_not_poison_later_files() {
        let directory =
            std::env::temp_dir().join(format!("fang-verify-recovered-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        let waited = directory.join("waited");
        let fresh = directory.join("fresh");
        let changed = directory.join("changed");
        for path in [&waited, &fresh, &changed] {
            std::fs::write(path, b"pinned").unwrap();
        }
        let pins = [
            pin(&waited, b"pinned", true),
            pin(&fresh, b"pinned", true),
            pin(&changed, b"other", true),
        ];
        let mut verifier = Verifier::new(pins, V8_MESSAGES);
        // A slice deadline stops the wait; the caller falls back to later stages.
        assert!(
            verifier
                .verify_checked(&[&waited], &mut || Err(Fault::Value(
                    "slice deadline".into()
                )))
                .is_err()
        );
        assert!(verifier.stop.load(Ordering::Relaxed));
        // A file first hashed after the stop is verified, not refused as changed.
        verifier.verify(&[&fresh]).unwrap();
        assert!(!verifier.stop.load(Ordering::Relaxed));
        verifier.verify(&[&waited]).unwrap();
        assert_eq!(verifier.listed().len(), 2);
        // A real mismatch is still refused after a recovered stop.
        assert!(verifier.verify(&[&changed]).is_err());
        assert!(verifier.verify(&[&changed]).is_err());
        let _ = std::fs::remove_dir_all(&directory);
    }
}
