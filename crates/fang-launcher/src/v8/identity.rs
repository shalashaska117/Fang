// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The installation's identity record (`v8-identity-record.json` beside the capability): for each pinned file, the
//! identity (device, inode, size, mtime_ns, ctime_ns) it had while it was hashed in full and matched its pin. A run
//! verifies a pinned file by its identity alone when the record holds an entry for its path with the pin's digests
//! and the file's current identity; otherwise it hashes the file as before and, once the hash matches, adds the
//! entry (first verified use). Install time and `fang --self-check` hash every pinned file and rewrite the record.
//!
//! Why the identity stands for the bytes: a user cannot set ctime, and every write, truncation, rename, link or
//! permission change moves it, so a file that keeps the recorded identity has not changed since it was hashed. The
//! one gap is the clock's granularity: a change in the same clock tick as the hash could keep ctime. An entry is
//! therefore only written for a file whose ctime is at least `SETTLED_NANOS` older than the start of its hash; any
//! later change gets a later ctime. The same identity is compared again before a positive status, as for a hashed
//! file, so a binary that changes during the run still stops it.
//!
//! The record is read only when it is a regular file owned by the capability file's owner and writable by neither
//! group nor others: whoever can change it can change the capability as well. It is written to a new file in the same
//! directory and renamed into place, so a reader sees a whole record. Concurrent runs may drop each other's new
//! entries, which costs a later hash, never a wrong verification. A run that cannot write it (a read-only
//! installation) hashes as before.

use std::collections::BTreeMap;
use std::io::Write;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::time::{SystemTime, UNIX_EPOCH};

use fang_json::{Object, ParseLimits, Value};
use fang_supervisor::Fault;

use super::verify::Identity;
use crate::capability::{CHUNKED_TAG, Capability, Pin};

/// The record's file name, in the capability's directory.
pub const FILE_NAME: &str = "v8-identity-record.json";
/// The record's schema.
pub const SCHEMA: &str = "fang-v8-identity-record-v2";
/// How much older than the start of its hash a file's ctime must be for its entry to be written.
pub const SETTLED_NANOS: i128 = 2_000_000_000;
/// In the default and kernel modes, an entry older than this is hashed again (24 hours).
pub const MAXIMUM_AGE_NANOS: i128 = 24 * 3600 * 1_000_000_000;
/// In the default and kernel modes, an entry hashed more than this after the run's clock (a clock set back) is hashed
/// again (one minute).
pub const FUTURE_SLACK_NANOS: i128 = 60 * 1_000_000_000;
/// The file systems on which the default and kernel modes trust an identity: the kernel itself maintains their ctime.
pub const KERNEL_CTIME_FILE_SYSTEMS: [&str; 4] = ["ext4", "xfs", "btrfs", "tmpfs"];
/// The most a record may hold, in bytes.
const RECORD_BYTES: u64 = 1 << 22;

/// When the record may stand for a hash.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Trust {
    /// Always (--check none, --casc): maximum speed.
    #[default]
    Always,
    /// The default and kernel modes: only for a file on a file system of `KERNEL_CTIME_FILE_SYSTEMS` and an entry
    /// hashed less than `MAXIMUM_AGE_NANOS` before and at most `FUTURE_SLACK_NANOS` after the clock.
    KernelCtime,
}

/// One recorded file: its identity and the digests it matched.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Entry {
    identity: Identity,
    sha256: String,
    chunked_sha256: Option<String>,
    /// When its hash started, in nanoseconds since the Unix epoch.
    hashed: i128,
}

/// The identity record of one installation, as loaded, with the entries this process added.
#[derive(Debug, Default)]
pub struct Record {
    /// Where the record is read and written; None when the capability has no directory.
    file: Option<PathBuf>,
    entries: BTreeMap<PathBuf, Entry>,
    /// Entries were added since the record was loaded.
    changed: bool,
    /// How old a file's ctime must be for its entry to be written, in nanoseconds.
    settled: i128,
    trust: Trust,
    /// The file system type of each mounted device (`/proc/self/mountinfo`), read when `KernelCtime` first needs it.
    mounts: std::cell::OnceCell<BTreeMap<u64, String>>,
    /// The clock the age rule reads; the system clock unless a test sets one.
    now: Option<i128>,
}

fn nanos(time: SystemTime) -> i128 {
    time.duration_since(UNIX_EPOCH)
        .map_or(0, |duration| duration.as_nanos() as i128)
}

fn identity_text(identity: &Identity) -> String {
    identity
        .iter()
        .map(i128::to_string)
        .collect::<Vec<_>>()
        .join(":")
}

fn parse_identity(text: &str) -> Option<Identity> {
    let parts: Vec<i128> = text
        .split(':')
        .map(str::parse)
        .collect::<Result<_, _>>()
        .ok()?;
    parts.try_into().ok()
}

/// The device number `stat` reports for `major:minor` (the glibc encoding of `makedev`).
pub fn device(major: u64, minor: u64) -> u64 {
    ((major & 0xffff_f000) << 32)
        | ((major & 0x0fff) << 8)
        | ((minor & 0xffff_ff00) << 12)
        | (minor & 0x00ff)
}

/// The file system type of each device in `/proc/self/mountinfo` text: the third field is `major:minor`, the field
/// after the ` - ` separator the type. A device mounted twice keeps its first line.
pub fn parse_mountinfo(text: &str) -> BTreeMap<u64, String> {
    let mut table = BTreeMap::new();
    for line in text.lines() {
        let fields: Vec<&str> = line.split(' ').collect();
        let Some(separator) = fields.iter().position(|field| *field == "-") else {
            continue;
        };
        let (Some(numbers), Some(kind)) = (fields.get(2), fields.get(separator + 1)) else {
            continue;
        };
        let Some((major, minor)) = numbers.split_once(':') else {
            continue;
        };
        if let (Ok(major), Ok(minor)) = (major.parse(), minor.parse()) {
            table
                .entry(device(major, minor))
                .or_insert_with(|| kind.to_string());
        }
    }
    table
}

/// The file's identity now, as the verifier compares it.
pub fn current(path: &Path) -> Option<Identity> {
    std::fs::symlink_metadata(path)
        .ok()
        .filter(|metadata| metadata.is_file())
        .map(|metadata| fang_hash::Identity::of(&metadata).as_array())
}

impl Record {
    /// The record beside the capability at `capability`. A missing, unreadable, malformed or untrusted record loads
    /// empty: every file is then hashed, as without a record.
    pub fn load(capability: &Path) -> Record {
        let file = capability
            .parent()
            .map(|directory| directory.join(FILE_NAME));
        let entries = file
            .as_deref()
            .and_then(|record| read(record, capability))
            .unwrap_or_default();
        Record {
            file,
            entries,
            changed: false,
            settled: SETTLED_NANOS,
            trust: Trust::Always,
            mounts: std::cell::OnceCell::new(),
            now: None,
        }
    }

    /// The same record under `trust`.
    pub fn with_trust(mut self, trust: Trust) -> Record {
        self.trust = trust;
        self
    }

    /// The same record with a given mount table (`/proc/self/mountinfo` text) and clock, for tests.
    pub fn with_mounts(mut self, mountinfo: &str, now: SystemTime) -> Record {
        self.mounts = std::cell::OnceCell::from(parse_mountinfo(mountinfo));
        self.now = Some(nanos(now));
        self
    }

    fn now(&self) -> i128 {
        self.now.unwrap_or_else(|| nanos(SystemTime::now()))
    }

    /// The file system type of the device `dev`, from the mount table.
    fn file_system(&self, dev: u64) -> Option<&str> {
        self.mounts
            .get_or_init(|| {
                std::fs::read_to_string("/proc/self/mountinfo")
                    .map(|text| parse_mountinfo(&text))
                    .unwrap_or_default()
            })
            .get(&dev)
            .map(String::as_str)
    }

    /// Whether `trust` lets `entry` stand for a hash of the file on device `dev`.
    fn trusted(&self, entry: &Entry, dev: u64) -> bool {
        match self.trust {
            Trust::Always => true,
            Trust::KernelCtime => {
                (-FUTURE_SLACK_NANOS..MAXIMUM_AGE_NANOS).contains(&(self.now() - entry.hashed))
                    && self
                        .file_system(dev)
                        .is_some_and(|kind| KERNEL_CTIME_FILE_SYSTEMS.contains(&kind))
            }
        }
    }

    /// The same record with another settling time, for tests.
    pub fn with_settled(mut self, settled: i128) -> Record {
        self.settled = settled;
        self
    }

    /// Whether the record vouches for `pin`: an entry for its path with its digests and the file's current identity
    /// `now`, which the record's `Trust` admits.
    pub fn vouches(&self, pin: &Pin, now: &Identity) -> bool {
        self.entries.get(&pin.path).is_some_and(|entry| {
            entry.identity == *now
                && entry.sha256 == pin.sha256
                && entry.chunked_sha256 == pin.chunked_sha256
                && self.trusted(entry, now[0] as u64)
        })
    }

    /// Add the entry of a file that matched `pin` with `identity` in a hash started at `begun`, unless its ctime is
    /// too recent (see the module text) or the record already holds the same entry hashed less than
    /// `MAXIMUM_AGE_NANOS` before and at most `FUTURE_SLACK_NANOS` after the clock.
    pub fn add(&mut self, pin: &Pin, identity: Identity, begun: SystemTime) {
        let held = self.entries.get(&pin.path).is_some_and(|entry| {
            entry.identity == identity
                && entry.sha256 == pin.sha256
                && entry.chunked_sha256 == pin.chunked_sha256
                && (-FUTURE_SLACK_NANOS..MAXIMUM_AGE_NANOS).contains(&(self.now() - entry.hashed))
        });
        if identity[4] + self.settled > nanos(begun) || held {
            return;
        }
        self.entries.insert(
            pin.path.clone(),
            Entry {
                identity,
                sha256: pin.sha256.clone(),
                chunked_sha256: pin.chunked_sha256.clone(),
                hashed: nanos(begun),
            },
        );
        self.changed = true;
    }

    /// Write the record if entries were added: a new file in the same directory, renamed over the record. A failure
    /// (a read-only installation, for one) leaves the record as it was.
    pub fn save(&mut self) -> std::io::Result<()> {
        let Some(file) = self.file.as_ref().filter(|_| self.changed) else {
            return Ok(());
        };
        let mut rows = Vec::new();
        for (path, entry) in &self.entries {
            let mut row = Object::new();
            row.set("path", path.display().to_string());
            row.set("identity", identity_text(&entry.identity));
            row.set("sha256", entry.sha256.as_str());
            row.set("hashed", entry.hashed.to_string());
            row.set(
                "chunked_sha256",
                entry
                    .chunked_sha256
                    .as_deref()
                    .map_or(Value::Null, Value::from),
            );
            rows.push(Value::Object(row));
        }
        remove_stale_temporaries(file);
        let mut object = Object::new();
        object.set("schema", SCHEMA);
        object.set("files", Value::Array(rows));
        let mut text = fang_json::dumps_manifest(&Value::Object(object))
            .map_err(|error| std::io::Error::other(error.to_string()))?;
        text.push('\n');
        let temporary = file.with_file_name(format!(
            ".{FILE_NAME}.{}.{}",
            std::process::id(),
            nanos(SystemTime::now())
        ));
        let written = std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o644)
            .open(&temporary)
            .and_then(|mut handle| handle.write_all(text.as_bytes()))
            .and_then(|()| std::fs::rename(&temporary, file));
        if written.is_err() {
            let _ = std::fs::remove_file(&temporary);
        }
        written?;
        self.changed = false;
        Ok(())
    }
}

/// A temporary record older than this was left by a writer that was killed before its rename.
const STALE: std::time::Duration = std::time::Duration::from_secs(60);

/// Remove the temporary records of writers killed between their write and their rename: those older than `STALE`. A
/// live writer renames its own within milliseconds, and a removal it races only costs it this save.
fn remove_stale_temporaries(record: &Path) {
    let Some(Ok(entries)) = record.parent().map(std::fs::read_dir) else {
        return;
    };
    let prefix = format!(".{FILE_NAME}.");
    for entry in entries.flatten() {
        let stale = entry.file_name().to_string_lossy().starts_with(&prefix)
            && entry
                .metadata()
                .ok()
                .and_then(|metadata| metadata.modified().ok())
                .and_then(|modified| modified.elapsed().ok())
                .is_some_and(|age| age > STALE);
        if stale {
            let _ = std::fs::remove_file(entry.path());
        }
    }
}

/// The entries of a trusted record file, or None.
fn read(record: &Path, capability: &Path) -> Option<BTreeMap<PathBuf, Entry>> {
    let owner = std::fs::metadata(capability).ok()?.uid();
    // One open: the checks apply to the file that is read. The path must not be a symbolic link, and the open file
    // must be the inode the path named.
    let named = std::fs::symlink_metadata(record).ok()?;
    let mut file = std::fs::File::open(record).ok()?;
    let metadata = file.metadata().ok()?;
    if !named.is_file()
        || (named.dev(), named.ino()) != (metadata.dev(), metadata.ino())
        || !metadata.is_file()
        || metadata.uid() != owner
        || metadata.mode() & 0o022 != 0
        || metadata.len() > RECORD_BYTES
    {
        return None;
    }
    let mut bytes = Vec::new();
    std::io::Read::read_to_end(
        &mut std::io::Read::take(&mut file, RECORD_BYTES + 1),
        &mut bytes,
    )
    .ok()?;
    let limits = ParseLimits {
        max_bytes: RECORD_BYTES as usize,
        max_depth: 8,
    };
    let value = fang_json::parse(&bytes, &limits).ok()?;
    if value.get("schema").and_then(Value::as_str) != Some(SCHEMA) {
        return None;
    }
    let mut entries = BTreeMap::new();
    for row in value.get("files")?.as_array()? {
        let text = |key: &str| row.get(key).and_then(Value::as_str);
        let chunked_sha256 = match row.get("chunked_sha256")? {
            Value::Null => None,
            Value::String(text) if text.starts_with(CHUNKED_TAG) => Some(text.clone()),
            _ => return None,
        };
        entries.insert(
            PathBuf::from(text("path")?),
            Entry {
                identity: parse_identity(text("identity")?)?,
                sha256: text("sha256")?.to_string(),
                chunked_sha256,
                hashed: text("hashed")?.parse().ok()?,
            },
        );
    }
    Some(entries)
}

/// Hash every pinned file of `capability` in full (the plain SHA-256 and, for binaries, the chunked one), refuse any
/// that differs from its pin or changes while it is hashed, and rewrite the identity record with the result. This is
/// `fang --self-check` and the installer's last step. Returns the number of pinned files.
pub fn refresh(capability: &Capability) -> Result<usize, Fault> {
    let mut record = Record::load(&capability.path);
    let pins = capability.pins();
    for pin in &pins {
        let changed = || {
            Fault::Value(format!(
                "Pinned version-8 dependency changed: {}",
                pin.path.display()
            ))
        };
        let begun = SystemTime::now();
        let mut check = || Ok::<(), ()>(());
        let limit = fang_hash::DEFAULT_FILE_LIMIT;
        let (plain, opened) =
            fang_hash::hash_file(&pin.path, limit, &mut check).map_err(|_| changed())?;
        if plain != pin.sha256 {
            return Err(changed());
        }
        if let Some(chunked) = &pin.chunked_sha256 {
            let (digest, again) = fang_hash::hash_file_chunked(&pin.path, limit, 0, &mut check)
                .map_err(|_| changed())?;
            if format!("{CHUNKED_TAG}{digest}") != *chunked || again.as_array() != opened.as_array()
            {
                return Err(changed());
            }
        }
        let identity = opened.as_array();
        if current(&pin.path) != Some(identity) {
            return Err(changed());
        }
        record.add(pin, identity, begun);
    }
    // A record that cannot be written leaves the runs hashing as before; the check itself passed.
    let _ = record.save();
    Ok(pins.len())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn pin(path: &Path, data: &[u8]) -> Pin {
        Pin {
            path: path.to_path_buf(),
            sha256: fang_hash::sha256_hex(data),
            chunked_sha256: Some(format!("{CHUNKED_TAG}{}", fang_hash::chunked_digest(data))),
        }
    }

    fn directory(name: &str) -> PathBuf {
        let directory =
            std::env::temp_dir().join(format!("fang-identity-test-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir_all(&directory).unwrap();
        directory
    }

    #[test]
    fn records_settled_files_and_vouches_only_for_the_same_identity_and_digests() {
        let directory = directory("vouch");
        let capability = directory.join("v8-capability.json");
        std::fs::write(&capability, b"{}").unwrap();
        let binary = directory.join("bin");
        std::fs::write(&binary, b"abc").unwrap();
        let pinned = pin(&binary, b"abc");
        let identity = current(&binary).unwrap();
        // A file changed just before its hash is not recorded.
        let mut record = Record::load(&capability);
        record.add(&pinned, identity, SystemTime::now());
        record.save().unwrap();
        assert!(!directory.join(FILE_NAME).exists());
        let mut record = Record::load(&capability).with_settled(0);
        record.add(&pinned, identity, SystemTime::now());
        record.save().unwrap();
        let loaded = Record::load(&capability);
        assert!(loaded.vouches(&pinned, &identity));
        // Other digests, or another identity, are not vouched for.
        assert!(!loaded.vouches(&pin(&binary, b"abd"), &identity));
        let mut moved = identity;
        moved[4] += 1;
        assert!(!loaded.vouches(&pinned, &moved));
        // A rewrite moves ctime, so the new identity is not vouched for.
        std::thread::sleep(std::time::Duration::from_millis(20));
        std::fs::write(&binary, b"abc").unwrap();
        assert!(!loaded.vouches(&pinned, &current(&binary).unwrap()));
        let _ = std::fs::remove_dir_all(&directory);
    }

    /// A mount table with one device of each kind the rule tells apart.
    const MOUNTINFO: &str = concat!(
        "22 1 8:1 / / rw,relatime shared:1 - ext4 /dev/sda1 rw\n",
        "23 1 8:2 / /x rw - xfs /dev/sda2 rw\n",
        "24 1 0:40 / /b rw - btrfs /dev/sdb rw\n",
        "25 1 0:41 / /t rw - tmpfs tmpfs rw\n",
        "26 1 0:50 / /n rw - nfs4 server:/e rw\n",
        "27 1 0:51 / /f rw - fuse.sshfs host: rw\n",
        "28 1 0:52 / /w rw - 9p drvfs rw\n",
    );

    /// A record holding one entry for `binary` on device `major:minor`, hashed `age` before the record's clock.
    fn held(
        binary: &Path,
        data: &[u8],
        major: u64,
        minor: u64,
        age: Duration,
    ) -> (Record, Pin, Identity) {
        let pinned = pin(binary, data);
        let mut identity = current(binary).unwrap();
        identity[0] = i128::from(device(major, minor));
        // A ctime older than the hash, so that the entry is written.
        identity[4] = 0;
        let now = SystemTime::now();
        let mut record = Record::default()
            .with_settled(0)
            .with_mounts(MOUNTINFO, now);
        record.add(&pinned, identity, now - age);
        (record, pinned, identity)
    }

    /// A record on ext4 whose one entry was hashed `ahead` after the record's clock.
    fn future(binary: &Path, data: &[u8], ahead: Duration) -> (Record, Pin, Identity) {
        let pinned = pin(binary, data);
        let mut identity = current(binary).unwrap();
        identity[0] = i128::from(device(8, 1));
        identity[4] = 0;
        let now = SystemTime::now();
        let mut record = Record::default()
            .with_settled(0)
            .with_mounts(MOUNTINFO, now - ahead);
        record.add(&pinned, identity, now);
        (record, pinned, identity)
    }

    #[test]
    fn the_default_modes_trust_kernel_ctime_file_systems_only() {
        let directory = directory("filesystems");
        let binary = directory.join("bin");
        std::fs::write(&binary, b"abc").unwrap();
        let fresh = Duration::from_secs(60);
        for (major, minor, trusted) in [
            (8, 1, true),
            (8, 2, true),
            (0, 40, true),
            (0, 41, true),
            (0, 50, false),
            (0, 51, false),
            (0, 52, false),
            (7, 7, false),
        ] {
            let (record, pinned, identity) = held(&binary, b"abc", major, minor, fresh);
            let strict = record.with_trust(Trust::KernelCtime);
            assert_eq!(
                strict.vouches(&pinned, &identity),
                trusted,
                "{major}:{minor}"
            );
            // --casc trusts the record on every file system.
            let (record, pinned, identity) = held(&binary, b"abc", major, minor, fresh);
            assert!(record.with_trust(Trust::Always).vouches(&pinned, &identity));
        }
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn the_default_modes_hash_again_entries_older_than_a_day() {
        let directory = directory("age");
        let binary = directory.join("bin");
        std::fs::write(&binary, b"abc").unwrap();
        let day = Duration::from_secs(24 * 3600);
        // An entry hashed 72 hours after the clock (a clock set back) stands only under --casc, a minute's skew does.
        let ahead = Duration::from_secs(72 * 3600);
        let (record, pinned, identity) = future(&binary, b"abc", ahead);
        assert!(
            !record
                .with_trust(Trust::KernelCtime)
                .vouches(&pinned, &identity)
        );
        let (record, pinned, identity) = future(&binary, b"abc", ahead);
        assert!(record.with_trust(Trust::Always).vouches(&pinned, &identity));
        let (record, pinned, identity) = future(&binary, b"abc", Duration::from_secs(30));
        assert!(
            record
                .with_trust(Trust::KernelCtime)
                .vouches(&pinned, &identity)
        );
        // A new hash replaces the future entry, so the record does not keep refusing it.
        let (mut record, pinned, identity) = future(&binary, b"abc", ahead);
        record.changed = false;
        record.add(&pinned, identity, SystemTime::now() - ahead);
        assert!(record.changed);
        assert!(
            record
                .with_trust(Trust::KernelCtime)
                .vouches(&pinned, &identity)
        );
        let (record, pinned, identity) = held(&binary, b"abc", 8, 1, day - Duration::from_secs(60));
        assert!(
            record
                .with_trust(Trust::KernelCtime)
                .vouches(&pinned, &identity)
        );
        let (record, pinned, identity) = held(&binary, b"abc", 8, 1, day + Duration::from_secs(60));
        assert!(
            !record
                .with_trust(Trust::KernelCtime)
                .vouches(&pinned, &identity)
        );
        let (record, pinned, identity) = held(&binary, b"abc", 8, 1, day + Duration::from_secs(60));
        let mut record = record.with_trust(Trust::Always);
        assert!(record.vouches(&pinned, &identity));
        // A new hash of an old entry rewrites it; a new hash of a fresh one leaves it.
        record.add(&pinned, identity, SystemTime::now());
        assert!(record.changed);
        let mut strict = record.with_trust(Trust::KernelCtime);
        assert!(strict.vouches(&pinned, &identity));
        strict.changed = false;
        strict.add(&pinned, identity, SystemTime::now());
        assert!(!strict.changed);
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn mountinfo_gives_each_device_its_file_system() {
        let table = parse_mountinfo(MOUNTINFO);
        assert_eq!(table.get(&device(8, 1)).map(String::as_str), Some("ext4"));
        assert_eq!(table.get(&device(0, 52)).map(String::as_str), Some("9p"));
        // This process's own table names the device of a file it can stat.
        let text = std::fs::read_to_string("/proc/self/mountinfo").unwrap();
        let own = parse_mountinfo(&text);
        let dev = std::fs::metadata("/proc/self/mountinfo").unwrap().dev();
        assert_eq!(own.get(&dev).map(String::as_str), Some("proc"));
    }

    #[test]
    fn a_symlinked_record_is_not_read_and_stale_temporaries_are_removed() {
        let directory = directory("links");
        let capability = directory.join("v8-capability.json");
        std::fs::write(&capability, b"{}").unwrap();
        let binary = directory.join("bin");
        std::fs::write(&binary, b"abc").unwrap();
        let pinned = pin(&binary, b"abc");
        let identity = current(&binary).unwrap();
        let mut record = Record::load(&capability).with_settled(0);
        record.add(&pinned, identity, SystemTime::now());
        record.save().unwrap();
        let file = directory.join(FILE_NAME);
        let moved = directory.join("elsewhere.json");
        std::fs::rename(&file, &moved).unwrap();
        std::os::unix::fs::symlink(&moved, &file).unwrap();
        assert!(!Record::load(&capability).vouches(&pinned, &identity));
        std::fs::remove_file(&file).unwrap();
        // A temporary record of a killed writer: kept while it may be live, removed by a later save once stale.
        let left = directory.join(format!(".{FILE_NAME}.1.2"));
        std::fs::write(&left, b"partial").unwrap();
        let mut record = Record::load(&capability).with_settled(0);
        record.add(&pinned, identity, SystemTime::now());
        record.save().unwrap();
        assert!(left.exists());
        std::fs::File::options()
            .write(true)
            .open(&left)
            .unwrap()
            .set_modified(SystemTime::now() - STALE - std::time::Duration::from_secs(1))
            .unwrap();
        let mut record = Record {
            file: Some(file.clone()),
            changed: true,
            ..Record::default()
        };
        record.save().unwrap();
        assert!(!left.exists());
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn an_untrusted_or_malformed_record_loads_empty() {
        use std::os::unix::fs::PermissionsExt;
        let directory = directory("untrusted");
        let capability = directory.join("v8-capability.json");
        std::fs::write(&capability, b"{}").unwrap();
        let binary = directory.join("bin");
        std::fs::write(&binary, b"abc").unwrap();
        let pinned = pin(&binary, b"abc");
        let identity = current(&binary).unwrap();
        let mut record = Record::load(&capability).with_settled(0);
        record.add(&pinned, identity, SystemTime::now());
        record.save().unwrap();
        let file = directory.join(FILE_NAME);
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o666)).unwrap();
        assert!(!Record::load(&capability).vouches(&pinned, &identity));
        std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o644)).unwrap();
        assert!(Record::load(&capability).vouches(&pinned, &identity));
        std::fs::write(&file, b"{\"schema\": \"other\", \"files\": []}").unwrap();
        assert!(!Record::load(&capability).vouches(&pinned, &identity));
        let _ = std::fs::remove_dir_all(&directory);
    }
}
