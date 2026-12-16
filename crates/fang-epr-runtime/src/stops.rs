// Stage failures that are limits, read from the failed stage's own output. These rules only choose
// between two refusals, a limit (`outcome::RESOURCE`) or an error; acceptance still comes only
// from the verifier's claim. A rule matches only exact texts the pinned tools print, and anything
// it does not recognise stays an error, so a rejection is never reported as a limit:
// - Lean's compile of the generated module: every error Lean printed is a limit it stopped at (the
//   maximum recursion depth or the heartbeat limit), or follows from a declaration of the module
//   that an earlier error already stopped (the kernel's `unknown constant`, or the code generator's
//   `dependsOnNoncomputable` for a definition whose dependency was stopped), and standard error is
//   empty;
// - the same compile when Lean elaborated the whole module without an error and only the module
//   file could not be written: the file-size limit of the stage, checked by `olean_limit`;
// - the generator's own typed refusal of an input over one of its limits.

use crate::forms;
use std::collections::BTreeSet;
use std::fs;
use std::io::{BufRead as _, BufReader, Read as _};
use std::path::Path;

/// Lean's message when it reaches `maxRecDepth`.
const RECURSION: &str = "maximum recursion depth has been reached";
/// The namespace of every declaration the generated module makes.
const NAMESPACE: &str = "EprGeneratedFront.";
/// More output than this is not classified.
const OUTPUT_LIMIT: u64 = 64 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Stop {
    Recursion,
    Heartbeats,
}

/// The limit an error message reports, if it is one.
fn stop(text: &str) -> Option<Stop> {
    if text == RECURSION {
        return Some(Stop::Recursion);
    }
    // `(deterministic) timeout at `PLACE`, maximum number of heartbeats (N) has been reached`
    let rest = text.strip_prefix("(deterministic) timeout at `")?;
    let (place, rest) = rest.split_once("`, maximum number of heartbeats (")?;
    let count = rest.strip_suffix(") has been reached")?;
    (!place.is_empty()
        && !place.contains('`')
        && !count.is_empty()
        && count.bytes().all(|b| b.is_ascii_digit()))
    .then_some(Stop::Heartbeats)
}

/// The commands of the module by first line, with the name each declares or prints.
fn commands(module: &str) -> Result<Vec<(usize, Option<String>)>, String> {
    let tokens = forms::lex(module)?;
    let mut heads = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        if token.column != 0 {
            continue;
        }
        let name = match (token.kind, token.text) {
            (forms::Kind::Ident, "def" | "theorem") => tokens.get(index + 1),
            (forms::Kind::Attribute | forms::Kind::Print, _) => tokens.get(index + 2),
            (forms::Kind::Ident, "import" | "namespace" | "end" | "open" | "set_option") => None,
            _ => continue,
        };
        heads.push((token.line, name.map(|name| name.text.to_owned())));
    }
    Ok(heads)
}

/// One error Lean printed: its line, its tag (`error(TAG): `) if any, and its first line.
struct Error {
    line: usize,
    tag: Option<String>,
    text: String,
}

/// Lean's errors about `source`, or `None` when a line names the source in another form or the
/// output is too long to read whole.
fn errors(source: &str, stdout: &Path) -> Result<Option<Vec<Error>>, String> {
    let file = fs::File::open(stdout).map_err(|e| format!("{}: {e}", stdout.display()))?;
    let mut reader = BufReader::new(file.take(OUTPUT_LIMIT + 1));
    let prefix = format!("{source}:");
    let mut found = Vec::new();
    let mut total = 0;
    let mut bytes = Vec::new();
    loop {
        bytes.clear();
        let read = reader
            .read_until(b'\n', &mut bytes)
            .map_err(|e| format!("{}: {e}", stdout.display()))?;
        if read == 0 {
            break;
        }
        total += read as u64;
        if total > OUTPUT_LIMIT {
            return Ok(None);
        }
        let Ok(line) = std::str::from_utf8(&bytes) else {
            return Ok(None);
        };
        let Some(rest) = line
            .strip_suffix('\n')
            .unwrap_or(line)
            .strip_prefix(&prefix)
        else {
            continue;
        };
        let mut parts = rest.splitn(3, ':');
        let (Some(line), Some(column), Some(message)) = (parts.next(), parts.next(), parts.next())
        else {
            return Ok(None);
        };
        // ` error: TEXT` or ` error(TAG): TEXT`, the tag a dotted name.
        let tagged = |rest: &str| -> Option<(Option<String>, String)> {
            if let Some(text) = rest.strip_prefix(": ") {
                return Some((None, text.to_owned()));
            }
            let (tag, text) = rest.strip_prefix('(')?.split_once("): ")?;
            (!tag.is_empty()
                && tag
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_'))
            .then(|| (Some(tag.to_owned()), text.to_owned()))
        };
        let (Ok(line), true, Some((tag, text))) = (
            line.parse::<usize>(),
            !column.is_empty() && column.bytes().all(|b| b.is_ascii_digit()),
            message.strip_prefix(" error").and_then(tagged),
        ) else {
            return Ok(None);
        };
        found.push(Error { line, tag, text });
    }
    Ok(Some(found))
}

/// The declaration a follow-on error names, if the error is one that only follows from a stopped
/// declaration: the kernel missing a declaration of the module, or the code generator refusing a
/// definition because a dependency could not be compiled.
fn follows(error: &Error) -> Option<&str> {
    match error.tag.as_deref() {
        None => error
            .text
            .strip_prefix("(kernel) unknown constant '")?
            .strip_suffix('\'')?
            .strip_prefix(NAMESPACE),
        Some("lean.dependsOnNoncomputable") => error
            .text
            .strip_prefix("failed to compile definition, consider marking it as 'noncomputable' because it depends on '")?
            .strip_suffix("', which is 'noncomputable'"),
        Some(_) => None,
    }
}

/// The limit refusal for a compile that exited with status 1, or `None` for a rejection.
pub fn compile(
    source: &Path,
    module: &str,
    stdout: &Path,
    stderr: &Path,
) -> Result<Option<String>, String> {
    if fs::metadata(stderr)
        .map_err(|e| format!("{}: {e}", stderr.display()))?
        .len()
        != 0
    {
        return Ok(None);
    }
    let Some(errors) = errors(&source.display().to_string(), stdout)? else {
        return Ok(None);
    };
    let heads = commands(module)?;
    let owner = |line: usize| {
        heads
            .iter()
            .rev()
            .find(|(at, _)| *at <= line)
            .and_then(|(_, name)| name.clone())
    };
    let mut stopped = BTreeSet::new();
    let mut limits = BTreeSet::new();
    for error in &errors {
        match (error.tag.as_deref(), stop(&error.text)) {
            (None, Some(limit)) => {
                limits.insert(limit);
            }
            _ => {
                if !follows(error).is_some_and(|name| stopped.contains(name)) {
                    return Ok(None);
                }
            }
        }
        if let Some(name) = owner(error.line) {
            stopped.insert(name);
        }
    }
    let reached: Vec<&str> = limits
        .iter()
        .map(|limit| match limit {
            Stop::Recursion => "the maximum recursion depth",
            Stop::Heartbeats => "the heartbeat limit",
        })
        .collect();
    if reached.is_empty() {
        return Ok(None);
    }
    Ok(Some(format!(
        "{}lean stopped at {}",
        crate::outcome::RESOURCE,
        reached.join(" and ")
    )))
}

/// Lean elaborated the module without an error and could not write the module file, the only
/// file it writes: `failed to write 'FILE': failed to create file` is the whole of standard error.
/// The caller has checked that the compile's writable directory is empty, as Lean leaves it. This
/// is how Lean 4.35, as the init process of the stage's PID namespace, reports a module file over
/// the stage's file-size limit: the write fails with EFBIG instead of raising SIGXFSZ. SYN056-1's
/// module file is 118,754,088 bytes when the limit is lifted, and is refused this way under it.
pub fn olean_limit(
    source: &Path,
    olean: &Path,
    stdout: &Path,
    stderr: &Path,
) -> Result<Option<String>, String> {
    let mut bytes = Vec::new();
    fs::File::open(stderr)
        .and_then(|file| file.take(4097).read_to_end(&mut bytes))
        .map_err(|e| format!("{}: {e}", stderr.display()))?;
    if bytes
        != format!(
            "failed to write '{}': failed to create file\n",
            olean.display()
        )
        .as_bytes()
    {
        return Ok(None);
    }
    match errors(&source.display().to_string(), stdout)? {
        Some(errors) if errors.is_empty() => Ok(Some(format!(
            "{}lean could not write the compiled module within the {}-byte file size limit",
            crate::outcome::RESOURCE,
            crate::unit::FILE_SIZE_BYTES
        ))),
        _ => Ok(None),
    }
}

/// The generator's refusal `refused: resource: WHAT` with exit status 2 and nothing on standard
/// output, the form of all its limit refusals.
pub fn generator(code: i32, stdout: &Path, stderr: &Path) -> Result<Option<String>, String> {
    if code != 2
        || fs::metadata(stdout)
            .map_err(|e| format!("{}: {e}", stdout.display()))?
            .len()
            != 0
    {
        return Ok(None);
    }
    let mut bytes = Vec::new();
    fs::File::open(stderr)
        .and_then(|file| file.take(4097).read_to_end(&mut bytes))
        .map_err(|e| format!("{}: {e}", stderr.display()))?;
    let what = std::str::from_utf8(&bytes)
        .ok()
        .and_then(|text| text.strip_suffix('\n'))
        .and_then(|text| text.strip_prefix("refused: resource: "))
        .filter(|what| {
            !what.is_empty() && what.bytes().all(|b| b.is_ascii_lowercase() || b == b' ')
        });
    Ok(what.map(|what| format!("{}generator: {what}", crate::outcome::RESOURCE)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fresh directory for one test's files.
    fn scratch(name: &str) -> std::path::PathBuf {
        let token = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let directory = std::env::temp_dir().join(format!(
            "fang-epr-stops-{name}-{}-{token}",
            std::process::id()
        ));
        fs::create_dir(&directory).unwrap();
        directory
    }

    const SOURCE: &str = "/w/compile-in/EprKernelInput.lean";
    const HINT: &str = "use `set_option maxRecDepth <num>` to increase limit\nuse `set_option diagnostics true` to get diagnostic information\n";

    /// Lines 1 to 9 of a module: the header, then declarations a, b and c and two prints.
    const MODULE: &str = "import FangEprKernelFront\n\nnamespace EprGeneratedFront\nset_option maxRecDepth 10000\ndef a := 1\ntheorem b : a = 1 := rfl\ntheorem c : a = 1 := b\n#print axioms c\nend EprGeneratedFront\n";

    fn classify(stdout: &str, stderr: &str) -> Option<String> {
        let directory = scratch("compile");
        fs::write(directory.join("stdout"), stdout).unwrap();
        fs::write(directory.join("stderr"), stderr).unwrap();
        let found = compile(
            Path::new(SOURCE),
            MODULE,
            &directory.join("stdout"),
            &directory.join("stderr"),
        )
        .unwrap();
        fs::remove_dir_all(directory).unwrap();
        found
    }

    #[test]
    fn recursion_and_its_consequences_are_a_limit() {
        // The shape Lean 4.35 printed for SYN531-1 and, with its kernel follow-up, LAT005-2.
        let stdout = format!(
            "{SOURCE}:6:0: error: {RECURSION}\n{HINT}'EprGeneratedFront.b' depends on axioms: [propext, sorryAx]\n{SOURCE}:7:21: error: (kernel) unknown constant 'EprGeneratedFront.b'\n{SOURCE}:8:0: error: (kernel) unknown constant 'EprGeneratedFront.c'\n"
        );
        assert_eq!(
            classify(&stdout, "").as_deref(),
            Some("resource limit: lean stopped at the maximum recursion depth")
        );
        let heartbeats = format!(
            "{SOURCE}:6:12: error: (deterministic) timeout at `elaborator`, maximum number of heartbeats (2000000) has been reached\n\nNote: Use `set_option maxHeartbeats <num>` to set the limit.\n"
        );
        assert_eq!(
            classify(&heartbeats, "").as_deref(),
            Some("resource limit: lean stopped at the heartbeat limit")
        );
        assert_eq!(
            classify(&format!("{stdout}{heartbeats}"), "").as_deref(),
            Some(
                "resource limit: lean stopped at the maximum recursion depth and the heartbeat limit"
            )
        );
        // The shape Lean 4.35 printed for SYN531-1: the stopped definition cannot be compiled, so
        // neither can the definitions that use it.
        let noncomputable = format!(
            "{SOURCE}:5:4: error: {RECURSION}\n{HINT}{SOURCE}:6:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'a', which is 'noncomputable'\n{SOURCE}:7:21: error: (kernel) unknown constant 'EprGeneratedFront.b'\n"
        );
        assert_eq!(
            classify(&noncomputable, "").as_deref(),
            Some("resource limit: lean stopped at the maximum recursion depth")
        );
    }

    #[test]
    fn follow_on_errors_need_a_stopped_dependency() {
        let limit = format!("{SOURCE}:6:0: error: {RECURSION}\n{HINT}");
        let depends = |name: &str| {
            format!(
                "{SOURCE}:7:4: error(lean.dependsOnNoncomputable): failed to compile definition, consider marking it as 'noncomputable' because it depends on '{name}', which is 'noncomputable'\n"
            )
        };
        assert!(classify(&format!("{limit}{}", depends("b")), "").is_some());
        for stdout in [
            format!("{limit}{}", depends("a")),
            depends("b"),
            format!(
                "{limit}{SOURCE}:7:4: error(lean.other): failed to compile definition, consider marking it as 'noncomputable' because it depends on 'b', which is 'noncomputable'\n"
            ),
            format!("{limit}{SOURCE}:7:4: error(lean.dependsOnNoncomputable): x\n"),
            format!("{SOURCE}:6:0: error(lean.x): {RECURSION}\n"),
            format!("{limit}{SOURCE}:7:4: error(): type mismatch\n"),
        ] {
            assert_eq!(classify(&stdout, ""), None, "{stdout}");
        }
    }

    #[test]
    fn any_other_error_is_a_rejection() {
        let limit = format!("{SOURCE}:6:0: error: {RECURSION}\n{HINT}");
        for (stdout, stderr) in [
            // No limit at all.
            (format!("{SOURCE}:6:21: error: type mismatch\n"), ""),
            // A rejection besides the limit, before or after it.
            (format!("{SOURCE}:5:9: error: type mismatch\n{limit}"), ""),
            (format!("{limit}{SOURCE}:7:21: error: type mismatch\n"), ""),
            // The kernel misses a declaration no limit stopped.
            (
                format!(
                    "{limit}{SOURCE}:7:21: error: (kernel) unknown constant 'EprGeneratedFront.a'\n"
                ),
                "",
            ),
            (
                format!("{limit}{SOURCE}:7:21: error: (kernel) unknown constant 'b'\n"),
                "",
            ),
            (
                format!("{limit}{SOURCE}:7:21: error: unknown constant 'EprGeneratedFront.b'\n"),
                "",
            ),
            // Near misses of the limit texts.
            (format!("{SOURCE}:6:0: error: {RECURSION}.\n"), ""),
            (
                format!(
                    "{SOURCE}:6:0: error: (deterministic) timeout at `whnf`, maximum number of heartbeats () has been reached\n"
                ),
                "",
            ),
            (
                format!("{SOURCE}:6:0: error: (kernel) deterministic timeout\n"),
                "",
            ),
            // A warning or another file, or text on standard error.
            (
                format!("{limit}{SOURCE}:7:0: warning: unused variable\n"),
                "",
            ),
            (format!("{limit}{SOURCE}:7: error: x\n"), ""),
            (limit.clone(), "Stack overflow detected. Aborting.\n"),
            // Nothing at all.
            (String::new(), ""),
        ] {
            assert_eq!(classify(&stdout, stderr), None, "{stdout}{stderr}");
        }
    }

    #[test]
    fn only_the_exact_module_file_refusal_after_a_clean_elaboration_is_a_size_limit() {
        let directory = scratch("olean");
        let olean = Path::new("/w/compile-out/EprKernelInput.olean");
        let stdout = directory.join("stdout");
        let stderr = directory.join("stderr");
        let check = |out: &str, err: &str| {
            fs::write(&stdout, out).unwrap();
            fs::write(&stderr, err).unwrap();
            olean_limit(Path::new(SOURCE), olean, &stdout, &stderr).unwrap()
        };
        let refusal = format!(
            "failed to write '{}': failed to create file\n",
            olean.display()
        );
        // SYN056-1: eight `#print axioms` lines and the refusal.
        let printed = "'EprGeneratedFront.observation_eq' depends on axioms: [propext, Classical.choice, Quot.sound]\n";
        assert_eq!(
            check(printed, &refusal).as_deref(),
            Some(
                "resource limit: lean could not write the compiled module within the 67108864-byte file size limit"
            )
        );
        assert_eq!(
            check(&format!("{printed}{SOURCE}:6:0: error: x\n"), &refusal),
            None
        );
        assert_eq!(
            check(printed, &refusal.replace("compile-out", "elsewhere")),
            None
        );
        assert_eq!(check(printed, &format!("{refusal}more\n")), None);
        assert_eq!(check(printed, ""), None);
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn only_typed_generator_resource_refusals_are_limits() {
        let directory = scratch("generator");
        let stdout = directory.join("stdout");
        let stderr = directory.join("stderr");
        let check = |code: i32, out: &str, err: &str| {
            fs::write(&stdout, out).unwrap();
            fs::write(&stderr, err).unwrap();
            generator(code, &stdout, &stderr).unwrap()
        };
        assert_eq!(
            check(2, "", "refused: resource: generated module bytes\n").as_deref(),
            Some("resource limit: generator: generated module bytes")
        );
        for (code, out, err) in [
            (1, "", "refused: resource: generated module bytes\n"),
            (2, "x", "refused: resource: generated module bytes\n"),
            (2, "", "refused: invalid certificate\n"),
            (2, "", "refused: resource: \n"),
            (2, "", "refused: resource: bytes\nagain\n"),
            (2, "", "refused: resource: Bytes\n"),
        ] {
            assert_eq!(check(code, out, err), None, "{code} {err}");
        }
        fs::remove_dir_all(directory).unwrap();
    }
}
