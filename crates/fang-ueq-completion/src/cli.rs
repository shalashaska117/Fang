// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The command line of `fang-ueq-completion`, run by the binary and by the launcher's single-process --casc.
use crate::{Budget, CHECKER_WORK, Task, certificate};
use fang_models::cli_io::Io;
use fang_tptp_coverage_candidate::Root;
use std::time::{Duration, Instant};

const USAGE: &str = "usage: fang-ueq-completion (--single | --bundle | --inputs | --goal N) [--seconds S] [--work N] [--checker-work N] ROOT PATH FILE...";

/// Run the producer on its arguments (without the program name); the exit code. A refusal is a single line of
/// printable ASCII on stderr, the form the launcher reads (`fang-launcher/src/v8/ueq.rs`); an argument error carries
/// the usage on that line.
pub fn run(args: Vec<String>, io: &mut Io) -> u8 {
    let started = Instant::now();
    match produce(started, &args, io) {
        Ok(code) => code,
        Err(message) => {
            let line: String = message
                .chars()
                .map(|c| if (' '..='~').contains(&c) { c } else { '?' })
                .collect();
            let _ = writeln!(io.stderr, "refused: {line}");
            3
        }
    }
}

struct Options<'a> {
    task: Task,
    seconds: f64,
    work: u64,
    checker_work: u64,
    rest: &'a [String],
}

fn produce(started: Instant, args: &[String], io: &mut Io) -> Result<u8, String> {
    let Options {
        task,
        seconds,
        work,
        checker_work,
        rest,
    } = options(args).map_err(|message| format!("{message}; {USAGE}"))?;
    let mut files = Vec::new();
    let mut total = 0;
    for triple in rest.chunks(3) {
        let root = match triple[0].as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return Err(format!("unknown root; {USAGE}")),
        };
        let bytes = (io.read)(&triple[2], Some(65_537)).map_err(|e| e.to_string())?;
        total += bytes.len();
        if bytes.len() > 65_536 || total > 4 * 65_536 {
            return Err("input byte bound".into());
        }
        files.push((root, triple[1].clone(), bytes));
    }
    let problem = fang_models::problem::load(files).map_err(|e| e.to_string())?;
    let mut budget = Budget::new(started + Duration::from_secs_f64(seconds), work);
    match certificate(&problem, task, &mut budget, checker_work) {
        Ok((text, stats)) => {
            io.stdout
                .write_all(text.as_bytes())
                .map_err(|e| e.to_string())?;
            let _ = writeln!(
                io.stderr,
                "candidate-ueq-completion: unchecked rules={} symbols={} bytes={} pairs={} checker_work={} completion_ms={} check_ms={} work={}",
                stats.rules,
                stats.symbols,
                stats.bytes,
                stats.pairs,
                stats.checker_work,
                stats.completion_ms,
                stats.check_ms,
                work - budget.remaining
            );
            Ok(0)
        }
        Err(reason) => {
            let _ = writeln!(io.stderr, "no-certificate: {reason:?}; result unknown");
            Ok(2)
        }
    }
}

fn options(args: &[String]) -> Result<Options<'_>, String> {
    let mut index = 0;
    let mut task = None;
    let mut seconds = 10.0f64;
    let mut work = 200_000_000u64;
    let mut checker_work = CHECKER_WORK;
    while let Some(flag) = args.get(index).filter(|arg| arg.starts_with("--")) {
        match flag.as_str() {
            "--single" | "--bundle" | "--inputs" => {
                if task.is_some() {
                    return Err("duplicate task".into());
                }
                task = Some(match flag.as_str() {
                    "--single" => Task::Single,
                    "--bundle" => Task::Bundle,
                    _ => Task::Inputs,
                });
            }
            "--goal" | "--seconds" | "--work" | "--checker-work" => {
                index += 1;
                let value = args.get(index).ok_or("missing option value")?;
                match flag.as_str() {
                    "--goal" => {
                        if task.is_some() {
                            return Err("duplicate task".into());
                        }
                        task = Some(Task::Goal(value.parse().map_err(|_| "bad goal index")?));
                    }
                    "--seconds" => seconds = value.parse().map_err(|_| "bad seconds")?,
                    "--work" => work = value.parse().map_err(|_| "bad work limit")?,
                    _ => checker_work = value.parse().map_err(|_| "bad checker work limit")?,
                }
            }
            _ => return Err("unknown option".into()),
        }
        index += 1;
    }
    if !seconds.is_finite() || seconds <= 0.0 || seconds > 86400.0 || work > 10_000_000_000 {
        return Err("invalid bound".into());
    }
    let task = task.ok_or("missing task")?;
    let rest = &args[index..];
    if rest.is_empty() || !rest.len().is_multiple_of(3) || rest.len() > 384 {
        return Err("expected at most 128 ROOT PATH FILE triples".into());
    }
    if task == Task::Single && rest.len() != 3 {
        return Err("single task needs one file".into());
    }
    Ok(Options {
        task,
        seconds,
        work,
        checker_work,
        rest,
    })
}

#[cfg(test)]
mod tests {
    use super::run;
    use fang_models::cli_io::Io;

    fn refused(args: &[&str], input: &[u8]) -> (u8, String) {
        let mut stdin: &[u8] = &[];
        let mut stdout = Vec::new();
        let mut stderr = Vec::new();
        let read = |_: &str, _: Option<u64>| -> std::io::Result<Vec<u8>> { Ok(input.to_vec()) };
        let write = |_: &std::path::Path, _: &[u8]| -> std::io::Result<()> { Ok(()) };
        let mut io = Io {
            stdin: &mut stdin,
            stdout: &mut stdout,
            stderr: &mut stderr,
            read: &read,
            write: &write,
        };
        let code = run(args.iter().map(|arg| arg.to_string()).collect(), &mut io);
        assert!(stdout.is_empty());
        let body = stderr.strip_suffix(b"\n").expect("a final newline");
        assert!(
            body.iter().all(|byte| (b' '..=b'~').contains(byte)),
            "not one printable line: {body:?}"
        );
        (code, String::from_utf8(body.to_vec()).unwrap())
    }

    #[test]
    fn an_input_the_loader_refuses_gives_one_line() {
        let formula = format!("{}p{}", "~(".repeat(100), ")".repeat(100));
        let input = format!("fof(a, conjecture, {formula}).\n");
        let (code, line) = refused(&["--single", "base", "deep.p", "deep.p"], input.as_bytes());
        assert_eq!(code, 3);
        assert!(line.starts_with("refused: input: "), "{line}");
    }

    #[test]
    fn an_argument_error_carries_the_usage_on_its_line() {
        let (code, line) = refused(&["--single", "--bogus"], b"");
        assert_eq!(code, 3);
        assert!(
            line.starts_with("refused: unknown option; usage: fang-ueq-completion "),
            "{line}"
        );
    }
}
