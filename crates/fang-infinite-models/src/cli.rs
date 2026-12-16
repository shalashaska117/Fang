// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The command line of `fang-infinite-models`, run by the binary and by the launcher's single-process --casc.
use crate::{Budget, Found, Task, find};
use fang_models::cli_io::Io;
use fang_tptp_coverage_candidate::Root;
use std::time::{Duration, Instant};

/// Run the producer on its arguments (without the program name); the exit code.
pub fn run(args: Vec<String>, io: &mut Io) -> u8 {
    let started = Instant::now();
    match produce(started, &args, io) {
        Ok(code) => code,
        Err(message) => {
            let _ = writeln!(io.stderr, "refused: {message}");
            3
        }
    }
}

fn produce(started: Instant, args: &[String], io: &mut Io) -> Result<u8, String> {
    let mut index = 0;
    let mut task = None;
    let mut seconds = 10.0f64;
    let mut work = 2_000_000u64;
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
            "--goal" | "--seconds" | "--work" => {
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
                    _ => work = value.parse().map_err(|_| "bad work limit")?,
                }
            }
            _ => return Err("unknown option".into()),
        }
        index += 1;
    }
    if !seconds.is_finite() || seconds <= 0.0 || seconds > 86400.0 || work > 10_000_000 {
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
    let mut files = Vec::new();
    let mut total = 0;
    for triple in rest.chunks(3) {
        let root = match triple[0].as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return Err("unknown root".into()),
        };
        let bytes = (io.read)(&triple[2], Some(65537)).map_err(|e| e.to_string())?;
        total += bytes.len();
        if bytes.len() > 65536 || total > 4 * 65536 {
            return Err("input byte bound".into());
        }
        files.push((root, triple[1].clone(), bytes));
    }
    let problem = fang_models::problem::load(files).map_err(|e| e.to_string())?;
    let mut budget = Budget {
        deadline: started + Duration::from_secs_f64(seconds),
        remaining: work,
    };
    match find(&problem, task, &mut budget) {
        Ok(Found::Candidate { text, tried }) => {
            io.stdout
                .write_all(text.as_bytes())
                .map_err(|e| e.to_string())?;
            let _ = writeln!(
                io.stderr,
                "candidate-infinite-model: unchecked domain nat; candidates {tried}"
            );
            Ok(0)
        }
        Ok(Found::Exhausted { tried }) => {
            let _ = writeln!(
                io.stderr,
                "no-model: exhausted {tried} templates; result unknown"
            );
            Ok(2)
        }
        Err(reason) => {
            let _ = writeln!(io.stderr, "no-model: {reason:?}; result unknown");
            Ok(2)
        }
    }
}
