// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The command line of `fang-epr-producer`, run by the binary and by the launcher's single-process --casc.
use crate::{
    BUNDLE_BYTES, FILE_BYTES, Grounding, MAX_FILES, Root, Selection, Unclassified, classify_task,
    produce_with,
};
use fang_models::cli_io::Io;
use std::time::{Duration, Instant};

/// The producer's own time limit when the launcher gives none.
const DEFAULT_SECONDS: u64 = 30;

enum Mode {
    /// Print `epr` or `not-epr: REASON`; never a candidate.
    Classify,
    /// Print an unchecked candidate certificate.
    Produce,
}

fn produce(arguments: &[String], io: &mut Io) -> Result<String, String> {
    let mut rest = arguments;
    let mut seconds = DEFAULT_SECONDS;
    let mut mode = Mode::Produce;
    let mut grounding = Grounding::Any;
    loop {
        match rest {
            [flag, value, tail @ ..] if flag == "--time-limit" => {
                seconds = value
                    .parse()
                    .ok()
                    .filter(|value| (1..=86_400).contains(value))
                    .ok_or("invalid time limit")?;
                rest = tail;
            }
            [flag, tail @ ..] if flag == "--classify" => {
                mode = Mode::Classify;
                rest = tail;
            }
            // Full grounding only, as the kernel route requires: an input over the static bounds
            // is classified as not EPR and refused by the producer.
            [flag, tail @ ..] if flag == "--static-bounds" => {
                grounding = Grounding::StaticOnly;
                rest = tail;
            }
            _ => break,
        }
    }
    let (selection, files) = match rest {
        [flag, tail @ ..] if flag == "--inputs" => (Selection::Inputs, tail),
        [flag, index, tail @ ..] if flag == "--goal" => (
            Selection::Goal(index.parse().map_err(|_| "invalid goal index")?),
            tail,
        ),
        _ => {
            return Err(
                "usage: fang-epr-producer [--time-limit SECONDS] [--classify] [--static-bounds] (--inputs | --goal N) ROOT PATH FILE..."
                    .into(),
            );
        }
    };
    if files.is_empty() || !files.len().is_multiple_of(3) || files.len() / 3 > MAX_FILES {
        return Err("invalid bundle arguments".into());
    }
    let deadline = Instant::now() + Duration::from_secs(seconds);
    let mut input = vec![];
    let mut total = 0usize;
    for triple in files.chunks_exact(3) {
        let root = match triple[0].as_str() {
            "base" => Root::Base,
            "tptp" => Root::Tptp,
            _ => return Err("invalid root".into()),
        };
        let bytes = (io.read)(&triple[2], Some(FILE_BYTES as u64 + 1))
            .map_err(|error| error.to_string())?;
        total = total
            .checked_add(bytes.len())
            .filter(|&value| value <= BUNDLE_BYTES)
            .ok_or("resource: bundle bytes")?;
        if bytes.len() > FILE_BYTES || fang_models::cli_io::past(deadline) {
            return Err("resource: file bytes or deadline".into());
        }
        input.push((root, triple[1].clone(), bytes));
    }
    match mode {
        // The shared classification (`classify_task`); its bundle checks passed while the files were read.
        Mode::Classify => match classify_task(input, selection, grounding) {
            Ok(()) => Ok("epr\n".to_owned()),
            Err(Unclassified::NotEpr(reason)) => Ok(format!("not-epr: {reason}\n")),
            Err(Unclassified::Refused(reason)) => Err(reason),
        },
        Mode::Produce => produce_with(input, selection, deadline, grounding),
    }
}

/// Run the producer on its arguments (without the program name); the exit code.
pub fn run(arguments: Vec<String>, io: &mut Io) -> u8 {
    let classify = arguments.iter().any(|argument| argument == "--classify");
    match produce(&arguments, io) {
        Ok(text) => {
            if io.stdout.write_all(text.as_bytes()).is_err() {
                return 74;
            }
            if !classify {
                let _ = writeln!(
                    io.stderr,
                    "candidate-certificate: unchecked original bundle"
                );
            }
            0
        }
        Err(error) => {
            let _ = writeln!(io.stderr, "refused: {error}");
            2
        }
    }
}
