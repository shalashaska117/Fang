// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The first producer call of a signed run (`--first [--epr-classify]` in place of the task selection).
//!
//! One process does what the goal listing, the EPR classification and the first search process did. The producer
//! prints an envelope, then goes on as for the task it names:
//!
//! ```text
//! first 1
//! goals N                      the listing, in the --goals format
//! goal I item F S              N lines
//! class TASK epr               with --epr-classify: one line per task in listing order, up to the first that
//! class TASK not-epr: REASON   is not EPR; TASK is `inputs` or `goal-I`; a refusal of the EPR producer reads
//! class TASK refused: REASON   `refused: REASON`
//! end
//! ```
//!
//! When every task is EPR the producer stops after `end`, prints `first: every task is EPR` on stderr and exits 0, so
//! that the EPR step runs its own producer. Otherwise the task is the inputs without goals, else goal 0, and what
//! follows `end` is that task's ordinary output; its time limit counts from the end of the envelope. A listing
//! failure prints nothing on stdout and exits as `--goals` does. The classification is the EPR producer's own
//! (`fang_epr_producer::classify_task`), so it equals what `fang-epr-producer --classify` prints for each task.

use fang_tptp_coverage_candidate::{Bundle, Root};
use fang_tptp_signed_bundle::{Error, Flat, flatten};
use fang_tptp_signed_roles::{Limits, Selection};

/// The envelope's first line.
pub const HEADER: &str = "first 1\n";
/// The envelope's last line.
pub const END: &str = "end\n";
/// The stderr line of a first call that stopped because every task is EPR.
pub const EVERY_TASK_EPR: &str = "first: every task is EPR";

/// What the producer does after the envelope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// Search this task and print its ordinary output.
    Search(Selection),
    /// Every task is EPR: stop.
    Stop,
}

/// The listing of `bundle` under `limits`, as `--goals` computes it.
pub fn listing(bundle: &Bundle, limits: &Limits) -> Result<Flat, Error> {
    flatten(bundle, limits)
}

/// The envelope for a listed bundle, and what follows it. `files` are the sealed files as the EPR producer reads
/// them; `classify` adds the classification lines.
pub fn envelope(flat: &Flat, files: &[(Root, String, Vec<u8>)], classify: bool) -> (String, Next) {
    let mut text = String::from(HEADER);
    text.push_str(&format!("goals {}\n", flat.goals.len()));
    for (index, (file, statement)) in flat.goals.iter().enumerate() {
        text.push_str(&format!("goal {index} item {file} {statement}\n"));
    }
    let tasks: Vec<(String, Selection)> = if flat.goals.is_empty() {
        vec![("inputs".to_string(), Selection::Inputs)]
    } else {
        (0..flat.goals.len())
            .map(|index| (format!("goal-{index}"), Selection::Goal(index)))
            .collect()
    };
    let mut every = classify;
    if classify {
        for (label, selection) in &tasks {
            match fang_epr_producer::classify_task(
                files.to_vec(),
                *selection,
                fang_epr_producer::Grounding::Any,
            ) {
                Ok(()) => text.push_str(&format!("class {label} epr\n")),
                Err(class) => {
                    text.push_str(&format!("class {label} {class}\n"));
                    every = false;
                    break;
                }
            }
        }
    }
    text.push_str(END);
    let next = if every {
        Next::Stop
    } else {
        Next::Search(tasks[0].1)
    };
    (text, next)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fang_tptp_signed_bundle::sealed;

    fn files(text: &str) -> Vec<(Root, String, Vec<u8>)> {
        vec![(Root::Base, "p.p".to_string(), text.as_bytes().to_vec())]
    }

    fn limits() -> Limits {
        Limits::default()
    }

    #[test]
    fn lists_then_classifies_until_the_first_task_that_is_not_epr() {
        let input = "cnf(a,axiom,p(f(X))).\ncnf(g,negated_conjecture,~p(a)).\n";
        let bundle = sealed(files(input));
        let flat = listing(&bundle, &limits()).unwrap();
        let (text, next) = envelope(&flat, &files(input), true);
        assert!(text.starts_with("first 1\ngoals 0\nclass inputs not-epr: "));
        assert!(text.ends_with("\nend\n"));
        assert_eq!(next, Next::Search(Selection::Inputs));
        let (plain, next) = envelope(&flat, &files(input), false);
        assert_eq!(plain, "first 1\ngoals 0\nend\n");
        assert_eq!(next, Next::Search(Selection::Inputs));
    }

    #[test]
    fn stops_when_every_task_is_epr() {
        let input = "fof(a,axiom,p(b)).\nfof(c,conjecture,p(b)).\nfof(d,conjecture,~q(b)).\n";
        let bundle = sealed(files(input));
        let flat = listing(&bundle, &limits()).unwrap();
        let (text, next) = envelope(&flat, &files(input), true);
        assert_eq!(
            text,
            "first 1\ngoals 2\ngoal 0 item 0 1\ngoal 1 item 0 2\nclass goal-0 epr\nclass goal-1 epr\nend\n"
        );
        assert_eq!(next, Next::Stop);
    }
}
