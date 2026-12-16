// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! Two-pass premise discovery. The bundle adapter supplies item mapping and
//! preparation, so this module does not depend on a newer bundle certificate API.
//! Only the second proof belongs to the kept task. Both proofs remain unchecked
//! candidates until the independent checker accepts them.

use crate::options::Options;
use crate::producer::{Refutation, refute_prepared_portfolio};
use fang_tptp_signed_roles::Prepared;
use std::time::Instant;

#[derive(Debug)]
pub enum Error<E> {
    Discovery(Refutation),
    Mapping(E),
    Preparation(E),
    Replay(Refutation),
}

pub struct Candidate<I> {
    pub premises: Vec<I>,
    /// Proof over the freshly prepared kept task, with its own symbol numbering.
    pub text: String,
    /// The proof is a version-9 splitting certificate (`avatar=on` only).
    pub split: bool,
}

/// Search the whole task, map used clauses to premise items, then prepare and
/// search the kept task again. The adapter adds the premise line and checks the
/// combined certificate length before writing any output.
///
/// `deadline` is absolute and includes both preparations and both searches.
/// `discovery_deadline` can reserve time for replay but cannot extend that budget.
/// The first preparation may use wider producer limits; `prepare_kept` must use
/// the checked path's limits. A failed second pass never returns the first proof.
///
/// `proof_bytes` gives, from the premises, the bytes the certificate leaves for the replayed proof: its bound less
/// what precedes the proof. Every replay slice is capped at it, so a slice whose proof would not fit in the
/// certificate is refused like any oversize proof and the replay's schedule goes on. Discovery keeps its own cap: its
/// proof is never written, and a proof too large there predicts a replay too large to write.
#[allow(clippy::too_many_arguments)]
pub fn refute<I, E>(
    prepared: Prepared,
    options: &Options,
    discovery_deadline: Option<Instant>,
    deadline: Option<Instant>,
    memory_mib: Option<u64>,
    map_inputs: impl FnOnce(&Prepared, &[usize]) -> Result<Vec<I>, E>,
    prepare_kept: impl FnOnce(&[I]) -> Result<Prepared, E>,
    proof_bytes: impl FnOnce(&[I]) -> usize,
) -> Result<Candidate<I>, Error<E>> {
    let _cpu_scope = crate::portfolio::cpu_scope();
    let discovery_deadline = match (discovery_deadline, deadline) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (a, b) => a.or(b),
    };
    // Discovery that stops a replay reserve early keeps the pace of the whole deadline, so the reserve does not shorten its slices' time caps.
    let discovery_options = match (discovery_deadline, deadline) {
        (Some(discovery), Some(end)) => {
            options.with_pace_extra(end.saturating_duration_since(discovery))
        }
        _ => options.clone(),
    };
    let inputs = match refute_prepared_portfolio(
        &prepared,
        &discovery_options,
        discovery_deadline,
        memory_mib,
    ) {
        Refutation::Candidate { inputs, .. } | Refutation::SplitCandidate { inputs, .. } => inputs,
        outcome => return Err(Error::Discovery(outcome)),
    };
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return Err(Error::Discovery(Refutation::Stopped("time limit")));
    }
    let premises = map_inputs(&prepared, &inputs).map_err(Error::Mapping)?;
    // Release the whole task before allocating the smaller task.
    drop(prepared);
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return Err(Error::Replay(Refutation::Stopped("time limit")));
    }
    let kept = prepare_kept(&premises).map_err(Error::Preparation)?;
    let proof_bytes = proof_bytes(&premises);
    // The replay searches a task known to have a refutation from these premises; the limited resource strategy
    // would only risk refusing a clause it needs, so the replay runs without it.
    let replay_options = if options.uses_lrs() {
        options.without_lrs()
    } else {
        options.clone()
    }
    .with_certificate_bytes(proof_bytes);
    let (text, split) =
        match refute_prepared_portfolio(&kept, &replay_options, deadline, memory_mib) {
            Refutation::Candidate { text, .. } => (text, false),
            Refutation::SplitCandidate { text, .. } => (text, true),
            outcome => return Err(Error::Replay(outcome)),
        };
    if deadline.is_some_and(|end| Instant::now() >= end) {
        return Err(Error::Replay(Refutation::Stopped("time limit")));
    }
    Ok(Candidate {
        premises,
        text,
        split,
    })
}
