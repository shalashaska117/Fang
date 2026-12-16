// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
#![forbid(unsafe_code)]

//! The third version's saturation search. It reads the prepared numeric
//! clauses the reviewed producers build and writes version-8 candidate certificates made of the steps the
//! checker accepts. Every result stays a candidate until the independent checker accepts it.

// The command-line modules below name this crate as `fang_saturation`, as the binaries do.
extern crate self as fang_saturation;

mod avatar;
mod avatar_sat;
pub mod cited;
#[path = "experimental/cited_bundle_cli.rs"]
pub mod cited_cli;
pub mod clause;
pub mod critical_score;
#[path = "experimental/final_limits.rs"]
pub mod final_limits;
pub mod first_call;
mod goal_transform;
mod ground_join;
mod guidance;
pub mod index;
pub mod kbo;
pub mod learned;
mod lpo;
mod match_set;
pub mod options;
pub mod portfolio;
pub mod producer;
pub mod producers;
pub mod proof;
pub mod search;
pub mod sine;
pub mod stats;
pub mod subst;
pub mod term;
pub mod term_index;
mod unit_join;
mod variable_balance;
pub mod weights;
pub mod work;

#[cfg(test)]
mod record_tests;
#[cfg(test)]
mod sine_tests;
#[cfg(test)]
mod tests;
