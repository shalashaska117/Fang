// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! `fang-epr-kernel-helpers`: the EPR kernel route's helper build at provisioning, under the
//! supervisor guard; see `fang_install::epr_helpers`.
#![forbid(unsafe_code)]

fn main() {
    let worker = fang_install::guarded();
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(fang_install::epr_helpers::main(&arguments, &worker))
}
