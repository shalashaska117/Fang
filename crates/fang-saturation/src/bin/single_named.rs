// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
// Diagnostic candidate transport. Exit 0 never means an independently checked result.
#![forbid(unsafe_code)]
//! `fang-v3-single-named`: `fang_saturation::producers::single_named` on the process's own streams.

fn main() -> std::process::ExitCode {
    fang_models::cli_io::process_main(fang_saturation::producers::single_named::run)
}
