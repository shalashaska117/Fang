// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
#![forbid(unsafe_code)]
//! `fang-epr-producer`: the command line in `fang_epr_producer::cli`, on the process's own streams.

fn main() -> std::process::ExitCode {
    fang_models::cli_io::process_main(fang_epr_producer::cli::run)
}
