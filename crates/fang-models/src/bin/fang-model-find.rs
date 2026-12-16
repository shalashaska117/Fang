// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
#![forbid(unsafe_code)]
//! `fang-model-find`: the command line in `fang_models::find_cli`, on the process's own streams.

fn main() -> std::process::ExitCode {
    fang_models::cli_io::process_main(fang_models::find_cli::run)
}
