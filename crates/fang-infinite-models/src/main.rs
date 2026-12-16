// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
#![forbid(unsafe_code)]
//! `fang-infinite-models`: the command line in `fang_infinite_models::cli`, on the process's own streams.

fn main() -> std::process::ExitCode {
    fang_models::cli_io::process_main(fang_infinite_models::cli::run)
}
