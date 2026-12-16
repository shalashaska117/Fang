// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
// Experimental final-record driver. The existing producer proof cap still applies.
//! `fang-v3-cited-bundle-final`: `fang_saturation::producers::cited_bundle_final` on the process's own streams.

fn main() -> std::process::ExitCode {
    fang_models::cli_io::process_main(fang_saturation::producers::cited_bundle_final)
}
