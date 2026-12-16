// Copyright (c) 2026 Pietro Pellegrino. BSD 3-Clause license.
//! The installed producers' command lines as functions of their arguments and streams (`fang_models::cli_io::Io`),
//! so that the binaries and the launcher's single-process `--casc` run the same code.

use fang_models::cli_io::Io;

pub mod bundle;
pub mod signed_named;
pub mod single_named;

/// `fang-v3-cited-bundle-final`, installed as the signed producer: the cited command line under the final limits
/// record.
pub fn cited_bundle_final(arguments: Vec<String>, io: &mut Io) -> u8 {
    let started = std::time::Instant::now();
    let limits = crate::final_limits::replay_limits();
    let config = crate::cited_cli::ReplayConfig {
        discovery_limits: limits.clone(),
        replay_limits: limits,
        discovery_naming_threshold: crate::final_limits::NAMING_THRESHOLD,
        certificate_bytes: crate::final_limits::CERTIFICATE_BYTES,
    };
    crate::cited_cli::run_with_limits(arguments, started, &config, io)
}
