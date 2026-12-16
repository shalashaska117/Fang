# Using Fang

Fang 0.1.0 reads TPTP CNF and FOF. See [Capabilities](CAPABILITIES.md) for the supported fragment and [Design](DESIGN.md) for what the checkers prove.

## Build

Use Linux or WSL with rustup-managed Rust 1.90.0 and Lean 4.35.0. Run the following in a fresh checkout on a Linux filesystem. The example uses elan's toolchain path.

```sh
export LEAN_ROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
cargo build --release --locked --offline -p fang-install -p fang-source-checks
target/release/fang-check-sources
target/release/fang-fetch-v8-backend --work .local/backend --lean-toolchain "$LEAN_ROOT"
target/release/fang-build-v8-local --out .local/fang --lean-toolchain "$LEAN_ROOT" \
  --packages .local/backend/project/.lake/packages --lean-work .local/lean-build
export PATH="$PWD/.local/fang/bin:$PATH"
fang --self-check
```

`fang-fetch-v8-backend` needs network access. It clones Aeneas and its Lake packages at the revisions in `lean-v8/lake-manifest.json`, downloads the prebuilt mathlib cache and checks every package against `tools/v8_szs/backend-pins.json`. A missing or different cache stops it; mathlib is never built from source.

`fang-build-v8-local` builds the Rust search engine and producers from `crates/` and the Lean checkers and TSTP exporters from `lean-v8/`. It first checks every source against the pinned lists in `tools/v8_szs/`. The Lean build checks the backend packages before and after building, requires the exact import closure of each executable and reruns the axiom audits of the proof gates, which allow only `propext`, `Classical.choice` and `Quot.sound`. The `--out`, `--work` and `--lean-work` directories must be new. The installation carries `LICENSE` and `LICENSES/`.

To reuse a completed Lean build of the exact same sources, replace `--packages ... --lean-work ...` with `--lean-build /path/to/lean-build`. The installer still runs the Rust checks. For a failed stage, inspect `setup-failure.json` and `stages/` inside the output directory. Retry with a fresh output directory. If a timed launcher test fails on a busy machine, rerun with less contention.

The restricted CNF and ground-FOF commands of the first release stay available as profiles. Build them with `target/release/fang-build-local --fof --out .local/fang-v1 --lean-tools "$LEAN_ROOT/bin"` and pass `--older .local/fang-v1` to `fang-build-v8-local`. `fang --profile cnf` and `fang --profile ground-fof` then run those commands with their own options and defaults (`fang --profile cnf --help`). Without `--older` the two profiles are not available.

## Run

```sh
fang examples/problems/socrates.p
fang examples/problems/mortality.p --output tstp
fang problem.p --tptp-root "$TPTP"
fang problem.p --wall-seconds 300 --memory-mib 8192
fang help
```

For a checked proof of `socrates.p`, the status line is

```text
% SZS status Theorem for socrates
```

Read the preceding comments for the input route and trust assumptions. The problem name is the filename without a final `.p`. Fang writes the path to its run directory to standard error. Each run keeps the captured files, certificates, logs and manifest under `.local/runs/`. Use `--artifacts PATH` to choose a new directory. The manifest records the chosen search schedule.

The [examples](../examples/problems/README.md) include a countermodel and an inconsistent set of clauses. For a larger input you can run four workers with a shared CPU budget.

```sh
fang problem.p --search-workers 4 --search-cpu-ms 240000 --memory-mib 4096 --wall-seconds 60
```

The CPU budget applies per producer invocation. The wall deadline covers the entire command, including checking and output. A worker can stop early if it reaches a search limit.

## Accepted input

Fang reads TPTP `cnf` and `fof` statements with or without equality. It handles comments, quoted and integer names, all eight FOF connectives, `$true` and `$false`, `include` directives with or without a name selection, annotations, and distinct objects (`"double quoted"`), which are pairwise unequal. The roles `axiom`, `hypothesis`, `definition`, `lemma`, `theorem` and `corollary` are premises, `conjecture` is a goal and `negated_conjecture` is an already negated input.

Comments may contain UTF-8 text. Syntax outside comments remains ASCII. Malformed UTF-8 and NUL bytes are rejected. Kernel replay has separate input restrictions.

An include path is resolved against the including file's directory first and then against `--tptp-root`, which defaults to the `TPTP` environment variable. A missing or cyclic include is an input error.

A selection filters the entire expansion of the included file, including nested includes. If a selected name is missing or ambiguous, Fang reports `InputError`.

Selected `assumption` statements count as premises in status-only refutation search. An assumption anywhere in the captured files disables EPR and model search. Asking for TSTP on such input gives `Inappropriate` because the exporter cannot discharge assumptions.

Fang also reports `Inappropriate` for typed or higher-order input, subroles, the roles `plain`, `type`, `interpretation` and `logic`, a mix of conjectures and negated conjectures, numeric terms and interpreted symbols such as `$sum`, `$less` and `$distinct`. Integer statement names and numbers in annotations are allowed. A quoted name such as `'$less'` denotes an ordinary symbol.

## Checking

### Compiled Lean (default)

The launcher picks a single-file checker, a bundle checker for includes, annotations or distinct objects, or a signed checker for conjectures and other non-axiom roles. It runs Rust search against captured files and checks each candidate against those files. This mode trusts the Lean compiler and runtime.

The first applicable step can ground effectively propositional (EPR) tasks and try SAT. A short refutation search follows if needed. The remaining schedule can search for finite models, try an infinite interpretation or unit-equation completion, and resume refutation search. With parallel workers a model search can run alongside the second refutation pass. See [search and certificates](CAPABILITIES.md#search-and-certificates) for restrictions.

### Unchecked search

`--casc` and `--check none` are aliases. The producer can return a refutation, a model, a completion result or a satisfiability claim from saturation. No Lean checker runs. The mode line explicitly says so. Do not treat an unchecked answer as a proof. This mode refuses `--output tstp` and cannot be combined with a checked mode.

### Kernel replay

Use `--check kernel` for supported single-file axiom refutations. The following limits are the minimum accepted by the launcher.

```sh
fang examples/problems/mortality.p --check kernel \
  --wall-seconds 600 --memory-mib 4096 --max-artifact-bytes 1073741824
```

The kernel checks a theorem specific to the input and certificate. Replay has separate proof, syntax and resource limits. A problem that passes compiled checking can still exhaust them. Bundles, conjectures, model search, `--infinite-model-seconds` and TSTP output are unavailable. Fang never switches to compiled checking on failure.

The optional EPR kernel route requires a separately provisioned runtime. Its wrapper refuses processes with Linux capabilities, including inherited ones. The standard build above does not provision this runtime.

### Installation checks

`fang --self-check` rehashes pinned files. Ordinary runs may reuse a matching identity record. Checked modes limit reuse to 24 hours on ext4, XFS, Btrfs and tmpfs. The launcher checks file identities again before a positive status. Use `--capability PATH` only with a trusted installation description. It selects the executable paths and hashes.

## Statuses

| Status | Exit | Meaning |
| --- | --- | --- |
| `Theorem` | 0 | The input selects at least one conjecture and every selected conjecture has an accepted certificate. |
| `Unsatisfiable` | 0 | The input has no conjecture and its refutation was accepted. |
| `Satisfiable` | 0 | A checked model or unit-equation completion establishes satisfiability. |
| `CounterSatisfiable` | 0 | A checked countermodel satisfies the premises and falsifies a selected conjecture. |
| `GaveUp` | 2 | The search ended without a result. This says nothing about the problem. |
| `InputError` | 3 | The input is not valid TPTP, or an include is missing or cyclic. |
| `Inappropriate` | 4 | The input uses something Fang does not support. |
| `ResourceOut` | 5 | A search, checker or size limit was reached. With a conjecture, running out of time or memory is also reported this way. |
| `Error` | 6 | Something failed, including a checker rejecting a candidate. This is never a result. |
| `Timeout`, `MemoryOut` | 7, 8 | The command reached its deadline or its memory limit. |
| `Forced` | 9 or signal-dependent | The run was cancelled from outside. A shell normally reports 143 for SIGTERM or 130 for SIGINT when the outer process ends by that signal; the retained run manifest records `Forced`. |

The acceptance descriptions above apply to checked modes. With `--check none`, every status describes an unchecked producer result: `Theorem` and `Unsatisfiable` a refutation candidate, `Satisfiable` and `CounterSatisfiable` a candidate model, completion or saturation result. Fang never reports a partial set of proved conjectures. An unsuccessful model search proves nothing.

## TSTP output

With `--output tstp`, an accepted refutation can produce a `CNFRefutation` document. Its leaves name the original statements with `file(...)` sources, followed by preprocessing and inference steps down to `$false`. A checked finite model can produce a `FiniteModel` document. Each document is enclosed by matching `% SZS output start` and `% SZS output end` lines.

Refutation documents are supported for premise-only single files and bundles, and for supported single files with conjectures. The cited-certificate exporter also handles conjectures with includes and signed inputs with distinct objects, preserving the original file and statement identities. A refutation from the EPR step is printed by the EPR exporter, which checks the proof again from the original files; a statement name repeated across files gets a distinct document label and keeps its original citation. Fang prints one document per proved conjecture, in index order. Named, unnamed and cited exporters have different syntax and resource limits; acceptance by a checker does not guarantee that the corresponding exporter can print the result.

Infinite models and unit-equation completions give a status only. An exporter can also run out of time or space after the checker accepts a result. Fang normally keeps the status and prints a diagnostic. An integrity failure can yield `Error` and cancellation can yield `Forced`. Require a successful exit and matching start and end lines for every requested document.

Export shares the original deadline, with one second reserved for delivery.

## Limits

| Option | Default | Meaning |
| --- | --- | --- |
| `--wall-seconds N` | `60` | Deadline for the whole command, from `0.25` to `86400`. |
| `--memory-mib N` | `2048` | Sampled memory limit for the command and its processes, from `16` to `1048576`. Sampling can miss brief peaks. |
| `--search-workers N` | `1` | From 1 to 8. More than one worker requires `--search-cpu-ms`. |
| `--search-cpu-ms N` | unset | From 1 to 86,400,000 sampled CPU milliseconds across workers per producer invocation. Parallel search only. |
| `--infinite-model-seconds N` | wall time / 30 | Use a positive value. The default allows at least one second. The slice covers all goals and checking. |
| `--max-input-bytes N` | `1048576` | Bytes read from one input file; the checkers cap it at 1 MiB. |
| `--max-certificate-bytes N` | `5081233` | Bytes of one candidate certificate. The refutation cap is 5,081,233 bytes. Finite models allow 1 MiB and UEQ completions 4 MiB. |
| `--max-solution-bytes N` | `16777216` | Bytes of the TSTP document, at most 16 MiB. |
| `--max-log-bytes N` | `4194304` | Bytes kept from each child output stream. |
| `--max-artifact-bytes N` | `268435456` | Bytes kept in the run directory. |

The time and memory limits cover the whole command, every conjecture included. The checkers also cap each problem at 83,412 function and constant symbols, 74,338 predicate symbols and 30,675 Skolem symbols. These symbol limits also apply to bundles.

A bundle has no separate limit on the number of files. Its include depth is at most 16, with 1 MiB per file and 4 MiB in total. Fang follows at most 1,024 include directives, counting each repeated expansion. The selected formulas of any input may use at most 64 different distinct objects, since each pair adds a disequality clause. Input past one of these limits ends in `ResourceOut`.

The saturation search is limited by time and memory. There is no global 1,000-clause search cap. Preprocessing, checkers and exporters retain separate structural and operation limits. The named formula decoder is configured for height 4,096. The [native limits](../lean-v8/NativeLimits.lean) also bound declarations, term depth and clausification. Unnamed exporters and kernel replay have narrower scope. Resources can run out before a configured structural limit is reached.

`ResourceOut` and `GaveUp` say nothing about whether the problem is satisfiable. Compare performance only using results from the same installed build, input corpus and resource limits.

## Development

```sh
cargo test --workspace --locked --offline
cargo clippy --workspace --locked --offline --all-targets -- -D warnings
target/release/fang-check-sources
```

`cargo test` runs the Rust tests of the engine and producers. `fang-check-sources` compares the Rust and Lean sources with the pinned lists that the installer uses. The Rust producers on their own print unchecked candidates. Use `fang` for checked results.
