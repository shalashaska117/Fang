# Fang 0.1.0

Fang is a first-order theorem prover for TPTP CNF and FOF problems with equality. Rust searches for a proof or a model. By default, a compiled Lean 4 checker reads the original problem and checks the result before Fang reports it.

For example, save these statements as `socrates.p` or use the [copy in the repository](examples/problems/socrates.p).

```tptp
fof(humans_are_mortal,axiom,! [X] : (human(X) => mortal(X))).
fof(socrates_is_human,axiom,human(socrates)).
fof(socrates_is_mortal,conjecture,mortal(socrates)).
```

Running `fang examples/problems/socrates.p` gives `% SZS status Theorem for socrates`. Add `--output tstp` to request the derivation. Remove the rule about mortality and Fang can exhibit a [countermodel](examples/problems/countermodel.p).

## Build and run

Use Linux or WSL with Rust 1.90.0 managed by rustup and Lean 4.35.0. Run these commands from the repository root on a Linux filesystem. Adjust `LEAN_ROOT` if you installed Lean outside elan. The fetch step needs network access.

```sh
export LEAN_ROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0"
cargo build --release --locked --offline -p fang-install -p fang-source-checks
target/release/fang-check-sources
target/release/fang-fetch-v8-backend --work .local/backend --lean-toolchain "$LEAN_ROOT"
target/release/fang-build-v8-local --out .local/fang --lean-toolchain "$LEAN_ROOT" \
  --packages .local/backend/project/.lake/packages --lean-work .local/lean-build
export PATH="$PWD/.local/fang/bin:$PATH"
fang --self-check
fang examples/problems/socrates.p --output tstp
fang examples/problems/countermodel.p --output tstp
```

Use the installed `.local/fang/bin/fang`. The root Cargo executable is an older CNF engine that only produces candidates.

## Choose a checking mode

| Command option | What a positive answer means |
| --- | --- |
| `--check compiled` (default) | A compiled Lean checker accepted a refutation, model or completion certificate. This trusts the Lean compiler and runtime. |
| `--check kernel` | Lean's kernel checked a proof for this input and certificate. Only a subset of refutations is supported. See [requirements](docs/USAGE.md#checking). |
| `--casc` or `--check none` | The Rust producer reported an unchecked answer. This mode skips Lean and cannot export TSTP. |

Search is bounded. `GaveUp` and `ResourceOut` leave the problem open. A checked status and a complete TSTP document are separate outcomes. Fang rejects typed and higher-order input and interpreted arithmetic.

## Documentation

- [Usage](docs/USAGE.md) covers installation, command options, exit codes and limits.
- [Examples](examples/problems/README.md) show all four positive statuses.
- [Capabilities](docs/CAPABILITIES.md) lists the supported input and search techniques.
- [Design and verification](docs/DESIGN.md) explains what Lean proves. The [code map](CODEMAP.md) links to the implementations.
- [Development results](docs/RESULTS.md) compare checked and unchecked runs on fixed samples.
- [Roadmap](docs/ROADMAP.md) and [open tasks](docs/todo.md) describe the work after 0.1.0.

## Attribution

Fang is inspired by [Vampire](https://github.com/vprover/vampire). It is an independent project and is not affiliated with or endorsed by the Vampire authors.

## License

Fang contributions use [BSD-3-Clause](LICENSE). See [LICENSES](LICENSES/) for third-party notices. Fang is built locally from source for local use. If you redistribute built binaries, you must meet the LGPL-3.0 terms of GMP, which is statically linked into the Lean executables, and keep the other notices in `LICENSES/`.
