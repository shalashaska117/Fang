# Design and verification

Fang separates the Rust search from the decision to accept an answer. In the default mode, the compiled Lean checker receives a candidate and the captured input. It parses the input independently. A mistake in a search heuristic can waste time or lose a proof. A candidate still has to pass the checker.

## From files to a result

1. The launcher captures the input and included files in a private run directory. The route depends on roles, annotations, includes and distinct objects.
2. On the signed route, the checked goal listing identifies the selected conjectures. Each task contains the premises and one negated conjecture. When there are no selected conjectures, the task is the input itself.
3. Rust prepares the search problem. It normalizes formulas, removes binders, Skolemizes and clausifies. Naming bounds some intermediate expansions. The launcher can first try grounding and SAT, then choose a portfolio by problem class and worker count.
4. A refutation certificate records the inference steps needed for replay. A cited certificate identifies the original premises used. A split certificate also records component definitions and dependencies. A model or completion certificate supplies a proposed interpretation or rewrite system.
5. The corresponding Lean checker reconstructs the task from the captured bytes and checks the certificate. No partial collection of proofs gives `Theorem`. A single accepted countermodel can disprove a selected goal.
6. If requested, a compiled Lean exporter can render a checked refutation or finite interpretation. The launcher checks the output framing and delivers the status and any complete documents.

The [code map](../CODEMAP.md) links to the entry points. [Capabilities](CAPABILITIES.md) explains when each route applies.

## What acceptance establishes

The input semantics is classical first-order logic with equality over a nonempty domain. The Lean proofs connect the checker definitions to those semantics, including name tables, statement selection and the preprocessing steps used by the route.

| Status in compiled mode | Claim |
| --- | --- |
| `Unsatisfiable` | There is no model of the selected inputs. |
| `Theorem` | There is at least one selected conjecture and the premises entail each selected conjecture. |
| `Satisfiable` | A model satisfies the selected input. |
| `CounterSatisfiable` | A model satisfies the premises and falsifies a selected conjecture. |

Finite models give tables for the symbols. The infinite-model route interprets symbols over the natural numbers. Unit-equation completion uses normal forms under a checked rewrite system. Model search can fail to find an interpretation even when one exists.

Parts of the checker use Lean definitions extracted from Rust with Charon and Aeneas. The proofs concern the Lean definitions that the checker runs. They do not require a separate claim that extraction preserved the Rust implementation. The build audits the listed declarations and allows only `propext`, `Classical.choice` and `Quot.sound`.

The export proofs concern Fang's own Lean renderers. A refutation traces original statements through preprocessing and inference to the empty clause. A finite-model document describes the accepted interpretation. A checked status does not entail that the document fits the remaining budget.

## Trust assumptions

The encoded grammar and semantics must match the intended problem. The user relies on Lean's foundations and kernel, accurate input capture, an authentic installation, the operating system and hardware. Compiled checking and rendering also rely on the Lean compiler and runtime. The [installation checks](USAGE.md#installation-checks) compare files with the local installation record. Anyone who can replace both binaries and their pins can change what runs.

Kernel mode checks a theorem for the specific input and certificate within its supported fragment. Unchecked mode bypasses Lean entirely, including the goal listing. Neither mode falls back to another checking mode.

The proofs do not establish completeness, fairness, performance or memory safety of the search. Resource limits apply independently to the producer, checker and exporter. The distributed Rust runtime forbids unsafe code and uses local crates and the standard library.
