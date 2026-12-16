# Capabilities in Fang 0.1.0

Fang searches classical first-order logic over one nonempty domain. Functions and predicates are uninterpreted. Equality means identity. A predicate named `eq` has no special meaning.

## Input

| Input | Support |
| --- | --- |
| TPTP CNF and FOF | Clauses and quantified formulas with or without equality, all eight FOF connectives, `$true` and `$false`. |
| Files | Includes with optional name selections, annotations, quoted and integer statement names, UTF-8 comments and pairwise distinct double-quoted objects. Syntax outside comments is ASCII. |
| Conjectures | Each selected conjecture gives a separate task. All must pass to report `Theorem`. A countermodel to one suffices for `CounterSatisfiable`. |
| Assumptions | Selected assumptions are premises for status-only refutation search. No TSTP, EPR or model route on files containing this role. |
| Unsupported | TFF, THF, interpreted arithmetic, numeric terms and built-in theories such as arrays and datatypes. There is no SMT-LIB parser. |

See [input rules](USAGE.md#accepted-input) for roles, include resolution and refusals. The kernel accepts a smaller fragment.

## Search and certificates

| Route | What the producer does | What compiled Lean checks |
| --- | --- | --- |
| Saturation | Selects clauses by age and weight, simplifies by subsumption and demodulation, then applies resolution, factoring, paramodulation, equality resolution and equality factoring. | Reconstructs preprocessing and the derivation of the empty clause. |
| AVATAR splitting | Splits clauses into components and uses propositional search to guide first-order reasoning. | Checks component definitions, dependencies and inference steps in split certificates. |
| Effectively propositional problems (EPR) | Grounds clauses, solves a SAT problem and adds instances or congruence lemmas as needed. | Checks the refutation or evaluates the finite interpretation on the input. |
| Finite models | Tries finite domains and encodes the function and predicate tables as SAT constraints. | Evaluates the input under the proposed interpretation. A compact certificate can expand into a much larger document. |
| Infinite models | Tries interpretations over the natural numbers. Functions are constants or argument projections plus offsets. Predicates are constant. | Checks the interpretation against the input. Status only. |
| Unit equality (UEQ) | Uses Knuth-Bendix completion to find rewrite rules whose normal forms give a model. | Checks orientation, critical pairs and the input constraints. Status only. |

The EPR step runs after preprocessing when all tasks qualify. A function-free task can have at most 64 constants. A task with positive-arity functions must be ground. Large function-free tasks can use model-guided instantiation. Ground tasks with functions use a lazy Ackermann reduction. If the producer declines or its time runs out, the launcher can continue with saturation.

## Choosing a strategy

The launcher classifies the captured files and chooses a portfolio for the worker count. A short initial search and a longer pass can use different strategies. With four workers, eligible problems with at least 32 formulas get a premise-ranking slice in the longer pass. Model search can share the time with refutation search. See [parallel options](USAGE.md#run) and [schedule selection](../crates/fang-launcher/src/v8/classify.rs).

The saturation engine has KBO and LPO term orderings, term and literal indexes, SInE premise selection, passive-clause pruning and limited resource strategies. Low-level [producer options](../crates/fang-saturation/src/options.rs) include learned clause scoring and unit-equation heuristics. The public launcher chooses its own options. An option in the engine need not appear in the selected schedule.

## Result boundaries

- In compiled mode, the checker accepts the certificate on the captured input before a positive status. Search and preprocessing have [resource limits](USAGE.md#limits).
- Kernel replay supports selected refutations. It does not check model answers or print TSTP.
- Unchecked mode can also claim satisfiability after saturation without a model certificate. Such an answer may have no checked counterpart.
- [TSTP output](USAGE.md#tstp-output) covers supported refutations and finite models. Export can fail after acceptance. Fang does not check arbitrary external TSTP proofs.

See [development results](RESULTS.md) for measured coverage and [open tasks](todo.md) for known gaps.
