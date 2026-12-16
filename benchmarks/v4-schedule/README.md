# Schedule selection experiments

These are historical trials. Fang 0.1.0 selects schedules by [input class, worker count and search pass](../../crates/fang-launcher/src/v8/classify.rs). For whole problems see [development results](../../docs/RESULTS.md).

This directory holds the data and tools used to choose the V4 refutation schedule. Every count here is a task outcome (one goal, or an inputs refutation, per input), not a whole-problem result, and every timing was taken on a shared development machine. None of it is a benchmark against another prover.

## Contents

- `harness/`: safe Rust tool. `self-test` checks every strategy on the four producer routes and refuses corrupted certificates; `split-self-test` checks a version-9 certificate with splitting and equality factoring on all four routes; `matrix` runs each strategy alone on the frozen training list in parallel shard processes and can resume; `select` builds a schedule greedily from recorded proof times; `simulate` replays schedules on a matrix; `evaluate` runs whole schedules on the frozen validation list; `compare` sums paired times; `corrupt` rechecks the accepted certificates of a finished run and refuses deliberately corrupted copies of each. Every positive result goes to the compiled checker of its certificate version. The held-out list is refused by every mode.
- `strategies-v1.tsv`: 22 option sets. They are the five of the V3 schedule, three V3 options that gained problems (goal constants, lightest-negative selection, invfreq precedence) and the V4 options (KBO weights, LPO, selection policies, UEQ options, connectedness, goal transformation, orphan deletion).
- `matrix-v1/`: the training matrix (256 inputs, 22 strategies, 20 producer seconds, 1,792 MiB, every positive result accepted by the installed compiled checker).
- `selection-v1-margin-1.5/`, `selection-v1-margin-2.0/`: greedy selections for a 38-second refutation pass, the producer time the test installation gave pass 2 at the 60-second default.
- `schedules-v1.tsv`: the shipped V3 schedule (gate v6) and the two candidates.
- `eval-v1/`: the three schedules run on the 64 validation inputs at 38 producer seconds.
- `schedule-v4-frozen.txt`: the chosen schedule, SHA-256 `c056a849c87480ca50296e2d44e911059bea42eee1b3d75fb19a13e3090f3c6d`. Input with assumption roles, kernel replay and installations without the split checkers still use it, because they can check only version-8 certificates.
- `strategies-v2.tsv`, `matrix-v2/`, `pool-v2-*.tsv`, `selection-v2-*/`, `schedules-v2.tsv`, `eval-v2/`, `corruption-v2/`: the second selection, which adds AVATAR, equality factoring, unit-equality and learned-selection variants (see below).
- `schedule-v4-candidate.txt`: the candidate chosen in the second selection, SHA-256 `6bb1ea0259a3cca5b5c110ec2d00b9758511476f37fe286295ff268cc29f2974`.

## Results

Training matrix: single strategies check 55 to 87 tasks; the base set with the Horn layer checks the most; the union of all 22 checks 103.

Replay on the training matrix (in-sample, margin 1.0): gate v6 proves 94 tasks in 209.7 s; the margin-1.5 candidate proves 101, and the margin-2.0 candidate 99. On the tasks each shares with gate v6 they take 117.9 s and 114.9 s against 209.7 s and 198.8 s.

Validation run (out of sample): all three schedules check 24 of 64 tasks.

| Schedule | Checked | Paired with gate v6 | Search seconds | Gate v6 search seconds |
| --- | ---: | ---: | ---: | ---: |
| gate v6 | 24 | 24 | 45.16 | 45.16 |
| margin 1.5 | 24 | 23 | 25.73 | 34.44 |
| margin 2.0 | 24 | 24 | 35.67 | 45.16 |

The margin-1.5 schedule loses one task gate v6 checks and gains another. The margin-2.0 schedule checks the same 24 tasks and needs 21% less search time on them. It is the chosen schedule. The training gain in task count did not repeat on the 64 validation inputs.

The `plan.json` copies here replace the machine-specific installation and library paths with `INSTALL` and `TPTP-v9.3.1`; the binary hashes they record identify the installation. Both runs used the installation built from commit `a3cdb5f`.

## Second selection: AVATAR, equality factoring, unit equality and learned selection

The producers were built from commit `adb6242`; the checkers are the qualified version-8 and version-9 Lean executables of combined build v3. The plans record every binary hash.

Training matrix v2 (`matrix-v2/`, 256 inputs, 20 producer seconds, 1,792 MiB) has 24 strategies: the ten of the frozen schedule and the base strategy L, rerun on the new producers, and thirteen variants. These are AVATAR splitting on six bases, equality factoring on two, two unit-equality combinations on the base set (ground joinability alone, and with connectedness, goal transformation and max-side critical-pair scores), and the learned selector `learned:-1:-1:0:1:1:0:9:6` on three bases. It ran in two phases with the same binaries: phase 1 the first 16 rows of `strategies-v2.tsv` (`plan-phase1.json`), phase 2 the last 8 (`plan-phase2.json`). `results.json` holds the phase-1 rows followed by the phase-2 rows. These eleven check the same tasks as in matrix-v1, except that B-horn, B-lightneg and N each lose one task that took them more than 13 seconds there.

Phase 1 ran under more machine load than phase 2. On the tasks both matrices check, the frozen strategies of phase 1 take longer than in matrix-v1 (L 1.14 times, B-horn 1.29, N-der 1.09), while those of phase 2 take about as long (0.97 to 1.04, except B-lightneg at 1.14). Interleaved runs of the matrix-v1 and matrix-v2 producers on the same tasks show no producer slowdown. All thirteen variants ran in phase 1, so their times carry the same inflation, and the selection gives their slices more time than they need. A later matrix should run every strategy in one phase.

AVATAR adds 2 to 5 checked tasks on every base: B 83 to 87, B-horn 86 to 88, N-der 77 to 82. Equality factoring adds one task on N-der, which AVATAR also checks, and loses three tasks near the time limit on B-horn; four of its certificates use the rule. The unit-equality combinations check 82 and 78 tasks, against 83 for the base set. The learned selector checks fewer tasks than each of its bases (B 76, L 70, N-der 30), although it alone checks GRP426-1. The union of all 24 is 111 tasks, against 103 for the ten frozen strategies.

Four greedy selections use the parameters of the first (38 s, margin 2.0, minimum slice 0.2 s, 200 shares) on different pools: the frozen strategies and L (`pool-v2-base.tsv`, `selection-v2-base`), with the AVATAR variants (`pool-v2-avatar.tsv`, `selection-v2-avatar`), with every variant except the learned ones (`pool-v2-nolearned.tsv`, `selection-v2-nolearned`), and with all of them (`pool-v2-all.tsv`, `selection-v2-all`). None chooses equality factoring. Replayed on matrix v2 at margin 2.0, the frozen schedule proves 96 tasks and the four selections 99, 107, 107 and 110; the AVATAR selection proves all 96 of the frozen schedule's tasks.

Validation run (`eval-v2/`, 64 inputs, 38 producer seconds):

| Schedule | Checked | Gained | Lost | Search seconds on the 24 frozen tasks |
| --- | ---: | ---: | ---: | ---: |
| frozen | 24 | | | 37.24 |
| sel-base | 23 | 0 | 1 | |
| sel-avatar | 26 | 2 | 0 | 28.68 |
| sel-nolearned | 26 | 2 | 0 | 28.82 |
| sel-all | 25 | 2 | 1 | |

The AVATAR selection is the candidate (`schedule-v4-candidate.txt`). It gains GRP245-1 and SYN469-1 and loses no task. Its lower search time on the 24 shared tasks comes from one task, GEO187+1 (11.80 s with the frozen schedule, 0.03 s with the candidate); on the other 23 the candidate takes 28.66 s against 25.45 s, 13% more. In the training replay it takes 213.1 s against 191.1 s on the 96 tasks both prove. The unit-equality slice of sel-nolearned gains nothing over it on either list. The learned slices take 56 of the 200 shares, and sel-all loses GRP429-1. sel-all also ends seven runs as unknown before their time limit, against one for the frozen schedule and two for the candidate.

`corruption-v2/` rechecks the accepted certificates of the candidate's four AVATAR strategies and of the two equality-factoring strategies on the training list, and of the candidate and the frozen schedule on the validation list: 542 certificates, 169 of them version 9, from the single-file, named single-file and cited routes. All 542 are accepted again. Each certificate also gets deliberately corrupted copies: unrelated text, the certificate without its final line, a changed final step, a changed parent of the final step and, where that parent has a claimed clause, a flipped literal in it. Version-9 certificates also get a changed split definition, a component with another definition, a split part with another definition and a dropped dependency literal; the four certificates with equality factoring also get a flipped literal in that step's claim. The checkers refuse all 3,358 copies, and the version-8 checkers refuse all 169 version-9 certificates. These strategies produced no certificate on the plain bundle route; the split self-test covers it.

These are development measurements on a shared machine, not a benchmark.

## Reproduction

Build with the project's pinned toolchain (`cargo build --locked --release --manifest-path benchmarks/v4-schedule/harness/Cargo.toml`), then run the modes listed by the binary without arguments. Output directories must not exist, except when resuming a matrix or evaluation with the identical plan.

The second selection ran these commands, with `H` the harness, `I` the installation, `T` the TPTP-v9.3.1 directory, `C` `benchmarks/v4-corpus` and `S` this directory. `phase1.tsv` and `phase2.tsv` are the header of `strategies-v2.tsv` with its first 16 and its last 8 rows.

```
H matrix I T C/train.tsv phase1.tsv 20 6 OUT/matrix-v2-phase1
H matrix I T C/train.tsv phase2.tsv 20 6 OUT/matrix-v2-phase2
H select S/matrix-v2/results.json S/pool-v2-NAME.tsv 38 2.0 0.2 200 OUT/selection-NAME
H simulate S/matrix-v2/results.json S/pool-v2-all.tsv S/schedules-v2.tsv 38 2.0
H evaluate I T C/validation.tsv S/schedules-v2.tsv 38 6 OUT/eval-v2
H corrupt I T C/train.tsv OUT/matrix-v2-phase1 B-horn-avatar 1000 OUT/corrupt-v2/bhornav
H corrupt I T C/train.tsv OUT/matrix-v2-phase1 B-avatar 1000 OUT/corrupt-v2/bav
H corrupt I T C/train.tsv OUT/matrix-v2-phase1 L-sine-avatar 1000 OUT/corrupt-v2/lsineav
H corrupt I T C/train.tsv OUT/matrix-v2-phase1 N-der-avatar 1000 OUT/corrupt-v2/nderav
H corrupt I T C/train.tsv OUT/matrix-v2-phase1 N-der-ef,B-horn-ef 1000 OUT/corrupt-v2/ef
H corrupt I T C/validation.tsv OUT/eval-v2 sel-avatar,frozen 1000 OUT/corrupt-v2/eval
```

`corruption-v2/results.json` concatenates the six `results.json` files in that order.
