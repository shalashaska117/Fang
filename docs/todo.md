# Open work after Fang 0.1.0

Start with the [measured gaps](RESULTS.md) and [current limits](USAGE.md#limits). The experiments below need tests on a complete installation before they can enter a release.

## Search and memory

- [ ] Reproduce the resource stop on `GEO308+1`. Separate memory pressure, timeouts, exhausted schedules and frontend refusals in the remaining hard cases.
- [ ] Compare the equality graph and its memory cap with the current indexes on equal work budgets. Check clause reconstruction and every recovered proof.
- [ ] Reuse proofs after matching cited premises to the original clauses. Reject mismatched or ambiguous mappings.
- [ ] Start the last worker in the second checked pass when the model worker finishes early. Check the CPU and memory accounting on both process and thread paths.
- [ ] Test AVATAR's early rejection of heavy clauses before instantiation across the whole portfolio. Measure missed proofs and peak memory.
- [ ] Profile substitution lookup, repeated simplification and term storage. Compare clause selection and passive pruning by problem class.
- [ ] Compare the four-worker schedule with sequential search under equal budgets. Evaluate learned selection, premise ranking and limited resource strategies on unseen inputs.
- [ ] Reduce EPR setup time on easy inputs. Preserve function-free structure through Skolemization where possible and measure cases that still hit grounding bounds.
- [ ] Profile clausification and premise selection on large theories. Count failures by input bytes, formula height, term depth, clause width and signed-goal memory. Test each changed limit on both sides of the boundary.

## Models and checked answers

- [ ] Close the gap between unchecked and compiled answers. Start with `SYO593-1` and the saturation claims on `SWV496-1.050` and `SWV484+1`. Require a checkable witness before reporting a checked answer.
- [ ] Compare named model terms, dependency-aware interpretations and affine functions against the installed finite and infinite model routes.
- [ ] Investigate congruence reasoning and finite-domain exhaustion certificates on new validation cases before adding either route.
- [ ] Measure models that exceed the checker step or table bounds. Keep evaluation and fallback within one budget.
- [ ] Track losses caused by the checker's reserved time separately from failures of search or replay.

## Certificates, export and kernel

- [ ] Try compact certificates, parent indexes for export and encodings of repeated rewrite chains. Rebuild the Lean checkers, audit every changed endpoint and reject corrupt references.
- [ ] Export large folded models such as `MSC013+1` and `SYN827-1` within explicit limits. Recheck that the document describes the accepted interpretation.
- [ ] Define output for infinite interpretations and unit-equation completion. Add tests for complete documents and for refusals.
- [ ] Support assumption discharge before enabling TSTP on assumptions. Keep original citations unambiguous across files.
- [ ] Inventory kernel refusals by input, depth, time and memory. Extend replay to more bundles, signed tasks, UTF-8 comments and split proofs.
- [ ] Evaluate replay from Lean values and the preprocessing proofs each new route needs. Recheck the certificate cap with installed measurements.
- [ ] Document a reproducible installation for the optional EPR kernel runtime. Include independent review records suitable for redistribution and test refusal on an invalid installation.

## Validation and release engineering

- [ ] Make timing-sensitive launcher tests reliable on busy hosts. Preserve the checks for model retries and CPU allocation.
- [ ] Recover partial diagnostic statistics on `PRO013+1` and handle truncated logs without losing later rows.
- [ ] Rerun the nested 10, 40 and 100 hard cases plus the fixed 200 regressions in both modes. Keep tuning data separate from validation and held-out inputs.
- [ ] Freeze sources, dependencies, binaries, corpus hashes and budgets. Compare unchecked, compiled and kernel runs with a pinned Vampire baseline. Keep kernel coverage separate from competition speed.
- [ ] Publish per-occurrence problem lists and timings in text and CSV, including repeated problems. Add a searchable report with paired times, exclusions, refusal causes, checker outcomes and document counts.
- [ ] Add end-to-end examples for includes, multiple conjectures, equality completion and infinite models. Keep CLI defaults and examples under test.
- [ ] Repeat independent review when a checker accepts a new certificate form. Check the source archive, installation and negative controls for each release.

## Later language support

- [ ] Add typed first-order input without arithmetic and typed finite models (TFN).
- [ ] Add higher-order input and the THF, SLH and THN problem families.
- [ ] Add typed arithmetic (TFA).
- [ ] Evaluate SMT-LIB, arrays, datatypes and induction after the first-order work.

See the [roadmap](ROADMAP.md) for priorities. No release date is assigned to these tasks.
