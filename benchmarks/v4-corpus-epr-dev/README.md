# EPR development set

Use this sample to tune grounding and SAT search. It shares no family with the [strategy corpora](../v4-corpus/README.md). See [development results](../../docs/RESULTS.md) for the separate 0.1.0 comparison.

## Selection

The source is TPTP v9.3.1 (`TPTP-v9.3.1.tgz`, SHA-256 `8e9462d9443a2250000224cf4f7002a64ea02cbe07fa5cdcdecfd0fe8cd81f03`), extracted unchanged. A problem is a candidate when the `SPC` field of its header starts with `CNF_` or `FOF_` and has an `EPR` component; 1,099 of the 26,990 problems qualify.

Every family listed in `benchmarks/v4-corpus/train.tsv`, `validation.tsv`, `heldout.tsv` and `excluded-families.txt` is excluded. A family is the first six characters of the filename, such as `SYN231`, as in the V4 corpus. That leaves 814 candidates (644 CNF, 170 FOF), listed with their SPC in `candidates.tsv`, SHA-256 `2daf27cc3f15133056763994f3c0e3695ad7ba4a3ef96cd0c8777ec7d8cc27ca`.

The 200 problems of `dev.tsv` (SHA-256 `d024e9a1f1ba7603ac72c4913dd493a81dfc5a8370d0b3b6f29866163663a945`) are the first 200 positions of a Fisher-Yates shuffle of the candidate list in path order. The shuffle uses SplitMix64 seeded with the first eight bytes of the SHA-256 of the seed text `fang-v4-epr-dev-20261119-v1`, with rejection sampling for each index. Problems are drawn individually, so a family can occur more than once: the set has 155 CNF and 45 FOF problems from 181 families.

## Checking the lists

The original sampling tool was local. The [candidate list](candidates.tsv) and [selected problems](dev.tsv) are included. From this directory, run `sha256sum candidates.tsv dev.tsv` and compare the results with the hashes above.
