# Development results for 0.1.0

On 13 December 2026 the installed search and checkers in 0.1.0 ran on two development samples. The 100 hard problems came from cases an earlier Fang build missed and Vampire solved. The regression set contains 200 problems selected to catch losses. Both samples have been used during development. Neither estimates performance across TPTP.

| Sample | Fang mode | Answers | Lean checked | Complete documents | Vampire answers | Common answers | Fang seconds | Vampire seconds |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [Hard 100](../benchmarks/0.1.0/development.csv) | `--casc` | 35 | 0 | 0 | 99 | 35 | 236.835 | 48.455 |
| Hard 100 | Compiled | 34 | 34 | 33 | 99 | 34 | 315.386 | 45.330 |
| [Regression 200](../benchmarks/0.1.0/regression.csv) | `--casc` | 200 | 0 | 0 | 195 | 195 | 70.488 | 18.864 |
| Regression 200 | Compiled | 200 | 200 | 200 | 196 | 196 | 142.106 | 18.749 |

Seconds are summed over the problems both provers answered in that row. Each row has its own Vampire run. Totals use unrounded process-tree wall times. The CSV files round individual times to six decimal places.

On the hard sample Fang's unchecked search finished first on two shared answers, `BOO073-1` and `HWC002-1`. The unchecked saturation result on `SYO593-1` lacks a certificate. On `MSC013+1` Lean accepted a countermodel but the expanded table exceeded the export limit. `GEO308+1` exhausted the budget in both modes.

## Conditions and files

Each run allowed four cores, 60 seconds and 4,096 MiB per problem. Fang used `--search-workers 4 --search-cpu-ms 240000`. The checked run requested `--output tstp`. The unchecked run requested status only. Vampire 5.1.2 used four cores and TPTP proof output. Kernel replay and the [held-out sample](../benchmarks/v4-corpus/README.md) were outside this comparison.

Each CSV row retains the occurrence number and problem identifier. `casc` and `standard` are Fang's unchecked and compiled statuses. `checked` and `documented` refer to the compiled run. The two Vampire status columns identify the reference run paired with each Fang mode. A refusal contributes no solve or paired time.

The [training matrices](../benchmarks/v4-training/README.md), [schedule selection](../benchmarks/v4-schedule/README.md) and [earlier search profiles](V4-SEARCH-PROFILE.md) cover individual strategies and earlier builds. Their task counts cannot be added to these whole-problem results.
