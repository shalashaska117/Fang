# Small example problems

Run these from the repository root after [installing Fang](../../docs/USAGE.md#build). The default mode checks the answer with compiled Lean.

```sh
fang examples/problems/socrates.p --output tstp
fang examples/problems/countermodel.p --output tstp
fang examples/problems/equality.p --output tstp
fang examples/problems/mortality.p --output tstp
fang examples/problems/open-world.p --output tstp
```

| Problem | Expected status | Document | Why |
| --- | --- | --- | --- |
| [socrates.p](socrates.p) | Theorem | CNFRefutation | The rule applies to Socrates because he is human. |
| [countermodel.p](countermodel.p) | CounterSatisfiable | FiniteModel | Without the rule, Socrates can be human and fail to be mortal. |
| [equality.p](equality.p) | Theorem | CNFRefutation | The morning star and the evening star name the same object. |
| [mortality.p](mortality.p) | Unsatisfiable | CNFRefutation | The clauses include both the rule and a denial of its conclusion for Socrates. |
| [open-world.p](open-world.p) | Satisfiable | FiniteModel | Removing the denial leaves two consistent clauses. |

Look for both `% SZS output start` and `% SZS output end`. The [output rules](../../docs/USAGE.md#tstp-output) explain when Fang can return a checked status without a document.

Copyright (c) 2026 Pietro Pellegrino. These examples use the project's BSD 3-Clause license.
