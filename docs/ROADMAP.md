# Roadmap after 0.1.0

Fang 0.1.0 is the first release without an alpha suffix. The older `v0.1.0-alpha.1`, `v0.2.0-alpha.1` and `v0.3.0-alpha.1` tags remain available. Historical directories labelled `v4` refer to the development cycle that produced 0.1.0. The `v8` CLI profile and certificate versions have their own numbering.

## First-order reasoning

The next target is to solve more untyped CNF and FOF problems within the same resource limits as Vampire, including unit equality and effectively propositional problems. Compare elapsed time on common solves. Track checked results and complete documents separately so that faster unchecked search does not hide a regression in checking or export.

The [development samples](RESULTS.md) identify current gaps. Keep the held-out corpus separate until the schedule and comparison settings are frozen. Improve kernel coverage independently of competition timings.

## Later language support

The planned order is typed first-order problems without arithmetic, higher-order problems, then typed arithmetic. Untyped non-theorems already use the first-order model routes. SMT-LIB, arrays, datatypes and induction remain longer-term proposals. There are no release dates for these extensions. Checking arbitrary third-party proofs is outside the current plan.

See [open tasks](todo.md) for the individual changes and [capabilities](CAPABILITIES.md) for what works today.
