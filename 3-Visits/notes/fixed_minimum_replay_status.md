# Fixed-minimum replay status at density at most one

**Snapshot: 2026-12-10, 03:42 UTC.** This is a status report for the search restricted to counterexamples with globally fewest tasks, not a decision for arbitrary instances with a specified minimum deadline.

The [finite search reduction](fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) bounds the task count and sorted deadlines. A root profile is specified by the task count, the minimum deadline and its multiplicity, and the next distinct deadline. A profile is closed only after its entire reduced region has been certified. Hitting a search limit or failing to find a calendar does not establish infeasibility.

| Minimum $a$ | Status in the globally fewest-task search |
| ---: | --- |
| 6–7 | Excluded by the [native checker and published branch counts](fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture). |
| 8 | Excluded by later exact certificate replays and independently reproduced by the [Pareto-cached native checker](fixed_minimum_decision.md#closing-the-minimum-eight-search-by-pareto-word-caching): all 600 pairs, 678,962 boxes. |
| 9–10 | Excluded by later exact certificate replays. |
| 11 | All 1,165 surviving root profiles certified. |
| 12 | All 1,540 surviving root profiles certified. |
| 13 | All 1,883 surviving root profiles certified. |
| 14 | 2,322 of 2,349 root profiles certified; 27 unresolved. |
| 15 | 2,123 of 2,970 root profiles certified; 847 unresolved. The 25- and 26-task bands are closed; 9 roots with 51 tasks remain open. |

For $a=14$, every unresolved profile has exactly one deadline equal to 14:

| Task count | Second deadlines | Profiles |
| ---: | --- | ---: |
| 39 | 21, 22, 23, 24 | 4 |
| 40 | 28 | 1 |
| 41 | 24, 25, 26, 27, 28, 29, 30 | 7 |
| 42 | 24, 25, 26, 27, 28, 29, 30, 31 | 8 |
| 43 | 25, 26, 27, 28, 29, 30, 31 | 7 |

For $a=9$ through $15$, this table reports coverage from later recursive replays; a standalone bundle for rerunning those searches is not included. For $a=8$, the native checker, [per-pair ledger](../data/least_minimum_eight.csv), and [replay audit](../scripts/audit_least_minimum_eight.py) now provide an independent reproducible finite verification. The construction verifiers for the later replays check the associated scheduling constructions, not their coverage ledger.

Thus **if a density-at-most-one counterexample exists, any one with globally fewest tasks has minimum deadline at least 14**. This does not rule out counterexamples with more tasks and a smaller minimum. The [global cutoff](computable_large_minimum.md) is computable but its numerical value has not been evaluated, and the conjecture remains open.
