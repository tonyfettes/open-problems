# Fixed-minimum replay status at density at most one

**Snapshot: 2026-12-10, 17:35 UTC.** This is a status report for the search restricted to counterexamples with globally fewest tasks, not a decision for arbitrary instances with a specified minimum deadline.

The [finite search reduction](fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) bounds the task count and sorted deadlines. A root profile is specified by the task count, the minimum deadline and its multiplicity, and the next distinct deadline. A profile is closed only after its entire reduced region has been certified. Hitting a search limit or failing to find a calendar does not establish infeasibility.

| Minimum $a$ | Status in the globally fewest-task search |
| ---: | --- |
| 6–7 | Excluded by the [native checker and published branch counts](fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture). |
| 8 | Excluded by later exact certificate replays and independently reproduced by the [Pareto-cached native checker](fixed_minimum_decision.md#closing-the-minimum-eight-search-by-pareto-word-caching): all 600 pairs, 678,962 boxes. |
| 9 | Independently reproduced by the [extended native checker](fixed_minimum_decision.md#extending-the-native-checker-through-minimum-eleven-and-closing-minimum-fourteen): all 765 pairs, 249,684 boxes, 19,204 canonical words. |
| 10 | Independently reproduced by the extended native checker: all 950 pairs, 851,858 boxes, 47,491 canonical words. |
| 11 | All 1,165 surviving root profiles certified in earlier replays, and independently reproduced across all 1,155 `(second, n)` pairs by the extended native checker: 2,716,422 boxes, 105,804 canonical words. |
| 12 | All 1,540 surviving root profiles certified. |
| 13 | All 1,883 surviving root profiles certified. |
| 14 | All 2,349 root profiles certified: 2,322 in the earlier replays and all 27 remaining profiles certified by the extended native checker (5,900,629 boxes, 81,677 canonical words). |
| 15 | 2,123 of 2,970 root profiles certified; 847 unresolved. The 25- and 26-task bands are closed; 9 roots with 51 tasks remain open. |

The 27 previously unresolved profiles for $a=14$ (each with a single deadline equal to 14) are all now certified in [least_minimum_fourteen_27.csv](../../data/least_minimum_fourteen_27.csv):

| Task count | Second deadlines | Profiles | Status |
| ---: | --- | ---: | --- |
| 39 | 21, 22, 23, 24 | 4 | Certified |
| 40 | 28 | 1 | Certified |
| 41 | 24, 25, 26, 27, 28, 29, 30 | 7 | Certified |
| 42 | 24, 25, 26, 27, 28, 29, 30, 31 | 8 | Certified |
| 43 | 25, 26, 27, 28, 29, 30, 31 | 7 | Certified |

For $a=8$ through $11$, the native checker, committed CSV ledgers ([8](../../data/least_minimum_eight.csv), [9](../../data/least_minimum_nine.csv), [10](../../data/least_minimum_ten.csv), [11](../../data/least_minimum_eleven.csv)), and replay audits ([eight](../../scripts/small_minima/audit_least_minimum_eight.py), [general](../../scripts/small_minima/audit_least_minimum.py)) provide standalone reproducible finite verifications. For $a=12,13$, the remaining 2,322 profiles of $a=14$, and the 2,123 closed profiles of $a=15$, this table reports coverage from the recursive replays; the 27 final profiles of $a=14$ have a standalone reproducible ledger and word replay via [audit_least_minimum.py](../../scripts/small_minima/audit_least_minimum.py).

Thus **if a density-at-most-one counterexample exists, any one with globally fewest tasks has minimum deadline at least 15** (and at least 12 from the standalone in-repository native ledgers alone). This does not rule out counterexamples with more tasks and a smaller minimum. The [global cutoff](../large_minimum/computable_large_minimum.md) is computable but its numerical value has not been evaluated, and the conjecture remains open.
