# Small minima and exact search

[3-Visits overview](../../README.md)

The first two proofs cover all instances with minimum through five. The decision procedure also supports a smaller search for a globally fewest-task counterexample. The replay log records which branches of that search are closed.

**Density at most one suffices when the shortest deadline is at most 5.** For minimum 5, the proof handles second deadlines at least 24 analytically and verifies the intermediate values 6 through 23 by exact finite search. Two tasks of deadline 5 are covered by the [common-deadline theorem](../common_deadline/deficiency_four.md). [Minimum 5 proof and verifier](minimum_five.md) · [Minima through 4](small_minima.md)

The [logarithmic prefix argument](../counterexamples/log_prefix.md) bounds the task count by $n+10<61.604a$ when testing any single exact minimum, and with [prefix retirement](../counterexamples/prefix_retirement.md) by $n<\min(4.89a,4a+90)$ in the global search.

## Reading order

- [Density 1 suffices for minimum deadline at most 4](small_minima.md) · [`check_prefix_subtrees.py`](../../scripts/calendars/check_prefix_subtrees.py) · [`check_small_minima.py`](../../scripts/small_minima/check_small_minima.py)
- [Three visits with shortest deadline five](minimum_five.md) · [`check_minimum_five.py`](../../scripts/calendars/check_minimum_five.py) · [`check_prefix_subtrees.py`](../../scripts/calendars/check_prefix_subtrees.py)
- [Finite searches at density one with a computable global cutoff](fixed_minimum_decision.md) · [Data](../../data/) · [Scripts](../../scripts/small_minima/)
- [Fixed-minimum replay status at density at most one](fixed_minimum_replay_status.md) · [Data](../../data/) · [Scripts](../../scripts/small_minima/)
