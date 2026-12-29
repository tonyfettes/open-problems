# Mixed-horizon reductions, exchanges, and adjacent triple bands

[3-Visits overview](../../README.md) · [Lean 4 formalization](../../../lean/README.md)

Sorting deadlines and restoring late visits reduces a three-visit problem to a mixed instance in which tasks need zero, one, two, or three visits. This directory collects the unconditional exchange theorems, mixed-horizon constructions, adjacent triple-band proofs, and reservation bounds.

## Unconditional reductions and base horizon (Lean-formalized)

- [Restoring a third visit](last_visit_exchange.md) reduces three visits to a shorter prefix of triples and a suffix of pairs (`T ≤ 2L + 2` for all triples is sharp without a density hypothesis). [Lean 4](../../../lean/Pinwheel/ThreeVisits/LastVisitExchange.lean) · [Checks](../../scripts/mixed_horizon/check_last_visit_exchange.py)
- [Restoring a second visit](second_visit_exchange.md) works through `T = ⌈3L / 2⌉`, sharp for every `L ≥ 3` without a density hypothesis. [Lean 4](../../../lean/Pinwheel/ThreeVisits/SecondVisitExchange.lean) · [Checks](../../scripts/mixed_horizon/check_second_visit_exchange.py)
- [Three rows at the mixed horizon](mixed_horizon.md) schedule every instance whose reduced size is at most `3W` (minimum deadline `W`), with no density assumption; sharp at `3W + 1`. [Lean 4](../../../lean/Pinwheel/ThreeVisits/MixedHorizon.lean) · [Checks](../../scripts/mixed_horizon/check_mixed_horizon.py)

## Extending the mixed horizon beyond `3W`

### Additive and linear extensions
- [One extra day at density one](extra_horizon.md) extends the reduced size bound to `3W + 1`. [Checks](../../scripts/mixed_horizon/check_extra_horizon.py)
- [Two extra days](two_extra_days.md) covers `T ≤ 3W + 2` analytically and `T ≤ 3W + 3` for triple deadlines `{W, W + 1}` with finite dependencies. [Checks](../../scripts/mixed_horizon/check_two_extra_days.py)
- [Moving a vacancy by variable jumps](slack_chains.md) removes the adjacent-deadline condition for `T ≤ 3W + 3`, and gives an analytic condition using `e - 1` qualifying triples. [Checks](../../scripts/mixed_horizon/check_slack_chains.py)
- [Exact vacancy paths](vacancy_paths.md) give a subset-sum criterion for two vacancies and a mixed scheduling theorem with `e - 2` qualifying triples. [Checks](../../scripts/mixed_horizon/check_vacancy_paths.py)
- [Four extra days](four_extra_days.md) covers `T ≤ 3W + 4` for arbitrary retained deadlines (using fixed-count certificates for small tasks). [Python checks](../../scripts/mixed_horizon/check_four_extra_days.py) · [JS checks](../../scripts/mixed_horizon/check_four_extra_days.js)
- [A variable cut for the last visits](mixed_tail.md) covers `T ≤ 3W + W/24` at density one when at most `W/2` tasks retain three visits. [Checks](../../scripts/mixed_horizon/check_mixed_tail.py)
- [A linear extension of the mixed horizon](narrow_horizon.md) gives the unconditional linear bound `T ≤ (3 + 10⁻²²)W` at density one. [Checks](../../scripts/mixed_horizon/check_narrow_horizon.py)
- [Wider rows](wide_rows.md) covers `a = W`, `5 ≤ e ≤ W/512` subject to a test on the eleven largest pair deadlines. [Checks](../../scripts/mixed_horizon/check_wide_rows.py)
- **Under audit:** [Linear mixed horizon (target theorem)](wide_horizon.md) aims to extend the unconditional linear bound to `T ≤ (3 + 1/250,000)W`; see the [Section 7.1 candidate repair](wide_horizon_71.md) (pending independent sign-off). [Checks](../../scripts/mixed_horizon/check_wide_horizon.py) · [7.1 checks](../../scripts/mixed_horizon/check_wide_horizon_71.py)

### Common and adjacent triple deadlines (`{W}` and `{W, W + 1}`)
- [Rounding up the deadlines of pairs](splitting_pairs.md) uses the stronger two-visit theorem to settle all mixtures in which retained triples share one common deadline. [Checks](../../scripts/mixed_horizon/check_splitting_pairs.py)
- [Two adjacent triple deadlines at density one](adjacent_complete.md) closes the remaining middle interval `4 ≤ T - 3W < 3W/4`, completing the full `{W, W + 1}` retained-triple band for arbitrary pairs and singles. [Checks](../../scripts/mixed_horizon/check_adjacent_complete.py)
- Component and earlier stage results feeding into or superseded by the complete `{W, W + 1}` proof:
  - [Adjacent triples through `W/100`](adjacent_width.md) · [Checks](../../scripts/mixed_horizon/check_adjacent_width.py)
  - [Starting pairs in row three (`4(T - 3W) ≥ 3W`)](adjacent_long.md) · [Checks](../../scripts/mixed_horizon/check_adjacent_long.py)
  - [Two adjacent triple deadlines (pairs through `2W`, no singles)](adjacent_triples.md) · [Checks](../../scripts/mixed_horizon/check_adjacent_triples.py)
  - [Late pairs (unbounded pair deadlines, no singles)](late_pairs.md) · [Checks](../../scripts/mixed_horizon/check_late_pairs.py)
  - [Two adjacent triple deadlines with singles](adjacent_singles.md) · [Checks](../../scripts/mixed_horizon/check_adjacent_singles.py)
  - [Long mixed horizons (`T ≥ 4W`)](long_horizon.md) · [Checks](../../scripts/mixed_horizon/check_long_horizon.py)
- [Advancing the opening dates](early_grid.md) allows arbitrarily many triple deadlines under a count and density test. [Checks](../../scripts/mixed_horizon/check_early_grid.py)

### Sparse triples, late dates, and obstructions
- [A proportional prefix bound](sparse_reservations.md) settles arbitrary mixed sizes whenever surviving triples have combined density at most `2/5`. [Checks](../../scripts/mixed_horizon/check_sparse_reservations.py)
- [Filling the late dates](late_slots.md) and [reassigning the slow tasks](spread_late_slots.md) reduce `8r + 12 ≤ 3n` to the prefix alone at density one. [Checks](../../scripts/mixed_horizon/check_late_slots.py)
- [Interleaving two prescribed words](word_merge.md) gives an exact implication test and an infinite obstruction to two fixed cyclic orders. [Checks](../../scripts/mixed_horizon/check_word_merge.py)
- [Moving the pair dates](moving_pair_slots.md) gives exact repair costs on a family with two consecutive triple deadlines. [Checks](../../scripts/mixed_horizon/check_moving_pair_slots.py)
- [One reservation with no ordering requirement](unordered_reservations.md) studies interval Hall conditions and local transfer stalls. [Checks](../../scripts/mixed_horizon/check_unordered_reservations.py)
- [Maximizing the reservation sum](reservation_sum.md) forces a quadratic loss before completion on a density-one family. [Checks](../../scripts/mixed_horizon/check_reservation_sum.py)
