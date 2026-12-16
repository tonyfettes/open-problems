# Fixed task counts and deadlines near the task count

[3-Visits overview](../../README.md)

The fixed-count note separates a conjectured exact threshold from proved subclasses. The result for at most two deadlines above the task count also covers the earlier case with exactly two deadlines at or above it.

## Fixed number of tasks

**A fixed-count obstruction and partial matching lower bound.** For every $n\ge3$, $(n-1,n,\ldots,n,n+1)$ (with $n-2$ copies of $n$) is infeasible and has density $\beta_n=1+2/(n^3-n)$. Every proper relaxation is feasible. For $n=2$, the corresponding exact obstruction is $(1,3)$ at $4/3$. We conjecture that every other instance of density at most $\beta_n$ is feasible. Exact boundary enumeration verifies this stronger conjecture for $2\le n\le15$ using [pairs with prefix completion](../anchors/tight_pairs.md#finite-fixed-count-verification) and for $2\le n\le30$ by [box certificates](box_counts.md). For arbitrary $n\ge3$ it is proved when [$\min d_i\ge n-2$](minimum_minus_two.md) or [$\max d_i\le n+2$](maximum_plus_two.md), extending the earlier unit-density constructions. The unrestricted claim remains open. [Proofs, Fetik comparison, and reproduction](fixed_count_threshold.md)

## Restrictions on a possible counterexample

For $U=(n-d_1)_+$ and $V=(d_n-n)_+$, the [cumulative row construction](cumulative_rows.md) also proves the stronger fixed-count conjecture when $n\ge\max(7U,5V+U)$. In particular any deadlines from $6n/7$ to $8n/7$ work at density one. [An extra opening visit](extra_opening.md) gives the alternative condition $n\ge\max(6U+V+1,5V+U)$. [Retaining the exact contribution of the largest offsets](../density_bounds/ten.md#1-a-slightly-larger-range-for-the-rows) allows $2n\ge9V+2U+4$ in place of $n\ge5V+U$ in this last result. Normalizing the deadlines gives density one whenever $5d_n\le6d_1$. [Earlier third visits](wrapped_rows.md) give density one on the wider band $4d_n\le5d_1+3$.

At density at most one, an instance of $N$ tasks is feasible if [at most one deadline lies below $N-1$](second_minimum.md), or if [at most two deadlines strictly exceed $N$](two_deadlines_above_n.md) (generalizing the case of [exactly two deadlines at least $N$](two_long_deadlines.md)). Fewer than two deadlines at least $N$ are impossible for $N\ge2$ at this density. Thus a counterexample needs at least two deadlines at most $N-2$ and at least three deadlines strictly greater than $N$. The [short runs](minimum_minus_two.md) and [three chains](maximum_plus_two.md) require the two extremes of a counterexample to be at most $N-3$ and at least $N+3$, respectively. Thus an interval of six consecutive deadlines always suffices at density one.

The [construction for deadlines at least $N-1$](unit_short_deadlines.md) allows arbitrary longer deadlines. The [construction for deadlines at most $N+1$](unit_long_deadlines.md) allows arbitrary shorter deadlines. Together they imply feasibility at density at most one whenever all deadlines lie in an interval of four consecutive integers, with arbitrary multiplicities.

## Reproduction

Run from `3-Visits/`.

```sh
python3 -B scripts/fixed_count/check_two_deadlines_above_n.py
```

## Reading order

- [Fixed-task-count thresholds for three visits](fixed_count_threshold.md) · [`check_fixed_count_threshold.py`](../../scripts/fixed_count/check_fixed_count_threshold.py)
- [Exact thresholds by box certificates](box_counts.md) · [Generator](../../scripts/density_bounds/generate_prefix_scale.cpp) · [Verifier](../../scripts/density_bounds/verify_prefix_scale.py)
- [First failed horizons and a zero-sum obstruction](critical_horizon.md) · [Prefix checker](../../scripts/fixed_count/check_critical_horizon.py)
- [Minimum deadline at least $n-2$](minimum_minus_two.md) · [Constructor and checks](../../scripts/fixed_count/check_minimum_minus_two.py)
- [Maximum deadline at most $n+2$](maximum_plus_two.md) · [Constructor and checks](../../scripts/fixed_count/check_maximum_plus_two.py)
- [One extra opening visit and scaling at cost eleven](extra_opening.md) · [Checks](../../scripts/fixed_count/check_extra_opening.py)
- [Third visits before the third row, ratio $5/4$ and scaling at cost eight](wrapped_rows.md) · [Checks](../../scripts/fixed_count/check_wrapped_rows.py)
- [Deadlines between $0.998n$ and $1.51n$](near_minimum.md) at density one · [Checks](../../scripts/fixed_count/check_near_minimum.py)
- [Cumulative capacities and the band of relative width $1/7$ on each side](cumulative_rows.md) · [Constructor and checks](../../scripts/fixed_count/check_cumulative_rows.py)
- [At most one deadline below $n-1$](second_minimum.md) · [First construction](../../scripts/calendars/second_minimum.py) · [Second construction](../../scripts/fixed_count/check_one_deep_short_deadline.mjs)
- [Exact threshold with a single deadline above $n$ at arbitrary density](single_long.md) · [Daily search and constructions](../../scripts/fixed_count/check_single_long.py)
- [The fixed-count bound when $\sum_{d_i<n}(n-d_i)/d_i\le1$](short_load.md) · [Row construction and checks](../../scripts/fixed_count/check_short_load.py)
- [Three visits with at most two deadlines strictly greater than the task count](two_deadlines_above_n.md) · [`check_two_deadlines_above_n.py`](../../scripts/fixed_count/check_two_deadlines_above_n.py)
- [Two long deadlines when every other deadline is below the task count](two_long_deadlines.md) · [`check_two_long_deadlines.mjs`](../../scripts/fixed_count/check_two_long_deadlines.mjs)

## Further notes

- [Finite decision for a fixed deadline band around the task count](fixed_width.md)
- [Three rounds with bounded deadline offsets](fixed_width_packets.md) · [`check_width_packets.py`](../../scripts/calendars/check_width_packets.py)
- [Density-one 3-Visits when longer deadlines are N+1](unit_long_deadlines.md) · [`check_unit_long_deadlines.mjs`](../../scripts/fixed_count/check_unit_long_deadlines.mjs)
- [Density-one 3-Visits when each short deadline is N−1](unit_short_deadlines.md) · [`check_unit_short_deadlines.mjs`](../../scripts/fixed_count/check_unit_short_deadlines.mjs)
- [Maximum deadline at most one more than the number of tasks](upper_deadline.md) · [`check_upper_deadline.py`](../../scripts/calendars/check_upper_deadline.py)
- [Density at most one and deadline span at most four for 3-Visits](width_four.md) · [`check_width_four_all.py`](../../scripts/calendars/check_width_four_all.py)
- [Independent classification of density shares at equality for span at most four](width_four_density_one.md) · [`check_width_four.py`](../../scripts/calendars/check_width_four.py)
