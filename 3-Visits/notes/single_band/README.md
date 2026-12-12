# One populated band and exceptional tasks

[3-Visits overview](../../README.md)

The bounded-exception theorem closes the qualitative argument. The sparse reduction and carry constructions explain how to reach its hypotheses from a larger exceptional set.

Here $N$ is the total task count, all but $o(N)$ tasks have deadline $N+o(N)$ uniformly, and density is at most one. Each scheduling assertion below applies to all sufficiently large instances.

| Exceptional deadlines | Result |
|---|---|
| At most a fixed $B$ arbitrary deadlines | All sufficiently late instances fit, including at exact density one. The ordinary deadlines may all differ independently by $o(N)$. [Proof](bounded_arbitrary_exceptions.md) · [Resonant fast groups](finite_resonant_fast.md) · [Integral slow groups](finite_integral_slow.md) |
| $a$ deadlines $3N/2+o(N)$ and $b$ deadlines $3N+o(N)$, with $q=a+b=o(N)$ | Every split fits, including fixed counts or either group alone. If $q\to\infty$, another $s=o(q)$ arbitrary deadlines fit for every split, including $b=0$. [Proof and density-one example beyond the harmonic-mean bound](../sparse_bands/sparse_slow_pair.md) |
| $a$ deadlines $2N/3+o(N)$ and $c$ deadlines $2N+o(N)$, with $q=a+c\to\infty$ and $q=o(N)$ | All fit for every split, together with $s=o(q)$ arbitrary further deadlines, assuming the global minimum diverges. The widths are independently $o(N)$ and may exceed $q$. Either outer count may be zero. [Full theorem and an explicit density-one family](../sparse_bands/sparse_outer_secondary.md) · [Fast majority](../sparse_bands/fast_majority_secondary.md) · [Slow majority with a bounded exceptional list](../sparse_bands/slow_majority_secondary.md) |
| Only deadlines $2N+o(N)$ outside the ordinary band | All fit for every $q=o(N)$, including fixed counts and the two-label boundary. [Double-period proof](single_sparse_double_period.md) |
| Boundedly many pairs, each with a deadline $2N/3+o(N)$ and a deadline $2N+o(N)$ | Equal numbers of the two types fit for every fixed pair count. [Shared-date construction](single_band_paired_outliers.md) |
| $q$ deadlines $N/2+o(N)$, with $q\to\infty$ and $q=o(N)$ | They fit with $s=o(q)$ further tasks of arbitrary deadlines. Density forces the minimum deadline to diverge in this regime. The two bands may have independent sublinear widths. [Half-period absorption theorem](../sparse_bands/sparse_half_secondary.md) · [Four-row construction for the two bands](single_sparse_half_period.md) |
| $q_2$ deadlines $N/2+o(N)$ and $q_3\to\infty$ deadlines in $[cN,(1/3+o(1))N]$, $c>0$ fixed | All fit even with $s=o(q_3)$ further arbitrary deadlines at least $cN$. The construction covers $q_3=o(q_2)$ as well as a positive proportion near or below one third. [Terminal dates and ordinary returns](single_sparse_thirds_and_halves.md) |
| Faster deadlines $e_i\le N$ approaching the main band from below | Order $b_i=1-e_i/N$ from largest to smallest. If their limits have infinitely many positive terms and finite sum, the profile fits together with any fixed number of additional tasks with limiting ratios in $(1,\infty]$, for any value of the sum. The earlier sum-below-one condition also covers finite profiles of faster tasks. [Any fixed number of slower tasks](fixed_slow_carry.md) · [Two slower tasks](two_slow_carry.md) · [One slower task](single_slow_carry.md) · [Faster tasks alone](single_band_carries.md) · [Single-chain construction](single_band_accumulating_fast.md) |
| Slower deadlines $e_i\ge(1+\eta)N$ for fixed $\eta>0$ | For any $1\le q=o(N)$, a mean reciprocal ratio $q^{-1}\sum_i N/e_i\ge 2/3+\delta$ with fixed $\delta>0$ suffices. All $q=o(N)$ deadlines $e_i\ge(2+\eta)N$ also fit, with no upper bound. [Slow-task schedules](single_band_slow_chains.md) |
| Boundedly many faster deadlines with limiting ratios in $(1/3,1/2)$ | Every combination fits. Other permitted groups include ratios at most $1/3$, at $1/2$, and above $3$, under the detailed hypotheses. A separate construction handles any $4k$ ratios in $(1/2,2/3)$. [Fast-task dates](single_band_fast_chains.md) |

In any reduced counterexample sequence, for each fixed $\delta>0$ only $O_\delta(1)$ deadlines lie outside $[(1-\delta)N,(1+\delta)N]$. An unbounded count there would produce a growing group concentrated near one of the three pairs $\{1/3,1/2\}$, $\{2/3,2\}$ and $\{3/2,3\}$. Each pair can absorb the remaining lower-order list. For the first pair, a positive fraction near $N/3$ invokes the third-period construction, while a vanishing fraction leaves a growing half-period group and $o(q)$ further tasks. [Third-period construction](single_sparse_thirds_and_halves.md) · [Half-period absorption](../sparse_bands/sparse_half_secondary.md) · [Two-thirds and double periods](../sparse_bands/sparse_outer_secondary.md) · [Three-halves and triple periods](../sparse_bands/sparse_slow_pair.md)

At the single-populated-band stage there is a **computable bound $B$ independent of all population ratios and of $a$**. At width $10^{-42}G$ the sampling argument leaves fewer than $42\cdot10^{102}$ labels outside a three-center template. If halves dominate thirds, already $10^{20}(s+1)$ thirds and $10^{10}$ halves suffice for a schedule, where $s$ is the off-template count. At the mixed centers the fast-majority calendar and the slow-helper calendar also handle vanishing proportions. The two remaining binary pairs use finite searches over return placements. Equation (3) in the proof gives $B$ at the original entry $v+2\le10^{-42}G$. Its value has not been evaluated. For bounded-span inputs already at the one-band stage, repeated sampling preserves at least $0.99a$ while reaching this template. There is now a computable scale $A_{\rm ent}=10^{400000}(T+2)^{180}$ for reaching that stage from arbitrary input. Here $T$ is the first successful depth of a populated-binary coverage test with fixed rational parameters. A counterexample above this scale yields one at the original entry with minimum at least $0.99$ times the input minimum. The stopping depth has not been evaluated. The single-band search uses this $B$ and the normalized deficit bound $63B$ to obtain the scheduling threshold $U(B)$. [Reduction from a general instance](../large_minimum/general_to_single_band.md) · [Uniform bound and entry hypotheses](../large_minimum/ratio_independent_exception_bound.md) · [Sampling and deficit cutoff](../large_minimum/sampling_template_bound.md)

Consequently the reduced instances have a constant $A$ such that at most $A$ deadlines exceed $N+A$ and $\sum_i(N-d_i)_+=O(N)$. Only finitely many limiting ratios can exceed one. If infinitely many lie below one, their summable deficits and the fixed list of slower tasks give a schedule. Thus, if counterexamples exist with arbitrarily large minimum deadline, one can select a counterexample sequence and a fixed number $B$ such that after deleting at most $B$ tasks from each instance, all remaining deadlines are uniformly $N+o(N)$. The [bounded-exception theorem](bounded_arbitrary_exceptions.md) excludes this last possibility, proving the [large-minimum theorem](../large_minimum/computable_large_minimum.md). [Reduction and precise quantifiers](single_band_sparse_reduction.md) · [Fixed slower tasks with infinitely many faster tasks](fixed_slow_carry.md)

## Reproduction

Run from `3-Visits/`.

```sh
python3 -B scripts/calendars/check_single_band_carries.py
python3 -B scripts/calendars/check_fixed_slow_carry.py
python3 -B scripts/calendars/check_finite_exceptions.py
python3 -B scripts/large_minimum/check_finite_resonant_fast.py
```

The first two checks cover faster exceptions and a fixed number of slower tasks, respectively.

## Reading order

- [A bounded number of arbitrary exceptions to one ordinary band](bounded_arbitrary_exceptions.md) · [`check_finite_exceptions.py`](../../scripts/calendars/check_finite_exceptions.py)
- [A structural reduction for one populated band with sparse exceptional deadlines](single_band_sparse_reduction.md)
- [Any fixed number of slower tasks with an infinite summable fast profile](fixed_slow_carry.md) · [`check_fixed_slow_carry.py`](../../scripts/calendars/check_fixed_slow_carry.py)
- [Faster deadlines with arbitrary summable limiting deficits](single_band_carries.md) · [`check_single_band_carries.py`](../../scripts/calendars/check_single_band_carries.py)

## Further notes

- [An integral reciprocal sum for finitely many slow exceptions](finite_integral_slow.md)
- [Finite resonant groups of faster tasks](finite_resonant_fast.md) · [`check_finite_resonant_fast.py`](../../scripts/large_minimum/check_finite_resonant_fast.py)
- [One short task must change columns](fixed_residue_limits.md) · [`check_fixed_residue_limits.py`](../../scripts/calendars/check_fixed_residue_limits.py) · [`check_fixed_residue_windows.py`](../../scripts/calendars/check_fixed_residue_windows.py)
- [Exact threshold for one short and one long deadline](one_fast_one_slow.md) · [`check_one_long.py`](../../scripts/calendars/check_one_long.py)
- [A chain of faster deadlines accumulating at the ordinary period](single_band_accumulating_fast.md)
- [A single ordinary band with boundedly many faster exceptional tasks](single_band_fast_chains.md)
- [Pairing faster and slower exceptions beside one perturbed ordinary band](single_band_paired_outliers.md)
- [One perturbed ordinary band and slower exceptional tasks](single_band_slow_chains.md)
- [A unit-density construction when all deadlines are near the task count](single_cluster_frame.md) · [`check_linear_single_cluster.py`](../../scripts/calendars/check_linear_single_cluster.py) · [`check_single_cluster_frame.py`](../../scripts/calendars/check_single_cluster_frame.py)
- [One arbitrary deadline and a group of nearby deadlines](single_outlier.md) · [`check_single_outlier.py`](../../scripts/calendars/check_single_outlier.py)
- [One slower deadline with an infinite summable profile from below](single_slow_carry.md) · [`check_single_band_carries.py`](../../scripts/calendars/check_single_band_carries.py)
- [A sparse group near twice the ordinary deadline](single_sparse_double_period.md)
- [One ordinary band and a growing sparse half-period group](single_sparse_half_period.md)
- [A populated middle band with two sparse outer bands at ratios 2/3 and 2](single_sparse_mixed_two_thirds_double.md)
- [One ordinary band with sparse deadlines near one third and one half](single_sparse_thirds_and_halves.md)
- [Two slower deadlines with an infinite summable profile from below](two_slow_carry.md)
