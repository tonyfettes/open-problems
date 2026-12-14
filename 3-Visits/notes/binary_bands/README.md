# Two populated bands in ratio 1 to 2

[3-Visits overview](../../README.md)

[Two chains with one spare day](one_spare_day.md) and [a cut at any horizon](tight_horizon.md) give density one for $N(D)+N(\lfloor D/2\rfloor)\ge D-1$ at some integer $D\ge2$, where $N(t)$ counts deadlines through $t$. [Counting three visits of the shortest tasks](third_cut.md) gives the alternative test $N(D)+2N(\lfloor D/3\rfloor)\ge D-1$. [Six rows](six_rows.md) handle the three demands together under divisibility conditions. [Six-row tests](../../scripts/binary_bands/check_six_rows.py) · [Three-row cut tests](../../scripts/binary_bands/check_third_cut.py) · [Chain tests](../../scripts/binary_bands/check_one_spare_day.py) · [Cut tests](../../scripts/binary_bands/check_tight_horizon.py)

Read the growing-outlier result for the general reduction. Bounded outliers and unperturbed ratios have separate constructions.

Let $m,b$ be the respective task counts in the ordinary bands $g\pm w,2g\pm w$, with $w=o(g)$, and assume density at most one. A populated band in this paragraph contains at least $\eta g$ tasks for a fixed $\eta>0$.

**Two populated bands can accommodate any $q=o(g)$ outliers when the minimum deadline tends to infinity.** At density at most one every sufficiently late instance has a three-visit schedule, even if $q$ tends to infinity. Both the ordinary and exceptional deadlines can vary independently. If infinitely many exceptional ratios accumulate at the ordinary centers, the construction schedules a slowly growing number $n$ of them on shared first- and third-row columns. Their required columns can be spaced at least a constant times $g/n$ days apart, while the remaining ordinary width is $o(g/n)$. [Theorem and proof](binary_growing_outliers.md) · [Return dates and spacing](binary_growing_return_chains.md) · [An explicit growing family](binary_growing_outliers.md#a-family-in-which-the-number-outside-both-bands-must-grow)

* For bounded exceptional counts, the proof gives individual dates on the first three rows and the tail, including at equality in its displacement estimate. [Bounded-outlier theorem](binary_bounded_outliers.md) · [Zero limiting gain](binary_mid_slow_chains.md#zero-gain-and-the-ordinary-source)
* With both bands populated and no outliers, all sufficiently large instances are schedulable. Deadlines in either band may move independently in both directions. Longer deadlines allow some tasks to finish early, giving the tasks with shorter deadlines enough room to move earlier on each return. [Two populated bands of sublinear width](binary_sublinear_width.md)
* With both ordinary bands populated, $q=o(g)$ tasks of deadlines $(2/3+o(1))g$ always fit for sufficiently large $g$. The result allows arbitrary counts and parities. In fact their deadlines may range independently from $cg$ up to $(2/3+o(1))g$ for any fixed $c>0$. For a growing sparse group, reserve the last few days of $H=3q+2m+b$ for visits to eligible rare or middle tasks; this ensures that the long tasks start in time. For bounded $q$, use three early positions per exception in a two-band schedule. [Growing sparse group, with schedules on both sides of balance](resonant_unbalanced_counts.md) · [Bounded sparse group](resonant_bounded_outliers.md)
* For $q=o(g)$ arbitrary outliers of deadlines $e_i\ge cg$, let $p=\sum_i1/e_i$. Their visits can be reserved using at most $pd+O_c(\log(q+2))$ days in every window of length $d\le3g$. With both bands populated, this gives a schedule even at density one if enough ordinary deadlines, after multiplication by $1-p$, exceed their count-based targets by more than the logarithmic error. There is also a one-band version. [Reservation bound and precise counts](../sparse_bands/sparse_calendar_reservations.md)
* A growing sparse band near $2g/3$ also tolerates $s=o(q)$ further tasks with arbitrary deadlines at least $cg$. Consequently, with two populated ordinary bands and $q\to\infty$ bounded-span outliers, a counterexample must have a vanishing fraction of outliers outside every fixed neighborhood of $\{1,2\}$. A positive fraction near $2/3$ can no longer account for an obstruction. [Allowing further arbitrary deadlines](resonant_secondary_outliers.md) · [Fractional reservation and reclassification argument](off_resonance_outliers.md)
* For two populated **exact** periods $g,2g$, arbitrary outliers with $q=o(g)$ can all be accommodated when their deadlines are at least $2g$, or when all are in $[10q,8g/9]$. The latter construction can also absorb $o(q)$ outliers of unrelated deadlines when the other $q-o(q)$ deadlines are $(2/3+o(1))g$ and the minimum outlier deadline is at least $10q$. For fully arbitrary deadlines there is a reduction to one common deadline with the same $q$ outliers when $g-m_g\ge3q$. A separate finite reduction lifts schedules from smaller exact periods and gives a finite cutoff for fixed rational exceptional slopes with fixed additive offsets and fixed $g-m-b/2$. [Constructions and exact-period reduction](binary_slow_outliers.md) · [Phase choice and finite descent](balanced_phase_descent.md)

In particular, for any counterexample sequence with minimum deadline tending to infinity and two such populated bands, the outside count must satisfy $\liminf q/g>0$. Otherwise a subsequence with $q=o(g)$ would admit a schedule. The general density-one conjecture remains open.

## Reading order

- [Two populated binary bands with a sublinear number of arbitrary outliers](binary_growing_outliers.md)
- [Two populated binary bands with boundedly many arbitrary extra deadlines](binary_bounded_outliers.md)
- [Two populated bands near a 1:2 ratio with sublinear width](binary_sublinear_width.md)
- [Uniform spacing for a summable sequence of exceptional ratios](binary_growing_return_chains.md)

## Further notes

- [Removing ordinary columns by choosing the phase of a smaller calendar](balanced_phase_descent.md)
- [Evenly spaced vacancies can fail at both critical multiplicities](balanced_short_obstruction.md) · [`check_balanced_obstruction.py`](../../scripts/calendars/check_balanced_obstruction.py)
- [Offsets accumulating at the two binary periods](binary_accumulating_outliers.md)
- [Finite decision for fixed-width bands around a deadline and its double](binary_band_decision.md)
- [Scheduling two deadline bands near a base period and its double](binary_bands.md) · [`check_binary_bands.py`](../../scripts/calendars/check_binary_bands.py)
- [A fixed short deadline and two consecutive long deadlines](binary_consecutive.md) · [`check_binary_consecutive.py`](../../scripts/calendars/check_binary_consecutive.py)
- [Removing extreme deadlines from two populated binary bands](binary_extreme_outliers.md)
- [Boundedly many deadlines between the two-thirds and short periods](binary_fast_chains.md)
- [Exact multiplicities with one day of deviation in each of two deadline bands](binary_harmonic_exact.md) · [`check_binary_harmonic_exact.py`](../../scripts/calendars/check_binary_harmonic_exact.py)
- [How long tasks make room for each other when the short deadline is fixed](binary_long_band.md) · [`check_binary_long_band.py`](../../scripts/binary_bands/check_binary_long_band.py)
- [Filling two populated binary bands around a growing number of prescribed visits](binary_many_cuts.md)
- [Bounded exceptional tasks above the shorter binary period](binary_mid_slow_chains.md)
- [Bounded exceptional tasks that can start in the middle row or in the tail](binary_midpoint_outliers.md)
- [Three permutations with bounds on successive and overall displacements](binary_mixed_packets.md) · [`check_binary_mixed_packets.py`](../../scripts/calendars/check_binary_mixed_packets.py)
- [One arbitrary deadline beside two perturbed binary bands](binary_one_arbitrary_outlier.md)
- [The remaining deadline ratios near two populated binary bands](binary_outlier_profile.md)
- [A three-row schedule with common long deadline $2g$](binary_pair_lift.md) · [`check_binary_pair_lift.py`](../../scripts/calendars/check_binary_pair_lift.py)
- [Quadratic displacement slack suffices for three permutations](binary_rank_sweep.md) · [`check_binary_rank_sweep.py`](../../scripts/calendars/check_binary_rank_sweep.py)
- [Bounded offset from twice the deadline, with a fixed number of common-deadline exceptions](binary_rare_decision.md)
- [Bounded heterogeneous slow tasks beside perturbed binary bands](binary_slow_chains.md)
- [Exact single and double periods with heterogeneous slower tasks](binary_slow_outliers.md)
- [$g,2g\pm1$ and one arbitrary deadline with small multiplicities at the extremes](near_binary_sparse.md) · [`check_near_binary_sparse.py`](../../scripts/calendars/check_near_binary_sparse.py)
- [Sparse outliers away from the harmonic ratios](off_resonance_outliers.md)
- [Two populated binary bands and a bounded number of faster exceptional tasks](resonant_bounded_outliers.md)
- [A growing sparse band near $2g/3$ with further arbitrary deadlines](resonant_secondary_outliers.md)
- [Three bands near the ratios 2, 3 and 6 with a growing sparse first band](resonant_unbalanced_counts.md)
- [How far can two populated deadlines depart from an exact ratio?](two_populated_periods.md)
