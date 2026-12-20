# Middle visits, Hall bounds and rounding

[3-Visits overview](../../README.md)

The order and block obstructions rule out two restrictions on anchor positions. Allowing interleaving gives a deficiency bound of $2q$ for $q$ deadline classes. The conjectured bound of one remains open.

## Three arbitrary deadline classes

[Density one for at most three classes](three_classes.md) holds for all multiplicities. The [constructor](../../scripts/anchors/check_three_classes.py) also checks the signed inequalities and the calendars used in the boundary cases.

## Alternative reductions for arbitrary minima

- [Restoring a third visit](last_visit_exchange.md) reduces three visits to a shorter prefix of triples and a suffix of pairs. The total bound $T\le 2L+2$ for all triples is sharp without a density assumption. [Checks](../../scripts/anchors/check_last_visit_exchange.py)
- [Restoring a second visit](second_visit_exchange.md) is possible through $T=\lceil3L/2\rceil$, sharp for every $L\ge3$ without a density hypothesis. Sorting the three bounds gives a mixed instance with zero to three visits per task. [Checks](../../scripts/anchors/check_second_visit_exchange.py)
- [Three rows at the mixed horizon](mixed_horizon.md) schedule every instance whose reduced size is at most three times its minimum deadline, with no density assumption. There is also a density-one theorem for a single cut. [Calendar and tests](../../scripts/anchors/check_mixed_horizon.py)
- [One extra day at density one](extra_horizon.md) extends the reduced size bound to three times the minimum plus one. [Checks](../../scripts/anchors/check_extra_horizon.py)
- [Two extra days](two_extra_days.md) covers $T\le3W+2$ at density one analytically and $T\le3W+3$ for triple deadlines $W,W+1$ with finite dependencies. [Checks](../../scripts/anchors/check_two_extra_days.py)
- [Moving a vacancy by variable jumps](slack_chains.md) removes the adjacent-deadline condition for $T\le3W+3$. It gives an analytic test using $e-1$ qualifying triples and a second test for several consecutive vacancies. [Checks](../../scripts/anchors/check_slack_chains.py)
- [Exact vacancy paths](vacancy_paths.md) gives a subset-sum criterion for two vacancies, a hardness reduction for variable block size, and a mixed scheduling theorem with $e-2$ qualifying triples. [Checks](../../scripts/anchors/check_vacancy_paths.py)
- [Four extra days](four_extra_days.md) covers $T\le3W+4$ with finite dependencies, including $a=W$ by insertion in wider rows. [Restoration checks](../../scripts/anchors/check_four_extra_days.py) · [Independent mixed checks](../../scripts/anchors/check_four_extra_days.js)
- [Wider rows](wide_rows.md) covers $a=W$, $5\le e\le W/512$ with a test on the eleven largest pair deadlines. It also handles nearby counts and a separate band around $2W$. [Checks](../../scripts/anchors/check_wide_rows.py)
- [Linear mixed horizon (target theorem)](wide_horizon.md) aims to remove the eleven-pair test throughout $W\ge30{,}000\,e+18{,}000\max(W-a,0)$ ($e\ge5$). The derivation is under audit; the [Section 7.1 candidate repair](wide_horizon_71.md) is not an independent sign-off. [Checks](../../scripts/anchors/check_wide_horizon.py)
- [Adjacent triples through one extra day per hundred](adjacent_width.md) covers $100(T-3W)\le W$ at density one when retained triple deadlines are in $\{W,W+1\}$. [Checks](../../scripts/anchors/check_adjacent_width.py)
- [Starting pairs in row three](adjacent_long.md) covers $4(T-3W)\ge3W$ in the same setting, and gives a quadratic sufficient condition. [Checks](../../scripts/anchors/check_adjacent_long.py)
- [Two adjacent triple deadlines at density one](adjacent_complete.md) closes the remaining middle interval $4\le T-3W<3W/4$, settling all mixtures whose retained triple deadlines lie in $\{W,W+1\}$ with arbitrary pairs and singles. [Checks](../../scripts/anchors/check_adjacent_complete.py)
- [Rounding up the deadlines of pairs](splitting_pairs.md) uses the stronger two-visit theorem to leave the rounding cost only on the triples. At density one it handles all mixtures in which the triples have one common deadline. [Checks](../../scripts/anchors/check_splitting_pairs.py)
- [Two adjacent triple deadlines](adjacent_triples.md) allows $W$ and $W+1$ with arbitrarily many pair deadlines through $2W$ and no singles at the mixed horizon. [Checks](../../scripts/anchors/check_adjacent_triples.py)
- [Late pairs](late_pairs.md) removes the upper bound on the pair deadlines in the preceding result. [Checks](../../scripts/anchors/check_late_pairs.py)
- [Two adjacent triple deadlines with singles](adjacent_singles.md) allows unrestricted pair and singleton deadlines when at least $T-3W$ singles remain. [Checks](../../scripts/anchors/check_adjacent_singles.py)
- [Long mixed horizons](long_horizon.md) cover the same two triple deadlines when $T\ge4W$ or when the pairs and singles together number more than $3(W-a)$, with $a$ triples. [Checks](../../scripts/anchors/check_long_horizon.py)
- [Advancing the opening dates](early_grid.md) keeps a two-way split while allowing unrestricted triple deadlines under a count and density test. [Checks](../../scripts/anchors/check_early_grid.py)
- [Interleaving two prescribed words](word_merge.md) gives a least merge or a path proving failure. Identical rounds for both sides can fail for all permutations. [Checks](../../scripts/anchors/check_word_merge.py)
- [Moving the pair dates](moving_pair_slots.md) gives an exact cost $\ell-2$ for moves by up to two days and $\min(\ell-2,3)$ for arbitrary moves on one family with two consecutive triple deadlines. [Checks](../../scripts/anchors/check_moving_pair_slots.py)
- [A proportional prefix bound](sparse_reservations.md) handles arbitrary mixed sizes when the surviving triples have density at most $2/5$. The sharp threshold for the stronger greedy bound $P(t)\le Rt$ is $1/3$. [Checks](../../scripts/anchors/check_sparse_reservations.py)
- [A variable cut for the last visits](mixed_tail.md) covers $T\le3W+W/24$ at density one when at most $W/2$ tasks retain three visits, and gives separate inequalities for other counts. [Checks](../../scripts/anchors/check_mixed_tail.py)
- [A linear extension of the mixed horizon](narrow_horizon.md) covers $T\le(3+10^{-22})W$ without a count condition. It inserts paths between moving ordinary columns. [Compressed calendar tests](../../scripts/anchors/check_narrow_horizon.py)
- [Filling the late dates](late_slots.md) reduces $3r+4\le n$ to the prefix alone at density one, where $r$ is the last rank failing $2d_i+2\ge2n+i$. [Reassigning the slow tasks](spread_late_slots.md) extends the range to $8r+12\le3n$. [Construction and tests](../../scripts/anchors/check_late_slots.py)
- [One missing visit at the first infeasible tightening](hall_minimum_step.md) reduces the general conjecture to **unrestricted** deficiency-one exchange, independently of supported initialization. [Verification](../../scripts/anchors/check_hall_minimum_step.py)
- [One reservation with no ordering requirement](unordered_reservations.md) reduces interval Hall to prefix counts and intervals ending at original deadlines. Lexicographically late reservations can lose linearly many dates, and transferring a missing visit between two labels can get stuck. [Checks](../../scripts/anchors/check_unordered_reservations.py)
- [Maximizing the reservation sum](reservation_sum.md) forces a quadratic loss before completion on a density-one family. The exact tradeoff also covers the restriction to positive phases. [Checks](../../scripts/anchors/check_reservation_sum.py)
- [Sorting equally spaced targets](target_order.md) works through maximum deadline $n+1$. Requiring all first targets to be nonnegative can fail at every $n\ge5$. [Constructors](../../scripts/anchors/check_target_families.py) · [Order search](../../scripts/anchors/check_target_order.cpp)
- [Reserving two visits exactly one deadline apart](tight_pairs.md) gives a prefix completion rule, a construction for maximum deadline $n+1$ and a finite check of the fixed-count conjecture. [Verification](../../scripts/anchors/check_tight_pairs.cpp)
- [Fixing the longest class](longest_columns.md) is possible for $D\le26$ by finite verification and for [sufficiently many copies](../common_deadline/longest_chains.md) by construction. Even spacing can force all but two columns to change. [Search](../../scripts/anchors/check_longest_columns.cpp) · [Spacing and path checks](../../scripts/anchors/check_column_paths.py)
- [Sharp displacement from the latest reservation set](latest_reservations.md) forces a linear number of changed dates and quadratic total movement, even with arbitrary reassignment. [Verification](../../scripts/anchors/check_latest_reservations.py)
- [Half-integral exact pairs](fractional_exact_pairs.md) exist on infeasible profiles approaching density one from above. A stronger disjointness requirement excludes all averaged solutions in the zero-sum case with maximum deadline at most $n+1$. [Checks](../../scripts/anchors/check_fractional_exact_pairs.py)
- [Averaged Hall inequalities within one deficiency-one component](fractional_pair_obstruction.md) can all hold for an infeasible instance just above density one. [Verification](../../scripts/anchors/check_fractional_pair_obstruction.py)
- [Counting all future visits due](../counterexamples/future_demand.md) can miss a failed prefix for an arbitrarily long continuation. This does not exclude Hall exchange.
- [A fractional completion can certify a bad first visit](fractional_prefix.md) even at density one with arbitrarily large minimum deadline. [Verification](../../scripts/anchors/check_fractional_prefix.py)
- [Offset obstructions](offset_obstructions.md) disprove a weakened induction with an unavailable initial segment. The unmodified offset hypothesis has a [packet reduction](offset_packet.md), an [analytic restriction $C<39a/40$ on a fewest-task counterexample](offset_extension.md) and [finite coverage through 21 tasks](offset_finite.md).
- [Exact test for two arbitrary deadline classes](two_classes.md) gives both necessity and a construction, even above density one. [Verification](../../scripts/anchors/check_two_classes.py)

## Reading order

- [Compact fractional phase calendars and middle-anchor initialization](hall_compressed_phases.md) · [`check_hall_compressed_phases.py`](../../scripts/anchors/check_hall_compressed_phases.py)
- [Counterexample to ordered compact-phase initialization](hall_anchor_order_obstructions.md) · [Scripts](../../scripts/anchors/)
- [Quadratic order violations are necessary in the replicated anchor family](hall_anchor_inversions.md) · [`check_scaled_anchor_inversion_bound.js`](../../scripts/anchors/check_scaled_anchor_inversion_bound.js) · [`check_scaled_ordered_anchor_upper.js`](../../scripts/anchors/check_scaled_ordered_anchor_upper.js)
- [One circular block per deadline still forces unbounded anchor deficiency](hall_anchor_blocks.md) · [`check_circular_deadline_block_obstruction.js`](../../scripts/anchors/check_circular_deadline_block_obstruction.js) · [`check_circular_deadline_block_obstruction_small.js`](../../scripts/anchors/check_circular_deadline_block_obstruction_small.js)
- [Phase-stratum rounding: a uniform bound in the number of deadline classes](hall_stratified_initialization.md) · [`check_hall_stratified_initialization.py`](../../scripts/anchors/check_hall_stratified_initialization.py)
- [Supported-anchor plateaus and canonical defect transport](hall_supported_exchange.md) · [`check_hall_supported_exchange.py`](../../scripts/anchors/check_hall_supported_exchange.py)
- [Pivot coupling and fixed-capacity anchor chains](hall_pivot_coupling.md) · [`check_hall_pivot_coupling.py`](../../scripts/anchors/check_hall_pivot_coupling.py)
- [Fixed-capacity alternating closures and escape diagnostics](hall_fixed_capacity.md) · [`check_hall_fixed_capacity.py`](../../scripts/anchors/check_hall_fixed_capacity.py)
- [Deficiency-one Hall spans and exchange certificates](hall_deficiency_one.md) · [`hall_d1_check.cpp`](../../scripts/anchors/hall_d1_check.cpp)

## Further notes

- [Middle-anchor repair for three visits](adaptive_middle_repair.md) · [`check_adaptive_middle_repair.py`](../../scripts/anchors/check_adaptive_middle_repair.py) · [`check_fixed_count_threshold.py`](../../scripts/fixed_count/check_fixed_count_threshold.py)
- [Assigning dates to tasks of the same deadline in 3-Visits](class_dates.md) · [`check_class_dates.cpp`](../../scripts/anchors/check_class_dates.cpp)
- [Core rotations at deficiency one](hall_core_rotations.md) · [`hall_d1_check.cpp`](../../scripts/anchors/hall_d1_check.cpp)
- [Canonical Hall obstructions and middle-anchor augmenting chains](hall_exchange_progress.md) · [`hall_exchange_check.py`](../../scripts/anchors/hall_exchange_check.py)
- [Prefix normal form for deficiency-one Hall exchange](hall_prefix_normal_form.md) · [`hall_d1_check.cpp`](../../scripts/anchors/hall_d1_check.cpp)
- [When fractional block schedules use all the capacity](phase_prices.md) · [`check_phase_prices.py`](../../scripts/anchors/check_phase_prices.py) · [`check_block_lifting.py`](../../scripts/binary_bands/check_block_lifting.py)
- [Rounding on the daily calendar with four extra fractional visits per deadline](quota_rounding.md) · [`check_class_dates.cpp`](../../scripts/anchors/check_class_dates.cpp)
