# Middle visits, target orders, and fractional rounding

[3-Visits overview](../../README.md)

This directory covers middle-anchor repair, reservation displacement, target-order constructions, fixed-column bounds for the longest class, and fractional rounding analyses. Related topics split into their own directories: [mixed-horizon reductions](../mixed_horizon/README.md), [Hall deficiency-one exchange](../hall_exchange/README.md), [two and three deadline classes](../few_classes/README.md), and [positive offsets](../offsets/README.md).

## Target orders, tight pairs, and fixed columns

- [Sorting equally spaced targets](target_order.md) works through maximum deadline $n+1$; requiring all first targets to be nonnegative can fail at every $n\ge5$. [Constructors](../../scripts/anchors/check_target_families.py) · [Order search](../../scripts/anchors/check_target_order.cpp)
- [Reserving two visits exactly one deadline apart](tight_pairs.md) gives a prefix completion rule, a construction for maximum deadline $n+1$, and a finite check of the fixed-count conjecture through $n=15$. [Verification](../../scripts/anchors/check_tight_pairs.cpp)
- [Fixing the longest class](longest_columns.md) holds for $D\le26$ by finite verification and for [sufficiently many copies](../common_deadline/longest_chains.md) by construction. Even spacing can force all but two columns to change. [Search](../../scripts/anchors/check_longest_columns.cpp) · [Spacing and path checks](../../scripts/anchors/check_column_paths.py)
- [Sharp displacement from the latest reservation set](latest_reservations.md) forces a linear number of changed dates and quadratic total movement, even with arbitrary reassignment. [Verification](../../scripts/anchors/check_latest_reservations.py)
- [Middle-anchor repair for three visits](adaptive_middle_repair.md) · [`check_adaptive_middle_repair.py`](../../scripts/anchors/check_adaptive_middle_repair.py) · [`check_fixed_count_threshold.py`](../../scripts/fixed_count/check_fixed_count_threshold.py)

## Fractional calendars and rounding

- [Half-integral exact pairs](fractional_exact_pairs.md) exist on infeasible profiles approaching density one from above. [Checks](../../scripts/anchors/check_fractional_exact_pairs.py)
- [Averaged Hall inequalities within one deficiency-one component](fractional_pair_obstruction.md) can all hold for an infeasible instance just above density one. [Verification](../../scripts/anchors/check_fractional_pair_obstruction.py)
- [A fractional completion can certify a bad first visit](fractional_prefix.md) even at density one with arbitrarily large minimum deadline. [Verification](../../scripts/anchors/check_fractional_prefix.py)
- [When fractional block schedules use all the capacity](phase_prices.md) · [`check_phase_prices.py`](../../scripts/anchors/check_phase_prices.py) · [`check_block_lifting.py`](../../scripts/binary_bands/check_block_lifting.py)
- [Rounding on the daily calendar with four extra fractional visits per deadline](quota_rounding.md) · [`check_class_dates.cpp`](../../scripts/few_classes/check_class_dates.cpp) · [`check_paired_rounding.py`](../../scripts/anchors/check_paired_rounding.py)
- See also [counting all future visits due](../counterexamples/future_demand.md).
