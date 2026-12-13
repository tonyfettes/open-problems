# Middle visits, Hall bounds and rounding

[3-Visits overview](../../README.md)

The order and block obstructions rule out two restrictions on anchor positions. Allowing interleaving gives a deficiency bound of $2q$ for $q$ deadline classes. The conjectured bound of one remains open.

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
