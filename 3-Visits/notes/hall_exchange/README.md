# Hall deficiency-one exchange and anchor order obstructions

[3-Visits overview](../../README.md)

This directory tracks the Hall-deficiency approach to the general three-visit density-one conjecture: reducing feasibility to escaping Hall deficiency one from a normalized partial calendar, together with initialization bounds, order obstructions, and retained-pair / monotone-defect exchange experiments.

## Entry reductions (open boundary)

- [One missing visit at the first infeasible tightening](hall_minimum_step.md) reduces density one to unrestricted deficiency-one exchange, independently of supported initialization. [Verification](../../scripts/hall_exchange/check_hall_minimum_step.py)
- [Prefix normal form for deficiency-one Hall exchange](hall_prefix_normal_form.md) normalizes the deficiency-one state left by the minimum-step lemma. [Checker](../../scripts/hall_exchange/hall_d1_check.cpp)

## Retained-pair exchange and monotone-defect frontier (active branch)

- [One-defect calendars and two-label preparation](hall_vacancy_transport.md) develops direct initialization after tightening, terminal-hole normalization, and fixed-pair rematching. [C++ verifier](../../scripts/hall_exchange/check_hall_vacancy_transport.cpp) · [Regressions](../../scripts/hall_exchange/check_hall_vacancy_regressions.py)
- [Retained-pair exchange: physical Hall cores and defect transport](hall_retained_date_exchange.md) analyzes the physical Hall core, colored-path criterion, and monotone-defect conjecture. [Retained dates](../../scripts/hall_exchange/check_hall_retained_dates.cpp) · [Monotone defect](../../scripts/hall_exchange/check_hall_monotone_defect.cpp)
- [Monotone defect: a prefix-background frontier and the minimum-class promotion lemma](hall_monotone_frontier.md) proves the prefix-background criterion and legal-pair improvement lemma, and verifies four-task cases. [Frontier](../../scripts/hall_exchange/check_hall_monotone_frontier.cpp) · [Legal pairs](../../scripts/hall_exchange/check_hall_monotone_legal_pairs.cpp) · [Prefix](../../scripts/hall_exchange/check_hall_monotone_prefix.py) · [Promotion](../../scripts/hall_exchange/check_hall_monotone_promotion.py)
- [Two donors at the first strict transfer](hall_first_promotion.md) covers all tightening starts with $a-m\ge5$, including the exceptional first two waits. It gives a choice passing the shorter-task packing test. [Independent search and trace](../../scripts/hall_exchange/check_hall_first_promotion.py)
- [Two strict promotions](hall_second_promotion.md) proves a hole transport theorem, a multiplicity obstruction at the sorted deadline boundary, and the full two-rise statement for relaxed round robins. The general case is open. [Hole transports](../../scripts/hall_exchange/check_hall_hole_sweep.py) · [Two rises](../../scripts/hall_exchange/check_hall_second_promotion.py)
- [Equal donors and completion at the sorted deadline boundary](hall_equal_donors.md) gives monotone repairs at $D=n+2m-1$ for $m\ge2$ or a common longer deadline, plus sufficient tests below the boundary. [Constructive replay and independent hole search](../../scripts/hall_exchange/check_hall_equal_donors.py)
- [One short task and mixed deadlines](hall_one_short.md) completes the remaining $m=1$, $x>1$ case at $D=n+2m-1$. Together the two results give monotone completion at equality with at most one strict transfer, which can be necessary. [Trace replay and tail enumeration](../../scripts/hall_exchange/check_hall_one_short.py)
- [One below the sorted boundary](hall_penultimate.md) gives a monotone repair at $D=n+2m-2$ for $m\ge3$ and a subset of $m=2$, with at most one strict increase and five equal transfers. [Constructive replay](../../scripts/hall_exchange/check_hall_penultimate.py)
- [Two short tasks one below the sorted boundary](hall_two_short.md) completes $m=2$ at $D=n+2m-2$ and shortens the final shift for all $m\ge2$ to give at most one strict increase and one equal transfer. [Trace replay and regression checks](../../scripts/hall_exchange/check_hall_two_short.py)
- [One short task at $D=n$ with a single longer helper](hall_single_helper.md) gives a sharp one-strict-increase bound and at most two equal transfers when exactly one long deadline exceeds $D$. [Trace replay](../../scripts/hall_exchange/check_hall_single_helper.py)
- [One short task at $D=n$ with long deadlines $D,D+1$](hall_unit_helpers.md) uses two equal-deadline helpers to complete with at most ten transfers, at most two strict. Multiple helpers including a deadline above $D+1$ remain open in general. [Trace replay](../../scripts/hall_exchange/check_hall_unit_helpers.py)
- [Induction on the tail hole](hall_delta_induction.md) covers every $k=n+2m-D\ge2$ with $3(m-k)\ge k+1$ and $a-m\ge2k+3$, for arbitrary long deadlines under density at most one. One strict transfer suffices, with no equal transfers. [Trace replay](../../scripts/hall_exchange/check_hall_delta_induction.py)
- [Saturation at $D=2a$ and $\Delta=m$](hall_saturated.md) proves that for $m\ge2$, $a>m$ and all $2(a-m)$ long deadlines equal to $2a$, short rows in every completion are periodic. Repair needs exactly zero or one transfer according to the residues of the deficient pair, always within the short class. [Trace replay and small exhaustive check](../../scripts/hall_exchange/check_hall_saturated.py)
- [One longer deadline at $D=2a$, $\Delta=m$](hall_saturated_helper.md) proves a sharp uniform bound of one equal transfer with no strict transfers when $m\ge2$, $a-m\ge4$ and one long deadline exceeds $2a$. [Trace replay](../../scripts/hall_exchange/check_hall_saturated_helper.py)
- [Induction on missing long rows](hall_missing_induction.md) allows arbitrary long deadlines at least $2a$ on the slice $D=2a$, $\Delta=m$, for $m\ge2$ and $a>m$. Each step either removes one missing long row without a transfer or finishes. The full repair uses no strict transfers and at most one equal transfer, with none needed for congruent pairs. [Trace replay and small exhaustive check](../../scripts/hall_exchange/check_hall_missing_induction.py)
- [One spare prefix date](hall_prefix_slack.md) proves zero-transfer repair with the original deficient pair fixed for $m\ge1$, $a\le n\le2a-m-1$ and every long deadline at least $2a$. This includes $D=2a$, $\Delta=m-1$. [Trace replay and small exhaustive checks](../../scripts/hall_exchange/check_hall_prefix_slack.py)

## Middle-anchor initialization and order obstructions

- [Compact fractional phase calendars and middle-anchor initialization](hall_compressed_phases.md) · [`check_hall_compressed_phases.py`](../../scripts/hall_exchange/check_hall_compressed_phases.py)
- [Counterexample to ordered compact-phase initialization](hall_anchor_order_obstructions.md) · [`check_ordered_anchor_counterexample.js`](../../scripts/hall_exchange/check_ordered_anchor_counterexample.js) · [`check_shortest_block_obstruction.js`](../../scripts/hall_exchange/check_shortest_block_obstruction.js)
- [Quadratic order violations are necessary in the replicated anchor family](hall_anchor_inversions.md) · [`check_scaled_anchor_inversion_bound.js`](../../scripts/hall_exchange/check_scaled_anchor_inversion_bound.js) · [`check_scaled_ordered_anchor_upper.js`](../../scripts/hall_exchange/check_scaled_ordered_anchor_upper.js)
- [One circular block per deadline still forces unbounded anchor deficiency](hall_anchor_blocks.md) · [`check_circular_deadline_block_obstruction.js`](../../scripts/hall_exchange/check_circular_deadline_block_obstruction.js) · [`check_circular_deadline_block_obstruction_small.js`](../../scripts/hall_exchange/check_circular_deadline_block_obstruction_small.js)
- [Phase-stratum rounding: a uniform bound in the number of deadline classes](hall_stratified_initialization.md) · [`check_hall_stratified_initialization.py`](../../scripts/hall_exchange/check_hall_stratified_initialization.py)

## Supported-anchor plateaus, pivot coupling, and Hall spans

- [Supported-anchor plateaus and canonical defect transport](hall_supported_exchange.md) · [`check_hall_supported_exchange.py`](../../scripts/hall_exchange/check_hall_supported_exchange.py) · [Case fixture](../../data/hall_exchange/hall_supported_exchange_cases.json)
- [Pivot coupling and fixed-capacity anchor chains](hall_pivot_coupling.md) · [`check_hall_pivot_coupling.py`](../../scripts/hall_exchange/check_hall_pivot_coupling.py)
- [Fixed-capacity alternating closures and escape diagnostics](hall_fixed_capacity.md) · [`check_hall_fixed_capacity.py`](../../scripts/hall_exchange/check_hall_fixed_capacity.py)
- [Deficiency-one Hall spans and exchange certificates](hall_deficiency_one.md) · [`hall_d1_check.cpp`](../../scripts/hall_exchange/hall_d1_check.cpp) · [Results (`n ≤ 4`)](../../data/hall_exchange/hall_d1_results.txt) · [Results (`n = 5`)](../../data/hall_exchange/hall_d1_results_n5.txt)
- [Core rotations at deficiency one](hall_core_rotations.md) · [`hall_d1_check.cpp`](../../scripts/hall_exchange/hall_d1_check.cpp)
- [Canonical Hall obstructions and middle-anchor augmenting chains](hall_exchange_progress.md) · [`hall_exchange_check.py`](../../scripts/hall_exchange/hall_exchange_check.py)
