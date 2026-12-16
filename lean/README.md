# Pinwheel (Lean 4)

Core Lean 4 definitions and foundational lemmas for finite and perpetual pinwheel scheduling.

## Build

```bash
cd lean && lake build && python3 scripts/lint.py
```

Zero external dependencies (pure Lean 4 core). `scripts/lint.py` enforces deterministic, zero-search proofs (forbids `grind`, `aesop`, `tauto`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, and `maxHeartbeats` / linter overrides).

## Modules

- `Pinwheel/Basic.lean`: Positive deadline instances (`AllPos`), sortedness (`Sorted`), and the sharp four-task boundary `boundary k = 2k - (k mod 2)`.
- `Pinwheel/Density.lean`: Exact rational density `density` (`∑ 1/d_i`), exact integer numerator/denominator representation (`densityNum`, `densityDen`), threshold `threshold k = 5/6 + 1/b_k`, permutation invariance, anti-monotonicity in deadlines, and equivalence `density ds ≤ 1 ↔ densityNum ds ≤ densityDen ds`.
- `Pinwheel/Schedule.lean`: Finite visit-date schedules (`ValidVisits`, `MixedSchedule`, `Schedule k`, `Feasible k`), quota/deadline monotonicity, permutation invariance, idle-day deletion, and the compaction theorem (`exists_compact_schedule`).
- `Pinwheel/Calendar.lean`: Calendar-word representation (`Calendar`), perpetual schedules (`PerpetualSchedule`, `PerpetualFeasible`), deadline monotonicity, permutation invariance, constructive truncation from perpetual to finite schedules (`PerpetualSchedule.toSchedule`), and finite-to-calendar conversion (`MixedSchedule.toCalendar`).
- `Pinwheel/TwoVisits/UpperBound.lean`: Classic 2-Visits upper bound (`θ₂ ≤ 1`): `d + 1` tasks of deadline `d` are infeasible for every `k ≥ 1`, yielding infeasible positive-deadline instances with density in `(1, r]` for every `r > 1`.
- `Pinwheel/TwoVisits/Calendar.lean`: Compact schedule bound, trailing-task reduction (`feasible_append_trailing`), and EDF/Hall calendar matching (`schedule_of_calendar_condition`).
- `Pinwheel/TwoVisits/Blocks.lean`: Maximal consecutive block structure (`Block`), rational floor/ceiling helpers, thin-block bound (`thin_block_bound`), and heavy-block proportional reservation (`heavy_block_reservation`).
- `Pinwheel/TwoVisits/DensityOne.lean`: Complete proof of the 2-Visits density-one theorem (`density_one : AllPos ds → density ds ≤ 1 → Feasible 2 ds`), closing `θ₂ = 1` with equality feasible.
- `Pinwheel/ThreeVisits/UpperBound.lean`: Fixed-count 3-Visits obstruction family `E_n = (n - 1, n^{n-2}, n + 1)` (`n ≥ 2`) with exact density `β_n = 1 + 2 / ((n - 1) n (n + 1))`, proving `¬ Feasible 3 (obstruction n)` and the sharp upper bound `θ₃ ≤ 1`.
- `Pinwheel/ThreeVisits/ExchangeCommon.lean`: Shared exchange primitives (`insertSorted`, `moveLastEarlier`, `compactOwner`, `IsTerminal`, `last_day_isTerminal`, `exists_earliest_terminal`, `pigeonhole_range`).
- `Pinwheel/ThreeVisits/SecondVisitExchange.lean`: Unconditional second-visit exchange theorem (`second_visit_exchange`): restoring a task's 2nd visit when `2 * T ≤ 3 * L + 1` (i.e. `T ≤ ⌈3L / 2⌉`).
- `Pinwheel/ThreeVisits/LastVisitExchange.lean`: Unconditional last-visit exchange theorem (`last_visit_exchange`: restoring a task's 3rd visit when `T ≤ 2 * L + 1`), `first_visit_append`, and the mixed-prefix reduction corollaries (`feasible_three_iff_mixed_prefix`, `feasible_three_of_density_one_of_prefix_empty`).
- `Pinwheel/ThreeVisits/MixedHorizon.lean`: Sharp three-row mixed-horizon theorem (`mixed_horizon`: `P(u) ≤ u` for all `u ≥ 3W` implies `Feasible 3 ds` with no density hypothesis), restoration induction (`restore_from_strict_threshold`, `restore_from_threshold`), and sharpness (`mixed_horizon_sharp`: `W` tasks of deadline `W` plus one of deadline `2W + 1` is infeasible).
- `Pinwheel/ThreeVisits/OuterPressure/` (`Defs`, `Bounds`, `Capacity`, `Claims`, `Calendar`, `LargeSurplus`, `OrdinaryOffsets`, `OrdinaryLists`, `Ordinary`, `Main`): Complete proof of the `outer_pressure` theorem (`D ≥ 7r`, at most `r` exceptions strictly below `2D`, density `≤ 1` implies `Feasible 3`).
- `Pinwheel/ThreeVisits/MixedPaths/` (`Defs`, `Prefix`, `Suffix`, `LargeA`, `Costs`, `CostsMain`, `Margins`, `CrossDeadline`, `InitCols`, `Paths`, `RealizeHelpers`, `RealizeOrd`, `Realize`, `Tail`, `Main`): Complete proof of the unrestricted `D ≥ 7r` common-deadline 3-Visits theorem (`Pinwheel.ThreeVisits.common_deadline_seven_r` and `Pinwheel.ThreeVisits.common_deadline_seven_r_general`: any instance of density `≤ 1` with minimum deadline `D ≥ 7r` and at least `D - r` tasks of deadline `D` is 3-visit feasible).
- `Pinwheel/ThreeVisits/ShiftedGuards/` (`Defs`, `Cuts`, `LargeA`, `Roles`, `ClosedPath`, `ListHelpers`, `Margins`, `Paths`, `CrossingsP0`, `CrossingsPos`, `OrdSteps`, `StepLayout`, `Steps`, `Common`, `Tail`, `Main`): Complete proof of the unrestricted `D ≥ 4r` common-deadline 3-Visits theorem (`Pinwheel.ThreeVisits.common_deadline_four_r` and `Pinwheel.ThreeVisits.common_deadline_four_r_general`: any instance of density `≤ 1` with minimum deadline `D ≥ 4r` and at least `D - r` tasks of deadline `D` is 3-visit feasible, covering every minimum occurring at least `3D/4` times).
- `Pinwheel/KVisits/FourTask.lean`: Exact four-task feasibility criterion (`Feasible k [3, 4, 4, M] ↔ boundary k < M` for all `k ≥ 2`) and the sharp `k`-Visits upper bound (`θ_k ≤ 5/6 + 1/b_k` via `(3, 4, 4, b_k)`).
