# Pinwheel (Lean 4)

[Repository overview](../README.md) · [Proof dependencies](../PROOFS.md) · [Reproduction guide](../REPRODUCING.md)

Primary formalization of finite and perpetual pinwheel scheduling in pure Lean 4, progressively replacing the legacy Agda proofs (`2-Visits/agda/`, `k-Visits/agda/`).

## Build and lint

From the repository root:

```bash
make check-lean
```

Or directly inside `lean/`:

```bash
lake build && python3 scripts/lint.py
```

Zero external dependencies (pure Lean 4 core, toolchain pinned in [lean-toolchain](lean-toolchain)). [scripts/lint.py](scripts/lint.py) enforces deterministic, zero-search proofs (forbids `grind`, `aesop`, `tauto`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `partial`, and `maxHeartbeats` / linter overrides).

## Migration status from legacy Agda

| Result | Legacy Agda | Lean 4 module |
|---|---|---|
| Core definitions, rational density, compaction, perpetual truncation | `2-Visits/agda/`, `k-Visits/agda/` | **Done** (`Basic`, `Density`, `Schedule`, `Calendar`) |
| 2-Visits density-one & sharpness ($\theta_2 = 1$) | `2-Visits/agda/TwoVisits.agda` | **Done** (`TwoVisits/DensityOne.lean`, `TwoVisits/UpperBound.lean`) |
| $k$-Visits exact four-task criterion & upper bound | `k-Visits/agda/KVisits/Four.agda` | **Done** (`KVisits/FourTask.lean`) |
| $k$-Visits sufficiency classification | `k-Visits/agda/KVisits.agda` ($k\ge94$) | **Extended to $k\ge54$ under the same two perpetual hypotheses** ([KVisits/Threshold.lean](Pinwheel/KVisits/Threshold.lean)) |
| 3-Visits upper bound, exchanges, mixed horizon, $D \ge 7r$, $D \ge 4r$ | Not in Agda | **Done** (`ThreeVisits/*`) |

## Modules

### Core
- [Pinwheel/Basic.lean](Pinwheel/Basic.lean): Positive deadline instances (`AllPos`), sortedness (`Sorted`), and the sharp four-task boundary `boundary k = 2k - (k mod 2)`.
- [Pinwheel/Density.lean](Pinwheel/Density.lean): Exact rational density `density` ($\sum 1/d_i$), exact integer numerator/denominator representation (`densityNum`, `densityDen`), threshold `threshold k = 5/6 + 1/b_k`, permutation invariance, anti-monotonicity in deadlines, and equivalence `density ds ≤ 1 ↔ densityNum ds ≤ densityDen ds`.
- [Pinwheel/Schedule.lean](Pinwheel/Schedule.lean): Finite visit-date schedules (`ValidVisits`, `MixedSchedule`, `Schedule k`, `Feasible k`), quota/deadline monotonicity, permutation invariance, idle-day deletion, and the compaction theorem (`exists_compact_schedule`).
- [Pinwheel/Calendar.lean](Pinwheel/Calendar.lean): Calendar-word representation (`Calendar`), perpetual schedules (`PerpetualSchedule`, `PerpetualFeasible`), deadline monotonicity, permutation invariance, constructive truncation from perpetual to finite schedules (`PerpetualSchedule.toSchedule`), and finite-to-calendar conversion (`MixedSchedule.toCalendar`).

### Two visits (complete)
- [Pinwheel/TwoVisits/UpperBound.lean](Pinwheel/TwoVisits/UpperBound.lean): Classic 2-Visits upper bound ($\theta_2 \le 1$): `d + 1` tasks of deadline `d` are infeasible for every `k ≥ 1`, yielding infeasible positive-deadline instances with density in `(1, r]` for every `r > 1`.
- [Pinwheel/TwoVisits/Calendar.lean](Pinwheel/TwoVisits/Calendar.lean): Compact schedule bound, trailing-task reduction (`feasible_append_trailing`), and EDF/Hall calendar matching (`schedule_of_calendar_condition`).
- [Pinwheel/TwoVisits/Blocks.lean](Pinwheel/TwoVisits/Blocks.lean): Maximal consecutive block structure (`Block`), rational floor/ceiling helpers, thin-block bound (`thin_block_bound`), and heavy-block proportional reservation (`heavy_block_reservation`).
- [Pinwheel/TwoVisits/DensityOne.lean](Pinwheel/TwoVisits/DensityOne.lean): Complete proof of the 2-Visits density-one theorem (`density_one : AllPos ds → density ds ≤ 1 → Feasible 2 ds`), closing $\theta_2 = 1$ with equality feasible.

### Three visits
- [Pinwheel/ThreeVisits/UpperBound.lean](Pinwheel/ThreeVisits/UpperBound.lean): Fixed-count 3-Visits obstruction family `E_n = (n - 1, n^{n-2}, n + 1)` (`n ≥ 2`) with exact density $\beta_n = 1 + 2 / ((n - 1) n (n + 1))$, proving `¬ Feasible 3 (obstruction n)` and the sharp upper bound $\theta_3 \le 1$.
- [Pinwheel/ThreeVisits/ExchangeCommon.lean](Pinwheel/ThreeVisits/ExchangeCommon.lean): Shared exchange primitives (`insertSorted`, `moveLastEarlier`, `compactOwner`, `IsTerminal`, `last_day_isTerminal`, `exists_earliest_terminal`, `pigeonhole_range`).
- [Pinwheel/ThreeVisits/SecondVisitExchange.lean](Pinwheel/ThreeVisits/SecondVisitExchange.lean): Unconditional second-visit exchange theorem (`second_visit_exchange`): restoring a task's 2nd visit when `2 * T ≤ 3 * L + 1` (i.e. $T \le \lceil 3L / 2 \rceil$).
- [Pinwheel/ThreeVisits/LastVisitExchange.lean](Pinwheel/ThreeVisits/LastVisitExchange.lean): Unconditional last-visit exchange theorem (`last_visit_exchange`: restoring a task's 3rd visit when `T ≤ 2 * L + 1`), `first_visit_append`, and the mixed-prefix reduction corollaries (`feasible_three_iff_mixed_prefix`, `feasible_three_of_density_one_of_prefix_empty`).
- [Pinwheel/ThreeVisits/MixedHorizon.lean](Pinwheel/ThreeVisits/MixedHorizon.lean): Sharp three-row mixed-horizon theorem (`mixed_horizon`: `P(u) ≤ u` for all `u ≥ 3W` implies `Feasible 3 ds` with no density hypothesis), restoration induction (`restore_from_strict_threshold`, `restore_from_threshold`), and sharpness (`mixed_horizon_sharp`).
- `Pinwheel/ThreeVisits/OuterPressure/` (`Defs`, `Bounds`, `Capacity`, `Claims`, `Calendar`, `LargeSurplus`, `OrdinaryOffsets`, `OrdinaryLists`, `Ordinary`, [Main](Pinwheel/ThreeVisits/OuterPressure/Main.lean)): Complete proof of the `outer_pressure` theorem ($D \ge 7r$, at most $r$ exceptions strictly below $2D$, density $\le 1$ implies `Feasible 3`).
- `Pinwheel/ThreeVisits/MixedPaths/` (`Defs`, `Prefix`, `Suffix`, `LargeA`, `Costs`, `CostsMain`, `Margins`, `CrossDeadline`, `InitCols`, `Paths`, `RealizeHelpers`, `RealizeOrd`, `Realize`, `Tail`, [Main](Pinwheel/ThreeVisits/MixedPaths/Main.lean)): Complete proof of the unrestricted $D \ge 7r$ common-deadline 3-Visits theorem (`common_deadline_seven_r`, `common_deadline_seven_r_general`).
- `Pinwheel/ThreeVisits/ShiftedGuards/` (`Defs`, `Cuts`, `LargeA`, `Roles`, `ClosedPath`, `ListHelpers`, `Margins`, `Paths`, `CrossingsP0`, `CrossingsPos`, `OrdSteps`, `StepLayout`, `Steps`, `Common`, `Tail`, [Main](Pinwheel/ThreeVisits/ShiftedGuards/Main.lean)): Complete proof of the unrestricted $D \ge 4r$ common-deadline 3-Visits theorem (`common_deadline_four_r`, `common_deadline_four_r_general`), covering every minimum occurring at least $3D/4$ times.

### General visit counts ($k$-Visits)
- [Pinwheel/KVisits/FourTask.lean](Pinwheel/KVisits/FourTask.lean): Exact four-task feasibility criterion (`Feasible k [3, 4, 4, M] ↔ boundary k < M` for all `k ≥ 2`) and the sharp $k$-Visits upper bound ($\theta_k \le 5/6 + 1/b_k$ via `(3, 4, 4, b_k)`).

### Classification from 54 visits

[Threshold](Pinwheel/KVisits/Threshold.lean) exports the following results in `Pinwheel.KVisits` for $k\ge54$. Write $C_k=5/6+1/b_k$.

| Agda entry point | Lean theorem | Statement for positive deadlines |
|---|---|---|
| `below-threshold` | `below_threshold`, `below_threshold_packed` | Density $< C_k$ implies feasibility. A packed schedule uses exactly days $1,\ldots,kn$. |
| `sharp-threshold` | `sharp_threshold` | For rational $q$, all lists of density $\le q$ are feasible iff $q<C_k$. |
| `unique-obstruction` | `unique_obstruction` | At density $\le C_k$, infeasibility is equivalent to being a permutation of $[3,4,4,b_k]$. |

Each takes [`PinwheelBounds`](Pinwheel/KVisits/Scale.lean) explicitly. Its fields give `PerpetualFeasible` at density $\le5/6$ for positive deadlines and at density $\le17/20$ when every deadline is at least four. The converse bound `guarantee_lt` uses only [FourTask](Pinwheel/KVisits/FourTask.lean) and holds for $k\ge2$.

#### Proof dependencies

`classification` sorts once and uses `allPos_perm`, `density_perm` and `feasible_perm` to transport the result. For a sorted list, `sorted_endpoint` splits as follows.

| Sorted prefix | Proof |
|---|---|
| $[2,3]$ or $[3,4,4]$ | [Tail](Pinwheel/KVisits/Tail.lean) subtracts $5/6$. [Scale](Pinwheel/KVisits/Scale.lean) sets $m=\lfloor k/2\rfloor$ and gap $m-4$. If the first tail deadline is below $7m$, every further deadline exceeds $9m$. [Pair](Pinwheel/KVisits/Pair.lean) and [FourTask](Pinwheel/KVisits/FourTask.lean) decide whether the first task can join the core. Only the triple fails at $b_k$, where no further positive task fits. |
| $[3,4,7,9]$ | [Exceptional](Pinwheel/KVisits/Exceptional.lean) rotates ABDABC so that task A occupies multiples of three. After its first $k$ visits the tail uses the released positions. |
| All other prefixes | [Isolation](Pinwheel/KVisits/Isolation.lean) bounds density by $C_{54}=91/108$. For minimum 2 or 3, [IsolationTable](Pinwheel/KVisits/IsolationTable.lean) applies [IsolationRules](Pinwheel/KVisits/IsolationRules.lean). For minimum at least 4, the second perpetual bound applies directly. Truncation gives $k$ visits. |

[Append](Pinwheel/KVisits/Append.lean) compacts a feasible prefix into at most $L$ days and shifts the schedule for deadlines $d-L$ forward by $L$ days. [Template](Pinwheel/KVisits/Template.lean) instead counts free slots in every window of a periodic reservation word. Both use `compressed_density` from Scale. The isolation table contains 24 reservation patterns, 83 periodic leaves, 31 interval exclusions, 84 splits and three excluded prefixes. Each leaf checks every phase, the ratio bounds and the exact rational budget with `decide +kernel`. The [Agda table](../k-Visits/agda/KVisits/IsolationTable.agda) stores the denominator minus one. Lean stores the denominator itself.

#### What changes below 94

The [44-visit argument](../k-Visits/notes/sharp_threshold/k_visits_44.md) motivates releasing the slots of task A. In Lean, the virtual deadline for a tail task is $f(d)=\lfloor d/3\rfloor-k$. Virtual date $u$ maps to day $3(k+u)$. At $k=54$ the tail budget is $1/108-1/252=1/189$. For $54\le k<126$ the four bands in `release_ratio` bound $d$ below by 189, 216, 276 and 408 starting at quotas 54, 59, 66 and 78 respectively. Thus $d\le64 f(d)$ and the virtual density is at most $64/189<5/6$. For $k\ge126$ no nonempty tail fits.

The isolation proof reuses periodic words from the [30](../k-Visits/data/sharp_threshold/k_visits_30_certificate.json) and [44](../k-Visits/data/sharp_threshold/k_visits_44_supplement.json) visit data, with the 19-day word `AABCADFABEAFCABDA*E` for $[3,7,10,10,10,16]$. All data needed by Lean are embedded and checked in the table. At $k=53$, $C_{53}=59/70$ admits the additional prefixes $[2,5,7]$ and $[3,4,7,15,20]$ with no residual budget. Extending the proof requires handling these equality cases.

Lean uses existence of visit dates. `feasible_iff_packed` connects this to the exact horizon using [compaction](Pinwheel/Schedule.lean), the [last-day bound](Pinwheel/TwoVisits/Calendar.lean) and [coverage of every compact day](Pinwheel/ThreeVisits/ExchangeCommon.lean). Agda retains its word-valued witness and the separate all-quota, limit and isolation-radius results.
