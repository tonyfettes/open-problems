# Finite scheduling with three visits

[Proof dependencies](../PROOFS.md#three-visits) · [Lean 4 formalization](../lean/README.md) · [Reproduction guide](../REPRODUCING.md) · `make check-3` from the repository root

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

## Status at a glance

| Result / regime | Guarantee or status | Proof & verification |
|---|---|---|
| **Upper bound** | $\theta_3 \le 1$ (obstruction family $E_n$ with $\rho \to 1^+$) | [Fixed-count threshold](notes/fixed_count/fixed_count_threshold.md) · [Lean 4](../lean/Pinwheel/ThreeVisits/UpperBound.lean) |
| **Universal density lower bound** | $\rho \le 19/20$ (inclusive, all minima) | [Prefix scaling](notes/density_bounds/prefix_scale.md) (integer box verifier, $\le 38$ tasks) |
| **Asymptotic density bound** | $\rho \le 1 - 8/a$ (analytic, no finite check) | [Wrapped rows](notes/fixed_count/wrapped_rows.md) |
| **Small minima** | Density 1 for $a \le 5$; global fewest-task counterexample needs $a \ge 15$ | [Small minima](notes/small_minima/README.md) · [Replay ledger](notes/small_minima/fixed_minimum_replay_status.md) |
| **Large minima** | Density 1 for $a \ge A$ ($A$ computable; numerical value open) | [Computable cutoff](notes/large_minimum/computable_large_minimum.md) |
| **Few distinct deadlines** | Density 1 for $\le 3$ distinct deadlines (arbitrary multiplicities) | [Three classes](notes/few_classes/three_classes.md) · [Two classes](notes/few_classes/two_classes.md) |
| **Distinct deadlines** | $\rho \le \log(71/25) > 1$ (allows bounded repetitions at density 1) | [Distinct returns](notes/density_bounds/distinct_returns.md) |
| **Common minimum deadline** | Density 1 when $m_D \ge 3D/4$ ($D \ge 4r$), arbitrary larger deadlines | [Shifted guards](notes/common_deadline/shifted_guards.md) · [Lean 4](../lean/Pinwheel/ThreeVisits/ShiftedGuards/Main.lean) |
| **Common deadline with few exceptions** | Density 1 for $\le 6$ exceptions or $m_D \ge D - 4$ ($D \ge 5$) | [Common deadline](notes/common_deadline/README.md) |
| **Narrow deadline bands** | Density 1 for $6N/7 \le d_i \le 8N/7$, $0.998N \le d_i \le 1.51N$, or $4d_N \le 5d_1+3$ | [Cumulative rows](notes/fixed_count/cumulative_rows.md) · [Near minimum](notes/fixed_count/near_minimum.md) · [Wrapped rows](notes/fixed_count/wrapped_rows.md) |
| **Mixed-horizon exchanges & base** | Exact 3rd/2nd-visit restoration and $T \le 3W$ (unconditional) | [Mixed horizon](notes/mixed_horizon/README.md) · [Lean 4](../lean/Pinwheel/ThreeVisits/MixedHorizon.lean) |
| **Mixed horizon beyond $3W$** | Density 1 for $T \le 3W+4$, $T \le (3+10^{-22})W$, and all $\{W,W+1\}$ triple bands | [Four extra days](notes/mixed_horizon/four_extra_days.md) · [Narrow horizon](notes/mixed_horizon/narrow_horizon.md) · [Adjacent complete](notes/mixed_horizon/adjacent_complete.md) |
| **Under audit** | Target linear mixed horizon $T \le (3+1/250{,}000)W$ | [Wide horizon](notes/mixed_horizon/wide_horizon.md) · [Section 7.1 repair](notes/mixed_horizon/wide_horizon_71.md) |
| **Active / open fronts** | Evaluate $A$ (shared polynomial radii), close $15 \le a < A$, Hall deficiency-1 escape, general offsets | [Large minimum](notes/large_minimum/README.md) · [Hall exchange](notes/hall_exchange/README.md) · [Offsets](notes/offsets/README.md) |

## How far is density one from settled?

Let $a$ be the minimum deadline and $N$ the task count.

1. **All instances.** Density one suffices for [$a\le5$](notes/small_minima/README.md) and for [$a\ge A$](notes/large_minimum/README.md). For each prescribed exact minimum $a$, a [linear search bound](notes/counterexamples/log_prefix.md#4-a-prescribed-exact-minimum) gives $N+8<50.404a$ in a fewest-task counterexample at that minimum. The cutoff $A$ is computable, but its numerical value has yet to be evaluated.
2. **A counterexample with globally fewest tasks.** The [finite reduction](notes/small_minima/fixed_minimum_decision.md) and [certificate replays](notes/small_minima/fixed_minimum_replay_status.md) leave $15\le a<A$ and [$N<\min(4.89a,4a+90)$](notes/counterexamples/prefix_retirement.md). The recorded search at $a=15$ is incomplete.
3. **Structure.** Every counterexample requires at least four distinct deadlines, some deadline occurring more than $a/34000$ times ([multiplicity bound](notes/density_bounds/band_gain.md) and [harmonic concentration](notes/quantitative/linear_concentration.md)), and surviving triple rank $8r+12>3N$ ([late dates](notes/mixed_horizon/spread_late_slots.md)). More [necessary conditions](notes/counterexamples/README.md) follow from the fixed-count and reservation constructions.

## Key results by theme

- **Fixed task counts and deadlines near $N$.** The [fixed-count conjecture](notes/fixed_count/README.md) asks for a stronger bound depending on $N$. It holds analytically for $\max d_i\le N+2$, $\min d_i\ge N-2$, and main cases of $\sum_{d_i<N}(N-d_i)/d_i\le1$ ([short load](notes/fixed_count/short_load.md)); with one deadline above $N$ there is an [exact test at arbitrary density](notes/fixed_count/single_long.md). Finite verification covers $2\le N\le30$ ([box counts](notes/fixed_count/box_counts.md)).
- **Count cuts at any day $D$.** Writing $N(t)$ for deadlines at most $t$, density one gives a schedule whenever $N(D)+N(\lfloor D/2\rfloor)\ge D-1$ ([tight horizon](notes/binary_bands/tight_horizon.md)), $N(D)+2N(\lfloor D/3\rfloor)\ge D-1$ ([third cut](notes/binary_bands/third_cut.md)), or the exact [six-row count](notes/binary_bands/six_rows.md) $N(D)+N(D/2)+N(D/3)=D-1$ with $6\mid D$ and group divisibility.
- **Common deadlines and fixed columns.** For minimum deadline $D$ of multiplicity $D-r$, [shifted guards](notes/common_deadline/shifted_guards.md) settle $D\ge4r$ for arbitrary larger deadlines (formalized in [Lean 4](../lean/Pinwheel/ThreeVisits/ShiftedGuards/Main.lean)). For maximum deadline $D$ occurring $D-r$ times, [multiple chains](notes/common_deadline/longest_chains.md) fix those columns for $D\ge30r$, with a separate [finite check](notes/anchors/longest_columns.md#3-finite-verification) through $D\le26$.
- **Large-minimum proof route and explicit radii.** [Concentration](notes/quantitative/README.md) restricts deadline patterns, the [two-band argument](notes/binary_bands/README.md) eliminates two populated bands, the [single-band reduction](notes/single_band/README.md) bounds exceptions, and [finite coverage](notes/large_minimum/computable_large_minimum.md) yields the cutoff $A$. Recent work replaces general real quantifier elimination with explicit polynomial radii: the [shared-radius proof](notes/large_minimum/slow_shared_radius.md) handles integral slow mass, and the [full single-band proof](notes/large_minimum/single_band_polynomial_radius.md) covers nonintegral profiles and combines both branches with the fast-prefix theorem (the global cutoff still involves iterated scales).
- **Hall deficiency-one exchange.** [Tightening one deadline](notes/hall_exchange/hall_minimum_step.md) reduces density one to escaping [prefix normal form](notes/hall_exchange/hall_prefix_normal_form.md) at Hall deficiency one; retained-pair exchange and the [monotone-defect frontier](notes/hall_exchange/hall_monotone_frontier.md) are under active investigation.

## Research notes directory

[External results and search notes](notes/external_results.md) include the December distinct-deadline hardness preprint and a density calculation for its reduction.

### Core bounds, small/large minima, and counterexamples
- [Universal density bounds](notes/density_bounds/README.md)
- [Small minima and exact search](notes/small_minima/README.md)
- [The computable cutoff and explicit radii](notes/large_minimum/README.md)
- [Restrictions on minimum counterexamples](notes/counterexamples/README.md)

### Structural constructions and reductions
- [Mixed-horizon reductions, exchanges, and adjacent triple bands](notes/mixed_horizon/README.md)
- [Few distinct deadline classes (two and three classes)](notes/few_classes/README.md)
- [Common deadline with exceptions](notes/common_deadline/README.md)
- [Fixed task counts and deadlines near the task count](notes/fixed_count/README.md)
- [Initially unavailable dates (positive offsets)](notes/offsets/README.md)
- [Middle visits, target orders, and fractional rounding](notes/anchors/README.md)
- [Hall deficiency-one exchange and anchor order obstructions](notes/hall_exchange/README.md)

### Band structure and concentration (large-minimum pipeline)
- [Quantitative concentration and band reductions](notes/quantitative/README.md)
- [Two populated bands in ratio 1 to 2](notes/binary_bands/README.md)
- [One populated band and exceptional tasks](notes/single_band/README.md)
- [Sparse secondary populations](notes/sparse_bands/README.md)
- [Two bands in ratio 2 to 3](notes/two_three/README.md)
- [Harmonic periods and three bands](notes/harmonic/README.md)

Reproduction commands are grouped by topic. The [shared calendar checkers](scripts/calendars/) import each other directly. The [search programs](scripts/search/) explore candidate instances; a search limit leaves a case unresolved.
