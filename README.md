# Pinwheel Scheduling

Density thresholds, constructive algorithms, computer-assisted certificates, and Lean 4 formal proofs for finite pinwheel scheduling ($k$-Visits) and its perpetual variant.

[Proof dependencies](PROOFS.md) · [Lean 4 formalization](lean/README.md) · [Reproduction guide](REPRODUCING.md) · `make check` · `make check-lean` · `make doctor`

## Repository layout

| Directory | Contents |
|---|---|
| [`lean/`](lean/README.md) | **Primary formalization (Lean 4, zero external dependencies).** Progressively replacing the legacy Agda proofs. |
| [`2-Visits/`](2-Visits/README.md) | Exact threshold $\theta_2=1$, polynomial-time solver, shorter-return strengthening, and legacy Agda proof. |
| [`3-Visits/`](3-Visits/README.md) | Open density-one conjecture ($19/20\le\theta_3\le1$): research notes, verification scripts, and search ledgers organized by topic. |
| [`k-Visits/`](k-Visits/README.md) | Sharp thresholds for $k\ge11$, bounds for $4\le k\le10$, separated certificate data in `k-Visits/data/`, and formal proofs in Lean 4 ($k\ge54$) and Agda ($k\ge94$). |
| [`Pinwheel/`](Pinwheel/README.md) | Perpetual pinwheel minimum-period density threshold survey and independent C++17 state-graph/SCC checker. |
| [`tools/`](tools/) | Link/reachability checker (`check_links.py`) and toolchain probe (`dependencies.py`). |

## Finite pinwheel scheduling

Task $i$ needs exactly $k$ visits. Its first visit must occur by day $d_i$, and consecutive visits to it must be at most $d_i$ days apart. Each day holds at most one visit. Deadlines are positive integers and may repeat.

How large can the density $\rho=\sum_i 1/d_i$ be while guaranteeing a schedule? Write $\theta_k$ for the supremum of such guarantees and $b_k=2k-(k\bmod 2)$.

| Visits | Best bounds recorded here | Formalization | Endpoint or open question |
|---|---|---|---|
| [2](2-Visits/README.md) | $\theta_2=1$ | [Lean 4](lean/Pinwheel/TwoVisits/DensityOne.lean) (complete) · [Legacy Agda](2-Visits/agda/TwoVisits.agda) | Equality is feasible. [Construction](2-Visits/density_one.md) |
| [3](3-Visits/README.md) | $19/20\le\theta_3\le1$ | [Lean 4](lean/README.md) (upper bound, exchanges, mixed horizon, $D\ge4r$) | Does density one suffice? [Prefix scaling](3-Visits/notes/density_bounds/prefix_scale.md) · [Remaining search](3-Visits/notes/small_minima/fixed_minimum_replay_status.md) |
| [4–5](k-Visits/notes/obstruction_cores/README.md) | $37/42\le\theta_4\le19/20$, $37/42\le\theta_5\le207/220$ | — | Larger obstruction cores improve the four-task bounds. |
| [6–9](k-Visits/README.md) | $37/42\le\theta_k\le5/6+1/b_k$ | [Lean 4 four-task upper bound](lean/Pinwheel/KVisits/FourTask.lean) | The upper bound comes from four tasks. |
| [10](k-Visits/notes/ten_visits/README.md) | $37/42\le\theta_{10}\le53/60$ | [Lean 4 four-task upper bound](lean/Pinwheel/KVisits/FourTask.lean) | The gap is $1/420$. |
| [11 and above](k-Visits/notes/sharp_threshold/README.md) | $\theta_k=5/6+1/b_k$ | [Four-task criterion](lean/Pinwheel/KVisits/FourTask.lean) · [Lean 4 classification ($k\ge54$)](lean/Pinwheel/KVisits/Threshold.lean) · [Legacy Agda ($k\ge94$)](k-Visits/agda/KVisits.agda) | Only $(3,4,4,b_k)$ fails at equality, up to permutation. |

The [three-visit obstruction family](3-Visits/notes/fixed_count/fixed_count_threshold.md) has densities approaching one from above, giving the upper bound for three visits ([Lean 4 proof](lean/Pinwheel/ThreeVisits/UpperBound.lean)).

The lower bound $37/42$ is inclusive for **3 through 10 visits**. Keep the first $k$ visits to each task in an [eleven-visit schedule](k-Visits/notes/sharp_threshold/k_visits_11.md) and close the gaps. The sole exception at eleven visits, $(3,4,4,21)$, admits ten visits.

## Formalization migration (Agda → Lean 4)

The repository is migrating all formal proofs from Agda (`2-Visits/agda/`, `k-Visits/agda/`) to pure zero-dependency Lean 4 ([`lean/`](lean/README.md), checked by `make check-lean`):

| Theorem / component | Legacy Agda | Lean 4 status |
|---|---|---|
| Core schedule, density, compaction, and perpetual truncation | Split across `2-Visits/agda/` and `k-Visits/agda/` | **Done** (`Pinwheel.Basic`, `Density`, `Schedule`, `Calendar`) |
| 2-Visits density-one & sharp upper bound ($\theta_2=1$) | `2-Visits/agda/TwoVisits.agda` | **Replaced** (`Pinwheel.TwoVisits.DensityOne`, `UpperBound`) |
| 3-Visits upper bound, exchanges, mixed horizon, $D\ge7r$, $D\ge4r$ | Not in Agda | **New in Lean 4** (`Pinwheel.ThreeVisits.*`) |
| $k$-Visits exact four-task criterion $(3,4,4,M)$ & upper bound | `k-Visits/agda/KVisits/Four.agda` | **Replaced** (`Pinwheel.KVisits.FourTask`) |
| $k$-Visits sufficiency classification under two perpetual hypotheses | `KVisits.agda` ($k\ge94$) | **Extended to $k\ge54$** ([Pinwheel.KVisits.Threshold](lean/Pinwheel/KVisits/Threshold.lean)) |

## Perpetual pinwheel scheduling

The [minimum-period density threshold survey](Pinwheel/README.md) records the refined conjecture, its confirmed counterexamples for exact minima 6–8, and an independent reachable-state/SCC checker (`make check-pinwheel`). It also derives minimum-period-specific finite-quota upper bounds from the verified idle budgets.

## Reading and verification

- [Two visits](2-Visits/README.md) includes a polynomial-time solver and both Lean 4 and legacy Agda proofs. [Earlier approaches](2-Visits/notes/README.md) study stronger restrictions on the schedules.
- [Three distinct deadlines](3-Visits/notes/few_classes/three_classes.md) permit three visits at density one with arbitrary multiplicities and deadline ratios.
- [Three visits](3-Visits/README.md) connects the large-minimum theorem to a finite search. The cutoff is computable and its numerical value remains unknown.
- [General visit counts](k-Visits/README.md) separates the computer-assisted proofs from the classifications in [Lean 4 for $k\ge54$](lean/Pinwheel/KVisits/Threshold.lean) and [Agda for $k\ge94$](k-Visits/agda/KVisits.agda). Both formalizations take two perpetual scheduling theorems as hypotheses.

Each project links to proof notes and reproduction commands. A finite experiment covers only the stated range unless a proof reduces the whole problem to those cases.
