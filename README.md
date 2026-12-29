# Pinwheel Scheduling

Density thresholds, constructive algorithms, and formal proofs for finite pinwheel scheduling (k-Visits) and its perpetual variant. The repository includes computer-assisted proofs, reproducible scheduling certificates, and Agda formalizations.

[Proof dependencies](PROOFS.md) · [Reproduction guide](REPRODUCING.md) · `make check` for quick checks · `make doctor` for dependencies

## Finite pinwheel scheduling

Task $i$ needs exactly $k$ visits. Its first visit must occur by day $d_i$, and consecutive visits to it must be at most $d_i$ days apart. Each day holds at most one visit. Deadlines are positive integers and may repeat.

How large can the density $\rho=\sum_i 1/d_i$ be while guaranteeing a schedule? Write $\theta_k$ for the supremum of such guarantees and $b_k=2k-(k\bmod 2)$.

| Visits | Best bounds recorded here | Endpoint or open question |
|---|---|---|
| [2](2-Visits/README.md) | $\theta_2=1$ | Equality is feasible. [Construction](2-Visits/density_one.md) · [Agda](2-Visits/agda/TwoVisits.agda) |
| [3](3-Visits/README.md) | $19/20\le\theta_3\le1$ | Does density one suffice? [Prefix scaling proof](3-Visits/notes/density_bounds/prefix_scale.md) · [Remaining search](3-Visits/notes/small_minima/fixed_minimum_replay_status.md) |
| [4–5](k-Visits/notes/obstruction_cores/README.md) | $37/42\le\theta_4\le19/20$ and $37/42\le\theta_5\le207/220$ | Larger obstruction cores improve the four-task bounds. |
| [6–9](k-Visits/README.md) | $37/42\le\theta_k\le5/6+1/b_k$ | The upper bound comes from four tasks. |
| [10](k-Visits/notes/ten_visits/README.md) | $37/42\le\theta_{10}\le53/60$ | The gap is $1/420$. |
| [11 and above](k-Visits/notes/sharp_threshold/README.md) | $\theta_k=5/6+1/b_k$ | Only $(3,4,4,b_k)$ fails at equality, up to permutation. |

The [three-visit obstruction family](3-Visits/notes/fixed_count/fixed_count_threshold.md) has densities approaching one from above, giving the upper bound for three visits.

The lower bound $37/42$ is inclusive for **3 through 10 visits**. Keep the first $k$ visits to each task in an [eleven-visit schedule](k-Visits/notes/sharp_threshold/k_visits_11.md) and close the gaps. The sole exception at eleven visits, $(3,4,4,21)$, admits ten visits.

## Perpetual pinwheel scheduling

The [minimum-period density threshold survey](Pinwheel/README.md) records the refined conjecture, its confirmed counterexamples for exact minima 6–8, and an independent reachable-state/SCC checker. It also derives minimum-period-specific finite-quota upper bounds from the verified idle budgets.

## Reading and verification

- [Two visits](2-Visits/README.md) includes a polynomial-time solver and a formal proof. The [earlier approaches](2-Visits/notes/README.md) study stronger restrictions on the schedules.
- [Three distinct deadlines](3-Visits/notes/anchors/three_classes.md) permit three visits at density one with arbitrary multiplicities and deadline ratios.
- [Three visits](3-Visits/README.md) connects the large-minimum theorem to a finite search. The cutoff is computable and its numerical value remains unknown.
- [General visit counts](k-Visits/README.md) separates the computer-assisted proofs from the [Agda result for $k\ge94$](k-Visits/agda/KVisits.agda), which takes two perpetual scheduling theorems as hypotheses.

Each project links to proof notes and reproduction commands. A finite experiment covers only the stated range unless a proof reduces the whole problem to those cases.
