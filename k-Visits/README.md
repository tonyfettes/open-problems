# Finite scheduling with k visits

[Proof dependencies](../PROOFS.md#general-visit-counts) · [Reproduction guide](../REPRODUCING.md) · `make check-k` from the repository root

Each task needs $k$ visits, with one visit per day. For task $i$, both the day of its first visit and the gap between consecutive visits are bounded by the positive integer $d_i$. Let $\theta_k$ be the supremum of the densities up to which every instance is feasible, where density is $\sum_i1/d_i$.

For all $k\ge11$, set $b_k=2k-(k\bmod 2)$. Then

$$
\theta_k=\frac56+\frac1{b_k}.
$$

Every instance of strictly smaller density is feasible. At the endpoint, the only infeasible deadline multiset is $(3,4,4,b_k)$. Consequently $k(\theta_k-5/6)$ converges to $1/2$. At $k=11$ the endpoint is $37/42$ and the exception is $(3,4,4,21)$. It admits ten visits. The [11-visit proof](notes/sharp_threshold/k_visits_11.md) extends the [12-visit theorem](notes/sharp_threshold/k_visits_12.md) with periodic schedules for bounded cores in $[7,83]$, $[9,99]$, $[11,119]$, $[13,278]$, and $[33,650]$, together with unbounded nine-period thresholds above minimum deadlines 66 and 118. The [13-visit certificate](notes/sharp_threshold/k_visits_13.md) also gives a periodic schedule for minimum deadline at least thirteen whenever the density after omitting one largest deadline is at most $131/150$. The [Lean 4 proof](../lean/README.md#classification-from-54-visits) covers $k\ge54$ and the [Agda proof](notes/sharp_threshold/k_visits_94.md) covers $k\ge94$.

For $3\le k\le10$, truncation gives the closed density guarantee $37/42$. The four-task family gives the upper bound $\min(1,5/6+1/b_k)$, sharpened to $19/20$ for $k=4$ and $207/220$ for $k=5$ by the [larger local obstruction cores](notes/obstruction_cores/obstruction_cores.md#finite-visit-consequences-and-open-questions). The same note gives a second obstruction at density $11/12$ for $k=6$ and an extremal conjecture for irreducible local insertion obstructions, verified through core size eight. At $k=10$ the interval is $[37/42,53/60]$, of width $1/420$. The [10-visit partial results](notes/ten_visits/k_visits_10.md) settle minimum deadlines 2 and 3 at $53/60$ (with $(3,4,4,20)$ the only exception in those branches), and give further pointwise and fewest-task reductions; they do not narrow the global interval. For $k=2$ the exact threshold is 1 and equality guarantees a schedule. The existing charts retain the four-task upper bounds: [Threshold chart](figures/threshold-bounds.png) · [Interactive chart](figures/threshold-bounds.html) · [Two-visit theorem](../2-Visits/density_one.md)

An independent public manuscript proves the same formula for $k\ge76$. For three visits, the [prefix scaling proof](../3-Visits/notes/density_bounds/prefix_scale.md) improves the closed lower bound to $19/20$. The charts above retain the earlier truncation bound. [External proofs, ranges, and reproducible certificates](notes/sharp_threshold/finite_threshold_sources.md)

## Research notes

- [Sharp thresholds from eleven visits onward](notes/sharp_threshold/README.md)
- [Ten visits at density 53/60](notes/ten_visits/README.md)
- [Local insertion obstructions](notes/obstruction_cores/README.md)

## Local obstruction cores

The [local insertion finiteness theorem](notes/obstruction_cores/local_core_37_42.md) bounds the size of irreducible cores at every fixed density ceiling $c<1$ by $O((1-c)^{-4})$. Exact native box replays exclude sizes 6 through 44 below density $37/42$; the analytic and integer reductions leave only $45\le m\le3304$ and minimum deadline between 10 and 635 for a possible counterexample to the weak core conjecture. The full extremal conjecture and its connection to global finite-visit infeasibility remain open. This is not an improvement of the global density lower bound.

## Formalizations

The repository is migrating its formal proofs from Agda to [Lean 4](../lean/README.md). The exact four-task criterion (`Feasible k [3, 4, 4, M] ↔ boundary k < M` for all $k\ge2$) and sharp upper bound $\theta_k\le5/6+1/b_k$ are formalized in [Lean 4](../lean/Pinwheel/KVisits/FourTask.lean) (`make check-lean`).

The [Lean 4 classification](../lean/Pinwheel/KVisits/Threshold.lean) holds for $k\ge54$. Its [Agda predecessor](agda/KVisits.agda) holds for $k\ge94$. For any rational $q$, `sharp_threshold` proves that all positive instances of density at most $q$ are feasible exactly when $q<5/6+1/b_k$. The theorem `below_threshold_packed` gives existence of a schedule using exactly days 1 through $kn$. The theorem `unique_obstruction` identifies the only infeasible multiset through the endpoint. See the [Lean dependency map](../lean/README.md#classification-from-54-visits).

For each $k\ge2$, the four-task family $(3,4,4,M)$ is feasible if and only if $M>b_k$. The criterion has a separate construction and infeasibility proof. For $2\le k<94$, all instances of density at most $5/6+1/188$ are feasible. For $k\ge\max(94,n)$ and positive integers $n$, the normalized threshold $k(\theta_k-5/6)$ differs from $1/2$ by strictly less than $1/n$. [Four-task criterion (Agda)](agda/KVisits/Four.agda) · [Bounds for all visit counts](agda/KVisits/AllK.agda) · [Limit and error bound](agda/KVisits/Limit.agda)

A schedule witness `Exact` contains the task sequence, a proof that its length is exactly $k n$, and proofs of the visit counts, first-visit deadlines, and gap constraints. Different tasks may have the same deadline. The formalization first proves window conditions on a stream of dates, then keeps the first $k$ visits of each task and closes the gaps. The maps `compact` and `expand` convert between the two representations. [Finite schedules and conversions](agda/KVisits/Compact.agda) · [Date windows](agda/KVisits/Model.agda)

Both sufficiency proofs take two infinite pinwheel theorems as explicit hypotheses in [Lean’s `PinwheelBounds`](../lean/Pinwheel/KVisits/Scale.lean) and Agda’s `Pinwheel` record. The first applies to positive integer deadlines and density at most $5/6$. The second applies when the minimum deadline is at least 4 and density is at most $17/20$. Their proofs are external to this repository. The four-task infeasibility proof is independent of both hypotheses. [Types of the hypotheses](agda/KVisits/Density.agda) · [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf) · [Fujiwara et al.'s theorem](https://arxiv.org/abs/2611.10624)

## Reproducing the results

Bundled certificate files (`.json` and `.txt.gz`) live in `k-Visits/data/sharp_threshold/`. See the [extension checks](notes/sharp_threshold/README.md#reproducing-the-extensions) for the proofs down to eleven visits. The commands below check the legacy Agda result and its Python companions (or run `make check-lean` from the repository root for Lean 4).

Run the commands below from this directory with Agda 2.6.4.1 and standard library 2.0 registered as `standard-library`. The Python checkers use only the standard library.

```sh
agda --safe --without-K -l standard-library -i agda agda/KVisits.agda
python3 -B scripts/sharp_threshold/verify_k_visits_theta.py
python3 -B scripts/sharp_threshold/verify_k_visits_sharp.py
python3 -B scripts/sharp_threshold/verify_k_visits_94.py
```

The first Python program recomputes the periodic templates and verifies their coverage for unbounded deadlines. The second exhausts both boundary cases for the four-task family for $2\le k\le19$ and replays the construction day by day. The third checks the new templates, density bounds, and finite state graph for the third prefix. [Template checker](scripts/sharp_threshold/verify_k_visits_theta.py) · [Four-task checker](scripts/sharp_threshold/verify_k_visits_sharp.py) · [Extension checker](scripts/sharp_threshold/verify_k_visits_94.py)
