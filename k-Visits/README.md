# Finite scheduling with k visits

Each task needs $k$ visits, with one visit per day. For task $i$, both the day of its first visit and the gap between consecutive visits are bounded by the positive integer $d_i$. Let $\theta_k$ be the supremum of the densities up to which every instance is feasible, where density is $\sum_i1/d_i$.

For all $k\ge34$, set $b_k=2k-(k\bmod 2)$. Then

$$
\theta_k=\frac56+\frac1{b_k}.
$$

Every instance of strictly smaller density is feasible. At the endpoint, the only infeasible deadline multiset is $(3,4,4,b_k)$. Consequently $k(\theta_k-5/6)$ converges to $1/2$. The [computer-assisted proof for $k\ge34$](notes/k_visits_34.md) extends the [earlier $k\ge44$ argument](notes/k_visits_44.md) with a larger classification budget and a shorter schedule before the period-three task releases its slots. It uses the original [four-task obstruction](notes/k_visits_sharp.md). The separate [Agda proof for $k\ge94$](notes/k_visits_94.md) is unchanged.

An independent public manuscript proves the same formula for $k\ge76$. For three visits, the [separate density guarantee](../3-Visits/notes/density_13_15.md) is $13/15$. [External proofs, ranges, and reproducible certificates](notes/finite_threshold_sources.md)

## Agda theorems

The entry point `sharp-threshold` proves that for any rational $q$ and any $k\ge94$, all positive integer deadline lists of density at most $q$ are feasible if and only if $q<5/6+1/b_k$. The theorem `below-threshold` returns the actual finite sequence of tasks. The theorem `unique-obstruction` proves that the endpoint counterexample is unique up to permutation. [Top-level theorems](agda/KVisits.agda)

For each $k\ge2$, the four-task family $(3,4,4,M)$ is feasible if and only if $M>b_k$. The criterion has a separate construction and infeasibility proof. For $2\le k<94$, all instances of density at most $5/6+1/188$ are feasible. For $k\ge\max(94,n)$ and positive integers $n$, the normalized threshold $k(\theta_k-5/6)$ differs from $1/2$ by strictly less than $1/n$. [Four-task criterion](agda/KVisits/Four.agda) · [Bounds for all visit counts](agda/KVisits/AllK.agda) · [Limit and error bound](agda/KVisits/Limit.agda)

A schedule witness `Exact` contains the task sequence, a proof that its length is exactly $k n$, and proofs of the visit counts, first-visit deadlines, and gap constraints. Different tasks may have the same deadline. The formalization first proves window conditions on a stream of dates, then keeps the first $k$ visits of each task and closes the gaps. The maps `compact` and `expand` convert between the two representations. [Finite schedules and conversions](agda/KVisits/Compact.agda) · [Date windows](agda/KVisits/Model.agda)

The sufficiency proof uses two infinite pinwheel theorems from a published paper and a public preprint. The `Pinwheel` record takes them as explicit hypotheses. The first applies to positive integer deadlines and density at most $5/6$. The second applies when the minimum deadline is at least 4 and density is at most $17/20$. Their proofs are external to this repository. The four-task infeasibility proof is independent of both hypotheses. [Types of the hypotheses](agda/KVisits/Density.agda) · [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf) · [Fujiwara et al.'s theorem](https://arxiv.org/abs/2611.10624)

## Reproducing the results

For the extension to $k\ge34$, follow the [exact certificate replay instructions](notes/k_visits_34.md#reproduction). The commands below check the earlier Agda result and its Python companions.

Run the commands below from this directory with Agda 2.6.4.1 and standard library 2.0 registered as `standard-library`. The Python checkers use only the standard library.

```sh
agda --safe --without-K -l standard-library -i agda agda/KVisits.agda
python3 -B scripts/verify_k_visits_theta.py
python3 -B scripts/verify_k_visits_sharp.py
python3 -B scripts/verify_k_visits_94.py
```

The first Python program recomputes the periodic templates and verifies their coverage for unbounded deadlines. The second exhausts both boundary cases for the four-task family for $2\le k\le19$ and replays the construction day by day. The third checks the new templates, density bounds, and finite state graph for the third prefix. [Template checker](scripts/verify_k_visits_theta.py) · [Four-task checker](scripts/verify_k_visits_sharp.py) · [Extension checker](scripts/verify_k_visits_94.py)
