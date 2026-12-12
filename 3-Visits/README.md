# Finite scheduling with three visits

[Proof dependencies](../PROOFS.md#three-visits) · [Reproduction guide](../REPRODUCING.md) · `make check-3` from the repository root

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

**The inclusive guarantee is $37/42$.** Truncate the [eleven-visit schedules](../k-Visits/notes/sharp_threshold/k_visits_11.md) to three visits and close the gaps. The endpoint exception $(3,4,4,21)$ admits ten visits. The [independent $13/15$ argument](notes/density_bounds/density_13_15.md) uses a perpetual scheduling theorem.

## How far is density one from settled?

Let $a$ be the minimum deadline and $N$ the task count.

1. **All instances.** Density one suffices for [$a\le5$](notes/small_minima/README.md) and for [$a\ge A$](notes/large_minimum/README.md). The cutoff $A$ is computable. Its numerical value has yet to be evaluated.
2. **A counterexample with globally fewest tasks.** The [finite reduction](notes/small_minima/fixed_minimum_decision.md) and [certificate replays](notes/small_minima/fixed_minimum_replay_status.md) leave $15\le a<A$ and $N<6.855a$. The recorded search at $a=15$ is incomplete.
3. **A smaller target.** At density $9/10$, [a separate reduction](notes/density_bounds/density_09_reduction.md) confines a smallest counterexample to $6\le a\le148$. The general $9/10$ guarantee remains open.

The [common-deadline constructions](notes/common_deadline/README.md) cover up to six exceptions or at least $D-4$ copies of a deadline $D\ge5$. The [fixed-count conjecture](notes/fixed_count/README.md) asks for a stronger bound depending on $N$. Exact enumeration covers $2\le N\le9$.

## Proof route for large minima

[Concentration](notes/quantitative/README.md) reduces the possible deadline patterns. The [two-band argument](notes/binary_bands/README.md) eliminates two populated bands. The [single-band reduction](notes/single_band/README.md) bounds the remaining exceptions, and [finite coverage](notes/large_minimum/computable_large_minimum.md) yields the cutoff.

## Research notes

- [Universal density bounds](notes/density_bounds/README.md)
- [Small minima and exact search](notes/small_minima/README.md)
- [The computable cutoff](notes/large_minimum/README.md)
- [Restrictions on minimum counterexamples](notes/counterexamples/README.md)
- [Fixed task counts and deadlines near the task count](notes/fixed_count/README.md)
- [A common deadline with exceptions](notes/common_deadline/README.md)
- [Middle visits, Hall bounds and rounding](notes/anchors/README.md)
- [Quantitative concentration and band reductions](notes/quantitative/README.md)
- [Two populated bands in ratio 1 to 2](notes/binary_bands/README.md)
- [One populated band and exceptional tasks](notes/single_band/README.md)
- [Sparse secondary populations](notes/sparse_bands/README.md)
- [Two bands in ratio 2 to 3](notes/two_three/README.md)
- [Harmonic periods and three bands](notes/harmonic/README.md)

Reproduction commands are grouped by topic. The [shared calendar checkers](scripts/calendars/) import each other directly. The [search programs](scripts/search/) explore candidate instances. A search limit leaves a case unresolved.
