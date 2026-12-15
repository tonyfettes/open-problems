# Finite scheduling with three visits

[Proof dependencies](../PROOFS.md#three-visits) · [Reproduction guide](../REPRODUCING.md) · `make check-3` from the repository root

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

**Up to three distinct deadlines.** [Density one suffices](notes/anchors/three_classes.md) for every minimum and arbitrary multiplicities. The proof uses a periodic class, difference inequalities for the other two classes and a separate construction when the initial capacity is tight. For [two classes](notes/anchors/two_classes.md) there is an exact test even above density one.

**A count at any day.** Write $N(t)$ for the number of deadlines at most $t$. At density at most one, [two chains and a cut](notes/binary_bands/tight_horizon.md) give a schedule whenever $N(D)+N(\lfloor D/2\rfloor)\ge D-1$ at some integer $D\ge2$. [Three rows per period](notes/binary_bands/third_cut.md) also cover $N(D)+2N(\lfloor D/3\rfloor)\ge D-1$. [Six rows](notes/binary_bands/six_rows.md) cover the mixed count $N(D)+N(D/2)+N(D/3)=D-1$ when $6\mid D$, the fastest group has even size and the middle group has size divisible by three. The tests allow arbitrarily many later deadlines.

**Universal guarantee.** [Prefix scaling](notes/density_bounds/prefix_scale.md) proves the inclusive bound $19/20$. The argument reduces arbitrary task counts to two finite tests with at most 38 tasks and maximum deadline 111. An independent integer verifier checks all boxes against explicit schedules. The proof applies to arbitrary minima. The analytic [prefix rounding argument](notes/density_bounds/ten.md) gives $\rho\le1-10/a$ for minimum deadline $a$, including $99/100$ for $a\ge1000$.

## How far is density one from settled?

Let $a$ be the minimum deadline and $N$ the task count.

1. **All instances.** Density one suffices for [$a\le5$](notes/small_minima/README.md) and for [$a\ge A$](notes/large_minimum/README.md). For each prescribed exact minimum $a$, a [linear search bound](notes/counterexamples/log_prefix.md#4-a-prescribed-exact-minimum) gives $N+10<61.604a$ in a fewest-task counterexample at that minimum. The cutoff $A$ is computable. Its numerical value has yet to be evaluated.
2. **A counterexample with globally fewest tasks.** The [finite reduction](notes/small_minima/fixed_minimum_decision.md) and [certificate replays](notes/small_minima/fixed_minimum_replay_status.md) leave $15\le a<A$ and [$N<\min(4.89a,4a+90)$](notes/counterexamples/prefix_retirement.md). The recorded search at $a=15$ is incomplete.
3. **Structure.** Every counterexample would require at least four distinct deadlines and some deadline occurring more than $a/34000$ times. The [multiplicity bound](notes/density_bounds/band_gain.md) and [harmonic concentration estimate](notes/quantitative/linear_concentration.md) apply at every minimum. [Distinct deadlines](notes/density_bounds/distinct_returns.md) are fully settled. More [necessary conditions](notes/counterexamples/README.md) follow from the fixed-count and reservation constructions.

With [distinct deadlines](notes/density_bounds/distinct_returns.md) the guarantee reaches $\log(71/25)>1$. At density one the same proof allows repetitions if every interval of $k$ consecutive integers contains at most $k+\lfloor a/16\rfloor$ tasks.

The [cumulative row construction](notes/fixed_count/cumulative_rows.md) covers every density-one instance with all deadlines between $6N/7$ and $8N/7$. It allows arbitrary repetitions and a number of distinct deadlines growing with $N$. [One extra opening visit](notes/fixed_count/extra_opening.md) extends coverage to $d_N/d_1\le6/5$.

If at least $3D/4$ tasks have the minimum deadline $D$ and all deadlines are at most $2D$, [paths of pairs](notes/common_deadline/slow_pairs.md) give a schedule. When the minimum occurs at least $6D/7$ times and every other deadline is at least $2D$, [inserting a middle row](notes/common_deadline/middle_row.md) into a two-visit schedule suffices. These tests address separate ranges for the other deadlines.

For maximum deadline $D$ occurring $D-r$ times, [multiple chains](notes/common_deadline/longest_chains.md) allow all these tasks to stay in fixed columns if $D\ge30r$ or $N(D)+N(\lfloor D/2\rfloor)+N(\lfloor D/3\rfloor)=D$. A [separate finite check](notes/anchors/longest_columns.md#3-finite-verification) gives fixed columns for every $D\le26$.

The [common-deadline constructions](notes/common_deadline/README.md) cover up to six exceptions or at least $D-4$ copies of a deadline $D\ge5$. The [fixed-count conjecture](notes/fixed_count/README.md) asks for a stronger bound depending on $N$. For arbitrary $N\ge3$ this stronger bound holds whenever [$\max d_i\le N+2$](notes/fixed_count/maximum_plus_two.md) or [$\min d_i\ge N-2$](notes/fixed_count/minimum_minus_two.md). In particular it holds for any six consecutive deadlines. The [exact-pair computation](notes/anchors/tight_pairs.md#finite-fixed-count-verification) covers $2\le N\le15$. An independent [box computation](notes/fixed_count/box_counts.md) covers $2\le N\le30$.

[Restoring third visits](notes/anchors/last_visit_exchange.md) gives an exact reduction for any minimum. Sort the deadlines and take the last rank $r$ with $2d_r+2<2n+r$, or zero if none. It suffices to give three visits to the first $r$ tasks and two to the rest. The reduction needs no density bound. At density at most one, [placing the late visits](notes/anchors/spread_late_slots.md) shows that $8r+12\le3n$ reduces feasibility to the first $r$ tasks alone. A globally fewest-task counterexample must therefore have $8r+12>3n$. [Restoring second visits](notes/anchors/second_visit_exchange.md) also permits a single sorted list of three bounds that can shorten the demands to zero, one, two or three visits. If the resulting size is at most three times the minimum deadline, [three rows suffice](notes/anchors/mixed_horizon.md) without a density assumption. [One more day](notes/anchors/extra_horizon.md) is possible at density at most one. The general mixed problem is open.

For arbitrary minima, [tightening one deadline](notes/anchors/hall_minimum_step.md) reduces density one to finding an exchange from [prefix normal form](notes/anchors/hall_prefix_normal_form.md) at Hall deficiency one. Existence of such an exchange is open.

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
