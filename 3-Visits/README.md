# Finite scheduling with three visits

[Proof dependencies](../PROOFS.md#three-visits) · [Reproduction guide](../REPRODUCING.md) · `make check-3` from the repository root

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

**Up to three distinct deadlines.** [Density one suffices](notes/anchors/three_classes.md) for every minimum and arbitrary multiplicities. The proof uses a periodic class, difference inequalities for the other two classes and a separate construction when the initial capacity is tight. For [two classes](notes/anchors/two_classes.md) there is an exact test even above density one.

**Deadlines below the task count.** For $n$ tasks at density at most one, [one early retirement](notes/fixed_count/short_load.md) suffices in the main case of the bound $\sum_{d_i<n}(n-d_i)/d_i\le1$. When every task retains three visits at the mixed horizon, a counterexample needs at least four deadlines above $n$. With just one deadline above $n$ there is an [exact feasibility test at arbitrary density](notes/fixed_count/single_long.md).

**A count at any day.** Write $N(t)$ for the number of deadlines at most $t$. At density at most one, [two chains and a cut](notes/binary_bands/tight_horizon.md) give a schedule whenever $N(D)+N(\lfloor D/2\rfloor)\ge D-1$ at some integer $D\ge2$. [Three rows per period](notes/binary_bands/third_cut.md) also cover $N(D)+2N(\lfloor D/3\rfloor)\ge D-1$. [Six rows](notes/binary_bands/six_rows.md) cover the mixed count $N(D)+N(D/2)+N(D/3)=D-1$ when $6\mid D$, the fastest group has even size and the middle group has size divisible by three. The tests allow arbitrarily many later deadlines.

**Universal guarantee.** [Prefix scaling](notes/density_bounds/prefix_scale.md) proves the inclusive bound $19/20$. The argument reduces arbitrary task counts to two finite tests with at most 38 tasks and maximum deadline 111. An independent integer verifier checks all boxes against explicit schedules. The proof applies to arbitrary minima. The analytic [row and prefix construction](notes/fixed_count/wrapped_rows.md) gives $\rho\le1-8/a$ for minimum deadline $a$, including $99/100$ for $a\ge800$.

## How far is density one from settled?

Let $a$ be the minimum deadline and $N$ the task count.

1. **All instances.** Density one suffices for [$a\le5$](notes/small_minima/README.md) and for [$a\ge A$](notes/large_minimum/README.md). For each prescribed exact minimum $a$, a [linear search bound](notes/counterexamples/log_prefix.md#4-a-prescribed-exact-minimum) gives $N+8<50.404a$ in a fewest-task counterexample at that minimum. The cutoff $A$ is computable. Its numerical value has yet to be evaluated.
2. **A counterexample with globally fewest tasks.** The [finite reduction](notes/small_minima/fixed_minimum_decision.md) and [certificate replays](notes/small_minima/fixed_minimum_replay_status.md) leave $15\le a<A$ and [$N<\min(4.89a,4a+90)$](notes/counterexamples/prefix_retirement.md). The recorded search at $a=15$ is incomplete.
3. **Structure.** Every counterexample would require at least four distinct deadlines and some deadline occurring more than $a/34000$ times. The [multiplicity bound](notes/density_bounds/band_gain.md) and [harmonic concentration estimate](notes/quantitative/linear_concentration.md) apply at every minimum. [Distinct deadlines](notes/density_bounds/distinct_returns.md) are fully settled. More [necessary conditions](notes/counterexamples/README.md) follow from the fixed-count and reservation constructions.

With [distinct deadlines](notes/density_bounds/distinct_returns.md) the guarantee reaches $\log(71/25)>1$. At density one the same proof allows repetitions if every interval of $k$ consecutive integers contains at most $k+\lfloor a/16\rfloor$ tasks.

The [cumulative row construction](notes/fixed_count/cumulative_rows.md) covers every density-one instance with all deadlines between $6N/7$ and $8N/7$. It allows arbitrary repetitions and a number of distinct deadlines growing with $N$. [Moving some third visits into the second row](notes/fixed_count/wrapped_rows.md) covers $4d_N\le5d_1+3$, including all ratios through $5/4$. [Staggered visits](notes/fixed_count/near_minimum.md) also cover $0.998N\le d_i\le1.51N$.

If at least $3D/4$ tasks have the minimum deadline $D$, [using different orders in two rows](notes/common_deadline/shifted_guards.md) gives a schedule for arbitrary larger deadlines. The [original paths of pairs](notes/common_deadline/slow_pairs.md) give a shorter construction when all deadlines are at most $2D$.

For maximum deadline $D$ occurring $D-r$ times, [multiple chains](notes/common_deadline/longest_chains.md) allow all these tasks to stay in fixed columns if $D\ge30r$ or $N(D)+N(\lfloor D/2\rfloor)+N(\lfloor D/3\rfloor)=D$. A [separate finite check](notes/anchors/longest_columns.md#3-finite-verification) gives fixed columns for every $D\le26$.

The [common-deadline constructions](notes/common_deadline/README.md) cover up to six exceptions or at least $D-4$ copies of a deadline $D\ge5$. The [fixed-count conjecture](notes/fixed_count/README.md) asks for a stronger bound depending on $N$. For arbitrary $N\ge3$ this stronger bound holds whenever [$\max d_i\le N+2$](notes/fixed_count/maximum_plus_two.md) or [$\min d_i\ge N-2$](notes/fixed_count/minimum_minus_two.md). In particular it holds for any six consecutive deadlines. The [exact-pair computation](notes/anchors/tight_pairs.md#finite-fixed-count-verification) covers $2\le N\le15$. An independent [box computation](notes/fixed_count/box_counts.md) covers $2\le N\le30$.

[Restoring third visits](notes/anchors/last_visit_exchange.md) gives an exact reduction for any minimum. Sort the deadlines and take the last rank $r$ with $2d_r+2<2n+r$, or zero if none. It suffices to give three visits to the first $r$ tasks and two to the rest. The reduction needs no density bound. At density at most one, [placing the late visits](notes/anchors/spread_late_slots.md) shows that $8r+12\le3n$ reduces feasibility to the first $r$ tasks alone. A globally fewest-task counterexample must therefore have $8r+12>3n$. [Restoring second visits](notes/anchors/second_visit_exchange.md) also permits a single sorted list of three bounds that can shorten the demands to zero, one, two or three visits. If the resulting size is at most three times the minimum deadline, [three rows suffice](notes/anchors/mixed_horizon.md) without a density assumption. At density at most one, the [one-day construction](notes/anchors/extra_horizon.md) extends to [two extra days](notes/anchors/two_extra_days.md) for every minimum $W$. [Variable jumps along a chain](notes/anchors/slack_chains.md) cover $T\le3W+3$ for arbitrary deadlines, using fixed-count certificates for small instances. For $e=T-3W\ge3$, $W\ge\max(28,e^2)$ and fewer than $W$ triples, it also suffices for the largest $e-1$ triple deadlines to dominate $W+1,\ldots,W+e-1$ in order. [Two disjoint vacancy paths](notes/anchors/vacancy_paths.md) reduce this to $e-2$ qualifying triples when $e\ge4$, $W\ge\max(52e,e^2)$ and at most $W-4$ tasks retain three visits. [Four extra days](notes/anchors/four_extra_days.md) covers $T\le3W+4$ for arbitrary retained deadlines and any number of triples at density at most one, with the small cases handled by existing fixed-count certificates. For minimum $W$, if at most $W/2$ tasks retain three visits, [a variable cut](notes/anchors/mixed_tail.md) permits $T\le3W+W/24$. [Inserting paths](notes/anchors/narrow_horizon.md) gives the unconditional count range $T\le (3+10^{-22})W$ at density one. [A proportional prefix bound](notes/anchors/sparse_reservations.md) gives a schedule whenever the tasks still needing three visits have combined density at most $2/5$, at any mixed size and without a further total density condition. If the mixed instance has at least three times as many single or pair tasks as triples, it reduces to the triples alone. The general mixed problem is open.

[Wider rows](notes/anchors/wide_rows.md) gives a stronger linear bound when $a=W$ triples remain. For $5\le e\le W/512$ the construction tests the eleven largest pair deadlines and works automatically with at most one pair or all pairs through $1.55W$. A separate construction covers even numbers of pairs near $2W$ with no singles and triple deadlines through $W+2e$. [Wider rows and pair paths](notes/anchors/wide_horizon.md) target removal of the eleven-pair test throughout $W\ge30{,}000\,e+18{,}000\max(W-a,0)$ for $e\ge5$, which would yield $T\le(3+1/250{,}000)W$ at density one. The proof is under audit; [a candidate repair of Section 7.1](notes/anchors/wide_horizon_71.md) is available but the stronger bound is not yet established.

[Splitting off the pairs and singles](notes/anchors/splitting_pairs.md) solves the mixed instance at density one whenever all tasks retaining three visits have a common deadline. The proof saves one day on every return in the [two-visit problem](../2-Visits/notes/constructions/shorter_returns.md) except for equal deadlines at full density.
[Two adjacent triple deadlines](notes/anchors/late_pairs.md) also suffice with arbitrary pair deadlines if the retained triples have deadlines $W,W+1$ for the minimum $W$ and no singles remain. [Pairs through $2W$](notes/anchors/adjacent_triples.md) have a separate proof without finite certificates.
[Two cuts and shifted columns](notes/anchors/adjacent_width.md) cover $T\le 3W+W/100$ for the same adjacent triple deadlines at density at most one, allowing arbitrary pair and singleton deadlines.
[Starting pairs in row three](notes/anchors/adjacent_long.md) covers $T\ge 3W+3W/4$ in the same setting, with a finite arithmetic check below $W=228$.
[The complete adjacent-triple construction](notes/anchors/adjacent_complete.md) closes the remaining middle interval $4\le T-3W<3W/4$ by splitting early singles at $\lceil 27W/10\rceil$ and combining pair-first cuts with zero-step separation, settling every density-one instance whose retained triple deadlines lie in $\{W,W+1\}$.
[Allowing longer pairs and singles](notes/anchors/adjacent_singles.md) gives a second sufficient condition for those triple deadlines. It suffices that at least $T-3W$ singles remain at the mixed horizon $T$.
[Longer mixed horizons](notes/anchors/long_horizon.md) are also covered for these triple deadlines if $T\ge4W$ or more than $3(W-a)$ labels retain just one or two visits, with $a$ triples.
[Advancing only the opening dates](notes/anchors/early_grid.md) permits arbitrarily many triple deadlines. For $a\ge5$ retained triples and retained pair and singleton density $G\le1/2$, it suffices that $a-(1-G)W\le1/2$ and two triple deadlines reach $W+1,W+2$, respectively.
[Interleaving two fixed visit orders](notes/anchors/word_merge.md) has an exact implication test. Even at density one, requiring identical rounds in both groups can fail for every choice of their orders.

For arbitrary minima, [tightening one deadline](notes/anchors/hall_minimum_step.md) reduces density one to finding an exchange from [prefix normal form](notes/anchors/hall_prefix_normal_form.md) at Hall deficiency one. Existence of such an exchange is open.

## Proof route for large minima

[Concentration](notes/quantitative/README.md) reduces the possible deadline patterns. The [two-band argument](notes/binary_bands/README.md) eliminates two populated bands. The [single-band reduction](notes/single_band/README.md) bounds the remaining exceptions, and [finite coverage](notes/large_minimum/computable_large_minimum.md) yields the cutoff.

The [shared-radius proof](notes/large_minimum/slow_shared_radius.md) gives a uniform inverse-polynomial radius for slow prefixes whose reciprocal sum is at or near an integer. It uses the existing filling and endpoint lemmas. The [full single-band proof](notes/large_minimum/single_band_polynomial_radius.md) covers the remaining nonintegral profiles and combines both branches with the fast-prefix theorem. Its inverse-polynomial bound applies to the finite-prefix radius. The global cutoff still involves iterated scales.

## Research notes

[External results and search notes](notes/external_results.md) include the December distinct-deadline hardness preprint and a density calculation for its reduction.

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
