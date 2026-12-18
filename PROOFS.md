# Proof dependencies

[Two visits](#two-visits) · [Three visits](#three-visits) · [General visit counts](#general-visit-counts) · [Reproduction guide](REPRODUCING.md)

An arrow points from an input to a result that uses it. The diagrams group case splits and omit routine lemmas. Dashed arrows mark work that remains open. The links below each diagram lead to the arguments, including the hypotheses behind each reduction.

## Two visits

The [density-one proof](2-Visits/density_one.md) has two independent parts. A schedule at density at most one gives the lower bound. A family of infeasible instances with densities decreasing to one gives the upper bound.

```mermaid
flowchart TD
    Core["Remove trailing tasks and reserve first visits"] --> Blocks["Partition consecutive reserved days"]
    Blocks --> Thin["Thin blocks: round down"]
    Blocks --> Heavy["Heavy block: round up"]
    Thin --> Sum["At most one ceiling in the sum"]
    Heavy --> Sum
    Sum --> Slots["Enough free slots by every due date"]
    Slots --> Sched["Construct two visits at density at most 1"]
    Sched --> Exact["Threshold 1, equality feasible"]
    Bad["n tasks with deadline n − 1"] --> Exact
```

For a block of $m$ reserved dates ending at $D$, the split is $2m\le D$ versus $2m>D$. Each heavy block consumes more than half the density. Summing the [block bounds](2-Visits/density_one.md#2-bounding-each-blocks-share) therefore gives $A(u)+L(u)\le u$, the [calendar condition](2-Visits/density_one.md#1-leaving-enough-room-for-the-second-date).

The formal proof combines [thin blocks](2-Visits/agda/TwoVisits/Thin.agda) and [heavy blocks](2-Visits/agda/TwoVisits/HeavyBlock.agda) in [Assembly](2-Visits/agda/TwoVisits/Assembly.agda). The [entry point](2-Visits/agda/TwoVisits.agda) exports the construction and [sharpness](2-Visits/agda/TwoVisits/Sharpness.agda). The [exchange arguments](2-Visits/notes/rounding/README.md) explore other ways of choosing dates.

[Saving one day on all returns](2-Visits/notes/constructions/shorter_returns.md) uses the same reservations with a second slope in the heavy block. Its only exception at density at most one has all deadlines equal to the task count. The stronger theorem is analytic and outside the Agda formalization.

## Three visits

Throughout this section $a=d_1$ is the shortest deadline, $n$ counts tasks and $\rho\le1$. Start with the [remaining search](#remaining-search) for the open question, or follow the two inputs below.

### Small minima and common deadlines

```mermaid
flowchart TD
    Three["Three vacant columns"] --> Equal["a = 5 and second deadline 5"]
    Equal --> Five["All instances with a = 5"]
    Periodic["External 13/15 theorem and early-start lemma"] --> Boxes["Exact boxes for second deadlines 6–23"]
    Periodic --> Long
    Boxes --> Five
    Long["Construction for second deadline at least 24"] --> Five
    Five --> Small["All instances with a at most 5"]
    Four["All instances with a at most 4"] --> Small
    Earlier["Up to five exceptions and reductions"] --> Three
    Three --> Six["At most six exceptions"]
    Earlier --> Six
    Small --> Vacant["Four vacant columns"]
    Six --> Vacant
    Rows["Finite checks and six unbounded rows"] --> Vacant
```

- The [minimum-five proof](3-Visits/notes/small_minima/minimum_five.md) uses [three vacant columns](3-Visits/notes/common_deadline/deficiency_three_finite.md) when two tasks have deadline five. For larger second deadlines the proof uses [Arisan’s perpetual theorem](3-Visits/notes/density_bounds/density_13_15.md) with the [early-start lemma](3-Visits/notes/small_minima/small_minima.md#starting-all-tasks-one-day-earlier-in-a-periodic-schedule) on tightened suffixes. Together with the [smaller minima](3-Visits/notes/small_minima/small_minima.md) this handles $a\le5$.
- For $m_D$ copies of deadline $D$, the [six-exception theorem](3-Visits/notes/common_deadline/six_exceptional_tasks.md) bounds $n-m_D$. It uses the [five-exception result](3-Visits/notes/common_deadline/five_exceptional_tasks.md) and reductions including [the second-minimum theorem](3-Visits/notes/fixed_count/second_minimum.md).
- The [four-vacancy theorem](3-Visits/notes/common_deadline/deficiency_four.md) bounds $D-m_D$ for $D\ge5$. It can invoke the minimum-five proof without a cycle. The latter needs only three vacancies. The [two constructions for the second minimum](3-Visits/notes/fixed_count/second_minimum.md) prove the same statement.

### Large minima

The effective proof follows a hypothetical counterexample through a sequence of reductions. The last step yields a computable integer $A$ such that $a\ge A$ guarantees feasibility.

```mermaid
flowchart TD
    Concentration["Quantitative concentration"] --> Entry["One band or two populated bands"]
    Entry --> Reduce["Effective reduction to one band"]
    Two["Populated binary coverage"] --> Reduce
    Sample["Sampling and template bounds"] --> Reduce
    Sample --> Uniform["Uniform exception bound B"]
    Sparse["Sparse fast, mixed and slow cases"] --> Uniform
    Reduce --> Cover["Finite coverage search for U(B)"]
    Uniform --> Cover
    Tests["Finite profiles and summable tails"] --> Cover
    Reduce --> A["Computable cutoff A"]
    Cover --> A
    A -.-> Value["Open: evaluate a numerical cutoff"]
```

| Step | Where the input is used |
|---|---|
| Locate the bands | [Quantitative concentration](3-Visits/notes/quantitative/quantitative_concentration.md) and the [band split](3-Visits/notes/quantitative/quantitative_band_entry.md) restrict the possible populations. |
| Reach a single band | The [effective reduction](3-Visits/notes/large_minimum/general_to_single_band.md) uses [sampling](3-Visits/notes/large_minimum/sampling_template_bound.md) and [populated-band estimates](3-Visits/notes/quantitative/quantitative_populated_sources.md). It supplies $A_{\rm ent}$ and retains at least $99/100$ of the input minimum. |
| Bound the exceptions | The [uniform bound](3-Visits/notes/large_minimum/ratio_independent_exception_bound.md) works independently of the population ratio. Its hypotheses describe the output of the preceding reduction. |
| Cover the profiles | [Finite profiles](3-Visits/notes/quantitative/quantitative_single_finite.md) and [summable tails](3-Visits/notes/quantitative/quantitative_single_tail.md) enter the [termination proof](3-Visits/notes/large_minimum/computable_large_minimum.md#why-the-search-stops). |

The [cutoff theorem](3-Visits/notes/large_minimum/computable_large_minimum.md) gives
$$
A=\max\{A_{\rm ent},\lceil100U(B)/99\rceil\}.
$$
The coverage self-test in `make check-3` exercises individual finite inputs. Computing $U(B)$ still requires the terminating search. The [qualitative bounded-exception proof](3-Visits/notes/single_band/bounded_arbitrary_exceptions.md) and the [alternative bounded-depth audit](3-Visits/notes/large_minimum/explicit_cutoff_audit.md) have different roles.

### Remaining search

```mermaid
flowchart TD
    Fixed["Fewest tasks at a prescribed minimum a"] --> One["Finite decision for that a"]
    One --> Finite["Finitely many fixed-minimum decisions"]
    Cutoff["Large-minimum theorem"] --> Finite
    Least["Fewest tasks over all minima"] --> Span["Stronger global span and prefix bounds"]
    Span --> Replay["Native checks through 11"]
    Replay --> Lower["Minimum at least 15"]
    More["Recursive replays through 14"] --> Lower
    Small["All minima through 5"] --> Lower
    Lower --> Window["Remaining global search: 15 ≤ a < A"]
    Cutoff --> Window
    Window -.-> Open["Open: settle the remaining cases"]
```

The [logarithmic prefix comparison](3-Visits/notes/counterexamples/log_prefix.md) gives $n+8<50.404a$ and $d_n\le3n-3$ at a specified exact minimum, independently of $A$. It uses the analytic [row and prefix bound](3-Visits/notes/fixed_count/wrapped_rows.md) $1-8/a$ only in this case. With a prescribed lower cutoff on the minimum it gives $n<6.362a$. Combined with [three reserved dates](3-Visits/notes/density_bounds/three_date_span.md) and [retiring a prefix](3-Visits/notes/counterexamples/prefix_retirement.md), together with the [suffix test](3-Visits/notes/small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture), it gives the smaller bounds
$$
n<\min(4.89a,4a+90),\qquad d_j\le n+2j-3\quad(2\le j\le n)
$$
for a globally smallest counterexample. This distinction matters when reading the [replay ledger](3-Visits/notes/small_minima/fixed_minimum_replay_status.md). The native results alone give $a\ge12$. The full recorded evidence gives $a\ge15$ only for the global search. The [box reduction](3-Visits/notes/small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) leaves the density-one conjecture open.

### Universal bound for three visits

The [prefix scaling proof](3-Visits/notes/density_bounds/prefix_scale.md) rules out any smallest counterexample at $19/20$. The two finite hypotheses are ordinary density through 37 tasks and a stricter test of a shifted reciprocal sum at 38 tasks. The [independent verifier](3-Visits/scripts/density_bounds/verify_prefix_scale.py) checks the boxes and schedules with integer arithmetic. This proof has no dependency on the numerical cutoff, the fixed-minimum ledgers or perpetual schedules.

The [analytic bound](3-Visits/notes/density_bounds/scaled_bands.md) $1-12/a$ uses the [cumulative row proof](3-Visits/notes/fixed_count/cumulative_rows.md) on a scaled prefix and inducts on a smaller suffix. There is no finite check. [An extra opening visit](3-Visits/notes/fixed_count/extra_opening.md) uses the same insertion lemma to reduce the charge to $11/a$ and raise the ratio bound to $6/5$. [Prefix rounding](3-Visits/notes/density_bounds/ten.md) refines the row inequality and reduces the charge to $10/a$. [Third visits before the third row](3-Visits/notes/fixed_count/wrapped_rows.md) use the unit cases and the single-long-task chain, then a different insertion rule, to cover $4d_n\le5d_1+3$ at density one and reduce the unrestricted charge to $8/a$.

### Other approaches for three visits

For [initially unavailable dates](3-Visits/notes/anchors/offset_obstructions.md), the [packet lemma](3-Visits/notes/anchors/offset_packet.md) reduces a class of instances to ordinary density one on fewer tasks. Combined with [a partial second round](3-Visits/notes/anchors/offset_extension.md) it excludes $C\ge39a/40$ in a fewest-task counterexample over all offsets. [Independent box verification](3-Visits/notes/anchors/offset_finite.md) covers positive offsets through 21 tasks. These results use the unchanged two-visit budget $\rho+C/(2a)\le1$ with the rank conditions. The general offset statement is open.

The [last-visit exchange](3-Visits/notes/anchors/last_visit_exchange.md) is independent of the density bound. Restoring the longer tasks in order leaves three visits on a prefix and two on its complement. If the prefix is empty, the [two-visit proof](2-Visits/density_one.md) settles the instance at density one.

The [second-visit exchange](3-Visits/notes/anchors/second_visit_exchange.md) applies to all mixed demands through $T=\lceil3L/2\rceil$. It combines with the unconditional part of the third-visit exchange to reduce any instance to the greatest fixed point of a count using three deadline thresholds. [A proportional bound for greedy reservations](3-Visits/notes/anchors/sparse_reservations.md) combines the unordered criterion with ranks of omitted visits to handle triples of combined density at most $2/5$ in this reduction without any further density condition. With at least three times as many singles and pairs in total as triples, the triples alone determine feasibility. When this fixed point is at most three times the minimum, [three rows at the mixed horizon](3-Visits/notes/anchors/mixed_horizon.md) finish the proof with no density assumption. At density at most one [a column construction](3-Visits/notes/anchors/extra_horizon.md) extends this range by one. [Moving vacancies](3-Visits/notes/anchors/two_extra_days.md) gives $T\le3W+2$ analytically and $T\le3W+3$ for retained triple deadlines in $\{W,W+1\}$ with finite dependencies. [Variable jumps](3-Visits/notes/anchors/slack_chains.md) remove the adjacent-deadline restriction at $T=3W+3$ with the same finite dependencies, and give an analytic sufficient condition at $T=3W+e$ using $e-1$ qualifying triples. [Exact vacancy paths](3-Visits/notes/anchors/vacancy_paths.md) give a subset-sum test for two vacancies and reduce the qualification count to $e-2$ for $e\ge4$, $W\ge\max(52e,e^2)$ and at most $W-4$ retained triples. [Four extra days](3-Visits/notes/anchors/four_extra_days.md) combines movable vacancies with insertion into three wider rows to cover $T\le3W+4$ for every minimum, using the fixed-count certificates through 30 active tasks. [A variable cut](3-Visits/notes/anchors/mixed_tail.md) combines the earlier mixed constructions with separation of late matches, giving $T\le3W+W/24$ when at most $W/2$ tasks retain three visits for minimum $W$. [Inserting paths into permutations](3-Visits/notes/anchors/narrow_horizon.md) combines the variable cut with the cumulative row lemma and the ratio theorem. It gives $T\le(3+10^{-22})W$ for every minimum at density one.

[Wider rows](3-Visits/notes/anchors/wide_rows.md) gives $W\ge512(e+\max(W-a,0))$ as a sufficient width for $e\ge5$, $2b+c\ge5$ and a cost test on the eleven largest pair deadlines. Section 6 gives a complementary theorem for an even number of pairs near twice the minimum. [An unconditional linear mixed horizon](3-Visits/notes/anchors/wide_horizon.md) unifies wider-row insertion, sharp convexity bounds for pair paths, exact step-slot offsets, and disjoint half-width blocks for $(r,G)=(2,2)$ to remove the eleven-pair test throughout $W\ge30{,}000\,e+18{,}000\max(W-a,0)$ ($e\ge5$), improving the purely analytic unconditional linear mixed horizon from $T\le(3+10^{-22})W$ to $T\le(3+1/250{,}000)W$.

[Splitting off the pairs](3-Visits/notes/anchors/splitting_pairs.md) uses the shorter-return theorem to charge the pairs and singles exactly their density, rounding down only the triple deadlines. In particular no counterexample can have only one deadline retaining three visits.
[Two adjacent triple deadlines](3-Visits/notes/anchors/adjacent_triples.md) uses the mixed ranks and the variable cut to handle $W,W+1$ for minimum $W$, with retained pairs through $2W$ and no retained singles.
[Late pairs](3-Visits/notes/anchors/late_pairs.md) removes the upper bound on pair deadlines, using the long-horizon result and fixed-count certificates below $W=18$.
[Adding single visits](3-Visits/notes/anchors/adjacent_singles.md) permits arbitrary deadlines on pairs and singles for the same triple band if at least $T-3W$ singles remain. The proof uses fixed-count certificates below $W=12$.
[Two cuts and shifted columns](3-Visits/notes/anchors/adjacent_width.md) gives $T\le3W+W/100$ for the same triple band, with a direct construction for $4\le T-3W\le W/100$.
[Starting pairs in row three](3-Visits/notes/anchors/adjacent_long.md) gives $4(T-3W)\ge3W$ in the same setting using a finite check of count parameters and three explicit calendars. A quadratic condition extends this range for large widths.
[Splitting early singles and pair-first cuts](3-Visits/notes/anchors/adjacent_complete.md) close the remaining middle interval $4\le T-3W<3W/4$ for $W\ge17$, settling the entire $\{W,W+1\}$ retained-triple band at density at most one for arbitrary pairs and singles (inheriting the existing finite checks at small widths and at $4(T-3W)\ge3W$).
[Long mixed horizons](3-Visits/notes/anchors/long_horizon.md) gives an analytic result for the same triple band when $T\ge4W$ or when $b+c>3(W-a)$ and $2b>3(W-a)$, writing $a,b,c$ for the counts of triples, pairs and singles.
[Advancing a prefix](3-Visits/notes/anchors/early_grid.md) uses the shorter-return theorem and a shifted opening for the triples. It allows arbitrarily many triple deadlines subject to the rate and endpoint tests.
[Interleaving two prescribed words](3-Visits/notes/anchors/word_merge.md) gives a necessary and sufficient implication test and an infinite obstruction to two cyclic orders.
[The exact threshold with a single long deadline](3-Visits/notes/fixed_count/single_long.md) uses a path of forced column moves across two rows. At equality this rules out every partition into two cyclic groups on a density-one family even with three visits on both sides.
[Bounding the contribution below the task count](3-Visits/notes/fixed_count/short_load.md) uses that threshold and the earlier unit maximum and minimum-minus-two cases. It proves the fixed-count bound for $\sum_{d_i<n}(n-d_i)/d_i\le1$, and gives an independent construction for larger sums with enough late deadlines.

With two consecutive triple deadlines, [an extra opening in the equally spaced columns](3-Visits/notes/anchors/moving_pair_slots.md) can still fail. The cost of repairing the pair dates in the example is bounded for unrestricted movement and unbounded for movements of up to two days.

The [late-date construction](3-Visits/notes/anchors/late_slots.md) uses the same rank $r$ but fills all visits directly. [Using the first and last late dates](3-Visits/notes/anchors/spread_late_slots.md) extends $3r+4\le n$ to $8r+12\le3n$. It reduces to the first $r$ tasks or to a smaller instance below [density $19/20$](3-Visits/notes/density_bounds/prefix_scale.md). To exclude a globally fewest-task counterexample with $8r+12\le3n$, minimality suffices in both cases with no finite input.

The [minimum-step lemma](3-Visits/notes/anchors/hall_minimum_step.md) constructs an ordinary deficiency-one matching at a hypothetical feasibility boundary. Combined with [prefix normalization](3-Visits/notes/anchors/hall_prefix_normal_form.md), it leaves the escape from normalized deficiency one open. This implication needs no supported-anchor initialization or large-minimum estimate.

[Sorting equally spaced targets](3-Visits/notes/anchors/target_order.md) uses the [one-extra-day bounds](3-Visits/notes/fixed_count/upper_deadline.md) to construct a strict order when all deadlines are at most $n+1$. A sliding-window argument forces the first target to be as early as $4-n$ in one family. The finite order search is independent of the construction.

The [fixed-count ceiling](3-Visits/notes/fixed_count/fixed_count_threshold.md) exceeds one. The [three-chain proof](3-Visits/notes/fixed_count/maximum_plus_two.md) and [short-run proof](3-Visits/notes/fixed_count/minimum_minus_two.md) attain it up to the stated exception for maximum at most $n+2$ or minimum at least $n-2$, independently of any enumeration. The explicit obstruction and immediate relaxations, together with [exact-pair enumeration](3-Visits/notes/anchors/tight_pairs.md#finite-fixed-count-verification), give the exact fixed-count result through 15 tasks. The [box proof](3-Visits/notes/fixed_count/box_counts.md) reaches 30 tasks, using the explicit obstruction and the ordinary-density verifier with one exceptional leaf. This finite check uses the number of tasks as its parameter, independently of the minimum-deadline replays.

The [linear multiplicity theorem](3-Visits/notes/density_bounds/band_gain.md) uses the row insertion lemma with a larger rounding allowance, simultaneous prefix matching and the $1-12/a$ bound. The [error bound $910000/a$](3-Visits/notes/quantitative/linear_concentration.md) also uses the two-class criterion and the calendar for $(2,4,6,6)$. Both arguments are independent of the cutoff.

### Number of distinct deadlines

For arbitrary multiplicities and numbers of distinct deadlines, the [relative band proof](3-Visits/notes/fixed_count/cumulative_rows.md) uses the earlier unit-width fixed-count cases and two bounds on the same cumulative capacities to cover $6n/7\le d_i\le8n/7$ at density one. [A different band](3-Visits/notes/fixed_count/near_minimum.md) covers $0.998n\le d_i\le1.51n$ using cumulative insertion, the ratio theorem and a staggered placement of three long tasks.

The [exact two-class criterion](3-Visits/notes/anchors/two_classes.md) uses necessary [window inequalities](3-Visits/notes/anchors/class_dates.md) and a periodic construction. The [three-class theorem](3-Visits/notes/anchors/three_classes.md) proves density one for arbitrary multiplicities. It combines the two near-task-count results above with a signed system of prefix inequalities, an integer identity and a separate periodic construction. Neither proof depends on a search ledger.

[Different orders in the last two rows](3-Visits/notes/common_deadline/shifted_guards.md) use the [mixed horizon](3-Visits/notes/anchors/mixed_horizon.md) and [restoration rules](3-Visits/notes/anchors/second_visit_exchange.md). For $D\ge4r$ with $D-r$ copies of the minimum, they allow arbitrary larger deadlines. [Simultaneous Hall displacements](3-Visits/notes/common_deadline/outer_horizon.md) give another construction for $r$ deadlines in $(D,3D/2]$ and any number at least $2D$.

[Paths of slower pairs](3-Visits/notes/common_deadline/slow_pairs.md) handle any list with minimum $D$ of multiplicity at least $3D/4$ and maximum at most $2D$. The construction is self-contained. [A middle-row insertion](3-Visits/notes/common_deadline/middle_row.md) uses the first block in the [two-visit construction](2-Visits/density_one.md) when the minimum occurs at least $6D/7$ times and every larger deadline is at least $2D$.

[Chains starting at early retirements](3-Visits/notes/common_deadline/longest_chains.md) fix all copies of the maximum deadline $D$ under $D\ge30r$ for $r=D-m_D$, or with zero spare days through $D$. They use [one extra column](3-Visits/notes/anchors/tight_pairs.md#one-more-day-than-tasks) in one boundary case. The [maximum-period computation](3-Visits/notes/anchors/longest_columns.md#3-finite-verification) proves the fixed-column property independently through period 26, with exact pairs for the shorter tasks through period 21.

[Two chains](3-Visits/notes/binary_bands/one_spare_day.md) use the [one-day construction](3-Visits/notes/anchors/tight_pairs.md#one-more-day-than-tasks) for the case with no short tasks. [The cut at any horizon](3-Visits/notes/binary_bands/tight_horizon.md) adds the [single vacant column theorem](3-Visits/notes/common_deadline/deficiency_reduction.md#one-unoccupied-column) when the core consists only of identical tasks. Together they give a schedule when all but at most one day through some $D\ge2$ are required by first and second deadlines. [The three-row variant](3-Visits/notes/binary_bands/third_cut.md) counts three visits of the shortest tasks and one of the rest. It uses the first-and-second test, its tail completion and the three-class theorem. [Six rows](3-Visits/notes/binary_bands/six_rows.md) handle all three demands simultaneously for groups of sizes $2f,3m,6l-1$ and horizon $6(f+m+l)$. This case has a direct calendar proof.

The [distinct-deadline theorem](3-Visits/notes/density_bounds/distinct_returns.md) uses two ordered lists of reserved dates. It proves the bound $\log(71/25)$ and covers limited repetition at density one. Its harmonic sum estimates are independent of the class-count and minimum-deadline reductions.

## General visit counts

Write $b_k=2k-(k\bmod 2)$ and $C_k=5/6+1/b_k$. For every $k\ge2$, the [four-task criterion](k-Visits/notes/sharp_threshold/k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks) says that $(3,4,4,M)$ admits $k$ visits exactly when $M>b_k$. This gives the obstruction at $C_k$. Showing that no other instance fails at or below $C_k$ requires a classification.

### Two proofs with overlapping ranges

```mermaid
flowchart TD
    P["External perpetual bounds: 5/6 and 17/20"] --> Formal["Agda classification for k ≥ 94"]
    F["Four-task criterion and tail argument"] --> Formal
    P --> High["Classification for k ≥ 44"]
    F --> High
    Zip["Upstream records and local supplements"] --> High
    Zip --> Mid["Additional cases 34–43"]
    High --> Range["All k ≥ 34"]
    Mid --> Range
    Range --> Next["Extend to k ≥ 30"]
    Next --> Below["Extend to k ≥ 16"]
    Below --> Low["Successive cases 15, 14, 13, 12, 11"]
    Low --> Exact["Sharp threshold and unique exception for k ≥ 11"]
```

- **Formal route.** The [94-visit argument](k-Visits/notes/sharp_threshold/k_visits_94.md) extends the earlier proof by handling the prefix $(3,4,7,9)$. [KVisits.agda](k-Visits/agda/KVisits.agda) takes [perpetual bounds](k-Visits/agda/KVisits/Density.agda) as hypotheses for sufficiency. The [four-task criterion](k-Visits/agda/KVisits/Four.agda) is independent of them.
- **Certificate route.** The [44-visit proof](k-Visits/notes/sharp_threshold/k_visits_44.md) and [34–43 extension](k-Visits/notes/sharp_threshold/k_visits_34.md) use the same upstream records. The [30–33 checker](k-Visits/notes/sharp_threshold/k_visits_30.md#exhausting-the-prefixes) verifies its own bundled records. The [16–29 proof](k-Visits/notes/sharp_threshold/k_visits_below_30.md) uses this prefix classification. An arrow combining ranges indicates which earlier theorem covers the larger quotas. Each replay command can run independently.
- **Last five cases.** The preceding quota gives a closed starting bound by truncation. New certificates fill the gap up to the next endpoint. Follow [15](k-Visits/notes/sharp_threshold/k_visits_15.md), [14](k-Visits/notes/sharp_threshold/k_visits_14.md), [13](k-Visits/notes/sharp_threshold/k_visits_13.md), [12](k-Visits/notes/sharp_threshold/k_visits_12.md) and [11](k-Visits/notes/sharp_threshold/k_visits_11.md). The last proof also uses the [two-prefix construction](k-Visits/notes/sharp_threshold/k_visits_14.md#two-exceptional-prefixes-for-every-quota-from-four-onwards). See the [source inventory](k-Visits/notes/sharp_threshold/finite_threshold_sources.md) for additional external results used in the smaller quotas.

### What follows for three through ten visits?

```mermaid
flowchart TD
    Eleven["Eleven visits except for (3,4,4,21) at 37/42"] --> Truncate["Keep the first k visits and compact"]
    F["Four-task criterion: 21 exceeds b₁₀"] --> Exception["The exception admits ten visits"]
    Truncate --> Bound["Inclusive 37/42 for k = 3 through 10"]
    Exception --> Bound
    Bound --> Gap["37/42 ≤ θ₁₀ ≤ 53/60"]
    Upper["(3,4,4,20) fails for ten visits"] --> Gap
    Gap -.-> Open["Open: close the gap of 1/420"]
```

The [endpoint argument](k-Visits/notes/sharp_threshold/k_visits_11.md#endpoint-and-reproduction) explains why the lower bound includes equality. For three visits, the [independent $13/15$ proof](3-Visits/notes/density_bounds/density_13_15.md) combines the small-minimum result through four with a perpetual theorem for minima at least five. For four and five visits, [larger obstruction cores](k-Visits/notes/obstruction_cores/obstruction_cores.md#finite-visit-consequences-and-open-questions) sharpen the upper bounds. The [ten-visit certificates](k-Visits/notes/ten_visits/k_visits_10.md) settle specific branches at $53/60$ while leaving the global interval open.
