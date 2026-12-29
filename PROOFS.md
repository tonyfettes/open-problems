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

The primary formal proof in **Lean 4** combines [calendar matching](lean/Pinwheel/TwoVisits/Calendar.lean) and [thin/heavy blocks](lean/Pinwheel/TwoVisits/Blocks.lean) in [DensityOne](lean/Pinwheel/TwoVisits/DensityOne.lean), paired with the [sharp upper bound](lean/Pinwheel/TwoVisits/UpperBound.lean). The legacy Agda formalization ([thin blocks](2-Visits/agda/TwoVisits/Thin.agda), [heavy blocks](2-Visits/agda/TwoVisits/HeavyBlock.agda), [Assembly](2-Visits/agda/TwoVisits/Assembly.agda), [entry point](2-Visits/agda/TwoVisits.agda), [sharpness](2-Visits/agda/TwoVisits/Sharpness.agda)) is retained during migration. The [exchange arguments](2-Visits/notes/rounding/README.md) explore other ways of choosing dates.

[Saving one day on all returns](2-Visits/notes/constructions/shorter_returns.md) uses the same reservations with a second slope in the heavy block. Its only exception at density at most one has all deadlines equal to the task count. The stronger theorem is analytic and outside the Lean 4 and Agda formalizations.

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

### Mixed-horizon reductions and extensions

- **Unconditional exchanges and base horizon (Lean 4).** The [last-visit exchange](3-Visits/notes/mixed_horizon/last_visit_exchange.md) ([Lean 4](lean/Pinwheel/ThreeVisits/LastVisitExchange.lean)) restores longer tasks in order, leaving three visits on a prefix and two on its complement; if the prefix is empty, the [two-visit proof](2-Visits/density_one.md) settles density one. The [second-visit exchange](3-Visits/notes/mixed_horizon/second_visit_exchange.md) ([Lean 4](lean/Pinwheel/ThreeVisits/SecondVisitExchange.lean)) handles mixed demands through $T=\lceil3L/2\rceil$. When the resulting fixed point is at most $3W$, [three rows at the mixed horizon](3-Visits/notes/mixed_horizon/mixed_horizon.md) ([Lean 4](lean/Pinwheel/ThreeVisits/MixedHorizon.lean)) finish with no density assumption.
- **Additive and linear extensions beyond $3W$.** At density at most one:
  - [Extra horizon](3-Visits/notes/mixed_horizon/extra_horizon.md) ($T\le3W+1$), [two extra days](3-Visits/notes/mixed_horizon/two_extra_days.md) ($T\le3W+2$ analytically), [variable jumps](3-Visits/notes/mixed_horizon/slack_chains.md) ($T\le3W+3$ with finite dependencies, or $e-1$ qualifying triples), [vacancy paths](3-Visits/notes/mixed_horizon/vacancy_paths.md) ($e-2$ qualifying triples for $e\ge4$), and [four extra days](3-Visits/notes/mixed_horizon/four_extra_days.md) ($T\le3W+4$ using fixed-count certificates through 30 tasks).
  - [Variable cut](3-Visits/notes/mixed_horizon/mixed_tail.md) gives $T\le3W+W/24$ when at most $W/2$ tasks retain three visits; [inserting paths](3-Visits/notes/mixed_horizon/narrow_horizon.md) gives the unconditional linear bound $T\le(3+10^{-22})W$.
  - [Wider rows](3-Visits/notes/mixed_horizon/wide_rows.md) covers $W\ge512(e+\max(W-a,0))$ subject to an eleven-pair cost test. [Linear mixed horizon (target theorem)](3-Visits/notes/mixed_horizon/wide_horizon.md) aims for $T\le(3+1/250{,}000)W$ and remains **under audit**, with a [candidate Section 7.1 repair](3-Visits/notes/mixed_horizon/wide_horizon_71.md) pending independent review.
- **Sparse triples and late dates.** [Sparse reservations](3-Visits/notes/mixed_horizon/sparse_reservations.md) settle arbitrary mixed sizes when triples have combined density at most $2/5$ (or at least three times as many singles/pairs as triples). [Late-date placement](3-Visits/notes/mixed_horizon/late_slots.md) and [reassignment](3-Visits/notes/mixed_horizon/spread_late_slots.md) reduce $8r+12\le3n$ to the first $r$ tasks or below [density $19/20$](3-Visits/notes/density_bounds/prefix_scale.md).

### Common and adjacent triple deadlines

- [Splitting off the pairs](3-Visits/notes/mixed_horizon/splitting_pairs.md) uses the shorter-return theorem to settle all mixtures where retained triples share one common deadline.
- [Splitting early singles and pair-first cuts](3-Visits/notes/mixed_horizon/adjacent_complete.md) settle the entire $\{W,W+1\}$ retained-triple band at density one for arbitrary pairs and singles, combining with earlier stage proofs ([adjacent triples](3-Visits/notes/mixed_horizon/adjacent_triples.md), [late pairs](3-Visits/notes/mixed_horizon/late_pairs.md), [adjacent singles](3-Visits/notes/mixed_horizon/adjacent_singles.md), [width $W/100$](3-Visits/notes/mixed_horizon/adjacent_width.md), [starting pairs in row three](3-Visits/notes/mixed_horizon/adjacent_long.md), and [long mixed horizons](3-Visits/notes/mixed_horizon/long_horizon.md)).
- Related mixed-word and pair-movement analyses: [advancing a prefix](3-Visits/notes/mixed_horizon/early_grid.md), [word merge](3-Visits/notes/mixed_horizon/word_merge.md), and [moving pair slots](3-Visits/notes/mixed_horizon/moving_pair_slots.md).

### Offsets, Hall exchange, and fixed-count bounds

- **Positive offsets.** For [initially unavailable dates](3-Visits/notes/offsets/offset_obstructions.md), the [packet lemma](3-Visits/notes/offsets/offset_packet.md) and [partial second round](3-Visits/notes/offsets/offset_extension.md) exclude $C\ge39a/40$ in a fewest-task counterexample, with [independent box verification](3-Visits/notes/offsets/offset_finite.md) through 21 tasks. The general offset statement is open.
- **Hall deficiency-one exchange.** The [minimum-step lemma](3-Visits/notes/hall_exchange/hall_minimum_step.md) and [prefix normalization](3-Visits/notes/hall_exchange/hall_prefix_normal_form.md) reduce density one to escaping normalized deficiency one (open). Active retained-pair exchange work is tracked in [Hall exchange](3-Visits/notes/hall_exchange/README.md).
- **Fixed-count bounds and target orders.** The [fixed-count ceiling](3-Visits/notes/fixed_count/fixed_count_threshold.md) exceeds one (obstruction family formalized in [Lean 4](lean/Pinwheel/ThreeVisits/UpperBound.lean)). [Maximum plus two](3-Visits/notes/fixed_count/maximum_plus_two.md), [minimum minus two](3-Visits/notes/fixed_count/minimum_minus_two.md), [single long](3-Visits/notes/fixed_count/single_long.md), and [short load](3-Visits/notes/fixed_count/short_load.md) give analytic regimes; [exact-pair enumeration](3-Visits/notes/anchors/tight_pairs.md#finite-fixed-count-verification) reaches 15 tasks and [box counts](3-Visits/notes/fixed_count/box_counts.md) reach 30 tasks. [Sorting equally spaced targets](3-Visits/notes/anchors/target_order.md) uses [one-extra-day bounds](3-Visits/notes/fixed_count/upper_deadline.md) through maximum deadline $n+1$.
- **Concentration.** The [linear multiplicity theorem](3-Visits/notes/density_bounds/band_gain.md) and [error bound $910000/a$](3-Visits/notes/quantitative/linear_concentration.md) apply independently of the cutoff.

### Number of distinct deadlines, common deadlines, and cuts

- **Narrow bands and few classes.** [Cumulative rows](3-Visits/notes/fixed_count/cumulative_rows.md) cover $6n/7\le d_i\le8n/7$ and [near minimum](3-Visits/notes/fixed_count/near_minimum.md) covers $0.998n\le d_i\le1.51n$. The [exact two-class criterion](3-Visits/notes/few_classes/two_classes.md) (via [window inequalities](3-Visits/notes/few_classes/class_dates.md)) and the [three-class theorem](3-Visits/notes/few_classes/three_classes.md) settle up to three distinct deadlines for arbitrary multiplicities.
- **Common minimum deadline (Lean 4).** [Shifted guards](3-Visits/notes/common_deadline/shifted_guards.md) ([Lean 4](lean/Pinwheel/ThreeVisits/ShiftedGuards/Main.lean)) settle $D\ge4r$ with $D-r$ copies of the minimum for arbitrary larger deadlines, superseding the $D\ge7r$ [mixed paths](lean/Pinwheel/ThreeVisits/MixedPaths/Main.lean), [outer pressure](lean/Pinwheel/ThreeVisits/OuterPressure/Main.lean), [slow pairs](3-Visits/notes/common_deadline/slow_pairs.md), [middle-row insertion](3-Visits/notes/common_deadline/middle_row.md), and [outer horizon](3-Visits/notes/common_deadline/outer_horizon.md) regimes.
- **Common maximum deadline.** [Chains starting at early retirements](3-Visits/notes/common_deadline/longest_chains.md) fix all $D-r$ copies of maximum deadline $D$ for $D\ge30r$ (using [one extra column](3-Visits/notes/anchors/tight_pairs.md#one-more-day-than-tasks)); [maximum-period computation](3-Visits/notes/anchors/longest_columns.md#3-finite-verification) verifies $D\le26$.
- **Horizon cuts.** [Two chains](3-Visits/notes/binary_bands/one_spare_day.md), [tight horizon](3-Visits/notes/binary_bands/tight_horizon.md) (via [single vacant column](3-Visits/notes/common_deadline/deficiency_reduction.md#one-unoccupied-column)), [three-row cut](3-Visits/notes/binary_bands/third_cut.md), and [six rows](3-Visits/notes/binary_bands/six_rows.md) give density-one schedules from deadline counts at a single horizon $D$.
- **Distinct deadlines.** The [distinct-deadline theorem](3-Visits/notes/density_bounds/distinct_returns.md) proves $\rho\le\log(71/25)>1$ and covers bounded repetitions at density one.

## General visit counts

Write $b_k=2k-(k\bmod 2)$ and $C_k=5/6+1/b_k$. For every $k\ge2$, the [four-task criterion](k-Visits/notes/sharp_threshold/k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks) ([Lean 4](lean/Pinwheel/KVisits/FourTask.lean)) says that $(3,4,4,M)$ admits $k$ visits exactly when $M>b_k$. This gives the obstruction at $C_k$. Showing that no other instance fails at or below $C_k$ requires a classification.

### Two proofs with overlapping ranges

```mermaid
flowchart TD
    P["External perpetual bounds: 5/6 and 17/20"] --> Formal["Legacy Agda classification for k ≥ 94"]
    F["Four-task criterion (Lean 4) and tail argument"] --> Formal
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

- **Formal route.** The exact four-task criterion and sharp upper bound are formalized in [Lean 4](lean/Pinwheel/KVisits/FourTask.lean). The [94-visit sufficiency classification](k-Visits/notes/sharp_threshold/k_visits_94.md) (handling $(3,4,7,9)$) currently remains in legacy Agda ([KVisits.agda](k-Visits/agda/KVisits.agda), taking [perpetual bounds](k-Visits/agda/KVisits/Density.agda) as hypotheses; [Four.agda](k-Visits/agda/KVisits/Four.agda) is independent of them) pending migration to Lean 4.
- **Certificate route.** The [44-visit proof](k-Visits/notes/sharp_threshold/k_visits_44.md) and [34–43 extension](k-Visits/notes/sharp_threshold/k_visits_34.md) use the same upstream records. The [30–33 checker](k-Visits/notes/sharp_threshold/k_visits_30.md#exhausting-the-prefixes) verifies its own bundled records (in `k-Visits/data/sharp_threshold/`). The [16–29 proof](k-Visits/notes/sharp_threshold/k_visits_below_30.md) uses this prefix classification. An arrow combining ranges indicates which earlier theorem covers the larger quotas. Each replay command can run independently.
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
