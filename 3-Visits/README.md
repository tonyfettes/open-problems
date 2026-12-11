# Finite scheduling with three visits

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

**Every instance of density at most $13/15\approx0.86667$ is feasible.** At minimum deadline at most 4, the small-minimum results apply up to density 1; at minimum deadline at least 5, Arisan's perpetual theorem applies and the first three visits per task can be compacted into a finite schedule. [Proof of the $13/15$ guarantee](notes/density_13_15.md) · [Independent span argument and $0.8502$ bound](notes/three_date_span.md)

**Density at most one suffices when the shortest deadline is at most 5.** For minimum 5, the proof handles second deadlines at least 24 analytically and verifies the intermediate values 6 through 23 by exact finite search. Two tasks of deadline 5 are covered by the common-deadline theorem below. [Minimum 5 proof and verifier](notes/minimum_five.md) · [Minima through 4](notes/small_minima.md)

## Restrictions on a possible counterexample

At density at most one, an instance of $N$ tasks is feasible if [at most one deadline lies below $N-1$](notes/one_deep_short_deadline.md), or if [at most two deadlines strictly exceed $N$](notes/two_deadlines_above_n.md) (generalizing the case of [exactly two deadlines at least $N$](notes/two_long_deadlines.md)). Fewer than two deadlines at least $N$ are impossible for $N\ge2$ at this density. Thus a counterexample needs at least two deadlines at most $N-2$ and at least three deadlines strictly greater than $N$.

The [construction for deadlines at least $N-1$](notes/unit_short_deadlines.md) allows arbitrary longer deadlines. The [construction for deadlines at most $N+1$](notes/unit_long_deadlines.md) allows arbitrary shorter deadlines. Together they imply feasibility at density at most one whenever all deadlines lie in an interval of four consecutive integers, with arbitrary multiplicities.

## A common deadline with exceptions

All results below assume $\rho\le1$. Write $N$ for the total number of tasks and $m_D$ for the number whose deadline is exactly $D$.

| Condition | Result at density at most one |
|---|---|
| $N-m_D\le6$ | Feasible for any common multiplicity and any exceptional deadlines. Fourteen rows of integer certificates cover the new six-exception case. [Six-exception proof and worked schedule](notes/six_exceptional_tasks.md) · [Five-exception proof and an instance requiring a common task to move](notes/five_exceptional_tasks.md) |
| $D\ge5$ and $m_D\ge D-4$ | The remaining tasks may have arbitrary deadlines and multiplicities. The proof reduces any counterexample with $D\ge97$ to six unbounded rows. [Four-vacant-column proof and certificates](notes/deficiency_four.md) · [Three-vacant-column theorem](notes/deficiency_three_finite.md) |

Consequently, for each deadline $D$ occurring in a counterexample, we must have $N-m_D\ge7$ and $m_D\le D-5$. Every deadline in a counterexample must also be at least 6. If 6 occurs, it occurs exactly once.

At $D\ge1000r^2$, write $r=D-m_D$. Repeatedly delete an exceptional task whose three visits can be appended at the end. A counterexample must leave a core whose exceptional count $k$ lies strictly between $4r/9$ and $13r/5$. Both endpoint constructions keep every common task in a fixed column. [Few exceptions relative to the vacant columns](notes/first_row_exceptions.md) · [Many exceptions relative to the vacant columns](notes/many_slow_exceptions.md)

## Progress on the general case

- A counterexample with the fewest tasks globally must have minimum deadline at least 12 by standalone native box checks (excluding minima 6 through 11, with task counts up to 75), and at least 15 together with the recursive certificate replays through minimum 14. [Finite search and checker](notes/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) · [Replay status](notes/fixed_minimum_replay_status.md)
- If a counterexample exists, one with the fewest tasks satisfies $N<6.855a$ and has maximum deadline less than $20.565a$, where $a$ is its minimum deadline. For any prescribed lower bound on the minimum deadline, a minimum-task counterexample among the instances satisfying that bound has $N<65a$ and maximum deadline below $195a$. [Global span](notes/three_date_span.md) · [Restricted span and numerical concentration](notes/quantitative_concentration.md)
- In every sufficiently large-minimum counterexample, the density shortfall $1-\rho$ and the sum of truncated log distances to a single harmonic template, weighted by reciprocal deadline, are each $O((1+\log a)/a)$. Some integer deadline occurs at least $c a/(1+\log a)$ times for an absolute $c>0$. [Logarithmic concentration](notes/logarithmic_concentration.md)
- Removing one task and reinserting its three visits gives a sufficient condition for ruling out a minimal counterexample. It remains open whether one can always choose a suitable task and insertion dates. [Reinsertion criterion](notes/retiring_column_reduction.md)

### Sufficiently large minimum deadlines

A [bounded-depth binary note](notes/explicit_binary_cutoff.md) develops a common explicit head-depth bound for the sparse-half, sparse-double and populated-binary coverage tests. The [interface audit and composed bound](notes/explicit_cutoff_audit.md) check the reduction conditional on the existing finite-profile and quantitative lifting theorems. Both the scalar allocation and typed phase-word regressions are reproducible; the numerical global cutoff remains unevaluated.

An [adaptive binary coverage research note](notes/adaptive_binary_cutoff.md) removes the finite slow-chain slack from the exponential depth factor by keeping slow phases fixed as anchors. The sparse tests also admit an amortized bound using the actual reciprocal gain across dyadic heads. Exact-rational phase-word regressions accompany the refinement; the original cutoff and lifting theorems remain the reference results.

A [source-credit populated binary refinement](notes/source_credit_binary.md) reuses the existing integer word construction to absorb a small negative exceptional net surplus when an ordinary endpoint source is available. Its alternative populated coverage branch places the inverse phase margin linearly, rather than inside the thirtieth power, in the size bound. The new dyadic bound retains the old branch; exact-rational budget and phase-word regressions accompany it. This is a conditional refinement, not an evaluated numerical cutoff.

An [adaptive single-band refinement](notes/adaptive_single_cutoff.md) allocates the surplus in each charge group in proportion to its length, replacing the inverse-square budget margin in the strict-word filler by a linear one. It also gives a direct, radius-free amortized cutoff for all-fast clipped profiles of total deficit at most $1-\kappa$ for fixed $\kappa>0$. Both refinements have exact-rational allocation and compressed fixed-slot regressions. The numerical global cutoff remains unevaluated.

A [bounded-depth single-band note](notes/explicit_single_band_cutoff.md) gives an alternative finite-dimensional QE route to the last coverage cutoff. The interface audit includes exact fixed-slot and compressed integer-date checks. Together the two reductions conditionally remove all increasing-depth coverage searches, without evaluating QE or replacing the reference lifting theorems.

**Density at most one suffices whenever the minimum deadline reaches the computable bound**
$$
 A=\max\{A_{\rm ent},\lceil 100U(B)/99\rceil\},\qquad a_0\le A.
$$
Here $A_{\rm ent}$ is the threshold for reaching one populated band, $B$ bounds the number of tasks outside it, and $U(B)$ comes from a terminating search for a finite cover by scheduling certificates. The reduction preserves at least $99/100$ of the input minimum. The numerical value of $A$ has not been computed. Standalone native box checks exclude minima 6 through 11, and recursive replays together with the native certification of the final 27 profiles of $a=14$ exclude minima through 14 for counterexamples with globally fewest tasks. Any such counterexample must therefore have $15\le a<A$. [Replay status](notes/fixed_minimum_replay_status.md) · [Computable global cutoff](notes/computable_large_minimum.md) · [Finite searches and minima already checked](notes/fixed_minimum_decision.md) · [Qualitative bounded-exception theorem](notes/bounded_arbitrary_exceptions.md)

**If counterexamples exist with arbitrarily large minimum deadline, there is a counterexample sequence on which all but $o(N)$ deadlines are $N+o(N)$**, where $N$ is the number of tasks. The error in the surviving group is uniform. The outliers in this one-band case may still grow in number.

To see this, first choose a sequence of counterexamples with $a\to\infty$ and scales $h$ comparable to $a$ such that, apart from $O(\sqrt{a(1+\log a)})$ tasks, **every deadline lies within $O(\sqrt{a(1+\log a)})$ days of $h$ or $2h$**. Either band may be empty. The exceptional tasks have total density $O(\sqrt{(1+\log a)/a})$.

To obtain this sequence, keep each prescribed minimum-deadline cutoff when selecting a counterexample with the fewest tasks. The resulting deadline ratio is bounded by 3300. Logarithmic concentration then gives two or three bands with the width and exceptional count above. In the three-band case the centers may be rounded to $2g,3g,6g$. If both outer counts exceed 2000 times $w+q+1$, where $w$ is the width on either side and $q$ the exceptional count, the instance has a schedule. Otherwise one outer band has only $O(w+q+1)$ tasks. If the first band is small, the remaining centers are $3g,6g$. If the last band is small, include it among the exceptions and apply the two-band theorem at $2g,3g$. It forces one of these two bands also to have only $O(w+q+1)$ tasks. This leaves one center, which can serve as $h$. In each application $g$ is comparable to $a$, every exceptional deadline is at least $a$, and $w+q+1=o(a)$. [Three bands with outliers](notes/three_bands_with_outliers.md) · [Two populated bands in ratio two to three](notes/two_three_sublinear_outliers.md)

For this sequence the smaller of the two band counts must be $o(a)$. Otherwise a subsequence would have both counts bounded below by a fixed multiple of $h$, and the remaining $o(h)$ tasks would be schedulable with them by the new theorem. Write $D$ for the center of the larger band and $M$ for its count. All tasks outside it have total density $o(a)/a=o(1)$. Since $D$ is comparable to $a$ and the density tends to one, $M/D=1+o(1)$. Consequently $N=M+o(a)=D+o(D)$, which gives the asserted concentration at the task count. [Two populated bands with sublinear exceptional count](notes/binary_growing_outliers.md) · [Density shortfall](notes/logarithmic_concentration.md)

The endpoint is rigid even in an exactly aligned two-band calendar. Suppose $m$ tasks have deadlines at most $h$, another $b$ have deadlines at most $2h$, and $2m+b=2h$. By day $2h$ each short task must have received exactly two visits and each long task exactly one. The first $h$ days contain distinct labels. A short task visited twice by $h$ would need its third visit by $2h$, and a long task has only one visit by $2h$. For the label first visited on day $x\le h$, the next visit still owed after day $2h$ is due by day $2h+x$. Induction on $x$ forces that visit to occur exactly on day $2h+x$. In particular each short task has dates $x,h+x,2h+x$.

### What a single populated band can absorb

Here $N$ is the total task count, all but $o(N)$ tasks have deadline $N+o(N)$ uniformly, and density is at most one. Each scheduling assertion below applies to all sufficiently large instances.

| Exceptional deadlines | Result |
|---|---|
| At most a fixed $B$ arbitrary deadlines | All sufficiently late instances fit, including at exact density one. The ordinary deadlines may all differ independently by $o(N)$. [Proof](notes/bounded_arbitrary_exceptions.md) · [Resonant fast groups](notes/finite_resonant_fast.md) · [Integral slow groups](notes/finite_integral_slow.md) |
| $a$ deadlines $3N/2+o(N)$ and $b$ deadlines $3N+o(N)$, with $q=a+b=o(N)$ | Every split fits, including fixed counts or either group alone. If $q\to\infty$, another $s=o(q)$ arbitrary deadlines fit for every split, including $b=0$. [Proof and density-one example beyond the harmonic-mean bound](notes/sparse_slow_pair.md) |
| $a$ deadlines $2N/3+o(N)$ and $c$ deadlines $2N+o(N)$, with $q=a+c\to\infty$ and $q=o(N)$ | All fit for every split, together with $s=o(q)$ arbitrary further deadlines, assuming the global minimum diverges. The widths are independently $o(N)$ and may exceed $q$. Either outer count may be zero. [Full theorem and an explicit density-one family](notes/sparse_outer_secondary.md) · [Fast majority](notes/fast_majority_secondary.md) · [Slow majority with a bounded exceptional list](notes/slow_majority_secondary.md) |
| Only deadlines $2N+o(N)$ outside the ordinary band | All fit for every $q=o(N)$, including fixed counts and the two-label boundary. [Double-period proof](notes/single_sparse_double_period.md) |
| Boundedly many pairs, each with a deadline $2N/3+o(N)$ and a deadline $2N+o(N)$ | Equal numbers of the two types fit for every fixed pair count. [Shared-date construction](notes/single_band_paired_outliers.md) |
| $q$ deadlines $N/2+o(N)$, with $q\to\infty$ and $q=o(N)$ | They fit with $s=o(q)$ further tasks of arbitrary deadlines. Density forces the minimum deadline to diverge in this regime. The two bands may have independent sublinear widths. [Half-period absorption theorem](notes/sparse_half_secondary.md) · [Four-row construction for the two bands](notes/single_sparse_half_period.md) |
| $q_2$ deadlines $N/2+o(N)$ and $q_3\to\infty$ deadlines in $[cN,(1/3+o(1))N]$, $c>0$ fixed | All fit even with $s=o(q_3)$ further arbitrary deadlines at least $cN$. The construction covers $q_3=o(q_2)$ as well as a positive proportion near or below one third. [Terminal dates and ordinary returns](notes/single_sparse_thirds_and_halves.md) |
| Faster deadlines $e_i\le N$ approaching the main band from below | Order $b_i=1-e_i/N$ from largest to smallest. If their limits have infinitely many positive terms and finite sum, the profile fits together with any fixed number of additional tasks with limiting ratios in $(1,\infty]$, for any value of the sum. The earlier sum-below-one condition also covers finite profiles of faster tasks. [Any fixed number of slower tasks](notes/fixed_slow_carry.md) · [Two slower tasks](notes/two_slow_carry.md) · [One slower task](notes/single_slow_carry.md) · [Faster tasks alone](notes/single_band_carries.md) · [Single-chain construction](notes/single_band_accumulating_fast.md) |
| Slower deadlines $e_i\ge(1+\eta)N$ for fixed $\eta>0$ | For any $1\le q=o(N)$, a mean reciprocal ratio $q^{-1}\sum_i N/e_i\ge 2/3+\delta$ with fixed $\delta>0$ suffices. All $q=o(N)$ deadlines $e_i\ge(2+\eta)N$ also fit, with no upper bound. [Slow-task schedules](notes/single_band_slow_chains.md) |
| Boundedly many faster deadlines with limiting ratios in $(1/3,1/2)$ | Every combination fits. Other permitted groups include ratios at most $1/3$, at $1/2$, and above $3$, under the detailed hypotheses. A separate construction handles any $4k$ ratios in $(1/2,2/3)$. [Fast-task dates](notes/single_band_fast_chains.md) |

In any reduced counterexample sequence, for each fixed $\delta>0$ only $O_\delta(1)$ deadlines lie outside $[(1-\delta)N,(1+\delta)N]$. An unbounded count there would produce a growing group concentrated near one of the three pairs $\{1/3,1/2\}$, $\{2/3,2\}$ and $\{3/2,3\}$. Each pair can absorb the remaining lower-order list. For the first pair, a positive fraction near $N/3$ invokes the third-period construction, while a vanishing fraction leaves a growing half-period group and $o(q)$ further tasks. [Third-period construction](notes/single_sparse_thirds_and_halves.md) · [Half-period absorption](notes/sparse_half_secondary.md) · [Two-thirds and double periods](notes/sparse_outer_secondary.md) · [Three-halves and triple periods](notes/sparse_slow_pair.md)

At the single-populated-band stage there is a **computable bound $B$ independent of all population ratios and of $a$**. At width $10^{-42}G$ the sampling argument leaves fewer than $42\cdot10^{102}$ labels outside a three-center template. If halves dominate thirds, already $10^{20}(s+1)$ thirds and $10^{10}$ halves suffice for a schedule, where $s$ is the off-template count. At the mixed centers the fast-majority calendar and the slow-helper calendar also handle vanishing proportions. The two remaining binary pairs use finite searches over return placements. Equation (3) in the proof gives $B$ at the original entry $v+2\le10^{-42}G$. Its value has not been evaluated. For bounded-span inputs already at the one-band stage, repeated sampling preserves at least $0.99a$ while reaching this template. There is now a computable scale $A_{\rm ent}=10^{400000}(T+2)^{180}$ for reaching that stage from arbitrary input. Here $T$ is the first successful depth of a populated-binary coverage test with fixed rational parameters. A counterexample above this scale yields one at the original entry with minimum at least $0.99$ times the input minimum. The stopping depth has not been evaluated. The single-band search uses this $B$ and the normalized deficit bound $63B$ to obtain the scheduling threshold $U(B)$. [Reduction from a general instance](notes/general_to_single_band.md) · [Uniform bound and entry hypotheses](notes/ratio_independent_exception_bound.md) · [Sampling and deficit cutoff](notes/sampling_template_bound.md)

Consequently the reduced instances have a constant $A$ such that at most $A$ deadlines exceed $N+A$ and $\sum_i(N-d_i)_+=O(N)$. Only finitely many limiting ratios can exceed one. If infinitely many lie below one, their summable deficits and the fixed list of slower tasks give a schedule. Thus, if counterexamples exist with arbitrarily large minimum deadline, one can select a counterexample sequence and a fixed number $B$ such that after deleting at most $B$ tasks from each instance, all remaining deadlines are uniformly $N+o(N)$. The [bounded-exception theorem](notes/bounded_arbitrary_exceptions.md) excludes this last possibility, proving the large-minimum assertion above. [Reduction and precise quantifiers](notes/single_band_sparse_reduction.md) · [Fixed slower tasks with infinitely many faster tasks](notes/fixed_slow_carry.md)

### What can be scheduled around a $1:2$ pair

Let $m,b$ be the respective task counts in the ordinary bands $g\pm w,2g\pm w$, with $w=o(g)$, and assume density at most one. A populated band in this paragraph contains at least $\eta g$ tasks for a fixed $\eta>0$.

**Two populated bands can accommodate any $q=o(g)$ outliers when the minimum deadline tends to infinity.** At density at most one every sufficiently late instance has a three-visit schedule, even if $q$ tends to infinity. Both the ordinary and exceptional deadlines can vary independently. If infinitely many exceptional ratios accumulate at the ordinary centers, the construction schedules a slowly growing number $n$ of them on shared first- and third-row columns. Their required columns can be spaced at least a constant times $g/n$ days apart, while the remaining ordinary width is $o(g/n)$. [Theorem and proof](notes/binary_growing_outliers.md) · [Return dates and spacing](notes/binary_growing_return_chains.md) · [An explicit growing family](notes/binary_growing_outliers.md#a-family-in-which-the-number-outside-both-bands-must-grow)

* For bounded exceptional counts, the proof gives individual dates on the first three rows and the tail, including at equality in its displacement estimate. [Bounded-outlier theorem](notes/binary_bounded_outliers.md) · [Zero limiting gain](notes/binary_mid_slow_chains.md#zero-gain-and-the-ordinary-source)
* With both bands populated and no outliers, all sufficiently large instances are schedulable. Deadlines in either band may move independently in both directions. Longer deadlines allow some tasks to finish early, giving the tasks with shorter deadlines enough room to move earlier on each return. [Two populated bands of sublinear width](notes/binary_sublinear_width.md)
* With both ordinary bands populated, $q=o(g)$ tasks of deadlines $(2/3+o(1))g$ always fit for sufficiently large $g$. The result allows arbitrary counts and parities. In fact their deadlines may range independently from $cg$ up to $(2/3+o(1))g$ for any fixed $c>0$. For a growing sparse group, reserve the last few days of $H=3q+2m+b$ for visits to eligible rare or middle tasks; this ensures that the long tasks start in time. For bounded $q$, use three early positions per exception in a two-band schedule. [Growing sparse group, with schedules on both sides of balance](notes/resonant_unbalanced_counts.md) · [Bounded sparse group](notes/resonant_bounded_outliers.md)
* For $q=o(g)$ arbitrary outliers of deadlines $e_i\ge cg$, let $p=\sum_i1/e_i$. Their visits can be reserved using at most $pd+O_c(\log(q+2))$ days in every window of length $d\le3g$. With both bands populated, this gives a schedule even at density one if enough ordinary deadlines, after multiplication by $1-p$, exceed their count-based targets by more than the logarithmic error. There is also a one-band version. [Reservation bound and precise counts](notes/sparse_calendar_reservations.md)
* A growing sparse band near $2g/3$ also tolerates $s=o(q)$ further tasks with arbitrary deadlines at least $cg$. Consequently, with two populated ordinary bands and $q\to\infty$ bounded-span outliers, a counterexample must have a vanishing fraction of outliers outside every fixed neighborhood of $\{1,2\}$. A positive fraction near $2/3$ can no longer account for an obstruction. [Allowing further arbitrary deadlines](notes/resonant_secondary_outliers.md) · [Fractional reservation and reclassification argument](notes/off_resonance_outliers.md)
* For two populated **exact** periods $g,2g$, arbitrary outliers with $q=o(g)$ can all be accommodated when their deadlines are at least $2g$, or when all are in $[10q,8g/9]$. The latter construction can also absorb $o(q)$ outliers of unrelated deadlines when the other $q-o(q)$ deadlines are $(2/3+o(1))g$ and the minimum outlier deadline is at least $10q$. For fully arbitrary deadlines there is a reduction to one common deadline with the same $q$ outliers when $g-m_g\ge3q$. A separate finite reduction lifts schedules from smaller exact periods and gives a finite cutoff for fixed rational exceptional slopes with fixed additive offsets and fixed $g-m-b/2$. [Constructions and exact-period reduction](notes/binary_slow_outliers.md) · [Phase choice and finite descent](notes/balanced_phase_descent.md)

In particular, for any counterexample sequence with minimum deadline tending to infinity and two such populated bands, the outside count must satisfy $\liminf q/g>0$. Otherwise a subsequence with $q=o(g)$ would admit a schedule. The general density-one conjecture remains open.

The [research overview](notes/three_visits.md) collects earlier finite enumerations, more feasible subclasses, and counterexamples for four visits.

## Reproducing the results

Run these commands from `3-Visits/`. The scale-free word-certificate checks use the Python standard library and the `z3` command-line program on PATH.

```sh
python3 -B scripts/check_six_exceptional.py
python3 -B scripts/audit_five_exceptional.py 6
python3 -B scripts/check_five_exceptional.py
python3 -B scripts/audit_five_exceptional.py
python3 -B scripts/check_deficiency_three_finite.py
python3 -B scripts/check_deficiency_three_large_k.py
python3 -B scripts/check_many_slow_exceptions.py
python3 -B scripts/check_sparse_slow_pair.py
python3 -B scripts/check_sparse_half_secondary.py
python3 -B scripts/check_single_band_carries.py
python3 -B scripts/check_fixed_slow_carry.py
python3 -B scripts/check_finite_exceptions.py
python3 -B scripts/check_finite_resonant_fast.py
python3 -B scripts/check_two_deadlines_above_n.py
```

The [four-vacant-column proof](notes/deficiency_four.md) gives the commands for compiling its candidate-word generator and replaying its finite checks and two large-width encodings.

The six- and five-exception catalogues each have a negative-cycle check and a second check by column elimination. The cycle checkers also reconstruct schedules and replay their dates. The three-free-column checks cover its finite branches and four unbounded families. The final five commands check the fixed-column construction through its $13r/5$ endpoint, the sparse slow-pair calendars, sample half-period calendars with secondary tasks, the carry construction for faster exceptions, and the lattice windows and physical calendars for a fixed number of slower tasks.
