# Finite scheduling with three visits

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

Every instance of density at most $0.8502$ is feasible. The proof uses a shorter span bound for a minimum-task counterexample, two infinite scheduling results, and the existing finite verification through nine tasks. Theorem 6.3 of Guo's preprint gives the earlier guarantee of $17/20$. [Proof of the $0.8502$ guarantee](notes/three_date_span.md) · [Guo's preprint](https://doi.org/10.5281/zenodo.24621183)

## A common deadline with exceptions

All results below assume $\rho\le1$. Write $N$ for the total number of tasks and $m_D$ for the number whose deadline is exactly $D$.

| Condition | Result at density at most one |
|---|---|
| $N-m_D\le5$ | Feasible for any number of common-deadline tasks and any exceptional deadlines. The reduction needs only 12 groups of certificates and includes an example where a common-deadline task must move. [Proof and examples for five exceptions](notes/five_exceptional_tasks.md) |
| $D\ge4$ and $m_D\ge D-3$ | The remaining tasks can have arbitrary deadlines and multiplicities. Designate $D-3$ of the common-deadline tasks and include the rest in the proof along with the other tasks. [Reduction and certificates](notes/deficiency_three_finite.md) |

Consequently, for each deadline $D$ occurring in a counterexample, we must have $N-m_D\ge6$ and $m_D\le D-4$. Instances with $D\le3$ are covered by the [small-deadline results](notes/small_minima.md).

## Progress on the general case

- If a counterexample exists, one with the fewest tasks satisfies $N<6.855a$ and has maximum deadline less than $20.565a$, where $a$ is its minimum deadline. For any prescribed lower bound on the minimum deadline, a minimum-task counterexample among the instances satisfying that bound has $N<1100a$ and has maximum deadline below $3300a$. [Both span bounds](notes/three_date_span.md)
- In every sufficiently large-minimum counterexample, the density shortfall $1-\rho$ and the sum of truncated log distances to a single harmonic template, weighted by reciprocal deadline, are each $O((1+\log a)/a)$. Some integer deadline occurs at least $c a/(1+\log a)$ times for an absolute $c>0$. [Logarithmic concentration](notes/logarithmic_concentration.md)
- Removing one task and reinserting its three visits gives a sufficient condition for ruling out a minimal counterexample. It remains open whether one can always choose a suitable task and insertion dates. [Reinsertion criterion](notes/retiring_column_reduction.md)

### The remaining shape of large-minimum counterexamples

Suppose counterexamples exist with arbitrarily large minimum deadline. Then there is a sequence of counterexamples with $a\to\infty$ and scales $h$ comparable to $a$ such that, apart from $O(\sqrt{a(1+\log a)})$ tasks, **every deadline lies within $O(\sqrt{a(1+\log a)})$ days of $h$ or $2h$**. Either band may be empty. The exceptional tasks have total density $O(\sqrt{(1+\log a)/a})$.

To obtain this sequence, keep each prescribed minimum-deadline cutoff when selecting a counterexample with the fewest tasks. The resulting deadline ratio is bounded by 3300. Logarithmic concentration then gives two or three bands with the width and exceptional count above. In the three-band case the centers may be rounded to $2g,3g,6g$. If both outer counts exceed 2000 times $w+q+1$, where $w$ is the width on either side and $q$ the exceptional count, the instance has a schedule. Otherwise one outer band has only $O(w+q+1)$ tasks. If the first band is small, the remaining centers are $3g,6g$. If the last band is small, include it among the exceptions and apply the two-band theorem at $2g,3g$. It forces one of these two bands also to have only $O(w+q+1)$ tasks. This leaves one center, which can serve as $h$. In each application $g$ is comparable to $a$, every exceptional deadline is at least $a$, and $w+q+1=o(a)$. [Three bands with outliers](notes/three_bands_with_outliers.md) · [Two populated bands in ratio two to three](notes/two_three_sublinear_outliers.md)

The endpoint is rigid even in an exactly aligned two-band calendar. Suppose $m$ tasks have deadlines at most $h$, another $b$ have deadlines at most $2h$, and $2m+b=2h$. By day $2h$ each short task must have received exactly two visits and each long task exactly one. The first $h$ days contain distinct labels. A short task visited twice by $h$ would need its third visit by $2h$, and a long task has only one visit by $2h$. For the label first visited on day $x\le h$, the next visit still owed after day $2h$ is due by day $2h+x$. Induction on $x$ forces that visit to occur exactly on day $2h+x$. In particular each short task has dates $x,h+x,2h+x$.

### What can be scheduled around a $1:2$ pair

Write the ordinary bands as $g\pm w,2g\pm w$, with $w=o(g)$, and assume density at most one. A populated band in this paragraph contains at least $\eta g$ tasks for a fixed $\eta>0$.

* With both bands populated and no outliers, all sufficiently large instances are schedulable. Deadlines in either band may move independently in both directions. Longer deadlines allow some tasks to finish early, giving the tasks with shorter deadlines enough room to move earlier on each return. [Two populated bands of sublinear width](notes/binary_sublinear_width.md)
* With both ordinary bands populated, $q=o(g)$ tasks of deadlines $(2/3+o(1))g$ always fit for sufficiently large $g$. The result allows arbitrary counts and parities. In fact their deadlines may range independently from $cg$ up to $(2/3+o(1))g$ for any fixed $c>0$. For a growing sparse group, reserve the last few days of $H=3q+2m+b$ for visits to eligible rare or middle tasks; this ensures that the long tasks start in time. For bounded $q$, use three early positions per exception in a two-band schedule. [Growing sparse group, with schedules on both sides of balance](notes/resonant_unbalanced_counts.md) · [Bounded sparse group](notes/resonant_bounded_outliers.md)
* For $q=o(g)$ arbitrary outliers of deadlines $e_i\ge cg$, let $p=\sum_i1/e_i$. Their visits can be reserved using at most $pd+O_c(\log(q+2))$ days in every window of length $d\le3g$. With both bands populated, this gives a schedule even at density one if enough ordinary deadlines, after multiplication by $1-p$, exceed their count-based targets by more than the logarithmic error. There is also a one-band version. [Reservation bound and precise counts](notes/sparse_calendar_reservations.md)
* A growing sparse band near $2g/3$ also tolerates $s=o(q)$ further tasks with arbitrary deadlines at least $cg$. Consequently, with two populated ordinary bands and $q\to\infty$ bounded-span outliers, a counterexample must have a vanishing fraction of outliers outside every fixed neighborhood of $\{1,2\}$. A positive fraction near $2/3$ can no longer account for an obstruction. [Allowing further arbitrary deadlines](notes/resonant_secondary_outliers.md) · [Fractional reservation and reclassification argument](notes/off_resonance_outliers.md)
* For two populated **exact** periods $g,2g$, arbitrary outliers with $q=o(g)$ can all be accommodated when their deadlines are at least $2g$, or when all are in $[10q,8g/9]$. The latter construction can also absorb $o(q)$ outliers of unrelated deadlines when the other $q-o(q)$ deadlines are $(2/3+o(1))g$ and the minimum outlier deadline is at least $10q$. For fully arbitrary deadlines there is a reduction to one common deadline with the same $q$ outliers when $g-m_g\ge3q$. [Constructions and exact-period reduction](notes/binary_slow_outliers.md)

Consider a remaining counterexample sequence with two populated ordinary bands, $o(g)$ other tasks and minimum deadline at least $cg$. At least one task must have deadline greater than $(2/3+\delta)g$ and be at least $\delta g$ away from both $g$ and $2g$ for some fixed $\delta>0$ along all sufficiently large instances. Otherwise a subsequence could move all tasks within $o(g)$ of $g,2g$ into the ordinary bands and every remaining deadline would satisfy the new sparse-group theorem. A bounded number of unrelated deadlines can still matter. Sequences with only one populated ordinary band also require separate treatment. The general density-one conjecture remains open.

The [research overview](notes/three_visits.md) collects earlier finite enumerations, more feasible subclasses, and counterexamples for four visits.

## Reproducing the results

Run these commands from `3-Visits/`. The five-exception and three-free-column checks use the Python standard library and the `z3` command-line program on PATH.

```sh
python3 -B scripts/check_five_exceptional.py
python3 -B scripts/audit_five_exceptional.py
python3 -B scripts/check_deficiency_three_finite.py
python3 -B scripts/check_deficiency_three_large_k.py
```

The first two commands verify the five-exception certificates by negative cycles and by elimination, respectively. The first also reconstructs the actual dates and checks each day of the schedule. The last two cover the finite branches in the three-free-column reduction and the four remaining unbounded parameter families, respectively.
