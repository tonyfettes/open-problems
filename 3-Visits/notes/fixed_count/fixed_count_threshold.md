# Fixed-task-count thresholds for three visits

This note compares the anchor-cluster construction of Fabian Fetik with the
local insertion and multi-row constructions already in this repository. It
also proves an all-size obstruction, proves the proposed matching lower bound
in two structural regimes, and supplies a finite exact check for task counts
through nine. A [subsequent computation](../anchors/tight_pairs.md#finite-fixed-count-verification)
extends the finite result through fifteen. A [box proof](box_counts.md) reaches $n=28$. The unrestricted lower bound
remains a conjecture. A [three-chain construction](maximum_plus_two.md)
extends the maximum-deadline result to $n+2$ for arbitrary task counts.
A [construction using short runs](minimum_minus_two.md) extends the
minimum-deadline result to $n-2$.

## 1. Relation to the two-visit proofs

For fixed task count $n\ge2$, Fetik's Theorem B in
[*Sharp density thresholds for finite two-visit scheduling*](https://doi.org/10.5281/zenodo.23089289)
states that the minimum infeasible two-visit density is
$\alpha_n=1+1/[n(n-1)]$, attained uniquely by $(n-1,n,\ldots,n)$.
See the [source and inspection record](../../../2-Visits/README.md#full-density-one-results).
The argument packs intervals of short-task deficits into nondecreasing
long-task capacities, keeping two orders of visits. The ordered reciprocal
inequality proves that the auxiliary calendar meets its completion bounds.

There are several closely related earlier constructions in this repository:

- [Packing deadline deficits](../../../2-Visits/notes/constructions/packing_progress.md) and
  [the single-machine clock](../../../2-Visits/notes/constructions/clock_progress.md) model
  shortened deadlines as extra demand intervals. The final
  [proportional-block proof](../../../2-Visits/density_one.md) controls overlap
  with reciprocal-density budgets, then globally matches free slots by EDF.
  Fetik instead preserves each cluster's partner slice and controls the
  relative ranks in two separate permutations.
- [Irreducible local insertion obstructions](../../../k-Visits/notes/obstruction_cores/obstruction_cores.md)
  ask for permutations $p,q$ of $1,\ldots,m$ with $p_i+q_i\le d_i$.
  Writing $p_i=m+1-r_i$, $q_i=s_i$ identifies this with a two-round gap
  $m+s_i-r_i$ plus one inserted day. The balanced deficient-total obstruction
  $C_m=(m,m+1,\ldots,m+1)$ is the one-day-shifted analogue of Fetik's
  fixed-count obstruction. The full local extremal conjecture is not a
  consequence of Fetik's theorem: a general two-visit word need not be a pair
  of rounds, and reciprocal densities change upon shifting deadlines.
- For three visits, [unit short deadlines](unit_short_deadlines.md),
  [unit long deadlines](unit_long_deadlines.md), [one deep short deadline](second_minimum.md#second-construction)
  and [bounded-width packets](fixed_width_packets.md) already use successive
  exchanges of ranks, with long tasks paying for short-task displacement.
  A third round needs compatible exchanges on both boundaries. Even at unit
  density, $(3,6,6,6,6)$ has no schedule consisting of three permutations of
  five tasks: the third visit of the deadline-three task would be at least
  day 11 but must be by day 9. It is feasible by the two-deadline theorem.
  Thus early retirement and late first visits must be allowed in any general
  extension of the two-permutation method.

## 2. A sharpness family for all task counts

Let $\theta_{3,n}$ denote the infimum of densities of infeasible instances
with exactly $n$ tasks. For $n\ge3$ put
$$
 E_n=(n-1,\underbrace{n,\ldots,n}_{n-2},n+1),\qquad
 \beta_n=1+\frac{2}{(n-1)n(n+1)}.
$$
For $n=2$ set $E_2=(1,3)$, $\beta_2=4/3$.

**Theorem.** $E_n$ is infeasible for three visits for every $n\ge2$,
has density $\beta_n$, and becomes feasible upon increasing any one
deadline by one. Consequently $\theta_{3,n}\le\beta_n$.

The case $n=2$ is immediate: a deadline-one task must occupy the first
three days, so the deadline-three task cannot start in time.

For $n\ge3$ call the deadline-$(n+1)$ task $X$. The other $n-1$ tasks
form $C_{n-1}$. Whenever all of them have a visit strictly before a day
assigned to $X$ and still need a visit strictly after that day, compress
their preceding and following visits separately towards that day.
Their gaps would be at least the sums of two permutations of
$1,\ldots,n-1$. These sums total $n(n-1)$, but the core's deadlines sum to
$n(n-1)-1$. This is impossible.

All core tasks must first visit by day $n$. If $X$ first visits on day
$n+1$, the core has already started and no core task can have finished:
finishing one and starting the others would require $(n-1)+2=n+1$
visits before that day. Hence $X$ starts by day $n$. The first $n$ days
then consist exactly of one visit of every task. In fact $X$ cannot be
the last of these first visits, by the core obstruction. It therefore
starts by $n-1$, and its second visit is due by $2n$. The second visits
of all core tasks are also due by $2n$. Thus exactly two visits of each
task fill the first $2n$ days, so no core task can finish before the
second visit of $X$. That visit is forbidden by the core obstruction,
a contradiction.

The reciprocal sum is
$$
 \frac1{n-1}+\frac{n-2}{n}+\frac1{n+1}
 =1+\frac{2}{(n-1)n(n+1)}.
$$
To check immediate relaxations, name the short task $A$, the long task
$X$, and the neutral tasks $B_1,\ldots,B_{n-2}$.

- Raising the shortest deadline to $n$ permits ordinary round robin.
- Raising a neutral deadline to $n+1$ gives two long tasks $X,Y$.
  For $n\ge4$ use the three rows starting with $XYA$, $XAY$, $AXY$,
  followed by the same remaining labels each time. For $n=3$ the
  deadlines $(2,4,4)$ admit the word ABA C A B C B C (remove spaces).
- Raising the long deadline to $n+2$ permits the word
  $AA B_1\cdots B_{n-2} A X (B_1\cdots B_{n-2}X)^2$.
  The first dates of the neutral labels are $3,\ldots,n$ and their
  successive gaps are $n,n-1$; the three dates of $A$ are $1,2,n+1$;
  $X$ first visits on $n+2$ and then every $n-1$ days.

For $n=2$ the relaxed instances $(2,3)$ and $(1,4)$ admit round robin
and AAABBB respectively. Monotonicity covers every proper componentwise
relaxation (up to sorting) of $E_n$.

This proves the $k=3$ case of the proposed core-plus-tail converse for
every core size $m=n-1\ge2$ at the boundary $M=m+2$; all smaller tail
deadlines are excluded by monotonicity. See
[the original local-core conjecture](../../../k-Visits/notes/obstruction_cores/obstruction_cores.md#finite-visit-consequences-and-open-questions).
The old candidate $\theta_{3,n}=\alpha_n$ is already false for $n=3$:
$(2,3,4)$ is infeasible at $13/12<7/6$. The new upper bound approaches
one at order $n^{-3}$, not $n^{-2}$.

**Conjecture.** For every $n\ge2$, every $n$-task instance of density
at most $\beta_n$ other than $E_n$ is feasible. In particular the
infimum is attained, and the endpoint obstruction is unique up to
relabelling. This implies the density-one conjecture, but is stronger
than it.

## 3. A matching lower bound when the largest deadline is at most n+1

**Theorem.** For $n\ge3$, if $\rho\le\beta_n$ and $\max d_i\le n+1$,
every instance except $E_n$ is feasible.

For $n=3$, the only qualifying profiles with a deadline less than 3
are $(2,3,4)$ and $(2,4,4)$; the latter has a valid word as above.
If all deadlines are at least $n$, use round robin. Assume henceforth
$n\ge4$ and at least one short deadline.

Use the notation and construction of
[upper_deadline.md](upper_deadline.md). Short deadlines are $n-q_i$,
$q_0=H\ge q_1\ge\cdots\ge q_m\ge1$; put
$Q=\sum_i q_i$. There are $\ell$ long labels with deadline $n+1$
and $z$ neutral labels. Put $\varepsilon=2/(n-1)<1$. The new density
promise gives
$$
 \ell\ge Q+S-\varepsilon,\qquad
 S=\sum_i\frac{q_i(q_i+1)}{n-q_i}.
$$
Each summand is at least $\varepsilon$, with equality only for $q_i=1$.
Unless there is exactly one short label of deficit one, integrality gives
$\ell\ge Q+1$. In that exceptional single-short case, $\ell\ge Q=1$;
equality gives exactly $E_n$, so again $\ell\ge Q+1$ outside the
obstruction.

The existing construction uses one longest-deficit short $A$, one long
$C$, disjoint ordered long lists $U,L_i$ of lengths $H,q_i$, and the
remaining nonshort labels $V$ of size $v=z+\ell-Q-1$. Its first two rows
are
~~~
A U A (L1 S1) ... (Lm Sm) V
C A U (S1 L1) ... (Sm Lm) V
~~~
The third row deletes $A$ from the second, appends $C$, and shifts each
$S_i$ left across the last $q_i-1$ labels of its preceding long list.
All gap bounds follow exactly as in the cited construction, once
$H+1\le n-H$ and the other short labels' first visits have been checked.

If $2H\ge n$, the density is at least
$$
 \frac1{n-H}+\frac{n-1}{n+1}
 =1+\frac{2H-n+1}{(n-H)(n+1)}
 \ge1+\frac{2}{n(n+1)}>\beta_n.
$$
Hence $H+1\le n-H$, as needed for $A$.

For a short label $S_i$ with deficit $q=q_i$, put
$W=\sum_{j>i}(q_j+1)$. If its first date in row one fails, then
$v+W\le q-1$. The row length gives
$\sum_{j\le i}(q_j+1)=n-1-v-W$ (including $q_0$).
Consequently
$$
 v+1\ge\ell-Q\ge S-\varepsilon
 \ge\frac{q(n-1-v-W)}{n-q}-\varepsilon
 \ge q-\varepsilon.
$$
Since $\varepsilon<1$, $v\ge q-1$; together with the failure condition
this forces $v=q-1$, $W=0$. Also $\ell-Q=q-z\ge q-\varepsilon$,
so $z=0$. If any deficit $h$ exceeds $q$, the difference between its
actual contribution to $S$ and the lower bound used above is
$$
 (h+1)\left(\frac h{n-h}-\frac q{n-q}\right)
 \ge\frac{n(q+2)}{(n-q-1)(n-q)}>\varepsilon.
$$
That contradicts $\ell-Q=q$. Thus every deficit equals $q$.
If there are $r$ short labels, $r(q+1)=n-q$ and
$\ell=n-r=(r+1)q$. The density is exactly
$r/[r(q+1)]+(r+1)q/[(r+1)(q+1)]=1$. The two-deadline
clock construction in [upper_deadline.md](upper_deadline.md) applies.
All other cases are covered by the original three-row construction.
This proves the theorem, without invoking the unrestricted density-one
conjecture.

## 4. A matching lower bound when the shortest deadline is at least n-1

**Theorem.** For $n\ge3$, if $\rho\le\beta_n$ and $\min d_i\ge n-1$,
every instance except $E_n$ is feasible.

Use the notation and construction of
[unit_short_deadlines.md](unit_short_deadlines.md). Let $r\ge1$ be the
number of short tasks of deadline $n-1$, $b$ the number of long tasks
with excesses $c_j=d_j-n\ge1$, $T=r+b$, and $C=\sum_j c_j$.
The rest have deadline $n$. The density promise reads
$$
 \frac r{n-1}-\sum_j\frac{c_j}{n+c_j}
 \le \frac{2}{(n-1)(n+1)}.
$$
If $C\le r$, the left side is at least
$r/(n-1)-C/(n+1)\ge 2r/[(n-1)(n+1)]$. Equality in the promise
requires $r=C=1$, giving $E_n$. Otherwise $C\ge r+1$ and $b\ge1$.
When $T<n$, this is exactly the capacity condition for the cited
construction (if all $c_j=1$, use Section 3). For $b=1$ it gives
$c_1\ge r+1$. For $b\ge2$ with largest excess $c_*\ge2$, allocate
$r$ shorts to capacities $c_*-1$ and the other $c_j$, with at least
one assigned to $c_*-1$.

For $T=n$ and $b=1$, the short tasks contribute density one alone,
so the one long deadline is at least $1/(\beta_n-1)
=n(n-1)(n+1)/2\ge3n-2$. Schedule the $n-1$ shorts by round robin
and append the long task. For $T=n$, $b\ge2$, the original construction
needs $r\le C-\min c_j-1$, unless all excesses equal $c$ and
$r=(b-1)c$ (the density-one two-class clock).

Write $a=\min c_j$, $S=C-a$. If $S\ge r+1$, the needed capacity holds:
reserve the smallest excess for last and do not assign shorts after
it. Otherwise $S\le r$. Put $t=r-S\ge0$, $u=S-(b-1)a\ge0$.
Since $n=r+b$, Jensen's inequality gives
$$
 \rho-1\ge\frac b{n+C/b}-\frac b{n+r/(b-1)}
 \ge\frac{(bt+u)(b-1)}{b^2(n-1)^2}.
$$
Indeed $r/(b-1)-C/b=(bt+u)/(b(b-1))$ and
$n+r/(b-1)=b(n-1)/(b-1)$. If $t\ge1$, the final expression is
at least $1/[2(n-1)^2]>\beta_n-1$.
If $t=0$, $u\ge2$, then $r=S\ge b$, so $b\le n/2$.
The final expression is at least
$1/[b(n-1)^2]\ge2/[n(n-1)^2]>\beta_n-1$.

For $t=u=0$ all excesses equal $a$ and $r=(b-1)a$, so use the
density-one equality construction. The remaining case $t=0,u=1$
has $b-1$ excesses equal $a$ and one equal $a+1$, with
$n=(b-1)(a+1)+2$. Here the exact density excess is
$$
 \rho-1=\frac{a+2}{(n-1)(n+a)(n+a+1)}.
$$
It exceeds $\beta_n-1$ for $n\ge5$, since after clearing
positive denominators the difference in numerators is
$a(n^2-3n-2a-2)>0$ using $1\le a\le n-3$.
The only possibility at smaller $n$ is $n=4,a=1,b=2$, the profile
$(3,3,5,6)$ at the endpoint. It has the valid word
$A D B A C B A D B C C D$ (dates $A:1,4,7$;
$B:3,6,9$; $C:5,10,11$; $D:2,8,12$).
All cases have now been covered.

**Corollary.** Any different counterexample to the fixed-count
conjecture must have at least one deadline at most $n-2$ and one
deadline at least $n+2$. In particular all profiles in any interval of
four consecutive deadlines satisfy the conjecture. This follows
because a profile spanning both excluded ends has width at least four.

**Follow-up.** The [three-chain construction](maximum_plus_two.md)
strengthens the necessary maximum to at least $n+3$.
Independently, [short runs with one vacancy](minimum_minus_two.md)
strengthen the necessary minimum to at most $n-3$. Together they
prove the fixed-count conjecture for span at most five, including all
multiplicities and all choices of the shortest deadline.
Both arguments use the earlier results of this note only for the
obstruction and the regimes in Sections 3 and 4.

## 5. Exact finite check for n<=9

At task count $n$, a deadline at least $3n-2$ can be removed and its
three visits appended after a smaller feasible instance. The candidate
ceilings $\beta_n$ strictly decrease. By induction, once the smaller
task counts have been settled, the reduced instance has density below
its own ceiling, so cannot be its exceptional endpoint. The singleton
base case is trivial. It therefore suffices to enumerate sorted
deadlines at most $3n-3$ (and to skip profiles with minimum at least
$n$ by round robin).

For each sorted prefix of length $n-1$, choose the least final deadline
compatible with the density ceiling and the sorted order. Keep the
profile only if decreasing any one of its distinct deadline values by
one (maintaining sorted order) violates the ceiling. These are exactly
the componentwise minimal profiles in the finite box with minimum
below $n$. The density check uses the least common multiple of all
possible denominators and the ceiling denominator, so all comparisons
are exact. Every admissible profile dominates a minimal one. If it
dominates $E_n$ properly, the immediate relaxations proved above
ensure feasibility.

For each minimal profile, exhaust compact words with three occurrences
of every label. A state records remaining visits, deadline and slack
to the next required date of every unfinished task. Equal states are
interchangeable. Reject an expired state, or one for which by some
date $t$ the mandatory visit count
$\sum_{s_i\le t}\min(c_i,1+\lfloor(t-s_i)/d_i\rfloor)$ exceeds $t$.
Every other next-label choice is explored until feasibility is found
or all choices fail. This is a finite exact decision, not timeout-based.

The following run on 2026-12-12 checked the Python reference
implementation [check_fixed_count_threshold.py](../../scripts/fixed_count/check_fixed_count_threshold.py):

| n | beta_n | Minimal profiles checked | Infeasible profiles |
|---:|---:|---:|---|
| 2 | 4/3 | 1 | E_2 only |
| 3 | 13/12 | 1 | E_3 only |
| 4 | 31/30 | 7 | E_4 only |
| 5 | 61/60 | 44 | E_5 only |
| 6 | 106/105 | 213 | E_6 only |
| 7 | 169/168 | 1226 | E_7 only |
| 8 | 253/252 | 7745 | E_8 only |
| 9 | 361/360 | 51385 | E_9 only |

Total: 60,622 minimal profiles, plus each distinct immediate
relaxation of each endpoint. Thus the fixed-count conjecture is
verified for $2\le n\le9$, including endpoint uniqueness, by this
exhaustive computation and the appendage and monotonicity arguments.
The [separate pair checker](../anchors/tight_pairs.md#finite-fixed-count-verification)
reproduces these counts and covers larger task counts.
Reproduce the original check from the repository root.

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_fixed_count_threshold.py 9
~~~

## 6. Research direction and limitations

A [middle-anchor repair note](../anchors/adaptive_middle_repair.md) now gives an exact interval-Hall characterization after fixing second visits. It tests active rematching and single-anchor changes against the standard deletion induction on 9,230 minimal profiles through eight tasks. All nine misses fall in independently solved classes. This is finite evidence for a possible repair invariant, not a general proof.

The direct finite construction route is promising because the
reciprocal budget and rank exchanges already prove a matching
fixed-count bound in the two near-count regimes above. There is a
remaining problem of handling both short deficits of size at least
three and long capacities of size at least three simultaneously, while
preserving first-visit bounds and compatibility of the two return
transitions. Fetik's variable-capacity interval calendar is a natural
candidate for allocating both transitions together. One should not
simply duplicate its two permutations: the counterexample
$(3,6,6,6,6)$ shows that some labels must be allowed to retire early
and others start late.

The new fixed-count conjecture is stronger than the original
density-one problem and could fail for larger $n$. The exact finite
checks and the structural theorems do not prove it for arbitrary
deadlines. Neither the new theorems nor the search have been
formalized in Agda. Fetik's external fixed-count theorem remains
attributed to him; this note uses its statement as motivation, not
as a new proof of unrestricted three-visit schedulability.
