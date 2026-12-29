# Rounding up the deadlines of pairs

[Three visits](../../README.md) · [Mixed horizon](second_visit_exchange.md) · [Shorter returns](../../../2-Visits/notes/constructions/shorter_returns.md) · [Checks](../../scripts/mixed_horizon/check_splitting_pairs.py)

**Theorem (analytic).** Consider a mixture of triples, pairs and
single visits. Write $P$ for the set of triples and $Q$ for all other
tasks. Let $G=\sum_{i\in Q}1/d_i<1$. If the triples admit a schedule
with deadlines
$$
                       h_i=\lfloor(1-G)d_i\rfloor,               \tag{1}
$$
the entire mixture is schedulable. In particular, **at density at
most one, a single distinct deadline on the triples suffices**.
The other deadlines can have arbitrary values and multiplicities,
with no restriction on their order relative to the triples.

Thus the [three restoration bounds](second_visit_exchange.md) yield
an unconditional result for the original three-visit problem whenever
the tasks retaining three visits all have the same deadline. In the
case of no triples one may simply use the ordinary two-visit theorem
and delete surplus visits.

## 1. Splitting the dates

Here is the more general statement used in the proof. Take any
$0<g<1$, use (1) with $g$ in place of $G$, and put
$$
              f_i=\lceil g d_i\rceil\quad(i\in Q),\qquad q=|Q|.
$$
Suppose $\sum_{i\in Q}1/f_i\le1$. When all $f_i=q$ and every
task in $Q$ needs both visits, assume also that all $g d_i=q$.

Give $Q$ every date $t$ at which $\lceil gt\rceil$ increases
and give $P$ all remaining dates. The latter have cumulative
count $\lfloor(1-g)t\rfloor$, so each $d_i$-day interval has at
least $h_i$ such dates. The initial and return waits of $P$ fit.
For a task in $Q$ the first $d_i$ days provide $f_i$ dates, but
an arbitrary $d_i$-day interval may have only $f_i-1$.

Unless all $f_i=q$, apply the
[shorter-return theorem](../../../2-Visits/notes/constructions/shorter_returns.md)
on the $Q$ dates. It allows the first visit by $f_i$ and every
return within $f_i-1$. Discard extra visits to singles. When
$f_i=q$ for all $i$ and at least one is a single, put the singles
first, then the pairs in two identical rounds. Their gaps are
at most $q-1$. When all tasks need both visits and $g d_i=q$,
two identical rounds work since every relevant window has $q$
dates available. Finally delete unused days. This proves the
general statement.

For $g=G>0$ one always has $\sum_{i\in Q}1/f_i\le1$ by rounding
up, with strict inequality if **any** $Gd_i$ is nonintegral. Thus
the exceptional extra hypothesis holds automatically. An empty
$Q$ needs no split. When the triples all have deadline $W$, density
at most one gives $(1-G)W\ge |P|$, so three identical rounds work
in (1).

In particular the cost of rounding down in the
[ordinary two-way split](../density_bounds/scaled_bands.md#paying-for-the-suffix)
can be removed entirely on the side needing at most two visits.

## 2. A gap above the shortest class

Let $W$ occur $W-r>0$ times as the minimum. Suppose every larger
deadline is at least $L$ and
$$
           0\le r<2W/3,\qquad
            3(W-r)\le(1-3r/(2W))(2L+1).                          \tag{2}
$$
At density at most one, the original three-visit instance has a
schedule. For example $L=2W$ works for $r\le W/3$. No upper bound
on the larger deadlines or on the number of labels is needed.

Indeed let $T$ be the last rank violating the restoration bounds
$d,\lceil3d/2\rceil,2d+1$, or zero if none. A task retaining $j>0$
visits satisfies $jd<3T/2$. Charging this only on the tasks above
the minimum gives
$$
               T\le3(W-r)+(3T/2)r/W .
$$
So $T\le2L+1$. No task of deadline at least $L$ retains three
visits, and Section 1 applies. For arbitrary larger deadlines the
[shifted-guard proof](../common_deadline/shifted_guards.md) only
needs $r\le W/4$.

## 3. Tests with unequal triple deadlines

One can use Section 1 without charging $Q$ its full density.
For instance, for $m=|P|$ with $0<m<W$ and $W$ the minimum of
$P$, try
$$
                     g=(W-m)/W .
$$
The triples then fit by identical rounds, even when some of their
deadlines are larger than $W$. Only the test on the $f_i$ and its
exception remain. One can also choose $g=G$ and check the scaled
triple deadlines directly, for example by the
[band theorem](../fixed_count/wrapped_rows.md).

For a density-one counterexample with globally fewest tasks, take
the mixed reduction, omit the tasks of demand zero, and let $Q$ be
**any nonempty subset** of the surviving pairs and singles. Put
all remaining active tasks in $P$, raising their demands to three.
If $P$ is nonempty, the following conditions cannot both hold for
any $0<g<1$.

* The $Q$ test in Section 1 succeeds, including the extra hypothesis.
* Every $h_i$ is positive and $\sum_{i\in P}1/h_i\le1$.

Otherwise minimality gives the scaled schedule for $P$, Section 1
combines it with $Q$, and we delete the excess visits and restore
the omitted ones. It is enough to test $g=j/d_i$ for $i\in P$,
$0<j<d_i$, since one can increase $g$ to the next such breakpoint
with the same $h_i$. The $f_i$ can only increase. If they become
all equal to $q$, they must already have been all equal to $q$
by the density test. In the all-pairs exception an increase above
a successful $g$ makes the ceilings larger than $q$.

The test does not settle density one. In particular it says nothing
when **every** surviving task retains three visits. Even with a
nonempty $Q$, the floor in (1) can lose nearly one
full day per deadline, and infeasibility after that tightening
would not imply infeasibility of the input.

### Two boundary examples

On $(6,7,7,11,11,12,12,13,13)$ the mixed horizon is 21,
retaining three triples and six pairs. At $G=431/858$ the scaled
triples have deadlines $(2,3,3)$, which are infeasible since all first
visits must occupy days 1 to 3, so the sum of the first return
gaps is at least 9 while the deadline sum is 8.
At $g=1/2$ the new deadlines are $(3,3,3)$ on the triples and
$(6,6,6,6,7,7)$ on the pairs, so the split succeeds.

In contrast, on $(5,5,5,6,9,10)$ of density $44/45$ the mixed
horizon is 16, with the last two tasks retained as pairs. For
this fixed partition no $g$ passes the tests, even with an
arbitrary solver for the scaled triples. If $g>1/5$ all four
triple deadlines are at most 4 and three are below 4. This is
impossible already for two visits, since the first four dates
must be first visits and the sum of the gaps is at least 16. If
$g\le1/5$, both pair ceilings are at most 2. Reaching density
at most one forces both to equal 2, with $9g<2$ violating the
extra hypothesis. The original input is covered by the
[one-extra-day theorem](extra_horizon.md).

[Moving the pair dates](moving_pair_slots.md) gives an infinite
family for which even adding a first date to the equally spaced
grid is insufficient. One further change of three days suffices.

## 4. Reproduction

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_splitting_pairs.py --limit 12 --trials 10000
~~~

The first batch uses every $2\le W\le12$, every positive
number of copies of the common triple deadline $W$, and one
through four other deadlines in $[2,12]$ in sorted order,
with a cut from pairs to singles, at total density at most one.
All 126,135 resulting mixtures pass. Rounding down on both sides
would give pair-side virtual density above one or a zero bound in
118,927 of them when treating singles as pairs. The seeded batch
constructs 10,000 mixed instances with $T>3W$, half with unequal
triple deadlines, and checks all restored visits. These are
finite checks. The choice of deadlines in the seeded batch is
biased toward successful splits.
