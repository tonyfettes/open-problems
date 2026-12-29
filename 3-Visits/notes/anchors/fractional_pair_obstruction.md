# Fractional Hall feasibility in one component of deficiency one

[Middle anchors](README.md) · [Minimum step](../hall_exchange/hall_minimum_step.md) · [Checker](../../scripts/anchors/check_fractional_pair_obstruction.py)

**Negative result about a proof method.** Even a convex combination of
two states in the same span-local deficiency-one component can satisfy
*every* Hall inequality in expectation while no integral calendar exists.
One endpoint comes from tightening a single shortest deadline. These
examples all have density **above** one. This result does not refute
either density one or the exchange conjecture under its density promise.

We use the ordinary chronological windows and the functions $g_M(S)$
of [the exchange model](../hall_exchange/hall_deficiency_one.md#1-notation).
A state is its vector $M$ of distinct middle dates. The windows for
a task of deadline $d$ and anchor $m$ are
$$
 [\max(1,m-d),\min(d,m-1)],\qquad \{m\},\qquad
 [m+1,\min(3n,m+d)].
$$
The number of windows inside $S$ minus $|S|$ is $g_M(S)$.

## 1. Conversely directed duplicates

For every $n\ge7$ use the deadlines
$$
 J_n=(n-2,n^{n-2},n+2),\qquad
 \rho(J_n)=1+\frac8{n(n^2-4)}.
$$
The [one-short, one-long theorem](../single_band/one_fast_one_slow.md)
proves infeasibility, since the long task needs deadline at least
$n+3$. There is also a short proof. The [active-cut lemma](../fixed_count/critical_horizon.md#all-tasks-active-at-a-cut)
forces a retirement before the last start, since the sum of deadlines
is $n^2$. Hence the last start is the long task on $n+2$, all other
tasks having started by $n$. Its predecessors on days $3,\ldots,n+1$
are a permutation of the other labels. Indeed none can finish by day
$n$, and any such label absent on those $n-1$ days would be overdue
by the long start. Thus the unique early retiree uses $1,2,n+1$
and cannot be the short task. Among the labels starting on
$3,\ldots,n$, their second visits are after $n+2$ and by $2n$.
The minimum sum of gaps is $n(n-2)$, exceeding the sum of their
deadlines.

First take $n=7$, naming the short task $X$, the long task $D$ and
the neutrals $U,V,W,Y,Z$. Each entry below is a legal triple. Each
line uses one date twice and omits another.

| State | $X$ | $U$ | $V$ | $W$ | $Y$ | $Z$ | $D$ | Twice | Free |
|---|---|---|---|---|---|---|---|---:|---:|
| 0 | 1,2,3 | 3,10,15 | 4,11,16 | 5,12,18 | 6,13,19 | 7,14,20 | 9,17,21 | 3 | 8 |
| 1 | 1,5,9 | 3,10,15 | 4,11,16 | 5,12,18 | 6,13,19 | 7,14,21 | 8,17,20 | 5 | 2 |
| 2 | 1,5,10 | 2,8,15 | 4,11,16 | 5,12,18 | 6,13,19 | 7,14,21 | 9,17,20 | 5 | 3 |
| 3 | 1,5,10 | 3,8,14 | 4,11,16 | 7,12,18 | 6,13,19 | 2,9,15 | 8,17,20 | 8 | 21 |
| 4 | 5,10,14 | 1,8,15 | 4,11,18 | 6,12,19 | 7,13,20 | 2,9,16 | 8,17,21 | 8 | 3 |

For larger $n$, view the dates as three rows of width seven, insert
$n-7$ columns after column 5 in every row, and give each inserted
column to a new neutral task in all three rows. Every gap of at most
seven, including one from day zero, increases by at most $n-7$.
The only larger waits are those of $D$ up to its middle date. Its
first date becomes $n+1$ or $n+2$ and its middle date is $2n+3$,
so both waits fit. All middle dates remain distinct within each line.
Removing one visit at the repeated date gives a matching of size
$3n-1$, hence exact deficiency one by infeasibility.

In state 0, replacing the third visit of $X$ by the free day $n+1$
yields an actual word for the relaxation $d_X=n-1$. Conversely the
[first case of the minimum-step lemma](../hall_exchange/hall_minimum_step.md#a-one-step-lemma)
gives exactly the anchors of state 0, with $X$'s third job omitted.

Each step changes just one middle date. The changed labels are
$X,U,Z,X$ in that order. The following intervals have overload one
in the respective states:
$$
 [1,n],\quad [3,3n],\quad [4,3n],\quad [1,2n-1],\quad [4,3n].
$$
In state 0 count every first visit except $D$'s, plus $X$'s middle
and last. In states 1, 2, 4 the windows excluded are precisely the
first visits of $X$, of $X,U$, and of $U,Z$, respectively.
In state 3 count all three jobs of $X$, the first two of every neutral,
and the first of $D$. Each changed label has a window inside the
indicated interval on **both** sides of its move. Thus all four
moves are span-local in either direction.

The distance is exactly four even for unrestricted single relocations.
Three labels have different anchors in the endpoints. In three moves
each would have to move just once. If both neutrals move before $X$,
then $[1,n]$ and $[n+1,n+2]$ are disjoint positive intervals, the
latter containing $D$'s first window and both new neutral anchors.
Otherwise $U$ must vacate $n+3$ before $X$ can take it. Immediately
after $X$ moves, $[4,3n]$ contains every window except $U$'s first,
giving overload two. The argument still holds up to permuting the
neutrals since the two new neutral anchors may be exchanged.

Let $M_0,M_4$ denote the endpoint anchors. For any date set $S$, the
number of contained windows in each state is at most the number of
visits to $S$ in its line. The two endpoint loads sum to exactly two
on every day, because the duplicated and free dates are exchanged.
Hence
$$
 \tfrac12 g_{M_0}(S)+\tfrac12 g_{M_4}(S)\le0
 \qquad\text{for every }S\subseteq[1,3n].
$$
In particular no nonnegative weighted sum of Hall overloads is
strictly positive on this whole component. The same example rules out
a strict ordering of dates in which every double date must precede
every associated hole, or vice versa, even within this component.

## 2. A fractional calendar exactly at the fixed-count obstruction

Even the [sharpness example](../fixed_count/fixed_count_threshold.md#2-a-sharpness-family-for-all-task-counts)
$E_n=(n-1,n^{n-2},n+1)$, at density $1+2/(n^3-n)$, admits an exact
fractional packing by triples of distinct dates for every $n\ge6$.
For the short and long tasks respectively use the following triples,
each with weight $1/3$:
$$
\begin{array}{c|ccc}
 n-1 & (1,2,3)&(n-2,n+3,2n+1)&(n-1,2n-2,2n+3)\\
 n+1 & (1,n+2,2n+1)&(n+1,2n-1,3n-2)&(n+1,2n+2,3n-1).
\end{array}
$$
The two gaps of length five for the short task fit because $n\ge6$.
Counting these six triples without weights gives the same profile
in each $n$-day row. In column 1 the count is two, in columns
$2,3,n-2,n-1$ it is one, and elsewhere zero. Top up each column
to three by copies of its stationary triple $(p,n+p,2n+p)$.
There are $3(n-2)$ such copies. Giving each weight $1/3$ and splitting
them into groups of three for the neutral tasks fills every day.

The fractional middle-date weights have row sums one and column sums
at most one. Decomposing the bipartite matching into integral ones
again gives distinct-anchor states satisfying every Hall test on
average. Here there is **no claim** that the decomposition can be
confined to deficiency one. The explicit connected pair in Section 1
is for $J_n$.

## 3. Interpretation and reproduction

The [compact phase argument](../hall_exchange/hall_compressed_phases.md#3-density-witness-for-the-hall-exchange-model)
gives the averaged inequalities at density at most one. These examples
show why the averaged inequalities alone cannot replace the density
assumption. They do not show a failure for the specific phase
distribution constructed at density one.

The [finite checker](../../scripts/anchors/check_fractional_pair_obstruction.py)
tests actual dates, overloads, path length, the relaxed word, and
the two fractional constructions. With the following arguments it
also checks every interval of the endpoint mixture through $n=25$.
The proof for arbitrary sets above uses only the two endpoint loads.

~~~sh
python3 -B 3-Visits/scripts/anchors/check_fractional_pair_obstruction.py --max-n 250 --intervals 25
~~~

[A separate family with an exact pair in every fractional triple](fractional_exact_pairs.md)
distinguishes fractional patterns from averaging over placements
with all primary dates disjoint.
