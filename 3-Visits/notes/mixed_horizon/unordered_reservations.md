# One reservation, two matchings and a linear loss for late choices

[Three visits](../../README.md) · [Middle anchors](../anchors/README.md) · [Two exact reservations](../anchors/tight_pairs.md) · [Checks](../../scripts/mixed_horizon/check_unordered_reservations.py)

This is an exact reformulation on a calendar allowing idle days, and
two obstructions to particular exchange rules at density one. Neither
obstruction is a counterexample to schedulability.

## 1. Ignore the order of the three visits

For each label of deadline $d$ reserve a distinct date $m\in[1,2d]$.
Use two further jobs with intervals
$$
                 [\max(1,m-d),d],\qquad [1,m+d].              \tag{1}
$$
If all these reservations and jobs are matched to distinct dates,
sorting the three dates of each label gives a legal calendar.
Indeed the first job and $m$ alone form a legal pair, including
when the job comes later. The second job either splits a wait of
that pair or appends a date at most $d$ after the later date.
Conversely an ordinary schedule works with its chronological
middle dates as reservations. One may compact the result.

Here is a two-part test for a **given** choice of reservations.

1. The reservations and first intervals alone admit a matching.
2. In the sorted union, with repetition, of $d_i,m_i,m_i+d_i$,
   each entry is at least its one-based rank.

Necessity follows by counting. For sufficiency, apply interval Hall
to both families in (1) and the singleton reservations. Every
nonprefix interval contains only jobs tested in part 1. Part 2 tests
all prefixes. These tests suffice by decomposing the union of any
collection of job intervals into consecutive components.

In part 1 it is enough to test intervals $(s,t]$ ending at an
original deadline. If an interval ends elsewhere, stripping off its
last day loses at most one job, by distinctness. Equivalently the
extra tests beyond part 2 are
$$
 \#\{i:s<m_i\le t\}+\#\{i:d_i\le t,\ m_i-d_i>s\}\le t-s
                      \qquad (1\le s<t,\ t\in\{d_i\}).         \tag{2}
$$
One may further restrict $s$ to the values $m_i-d_i-1$ and
$m_i-1$ by stripping off left endpoints. A matching in part 1
does not have to be kept in the final calendar.

### Positive phases

In the subclass $m_i=d_i+p_i$, $1\le p_i\le d_i$, conditions
(2) count the provisional dates $p_i,p_i+d_i$ in $(s,t]$
of just the labels with $d_i\le t$. The prefix test is
$$
           \sum_i\sum_{j=0}^2 {\bf1}_{p_i+jd_i\le t}\le t.
$$
Only the $p_i+d_i$ have to be distinct. One can match the other
two visits even with repeated phases, in contrast to reserving
both dates. The positive-phase restriction itself is equivalent to
requiring that no task finish by its own first deadline on the
uncompressed calendar. Indeed its first visit after $d_i$ then
lies in $(d_i,2d_i]$ and has a predecessor in $[1,d_i]$ at
distance at most $d_i$.

Independently uniform positive phases satisfy the count bounds in
expectation at density at most one. For (2) each included label
contributes at most $(t-s)/d_i$, and the expected prefix count
is $\sum_i\min(3,t/d_i)$. Finding compatible integral choices in
general is open.

## 2. A lexicographic choice can miss linearly many dates

Consider the following two-stage rule. Subject to part 1, maximize
lexicographically the **increasing** list of the $2n$ values
$m_i,m_i+d_i$. Thus the earliest entry is made as late as possible,
then the next earliest, and so on. Including the fixed $d_i$ in
the objective gives the same comparisons.

**Proposition.** For every integer $k\ge1$, on
$$
                  ((6k)^{3k},(9k)^{3k},(12k)^{2k})
$$
all maximizers violate part 2 by at least $k$ at $t=18k$.
The density is one. The claim holds with or without the
positive-phase restriction.

For the three classes $A,B,C$ in order, consider reservations
$$
        M_A=(9k,12k],\qquad M_B=(15k,18k],\qquad
        M_C=(13k,15k].
$$
Part 1 works with the exact phases $m-d$, occupying $(3k,6k]$,
$(6k,9k]$ and $(k,3k]$ respectively.

The $3k$ reservations of $A$ cannot exceed $12k$ and are
distinct. Their sorted list is componentwise at most the
first $3k$ entries exhibited above. Consequently every maximizer
uses exactly $M_A$ and has no other entry through $12k$.
This forces all the first jobs of $A$ into $(3k,6k]$.
The next entry must be at least $13k+1$, so every first job of
$B$ must come after $4k$. The only available dates through $9k$
for those $3k$ jobs are $(6k,9k]$. The first jobs of $C$ must
therefore lie in $[1,3k]$, because $(9k,12k]$ is reserved.
This bounds the $C$ reservations by $15k$ and forces $M_C$.
Finally $M_B$ is the componentwise latest possible list for $B$.
Making even one entry earlier would decrease the sorted objective.

By $18k$ the $8k$ first jobs, $8k$ reservations and $3k$ final
jobs of $A$ are due. This already requires $19k$ dates. In
particular, even with arbitrary rematching, repairing the
reservation vector requires changes on at least $\lceil k/2\rceil$
labels since one label can remove at most two entries from the
overloaded prefix.

Here is a full calendar for $k=1$, in class order.
$$
 \begin{gathered}
 (6,12,18),\quad (5,11,15),\quad (1,3,9),\\
 (8,17,21),\quad (7,16,20),\quad (4,13,19),\\
 (10,22,24),\quad (2,14,23).
 \end{gathered}
$$
For each base label use $k$ copies and for copy $j$ replace
each date $t$ by $(t-1)k+j$. All dates remain distinct and
every gap is multiplied by $k$. The first wait grows by at
most this factor.

[Maximizing the sum of reservations](reservation_sum.md) can also
fail even if one may choose among all tied optima. A three-class
family determines the exact quadratic loss required for completion.

## 3. Transferring a missing visit

Another exact description allows one deficient label with just two
dates $x<y$. Keeping those dates, the possible third dates, apart
from $x,y$ themselves, are given by the following table.

| Condition | Interval |
|---|---|
| $x\le d,\ y-x\le d$ | $[1,y+d]$ |
| $x\le d,\ y-x>d$ | $[y-d,x+d]$ |
| $x>d,\ y-x\le d$ | $[x-d,d]$ |
| $x>d,\ y-x>d$ | empty |

Take an interval as empty when its endpoints are inverted.
In the first case the two dates already form a legal pair.
In the second case the new date must split the gap. In the third
case it must come first. The fourth case needs both repairs.
One possible operation is to take any permitted date. If occupied,
give the deficiency to its former owner, holding all its other
dates fixed. The operation can change which visit is the middle.

**Obstruction.** Even in a compact calendar missing only the very
last day, this operation alone can be trapped in two states.
For deadlines $(4,4,5,5,10)$ take
$$
       (3,11),\quad(1,5,8),\quad(2,7,12),\quad
                        (4,9,13),\quad(6,10,14).
$$
The first label must take 7. Its former owner then also has to take 7.
The density is one, and a complete calendar is
$$
      (4,8,12),\quad(2,3,7),\quad(5,10,13),\quad
                        (1,6,11),\quad(9,14,15).
$$
For any $k$ use the same dilation as in Section 2 with the partial
word on copy $k$ and the complete word on the other copies. Only
day $15k$ is missing. Both required intervals are the singleton
$\{7k\}$. This rules out the proposed operation for arbitrarily
large minimum deadlines. A move that rematches several jobs or
changes dates of a full label is outside the restriction.

## Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_unordered_reservations.py --limit 100
~~~

The checker compares (2) and the prefix test against direct interval
matching for all 120,206 reservation vectors on sorted profiles of
one to four deadlines in $[1,5]$, including repeated reservations.
It also searches for the lexicographic optimum at $k=1$ and checks
both families and the exhibited solutions through $k=100$.
