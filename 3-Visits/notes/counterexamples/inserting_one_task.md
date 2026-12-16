# Inserting one task into a given calendar

[Counterexamples](README.md) · [Retiring a column](retiring_column_reduction.md) · [Uniform window losses](window_split.md)

Deleting a task of deadline $D$ and replacing each other deadline $e$
by $e-\lfloor e/D\rfloor$ preserves the density bound one, provided
$D>1$. Can we take **any** compact realization of the smaller deadlines
and insert three visits, perhaps changing a few old positions?

**Theorem.** This induction fails even with arbitrary integer
tightenings of the remaining deadlines and a sublinear number of
changes to the old word. For arbitrarily large $n$ there is a
schedulable instance of density at most one such that

* for every choice of task $X$ to delete, and
* for every choice of positive deadlines $e'\le e$ on the other
  tasks with $\sum 1/e'\le1$,

there is a compact legal word for those smaller deadlines at Hamming
distance at least $n/43200$ from **every** word obtained by removing
the three occurrences of $X$ from a compact solution of the original
instance. Here the distance counts positions where the two task labels
differ. Labels are fixed throughout.

**Even allowing arbitrary reassignment of first and third visits**,
at least $n/43200$ old labels must change their chronological middle
positions, comparing positions after deleting $X$. Thus the obstruction
also applies to [middle-anchor repair](../anchors/adaptive_middle_repair.md)
with a sublinear number of anchor changes on a supplied word.

The order of quantifiers matters. The proof constructs a bad word
after seeing the tightening. It leaves open an induction choosing a
favorable word for the smaller instance. Nor does it give a lower
bound on the number of exchanges if one exchange can shift a long
substring. All results through Section 3 are analytic.

## 1. Exact criterion for a fixed old word

Write $h=D-1$. An insertion has cut positions $t_1\le t_2\le t_3$,
the numbers of old visits strictly before each new one. Its dates
are $t_i+i$, so $t_1\le h$ and $t_{i+1}-t_i\le h$. For a wait
from $u$ to $v$ in the old word, including $u=0$ for a first visit,
its new length is
$$
                     v-u+\#\{i:u\le t_i<v\}.                    \tag{1}
$$
Suppose **all old waits have at least one day of slack** relative
to the original deadlines. For each $0\le t_2\le\min(2h,N)$, where
$N$ is the length of the old word, it suffices to try
$$
             t_1=\max(0,t_2-h),\qquad t_3=\min(N,t_2+h).          \tag{2}
$$
On an interval $[u,v)$ containing $t_2$, moving the first cut left
and the third right cannot increase (1). An interval missing $t_2$
contains at most one cut, which the slack allows. The hypothesis holds for
the usual deletion of a shortest task. With zero slack, use (1)
on all triples of cuts instead.

For $t_2\ge h$ the cuts in (2) give equal gaps $D$ on extending the
word with idle dates at the end. The other case puts the first visit
on day one. Thus shortening the first return adds only one family of
choices to the periodic insertion test when every old wait has slack.

## 2. A small obstruction to either rounding

Take $a=2m$, $m\ge2$, and the density-one instance
$$
                       (a^m,(a+2)^{m+1}).
$$
It has a solution by cycling the first group on even days and the
second group on odd days until each has three visits, then compacting.
The [window obstruction](window_split.md) treats uniform reductions
independent of the old calendar. Here even choosing the three dates
**after seeing** the calendar can fail.

Suppose each $e'$ is either floor or ceiling of $(1-1/D)e$ and
the reduced density is at most one. For either deletion there is
an allowed assignment of labels to
$$
             ((a-1)^{m-1},a,(a+1)^m)                            \tag{3}
$$
such that these deadlines are at most the corresponding $e'$.
Indeed the density of (3) is $1-1/[a(a^2-1)]$. When deleting
an $a$, all the remaining $a$ tasks have bound $a-1$, and at most
one of the $m+1$ long tasks can be tightened to $a$ since a second
would cost $1/[a(a+1)]$. Use one long task for the single $a$
of (3). When deleting an $a+2$, the remaining long tasks all
have bound $a+1$ and at least one short task has to keep bound
$a$, since $m/(a-1)+m/(a+1)>1$. Use that short task for the
single $a$.

Here is a common bad word for (3).

| Deadline | First two dates | Third date |
|---|---|---|
| $a$ | $a,2a$ | $3a$ |
| $a-1$ | $1,3$ | $a+2$ |
| $a-1$ | $x,x+a-1$ for odd $5\le x\le a-1$ | $x+2a-2$ |
| $a+1$ | $2,a+3$ | $2a+1$ |
| $a+1$ | $x,x+a+1$ for even $4\le x\le a-2$ | $x+2a$ |
| $a+1$ | $a+1,2a+2$ | $3a-1$ |

All waits meet their bounds. The firsts and the extra visit at 3
fill $1,\ldots,a+1$. The next dates fill $a+2,\ldots,2a+2$
including $2a$ and $2a+1$. The remaining dates are consecutive
from $2a+3$ to $3a$.

For deletion of $a+2$ the first line remains a short task at
its original deadline. Its three tight waits cover every possible
first cut. For deletion of $a$ the last three lines are long tasks.
The initial wait to $a+1$ rules out $t_1=0,1$, and every wait
from even $x$ to $x+a+1$ rules out $t_1=x,x+1$. In each case
$t_2\le t_1+a-1$ puts both cuts in the wait, increasing it by
at least two. This covers $0\le t_1\le a-1$.

## 3. Linearly many positions for arbitrary tightening

### A calendar with spare time

Take $M=5400 b$ for an integer $b\ge10$. First we show how to
pack at most $3M$ tasks of one type and $5M$ of another. Divide
the calendar into 15 blocks. Each block consists of $M/27$ segments
of 52 dates each. Repeat the following table in each segment
number, using new tasks for every repetition. Entries give block
numbers, allowing repeats within a block.

| Type | Blocks | Tasks per repetition |
|---|---|---|
| Short | $(1,1,1)$ | 15 |
| Short | $(1,4,7),(2,5,8),(3,6,9)$ | 7 each |
| Short | $(3,6,8)$ | 45 |
| Long | $(2,7,12),(4,9,14),(5,10,15)$ | 45 each |

There are 81 short and 135 long tasks per repetition. The first
nine blocks have load 52 each. The remaining six have loads
$45,0,45,0,45,45$. Assign visits in any order within their segments.
The wait bound including day zero is $j\cdot52M/27+51$ for $j=3,5$
respectively. Delete surplus tasks and unused dates. This is the
[block lifting construction](../anchors/phase_prices.md#turning-strict-slack-into-an-integer-daily-schedule)
with a different table.

### The instance and the cost of changes

Use exactly $3M$ short and $5M$ long tasks, with deadlines in
$[5.95M,6.05M]$ and $[9.95M,10.05M]$ respectively. Arrange that
no deadline occurs more than 200 times and that
$$
                     0\le 1-\rho\le 1/(25M^2).                  \tag{4}
$$
To do this start with 60 copies of each integer in $[5.95M,6M)$
and 100 copies of each in $[9.95M,10M)$. Increase all deadlines
by one, one label at a time, repeating these passes until the
density first reaches or crosses one. It starts above one and
after $M/20$ full passes would be below one. During a pass two
original levels can coincide and each individual change in
density is less than $1/(25M^2)$. The displayed calendar already
schedules the original instance.

Delete any $X$ and denote its deadline by $D$. For any permitted
tightening write $h_i=e_i-e_i'$ on the other tasks. Then
$$
  \sum_i h_i/e_i^2
    \ \le\ \sum_i h_i/(e_i e_i')\ \le\ 1/D+1/(25M^2)
    \ <\ \begin{cases}
           0.169/M& (X\text{ short}),\\
           0.101/M& (X\text{ long}).
         \end{cases}                                           \tag{5}
$$
Hence **one** of the following holds.

1. At least $M/10$ tasks are unchanged.
2. $X$ is short and at least $M/10$ long tasks have $h_i=1$.

Indeed if both fail and $X$ is long, multiply the left side of
(5) by $M$ and bound it below by
$2.8/6.05^2+4.7/10.05^2>0.101$. If $X$ is short, we have at
least $4.7M$ long tasks with $h_i\ge2$, giving the still larger
lower bound $2.8/6.05^2+9.4/10.05^2>0.169$.

### Middle positions preventing insertion

From the applicable group take $b$ tasks with deadlines mutually
spaced by at least two. Taking the least remaining deadline and
discarding at most $2\cdot200$ candidates at each choice suffices
since $M/10=540b$. Give these tasks dates
$$
                   e',\qquad 2e',\qquad 2e'+1 .
$$
They are legal for $e'$ and lie within the compact horizon
$24M-3$. Their first dates are at most $10.05M$ and their
other dates at least $11.9M$. Spacing ensures disjointness
within each range.

In any solution of the original problem, the $j$-th visit of $X$
is by $jD$. If another label has middle position $2e'$ after
deleting $X$, each visit to $X$ before $2e'$ pushes the actual
middle date one day later.

* In case 1 the first $X$ visit is by $10.05M<2e'$. The actual
  middle date would exceed $2e'=2e$.
* In case 2 all three $X$ visits are by
  $18.15M<2(9.95M-1)\le 2e'$. The actual middle date would be
  $2e'+3=2e+1$.

Both violate the necessary bound $2e$ regardless of the other
two visits of that label. Thus each of these $b$ labels must
change its middle position. For the Hamming bound observe that
at least one of its three old positions must change occupant.

### Completing the old calendar

By (5), $\sum h_i<18M$ and each $1/e_i'\le 1/e_i+0.169/M$,
so $e_i'>2M$. Fewer than 360 tasks have $h_i>M/20$.
Give these tasks consecutive triples starting on day one,
well before all prescribed dates. Place all other remaining
tasks by the block table on the unused days in order. There
are exactly enough days, since we compact the table first.
Each wait increases by at most $1080+3b$. Indeed these are
upper bounds on the total numbers of dates occupied by the
two types of prior assignments. The resulting waits fit since
$$
       j\cdot52M/27+51+1080+3b\ \le\ (2j-0.10)M,\qquad j=3,5 .
$$
The right side is a lower bound on $e'$ for the remaining tasks.
This gives the required compact bad word for every tightening.
As $n=8M=43200b$, the theorem follows. $\square$

## 4. Finite checks

From the directory for three visits run

~~~sh
python3 -B scripts/counterexamples/check_inserting_one_task.py --limit 300 --b 10
~~~

The [checker](../../scripts/counterexamples/check_inserting_one_task.py)
replayed both deletions at $2\le m\le300$, with direct enumeration
of all insertion triples through $m=6$. It also checked the block
loads and the original calendar of 432,000 tasks at $b=10$.
The two sample deletions use $D=541351$ and $322653$. In each sample
one task receives an extra tightening by $M/4$ to test the separate
early assignments. Integer bounds on rational sums check the density.
The program checks each wait and each cumulative bound from day
zero. In particular it counts middle positions pushed beyond
$2e$ even by the latest possible insertions. The latter count
was ten for each sample. These runs illustrate the
quantified argument in Section 3 with two particular tightenings.
