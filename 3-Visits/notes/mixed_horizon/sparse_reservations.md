# A proportional prefix bound for the surviving triples

[Middle anchors](../anchors/README.md) · [The mixed reduction](second_visit_exchange.md) · [Matching criterion](unordered_reservations.md) · [Checks](../../scripts/mixed_horizon/check_sparse_reservations.py)

**Theorem.** Sort the restoration bounds
$d,\lceil3d/2\rceil,2d+1$ of the input and let $T$ be the last
rank whose entry is strictly below its rank, or zero if absent.
The full three-visit instance has a schedule whenever
$$
                     R=\sum_{2d_i+2\le T}\frac1{d_i}\le\frac25 .
$$
The minimum deadline and the number of distinct deadlines are arbitrary.
The bound concerns just the tasks still requiring three visits.
There is **no additional bound on total density**.

There is also a count reduction independent of this constant. Let $a,b,c$
count the tasks still needing three, two and one visits. If $b+c\ge3a$,
feasibility is equivalent to feasibility of the $a$ triples alone.
In particular a globally fewest-task density-one counterexample has
$b+c<3a$ and $R>2/5$.

The proof is analytic. Sections 1–3 establish an independent prefix
inequality, including a sharp obstruction to increasing its constant
for this greedy rule. Sections 4–5 extend a calendar to the other
tasks using the additional ranks of omitted visits.

## 1. Two dates in increasing deadline order

For this part take **any** sorted list of deadlines $d_i$ of total
density $R\le2/5$. For label $i$ take the latest unused day
$q_i\le d_i$, then the latest unused day $m_i\le q_i+d_i$.
These choices exist, and for $k=i-1$,
$$
         q_i\ge d_i-k,\qquad m_i\ge 2d_i-3k/2>7d_i/5 .          \tag{1}
$$
Indeed $k<2d_i/5$. To see existence first, if $u$ of the
$2k$ earlier days are by $d_i$, then $q_i\ge d_i-u$.
At most $2k-u$ dates above $d_i$ are blocked, giving
$m_i\ge 2d_i-2k>d_i$. We sharpen this below.

The dates $q_i$ witness feasibility of the first intervals
$[m_i-d_i,d_i]$ with all the $m_i$ reserved. They can be
reassigned later. For every **positive** integer $t$ put
$$
  P(t)=\sum_i P_i(t),\qquad
  P_i(t)={\bf1}_{d_i\le t}+{\bf1}_{m_i\le t}
                          +{\bf1}_{m_i+d_i\le t}.
$$
We shall prove both bounds
$$
              P(t)<3t/7,\qquad P(t)\le Rt\quad(R\le1/3).          \tag{2}
$$
By the [unordered reservation criterion](unordered_reservations.md)
the first inequality suffices for the triples alone. The second
allows, when $R\le1/3$, any number of **single** visits of added
density at most $1-R$. Each is just an additional prefix job $[1,d]$.

**Doubling.** On any initial segment of the list with deadlines
at most $v$, the number of $m_i>v$ is at least the number of
$q_i>v/2$. Indeed the latter labels have distinct candidates
$2q_i\in(v,q_i+d_i]$. The greedy choices realize the maximum
number of matches above $v$. To see this, process labels in order
and constrain a maximum matching on those dates to agree with the
greedy rule. If the chosen date was in use, give the displaced
label the former match of the current one if it had one, or leave
the displaced label unmatched. This preserves the size since the
new date given to a displaced label is earlier and still exceeds
$v$. If the chosen date was free, move the current label there.
If no date was available, the label could not be matched after the
previous choices. No first date uses this region.

**Proof of (1).** Write $d=d_i$, $q=q_i$, $r=d-q$. By doubling
with $v=d$ on the earlier $k$ labels, at most $k$ of their dates
lie in $(d/2,d]$. Thus $q>d/2$ and $r\le k$. Put $v=d+q$.
All dates in $(v/2,d]$ are occupied. Applying doubling again
shows that at least $r/2$ earlier second dates are either by $d$
or above $v$. Consequently the interval $(d,v]$ contains at most
$k-r/2$ earlier dates. This gives $m_i\ge v-k+r/2\ge 2d-3k/2$.

**Counting a blocked interval.** Fix a label of deadline $D$ with
$m\le 2x$ where $x<D\le2x$ and $2x$ need not be integral. In the
initial segment ending at this label,
$$
        \#\{m_i>2x\}+\#\{x<m_i\le D\}\ \ge\ D-x .              \tag{3}
$$
If $q\le x$, every date in $(x,D]$ is already occupied. Apply
doubling with $v=\lfloor2x\rfloor$ to the first dates there.
If $q>x$, every date in $(2x,q+D]$ is already occupied by
a second date, and there are at least $D-x$ of them.

## 2. The cost of early second dates

For any positive integer $D$, let $z$ be the largest deadline
of a label with $m_i\le D$. Ignore this lemma if there is none.
Then
$$
               \sum_{d_i\le z}(2D/d_i-3)
                        \ \ge\ \tfrac23\,\#\{m_i\le D\}.       \tag{4}
$$
The point of the estimate is that some of the summands may be
negative.

Use only the $K$ labels with $d_i\le z$ for the proof, so $z<D$
by (1). Let $Q$ be their density, $f$ the number of their $m_i>D$,
and put
$$
       A=zQ-K=\sum_{d_i\le z}(z/d_i-1),\qquad H=2z-D.
$$
Write $E=H-f$. We will use
$$
                   A\ge 7E/36-11z/648.                         \tag{5}
$$
Let $k$ count the consecutive second dates beginning at $D+1$,
possibly zero, and put $U=D+k$. Thus $U+1$ stays unused in this
initial segment. Every label with $m_i\le U$ has $q_i+d_i\le U$,
since it could otherwise have taken $U+1$. In particular a label
of deadline $z$ with $m_i\le D$ has $q_i\le U-z$, so all dates
in $(U-z,z]$ were already taken at its first choice.

Let $s$ labels have a second date in this interval. Each contributes
at least $2/5$ to $A$ by (1). Exclude both dates of these labels,
and also the first dates of the $f-k$ labels with $m_i>U$.
There remain at least
$$
              2z-U-2s-(f-k)=E-2s
$$
first dates there. If their number is $l$, each gives
$z-d_i\ge q_i-(U-z)$, with distinct positive integers on the
right. Use $z/d_i-1\ge x+x^2$ for $x=(z-d_i)/z$. Consequently
$$
  A\ge 2s/5+\frac{l^2}{2z}+\frac{l^3}{3z^2}
    \ge 7(2s+l)/36-11z/648\ge 7E/36-11z/648 .
$$
The second inequality uses the tangent at $1/6$ of
$u^2/2+u^3/3$. This proves (5).

Subtract the right side of (4) from the left. The difference is
$$
               (z/3-2H)Q+11A/3+2f/3 .
$$
For $H\le z/6$ this is nonnegative directly. Otherwise $Q\le2/5$
bounds it below by
$$
               2z/15-2H/15-2E/3+11A/3 .
$$
For $E\le0$ use $H\le z$. For $E>0$ average $H\le E+K$ and
$H\le3K/2$, the latter by (1) on the label defining $z$.
Then $H\le E/2+5K/4\le E/2+z/2-5A/4$. Our lower bound is thus
at least
$$
 z/15-11E/15+23A/6\ge
       (1/15-253/3888)z+(161/216-11/15)E>0
$$
by (5), proving (4).

## 3. Paying for both kinds of early returns at once

Fix $t$. Let $B=\max_i d_iP_i(t)$, with the maximum of an empty
set taken to be zero. If $B\le t$ then $P(t)\le Rt$. Otherwise
choose a maximizing label, of deadline $D$, and let $j=P_i(t)$
for this label. Then $B=jD$ and $j=2$ or $3$. Put $x=t/j<D$.
Every label has nonnegative difference
$$
                         L_i=B/d_i-P_i(t).
$$
We will show $\sum L_i\ge (B-t)/3$. Use (3) with the maximizing
label. When $j=2$ we have $m\le t=2x$, and when $j=3$ we have
$m\le t-D<2x$. In either case $D<m$.

* If $j=3$, every $m_i>2x$ in the initial segment has $d_i>x$
  since $m_i\le2d_i$. Thus $m_i+d_i>t$, and $L_i\ge1$.
  Each $m_i\le D$ has $d_i\le3D/4$ by (1), hence also $L_i\ge1$.
  The sets in (3) provide $D-x=(B-t)/3$ in total.
* If $j=2$, each $m_i>2x=t$ in the initial segment has
  $P_i(t)\le1$, hence $L_i\ge1$. For the second set in (3)
  use (4). On the prefix $d_i\le z$ the identity
  $L_i=(2D/d_i-3)+(3-P_i(t))$ permits charging the first set
  from $3-P_i(t)$ for any overlapping labels. Thus altogether
  we have at least $2(D-x)/3=(B-t)/3$.

Thus $P(t)\le t/3+B(R-1/3)$. This proves the proportional
bound for $R\le1/3$. Otherwise $B<10t/7$ by (1), using $m\le t$
when $j=2$ and $m+D\le t$ when $j=3$. Hence
$$
                      P(t)<t/3+10t/(7\cdot15)=3t/7 .
$$

### Sharpness of the rule

For integers $s>0$, $L\ge 4s$, $s<b\le L-2s$ take $s$ labels of
deadline $L-s$ and $b$ of deadline $L$. The short first dates are
$(L-2s,L-s]$, the short seconds $(2L-3s,2L-2s]$. The first $s$
long labels take first dates $(L-s,L]$ and seconds $(2L-s,2L]$.
The next first date is $L-2s$, so the short seconds force the next
second down to $2L-3s$. The remaining first and second dates
continue decreasing by one. At $t=3(L-s)$ all but $s$ final jobs
are due and
$$
                          P(t)-Rt=s(3b/L-1).
$$
For example take $L=3k^3,\ s=k^2,\ b=k^3+k^2$ with $k\ge3$.
The excess is $k$ while $R$ tends to $1/3$ from above.
Thus even allowing a ceiling in (2) does not raise this universal
constant for the rule. The instances have only two deadlines and
are [schedulable](../few_classes/two_classes.md).

## 4. Bringing in the pairs

Return to the original instance.
When $T=0$ simply restore all visits. Otherwise keep only visits
with restoration bound less than $T$. Denote the counts of triples,
pairs and singles by $a,b,c$ and their respective deadlines in
increasing order by $d_i,B_i,C_i$. The
[rank argument](second_visit_exchange.md) gives
$$
 \begin{gathered}
 T=3a+2b+c,\quad 2d_i\le T-2,\quad 3B_i\le2T-2,\quad C_i<T,\\
              2B_i\ge T+i-1,\qquad 3C_i\ge 2(T+i)-1 .          \tag{6}
 \end{gathered}
$$

### When $b+c\ge3a$

Any schedule of the triples can be compacted to the first $3a$
dates. Put $V=\lfloor(T-b)/2\rfloor\ge3a$. Give pair $i$ the
dates $V+i,T-b+i$. Indeed
$V+i\le\lceil(T+i-1)/2\rceil\le B_i$ by $i\le b$, and the gap
is $\lceil(T-b)/2\rceil\le B_i$. The remaining $c$ dates in
$(3a,T-b]$ fit the singles in order, since the $i$-th date is at
most $3a+b+i$ and
$$
          3C_i\ge 2(T+i)-1\ge 3(3a+b+i)-1 .
$$
This proves the count reduction by restoration and deletion.
Under our density hypothesis on the triples use (2) for their
schedule. In the rest of the proof take $b+c<3a$.

### When $b+c<3a$

Here we also need the **joint ranks**. For $j$ pairs of deadline
at most $v$ and $l$ singles of deadline at most $t$, at least one
of the following inequalities holds.
$$
               2v+1\ge T+j+l,\qquad
               \lceil 3t/2\rceil\ge T+j+l .                   \tag{7}
$$
Indeed their $j+l$ next omitted bounds are at most the maximum
of these left sides, and their last rank is at least $T+j+l$.
Use this when $j>0$.

Take $q_i,m_i$ on the triples as in Section 1. The argument
from here uses only $P(t)<3t/7$ for positive $t$, distinct
dates with $1\le m_i-d_i\le q_i\le d_i$ and the doubling
inequality at every integer $v$ at least the largest triple
deadline.

For each triple use the singleton $m_i$ and intervals
$[m_i-d_i,d_i]$, $[1,m_i+d_i]$.
For each single use $[1,C_i]$. For a pair of
deadline $B_i$ use two intervals
$$
                 [\max(1,w_i-B_i),B_i],\qquad [1,w_i].
$$
After sorting the dates of a pair, both waits are legal.
Write $N_C(t)=\#\{i:C_i\le t\}$. Put
$$
 w_i=1+\max\{t\ge0:P(t)+b+N_C(t)+i>t\},\qquad P(0)=0 .        \tag{8}
$$
This maximum over integers exists since zero qualifies and
$P(t)\le3a$. Thus $w_i\le T-b+i\le2B_i$, and all intervals
are nonempty. The bounds $w_i$ are nondecreasing.

We check interval Hall. Before adding the jobs with bounds
$w_i$, the pair firsts and singles contribute at most $t/2$ to
a prefix through $t$. Indeed (6) implies $3b\le T-1$ if $b>0$,
so $B_i\ge2i$. Also $3C_i\ge 2(T+i)-1\ge6(b+i)$ since $b+c<3a$.
Together with (2) this suffices. If any $w_i\le t$, take the
last such $i$. Then $P(t)+b+N_C(t)+i\le t$ by (8), which
covers all jobs contained in the prefix.

## 5. A nonprefix interval would force a bad prefix

In a test on $(s,v]$, $s\ge1$, each counted triple first
interval contains its $q_i$. If no pair first interval is
contained, distinctness suffices. Otherwise let $i,j$ be the
least and greatest indices of contained pair intervals. Set
$I=i-1$, $J=j-1$, so $0\le I\le J<b$. We have $v\ge B_j$
and $s\le w_i-B_i-1$. Take $t=w_i-1$ and $l=N_C(t)$.
By (6) and (8),
$$
 \begin{gathered}
  2v\ge T+J,\qquad 2(t-s)\ge T+I,\\
  t\le P(t)+b+l+I,\qquad
  t<7(b+l+I)/4,\qquad t\le 3a+b+l+I .                         \tag{9}
 \end{gathered}
$$

All triple deadlines are below $v$. Let $H$ count the
triple jobs contained in the test. By doubling on the triples,
at least as many $m_i$ exceed $v$ as there are $q_i>v/2$.
Thus
$$
 H\le\min\{2a,\ a+\max(0,\lfloor v/2\rfloor-s)\}.
$$
There are at most $J-I+1$ counted pair intervals. An overload
requires
$$
                       H\ge L=v-s-J+I .                        \tag{10}
$$
We show this impossible, using (7).

### The pair bound is large

Suppose $2v\ge T+J+l$. Then by (9)
$$
 L\ge T-t+(3I-J+l)/2
      >3a+(b-I-2J+4c-5l)/4\ge3a-(2b+c)/4>a .
$$
If (10) holds, $L\le2a$ gives $I+2J>4a+b+4c-5l$. Therefore
$$
  4I-3J+2b+c+l>16a+6b+17c-19l-11J\ge16a-5b-2c>a .
$$
This implies $v/2-J+I>a$. Along with $L>a$ it gives $H<L$
by the bound on $H$, whether $s$ is above $v/2$ or below.

### The single bound is large

In the other case $3t>2(T+J+l)$ by (7). Combining with the
strict upper bound on $t$ in (9) yields
$$
         21I>24a-5b+8c+8J-13l>9a+8J .
$$
In particular $I>9a/13$ and $4I-J>a$. Hence again
$v/2-J+I>a$ by $2v\ge T+J$ and $J<b$. For (10) to hold
we must have $s>v/2$ and $L\le a$. Thus $s\ge v-J+I-a$
and (9) gives
$$
  3s-t\ge(-3a+4b+c-3J+4I)/2>0
$$
since $4b-3J\ge I$ and $5I>3a$.

There are at most $P(v)-a$ reservations through $v$.
Each counted triple first interval has $m_i-d_i>s$, so
$m_i+d_i>3s>t$. At most $3a-P(t)$ labels can have this
property. It follows from (10) that
$$
  v-s-J+I\le H\le P(v)+2a-P(t)<3v/7+2a-t+b+l+I .
$$
This gives $4v/7+t-s<2a+b+l+J$. Substitution of the lower
bounds in (9) gives
$$
      7I<14l+10J-5a-8b-11c\le3c+10J-5a-8b<4a-J ,
$$
contrary to $I>9a/13$. This completes the Hall proof.

This proves feasibility of the mixed instance. The matching
may move the $q_i$ as only the $m_i$ were assigned singleton
intervals. Sort each label's dates, close the gaps, then restore
the omitted visits in bound order. This proves the theorem.

## A stronger question

For arbitrary triples of density $R\le1$, can the first intervals
and distinct positive-phase reservations be matched with
$P(t)\le\lceil Rt\rceil$ for every $t$? This would suffice for
density one directly. The argument in Sections 1–3 proves the
stronger unrounded inequality for $R\le1/3$. Section 3 also
shows why using the same greedy choices throughout cannot answer
the question.

### An obstruction to imposing the density bound on every interval

A stronger version would also replace the right side of each
nonprefix Hall inequality by $\lceil R(v-s)\rceil$ on $(s,v]$.
That version fails even allowing $m_i\le d_i$ and requiring only
the **rounded** prefix bound. Take $(6,9,9,9)$ with $R=1/2$.
Write $u$ for the short reservation and $x<y<z$ for the others.
In each nonprefix test we count all reservations inside the interval
and all first intervals $[\max(1,m_i-d_i),d_i]$ contained in it.

* At $t=10,12,14$ the prefix has room for at most $1,2,3$
  reservations and final jobs combined. In particular $u\le4$
  is impossible. For $u=5,6$ we have $x\ge13$ by the second
  test, overloading $(3,9]$ by the short reservation and all
  long firsts. For $u=7,8$ we have $y\ge15$ by the third test,
  overloading $(5,9]$ by the short reservation and two long firsts.
* For $u=9,10$ we have $x\ge11$. The interval $(1,11]$ counts
  two short jobs and all three long firsts, so $x\ne11$. But
  $x\ge12$ puts these same five jobs in $(2,10]$.
* Finally let $u=11,12$. At $t=12$ we get $y\ge13$ and $x\ge4$,
  the latter because $x\le3$ would also make its final job due.
  The interval $(3,9]$ already counts three firsts, so
  $10\le x\le12$. Now $(4,12]$ counts two short jobs, the
  reservation $x$ and the first belonging to $z\ge14$. This
  forces $y=13$, but then $(3,13]$ counts the two short jobs,
  two long reservations and two long firsts.

The unrounded prefix bound alone works here with $m=(10,12,14,18)$
and first dates $(4,3,5,9)$. This obstruction leaves the stronger
question above open.

## Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_sparse_reservations.py --limit 24 --trials 30000
~~~

The [checker](../../scripts/mixed_horizon/check_sparse_reservations.py)
checks every sorted nonempty list of density at most $2/5$ with
deadlines at most 24, then samples mixed counts and deadlines with
a fixed seed. There are 112,798 prefix checks in total, including
those in the seeded loop, with 31,518 in the proportional range.
Each checks all jumps in (2), doubling and all new second dates
in (4). It also checks the sharpness family for $3\le k\le12$
and enumerates the interval obstruction.

The count reduction is replayed on 22,404 count triples with
$a\le24$, using three equal rows as the initial calendar and
the minimum pair and singleton deadlines allowed by the rank
lower bounds in (6). The seeded loop checks 15,677 mixed profiles,
2,298 of them above unit density. The profiles need only satisfy
(6), (7) and the triple density bound. In each case the program constructs
a compact calendar and checks every wait. For a sample of the
profiles it recomputes the actual last violating rank. When the
counts agree it also restores the omitted visits. Including five
targeted examples there are 700 full replays. These finite checks
are separate from the proof.
