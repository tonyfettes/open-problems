# Variable jumps at the mixed horizon

[Three visits](../../README.md) · [Earlier two-day proof](two_extra_days.md) · [Calendar checks](../../scripts/mixed_horizon/check_slack_chains.py)

For a list of positive integer deadlines sort the bounds
$d_i,\lceil3d_i/2\rceil,2d_i+1$ into $u_j$. Write
$T=\max(\{0\}\cup\{j:u_j<j\})$ and $W=\min_i d_i$.
Assume density at most one.

**Theorem 1 (with finite dependencies).** Three visits are possible if
$T\le3W+3$. There is no restriction on the number or spacing of the
deadlines. This extends the [adjacent case](two_extra_days.md#4-three-extra-days-for-adjacent-triple-deadlines)
to arbitrary retained triple deadlines.

**Theorem 2 (analytic).** Suppose $T=3W+e$, $e\ge3$,
$W\ge\max(28,e^2)$ and fewer than $W$ tasks retain three visits.
It suffices that the $e-1$ largest retained triple deadlines, in
increasing order, are at least $W+1,\ldots,W+e-1$ respectively.
In particular the longest need not reach $W+e$.

The main operation puts a free date earlier in the third row by
permitting each participating task to jump a different distance.
Section 3 handles the boundary with no free column. Section 4
extends the operation to several consecutive vacancies and gives
a separate sufficient test when there are no pairs. The
[exact two-path test](vacancy_paths.md) further reduces the number
of qualifying triples for some mixed counts.

## 1. Mixed counts and slack

As in the [two-day reduction](two_extra_days.md#1-reduction), keep
the bounds strictly below $T$. A mixed calendar uses the dates
$1,\ldots,T$ once each. The first wait from day zero and subsequent
gaps for a task must be at most its deadline. The
[restoration rules](second_visit_exchange.md) then recover the
full instance. Write $a,b,c$ for the numbers of triples, pairs and
singles, with respective deadlines $D_i,B_i,C_i$ in increasing order.
Let $p=W-a$, $N=a+b+c$ and $s_i=D_i-W$. For $e>0$ the minimum
is retained as a triple. We use
$$
\begin{gathered}
 2b+c=3p+e,\qquad N=W+2p+e-b,\\
 2D_i\le T-2,\quad T+i-1\le2B_i,\quad 3B_i\le2T-2,\quad
 2(T+i)-1\le3C_i,\quad C_i<T .                         \tag{1}
\end{gathered}
$$
Call $q$ triples qualifying if $a\ge q$ and the last $q$ slacks
dominate $1,\ldots,q$ in order. Measure the savings on triples in
units of $W/d$. Density gives
$$
 \Delta=\sum_{i=1}^a\frac{s_i}{W+s_i}
 \ \ge\ \sum_{j=1}^b\frac W{B_j}+\sum_{j=1}^c\frac W{C_j}-p.
                                                               \tag{2}
$$
Each term on the left is at most
$H=(W+e-2)/(3W+e-2)$ by (1). For $W\ge e^2$, $e\ge3$,
$$
 H\le\frac13+\frac{2(e-2)}{9W}\le\frac38 ,
 \qquad W/B_i\ge 9/20 .
$$
The last bound uses $B_i\le 2W+2(e-1)/3$.

### Moving one vacancy

Use ordinary triples on columns $x$, with dates $(x,W+x,2W+x)$.
Suppose the offsets $L,\ldots,z-1$ are ordinary and offset $z$
in row three is free. The ordinary labels may be assigned to
their columns in any order. If their total slack, including labels
available for other ordinary columns, is $S$, we can move the
vacancy to **any** $y\in[\max(L,z-S),z]$.

Indeed split $z-y$ into positive integer jumps, each bounded by
a different available label's slack, by taking successive capacities
until the required sum is met. Starting at $z$, subtract the jumps
in order. For a step from $v$ to $u$, put its label at
$(u,W+u,2W+v)$. Its last gap is $W+v-u$. The sources are distinct
ordinary columns. Fill the other ordinary columns unchanged.
The total jump bound is also necessary for this operation, by
summing the changes in the third dates.

For example, a vacancy at 12 can move to 5 with slacks $4,2,1$.
Use third-row moves $8\to12$, $6\to8$ and $5\to6$. Each first and
second visit stays in its original column. With any set of labels
reserved for special dates, write $E$ for their contribution to
$\Delta$. The other labels have total slack
$$
                         S\ge W(\Delta-E).                  \tag{3}
$$

## 2. One missing qualifying triple

We prove Theorem 2. Throughout $p\ge1$. If $b+c\ge3a$, schedule
the triples in identical rounds and apply the
[count reduction](sparse_reservations.md#when-bcge3a). Otherwise
$6p<3W-e+b$. If $c\ge e$ and $b\ge2$, then $p\ge2$ and the
[split construction](extra_horizon.md#2-splitting-the-extra-dates-between-triples-and-pairs)
works with $e-1$ qualifying triples. If $c<e$ and $b\ge3$, use
the [few-singles theorem](mixed_tail.md#few-singles) for $b\ge3e$.
For $3\le b<3e$ the [shifted endpoint](mixed_tail.md#shifting-the-endpoint)
works since $2(b-2)\le6e-6\le W-e+1$. Here
$\max(28,e^2)\ge7e-7$ for integer $e\ge3$.

It remains to treat $b=0,1$ and $(p,b)=(1,2)$. In these cases
$p<W/2$, $c\ge1$ and $b+e\le W$. If $e$ triples qualify use
[long triples](extra_horizon.md#1-using-long-triples). Otherwise,
**if at least $e$ slacks are positive**, some $2\le k\le e$ has
at most $e-k$ slacks at least $k$. For this witness
$k$, the contribution of any $l\ge e-k$ labels is at most
$$
                    (e-k)H+(l-e+k)(k-1)/W .                 \tag{4}
$$
This expression is convex in $k$, so we can use the larger endpoint
value at $2,e$.

The arguments below for $b=0,1$ also work when $e=3$, $W\ge15$
and $1\le p<W/2$, with the same qualification assumption. In all
calendars give unassigned dates to the singles in increasing order.

### No pairs

If $C_c\ge3W+1$, put the last single on day $3W+1$. Give the $e-1$
qualifying triples
$$
                 (W+i,2W+i,3W+i+1)\qquad(1\le i<e).
$$
Use ordinary columns $p+e,\ldots,W$. The only other single dates
after $2W$ are $2W+e-1+i$, $1\le i\le p$, of ranks $c-1-p+i$.
They fit by (1). This layout also works at $p=0$.

Now $C_c\le3W$. Put $t=(3W-C_c)/W\in[0,1]$. By (2),
$$
          \Delta\ge e/3+(p+e/3)t/(3-t)\ge e/3+2t/3 .
$$
Fewer than $e$ positive slacks would give
$\Delta\le(e-1)H\le(e-1)/3+2(e-1)(e-2)/(9W)<e/3$.
By (4) any $e$ labels contribute at most $e/3-1/3$. At $k=e$
this follows from $e(e-1)/W\le(e-1)/3$. At $k=2$ use
$2(e-2)^2+18\le3e^2\le3W$. The largest $e$ slacks therefore dominate
$1,1,2,\ldots,e-1$. Assign these $e$ triples in order to
$$
                    (W+j-1,2W+j,3W+j)\qquad(1\le j\le e).
$$
The ordinary columns are $p+e,\ldots,W-1$. Row three has a vacancy
at $W$. By (3), $S/W\ge1/3+2t/3\ge t$, so move it to
$y=\min(W,C_c-2W)$. This is at least $p+e$ by (1).
Give $2W+y$ to the last single. The other single dates beyond $2W$
are $2W+e+i$ for $1\le i<p$, of ranks $c-p+i$. They fit since
$2(T+c-p+i)-1\ge3(2W+e+i)$.

### One pair, or two pairs with $p=1$

Put $z=\lfloor(W+e)/2\rfloor$, $L=p+e-1$. Use the $e-1$
qualifying triples on $(W+i,2W+i,3W+i)$ for $1\le i<e$.
Give the last pair $(W+z,3W+e)$, with both waits at most
$\lceil T/2\rceil$. For $b=2$ give the other pair $(1,2)$.
The ordinary columns are $e,\ldots,W$ except for the $p$ columns
$$
                    e,\ldots,L-1,\quad \max(z,L).
$$
In particular column $z$ is free for the pair. The free third
offsets are exactly the same $p$ columns. The first $p-1$ go to
singles of ranks $c-p+i$, $1\le i<p$, and the last goes to single
$c$ after moving it if necessary. By (1),
$C_{c-p+i}\ge2W+e-1+i$ for $1\le i\le p$, using
$3p+e+2\ge4b$. Thus we are done unless
$L\le C_c-2W<z$.

Write $x=(C_c-2W)/W$, so $0\le x<z/W\le5/8$.
It suffices to show $\Delta-E+x\ge z/W$. Then (3) permits the
move from $z$ to $C_c-2W$. For $b=1$, (2) and $p\ge1$ give
$$
 \Delta-E+x\ge \frac9{20}+\frac{e+1}{2+x}-1+x-\frac{3(e-1)}8
                    \ge\frac7{10}.
$$
Here $4/(2+x)+x\ge2$ and $1/(2+x)\ge3/8$.

For $b=2,p=1$, we have $c=e-1$. We need at least $e$ positive
slacks to use (4) with $k\ge2$. If there are fewer, the minimum
occurs at least $W-e$ times and the [shifted guards theorem](../common_deadline/shifted_guards.md)
applies since $W\ge4e$. Otherwise (4) with $l=e-1$ gives
$E\le3(e-2)/8+1/W$ at either endpoint, using $e/W\le3/8$.
For $e=3$ use $B_i\le2W+1$ and $2/(2+x)+x\ge1$ to obtain
$$
 \Delta-E+x\ge\frac{2W}{2W+1}-\frac38-\frac1W
                \ge\frac{56}{57}-\frac38-\frac1{28}>
                \frac{31}{56}\ge z/W .
$$
For $e\ge4$, $W\ge5e$ gives $W/B_i\ge15/32$ and $z/W\le3/5$.
Using $3/(2+x)+x\ge3/2$ gives
$$
 \Delta-E+x\ge\frac{30}{32}+\frac32+\frac{3(e-4)}8
                      -1-\frac{3(e-2)}8-\frac1{28}>\frac35 .
$$
This completes Theorem 2.

## 3. Removing qualification for three extra days

By the [previous result](two_extra_days.md) we may set $e=3$ and
assume at least one slack is at least two. We use its finite
dependencies for adjacent triples. When $N\le30$ or
$N\le W+2$, use the [box certificates](../fixed_count/box_counts.md)
or the [minimum minus two theorem](../fixed_count/minimum_minus_two.md)
on the active tasks, using identical rounds if $N\le W$. Delete
surplus visits and close gaps. Hence take $N\ge31$, $N>W+2$.
By (1) the only possible negative $p$ is $-1$, giving $N=W+1$.
As before we can assume $b+c<3a$.

Write $h$ for the number of positive slacks. When $W\ge4(p+h)$,
[shifted guards](../common_deadline/shifted_guards.md) applies
because $W-p-h$ tasks have the minimum deadline. We can therefore
assume $W<4(p+h)$.

**Fewer than three singles.** For $b\ge9$ use the few-singles
theorem. Otherwise $p\le5$ and $N-W=(b+2c+3)/3\le5$, so
$W\ge26$ and $h\ge2$. Two triples qualify. For $b\ge3$ the shifted
endpoint works with $2(b-2)\le W-2$. For $b\le2$ the only counts
left by (1) and $N>W+2$ are $(p,b,c)=(1,2,2)$. Here $W\ge28$,
so Theorem 2 applies.

**At least three singles and at least two pairs.** We have $p\ge2$.
If $h\ge2$ use the split construction with two qualifying triples.
For $h=1$, $p\le3$ would imply $W\ge31-(2p+3-b)\ge24$,
contradicting $W<4(p+1)$. Hence $p\ge4$, and if $b\ge4$ use
the split construction with one qualifying triple.

We are left with $h=1$, $2\le b\le3$. Here and in the next case
$6p<3W-3+b$ gives $p<W/2$, so $31\le N<2W+3$ implies $W\ge15$.
If $C_c\le3W$ then
$$
 \Delta\ge bW/(2W+1)+1-2b/3\ge 3\cdot15/31-1>3/8,
$$
impossible for $h=1$. Put $z=\lfloor(W+3)/2\rfloor>p$ and use
the following dates.

* Give the unique longer triple $(W+1,2W+1,3W+3)$.
* Use ordinary columns $p+1,\ldots,W$ except $z$.
* Use pairs $(W+z,3W+2)$ and $(W+2,2W+z)$, adding $(1,2)$
  if $b=3$. All their waits are at most $\lceil T/2\rceil$.
* Give the last single $3W+1$. The other remaining dates after $2W$
  are $2W+1+i$, $1\le i<p$, of ranks $c-p+i$. They fit by (1)
  since $p\ge4$ and $b\le3$.

**At most one pair and at least three singles.** Again $p<W/2$
and $W\ge15$. In (2) use $B_i\le2W+1$, $C_i\le3W+2$ to get
$$
 \Delta\ge\frac{bW}{2W+1}+\frac{(3-2b)W-2p}{3W+2}>\frac38 .
$$
Thus $h\ge2$ and two triples qualify. For $p\ge1$ use Section 2,
including its smaller-width observation. For $p=0$ we have $b=0$,
$c=3$ and $W\ge28$. The case $C_c\ge3W+1$ was also covered there.

### All $W$ columns occupied

Let $p=b=0$ and $C_3\le3W$. We have $\Delta\ge1$ by (2) and
$\sum_i s_i\ge(W+1)\Delta\ge W+1$. If three triples qualify,
use the long-triple construction. Otherwise $h\ge3$ by
$\Delta\ge1$ and $H\le3/8$. Thus either all slacks are at most
two or there is a unique slack $u\ge3$ and all others are zero or
one. Write $m\ge1$ for the number of zeros.

Use rows of width $W+1$. Each row has one placeholder for a
different single. By (1) the second single can wait until $2W+2$
and the third until $2W+4$.

* If all slacks are at most two, at least $m+1$ slacks are two
  by the sum bound. Form an ordered list of all positive labels
  preceded by the placeholder. Put $m$ labels of slack two
  immediately after the placeholder. In row $j=0,1,2$ insert
  zero-slack label $i$ after $i+1-j$ entries of the original list,
  for $1\le i\le m$. Its first position $2i+1$ is at most $W$
  since $W\ge2m+1$. Each such label moves left once per step.
  Each step moves only entries among the first $m+1$ right,
  by at most one position each. The placeholder finishes in
  position two of the third row.
* In the unique-large case,
  $1\le(W-m-1)/(W+1)+u/(W+u)$ gives
  $m+2\le(W+1)u/(W+u)<u$. Put the placeholder first in every
  row. On the next $m+1$ columns use the
  [single positive offset construction](../fixed_count/cumulative_rows.md#2-retirements-and-the-end-of-row-one).
  With $X_1,\ldots,X_m$ the zero-slack labels and $Y$ the large one,
  the three lists are
  $$
    (X_1,X_1,X_2,\ldots,X_m),\quad
    (X_1,X_2,\ldots,X_m,Y),\quad
    (X_2,\ldots,X_m,Y,Y).
  $$
  Every cross-row wait of an $X_i$ is $W$. The first visit to
  $Y$ is on day $W+m+3\le W+u$ and both returns fit.
  Indeed $m+2<u\le(W+1)/2$, so even the first row's block fits.
  Repeat each remaining label in a fixed column.

This proves Theorem 1. For a density-one counterexample the remaining
range therefore begins at $e=4$. Theorem 2 still needs $e-1$
qualifying triples, $p>0$ and a width bound. It does not infer the
existence of several interacting chains from aggregate slack.

## 4. Several consecutive vacancies

Here is a sufficient test for arbitrary slacks that can work even
when $e-1$ triples do not qualify. The exchange itself has no
density or width assumption.

Suppose $k$ consecutive third-row offsets $z,\ldots,z+k-1$ are free
and $z-D,\ldots,z-1$ are ordinary. We want the free block to start at
$z-D$. As before we may assign the ordinary labels to columns before
any moves. Write $v_1\ge\cdots\ge v_m$ for the available ordinary
slacks **at least $k$**, and $m=qk+r$ with $0\le r<k$.
The move is possible if
$$
                    D\le r+\sum_{j=1}^q v_{jk}.               \tag{5}
$$
For $k=1$ this recovers the exact single-vacancy test.

Take the capacities in groups of $k$ in this order. Each group
can move the block left any distance $d$ up to its smallest
capacity, limited by the distance still needed.

* For $d\ge k$, move the $k$ labels starting at $z-d$ to the
  vacant block, each jumping $d$.
* For $0<d<k$, move the $d$ labels just before $z$ forward by
  $k$. These occupy the **last** $d$ vacancies.

Replace $z$ by $z-d$ and continue. The remaining $r$ labels can
supply a final distance at most $r$ by the second rule. Sources
are always strictly before the current block and are never reused.
These exchanges only move third visits to the right.

A weaker test is convenient for density estimates. Discard the
slacks below $k$ and the largest $k-1$ of those remaining. If the
surviving labels contribute at least $kD/W$ to $\Delta$, then
(5) holds. Indeed
$$
    kD\le\sum_{i=k}^m Wv_i/(W+v_i)
        \le\sum_{i=k}^m v_i\le k\sum_{j=1}^q v_{jk},
$$
where the last inequality groups terms starting at indices $jk$
and ending just before $(j+1)k$ or at the end of the list.

### Sharpness for one positive jump size

If the ordinary slacks are all in $\{0,u\}$ with $u\ge k$, (5) is
also necessary for rightward moves. For $D<k$ at least $D$ labels
must move. Otherwise the moves decompose into $k$ paths from the
new holes to the old holes, by following the third date displaced
at each step. Number each block from $1$ to $k$. A path from $i$
to $j$ covers $D+j-i$ in jumps of at most $u$. Write $D=fu+g$
with $0\le g<u$. Every path needs at least $f$ jumps since
$k\le u$. For the first $\min(k,g)$ sources even the nearest
destination is more than $fu$ away. Thus at least
$fk+\min(k,g)$ positive labels are needed. This is equivalent
to (5).

For example, start with holes at $7,8$ and ask for holes at $1,2$.
With slacks $(4,4,4,0,0,0)$ the total $12$ equals the required
displacement, but four positive labels are necessary. The same
total in $(3,3,3,3,0,0)$ works. This obstruction concerns the
prescribed third-row move only. For mixed positive sizes (5) is
only sufficient. For holes at $3,4$ moving to $1,2$, slacks $(3,1)$
allow $1\to4$ and $2\to3$ although (5) fails.

### Application with singles and no pairs

Suppose $b=0$, $a\ge e$, $1\le k\le\min(p,e)$, and
$l=\lfloor k/2\rfloor$. Choose $e$ special triples with slacks
at least $\max(k-l,j-k)$ in order for $1\le j\le e$.
Give them
$$
                (W+j-k,\ 2W+j-l,\ 3W+j).
$$
The two gaps cost $k-l$ and $l$ above $W$, respectively. Put all other triples
in columns $p+e+1-k,\ldots,W-k$. The last $k$ offsets of row
three are vacant. Define
$$
      Y=\min\left(W,\min_{1\le i\le k}(C_{c-k+i}-2W+k-i)\right).
$$
By (1), $Y\ge p+e$. Apply (5) to the remaining slacks with
$D=W-Y$. If it passes, give the last $k$ singles the dates
$2W+Y-k+i$. Other free dates after $2W$ are $2W+e-l+i$ for
$1\le i\le p-k+l$, with ranks $c-p-l+i$. They fit by (1) since
$2(T+c-p-l+i)-1-3(2W+e-l+i)=e+4p+l-i-1\ge0$.
All earlier dates fit automatically. This test only uses the mixed
ranks and the stated slack inequalities.

For a full example, take deadlines
$$
              (36,37^3,38^2,39^{18},40^{10},96^{12}).
$$
The density is $656711/658008$ and $T=114$, so $e=6$, $p=2$.
No slack reaches five. Take $k=2$ and reserve six copies of 40.
The other columns run from 7 through 34. The final two singles
need offsets at most 23 and 24, so $D=12$. The two holes move
from $(35,36)$ to $(31,32)$, $(27,28)$, $(24,25)$ and $(23,24)$.
The last step uses one jump of length two. This supplies the two
late dates while keeping all ordinary first and second dates fixed.

## 5. Reproduction and scope

Run from the repository root with Python 3.10 or later.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_slack_chains.py --width 100 --trials 15000
~~~

* The checker audits 35,383 single-hole moves for one to six ordinary
  columns, all ordered slack vectors in $\{0,1,2,3\}$ and all
  reachable distances in that interval.
* For $1\le k\le4$, $1\le D\le6$ it compares (5) with an independent
  enumeration of all rightward bijections for 12,008 slack multisets
  with $D$ entries in $[0,7]$. It checks necessity in the uniform
  case above and constructs all 7,165 moves passing (5).
* It audits 4,081 mixed calendars from Section 4 and 89,492 from
  Sections 2 and 3 using tight ranks or the minimum jumps needed
  for the chosen move. These synthetic layouts need not arise as
  actual mixed horizons and may exceed density one.
* Eight targeted inputs and a seeded loop give 3,040 full restorations
  for Sections 2 and 3. The example in Section 4 gives one more.
  For each, the checker recomputes the mixed counts from the full
  list, checks density exactly and audits every date and wait through
  restoration. The tests exercise the new branches. They do not
  regenerate the fixed-count certificates or verify the proofs of
  the inequalities.
