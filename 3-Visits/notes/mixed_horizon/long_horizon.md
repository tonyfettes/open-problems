# Two adjacent triple deadlines at a long mixed horizon

[Three visits](../../README.md) · [Mixed horizon](second_visit_exchange.md) · [Many singles](adjacent_singles.md) · [Calendar checks](../../scripts/mixed_horizon/check_long_horizon.py)

**Theorem (analytic).** Let $W$ be the minimum deadline in an
instance of density at most one. At the mixed horizon $T$ suppose
the tasks still requiring three visits all have deadlines in
$\{W,W+1\}$. Let $a,b,c$ be the counts of
triples, pairs and singles, and $r=W-a$. The original instance is
schedulable under either condition
$$
  T\ge4W,\qquad\text{or}\qquad b+c>3r\ \text{ and }\ 2b>3r.
$$
There is no restriction on the number of distinct pair or singleton
deadlines. Combining this with [the many-singles theorem](adjacent_singles.md)
removes the $2b>3r$ restriction for $b+c>3r$ (using that result's
finite dependency at small widths).

The same calendars give a sufficient condition for **arbitrary**
triple deadlines. Density is used to bound counts and ensure enough longer triples.
The calendar in Section 2 works with all triple deadlines reduced
to $W$. Section 3 needs just one triple of deadline at least $W+1$.
A case with $r=1$ needs more long triples and is treated separately.

## 1. Counts

Sort the bounds $d,\lceil3d/2\rceil,2d+1$ and take $T$ to be the
last rank having a bound strictly below its rank. Retain visits
of bound below $T$. Within the pair and singleton groups the deadlines
$B_i,C_i$ are sorted in nondecreasing order. Then
$$
 \begin{gathered}
 r=W-a,\quad N=b+c,\quad z=N-3r,\quad
 T=3a+2b+c=3W+e,\quad e=b+z=3r+2z-c>0,\\
 2B_i\ge T+i-1,\qquad 3B_i\le2T-2,\qquad
 3C_i\ge2(T+i)-1,\qquad C_i<T .                                \tag{1}
 \end{gathered}
$$
The [restoration theorem](second_visit_exchange.md)
reduces the problem to scheduling this list.

Assume both triple deadlines occur by the
[one-deadline result](splitting_pairs.md). Thus $a\ge2$ and $a\le W$
by density since the minimum occurs. When $N\ge3a$ use three
identical rounds of triples, then apply the
[count reduction](sparse_reservations.md#when-bcge3a).
Henceforth $N<3a$, so $z<3(W-2r)$.

Set $p=W-2r$. Bounding the suffix density from below by (1)
and the triple density by its smallest possible value gives
$$
 \frac{3r+e-b/2}{T-1}
    \le 1-\frac1W-\frac{a-1}{W+1}=\frac{r+1-1/W}{W+1}.
$$
Equivalently
$$
       (p-1)e+(W+1)z\le 2W+4p-2-2(T-1)/W.                       \tag{2}
$$

For $z>0$ we have $p\ge1$. The right side of (2) is
strictly below $2W+4p-8$ since $e=b+z\ge2$ in the cases at hand.
For $r=0$ this excludes $z\ge3$, using $e\ge z$ and $p=W$.
There are then at most $W+2$ active tasks, covered by the
[minimum minus two theorem](../fixed_count/minimum_minus_two.md).
Give every active task three visits, delete surplus visits and
compact. From now on $r\ge1$.

If $z\ge2$, then $e\ge4$ since either $2b>3r$ or $e\ge W$
(the width $W=3$ would have $p=1$ and contradict (2)).
Thus $4(p-1)+2(W+1)<2W+4p-8$, impossible. Hence whenever
$z>0$ we have $z=1$.

For $r\ge2$, $z=1$, only $p=1,2$ can occur. In fact if $p\ge3$
then $e\ge r+3$ under either condition of the theorem. But
$$
   (p-1)(r+3)+(W+1)-(2W+4p-8)=(p-3)(r-2)\ge0.
$$
For $p=1$, (2) forces $W\ge7$, or $r\ge3$.
For $p=2$ it requires $e+1+2(e-1)/W\le W$, so $e<W$
and $e\ge\lfloor3r/2\rfloor+2$. These inequalities exclude
$r=2,3,4$, giving $r\ge5$.
In both cases $c\ge1$. Otherwise $b=3r+1$ and $e=3r+2\ge W$,
so $p=1$. Then $W=2r+1$, $a=r+1$, $b=(3W-1)/2$,
$T=(9W+1)/2$ and $B_i\le3W-1$. Thus the pairs have density
at least $1/2$ and the triples strictly more than $1/2$.

Put
$$
 s=r\bmod 2,\qquad P=\lceil3r/2\rceil,\qquad m=P-s.
$$
We have $3(P-r)=P+s$.

## 2. At most $3r$ pairs and singles

Here $z\le0$, so $e\ge W$. We have $b=e-z\ge W$ and
$B_i\ge2W$. Also $e\le2N-3r<6W-9r$ gives $r<5W/9$
and $P\le W$.
We first prove
$$
                            N\ge W+s.                           \tag{3}
$$
Indeed $N=e+c-z\ge W$. The only issue is $s=1$ and equality.
Then $z=c=0$, $W=3r$, $a=2r$, $b=3r$, $T=12r$ and
$B_i\le8r-1$. The minimum possible excess above one is bounded
below by
$$
 \frac1{3r}+\frac{2r-1}{3r+1}+\frac{3r}{8r-1}-1
   =\frac{3r^3-12r^2+11r-1}{3r(3r+1)(8r-1)}>0.
$$
The numerator is positive at $r=1,3$ and for all $r\ge4$.
This excludes the odd values needed for (3).

Use three rows of width $W$ and the tail of $e$ dates. Give each
column $P+1,\ldots,W$ to a triple in all three rows. Give the
other $P-r$ triples successive groups of three dates from
$1,\ldots,P$, appending $W+1$ when $s=1$. The gap to this extra
date is at most $W$.

Write $k=b-m\ge0$, so $k+c=P+z$ and $e=2k+c-s$.
Use the following starts in order.
$$
 \begin{array}{c|c}
 \text{label}&\text{date}\\ \hline
 \text{pair }i\ (1\le i\le m)&W+s+i\\
 \text{pair }m+i\ (1\le i\le k)&2W+i\\
 \text{single }i\ (1\le i\le c)&2W+k+i
 \end{array}
$$
All pair returns go in label order on the last $-z$ free dates
of row three (offsets $P+z+1,\ldots,P$), then on the tail.
There are exactly $-z+e=b$ such dates.

For the starts in row three use
$$
 2(2W+i)\le T+m+i\quad (i\le k),\qquad
 3(2W+k+i)\le2(T+i)-1\quad (i\le c).
$$
For the first inequality it suffices to check $i=k$, giving (3).
We use that $2B_{m+i}$ is even in (1). For the second we need
$k+c\ge2s+1$, true since $2(k+c)\ge W+s$ and $W\ge4$
when $s=1$ by (3), $N\le3r$ and $a\ge2$.
A return in row three has gap less than $2W$. A return
in the tail has gap $2W+z-s$ for a pair from row two,
and $W+m+z$ for a pair from row three. Both are at most $2W$.

## 3. One more pair or single

Assume $z=1$ and $r\ge2$. From Section 1, $W=2r+p$ with
$p=1,2$ and $r\ge3,5$ respectively. Thus $b=e-1\ge P$.
Use a shift $Z=\max(0,\lfloor(W-e)/2\rfloor)$ to accommodate
returns even for $e<W$, since (1) gives $B_i\ge2W-Z$.
We have
$$
  P+1+Z\le W,\qquad
  2Z\le2P-W-1,\qquad 3Z\le P-2.                               \tag{4}
$$
Indeed $2Z\le\lceil r/2\rceil+p-2$ since $e\ge m+2$ when
$e<W$. For the first two inequalities compare this with
$r-s+2p-2$ and $r+s-p-1$, respectively. For the third use
$3(r+1)/4\le 3r/2-2$ at $r\ge4$ and $Z=0$ at $r=3$.

Give one long triple $(W+1,2W+1,3W+1)$. Reserve columns
$2,\ldots,W$ for fixed triples except the $P$ positions
$1+Z+i$ with $1\le i\le P$. Row one has these positions
and 1 free. Finish $P-r$ other triples on the first $P+s$ of
these free dates in consecutive groups of three. If $s=0$,
put the first single at the last free date.

With $k=b-P$ and $c'=c-1+s$, we have $k+c'=P$ and
$e=2k+c'+1$. Give pairs $1,\ldots,P$ first dates $W+1+Z+i$,
then pairs $P+i$ first dates $2W+1+Z+i$ for $1\le i\le k$.
Use $2W+1+Z+k+i$ for the $c'$ remaining singles. Give pair $j$
its return on $3W+1+j$.

The pair gaps are at most $2W-Z$. Row-two starts fit by
$2Z\le W+e-P-2$, which follows from $e\ge P+1$ and (4).
Row-three starts fit even if we ignore the rank of any early
single. Indeed $2(2W+1+Z+k)\le T+b$ and
$3(2W+1+Z+k+c')\le2(T+c')-1$ by (4).

## 4. Four labels after the triples

Suppose $z=r=1$. Then $N=4$, $e=b+1$. The case $b=4$ has
$B_i\le2W+2$, so the pairs alone cost at least $2/(W+1)$,
too much since $a=W-1$ and the minimum occurs. For $b\le1$
neither hypothesis of the theorem holds. Thus $b=2$ or $3$.

Write $h$ for the number of long triples. Both cases have
$W\ge5$ and $h\ge\lceil W/2\rceil$.

* At $b=2$, (1) gives
  $3h/(W+1)\ge 2-3/(2W+1)-4/(3W+2)$ by charging $3W$
  times the density. With $h\le W-2$ this excludes $W=3,4$.
  For $W=5$ it gives $h\ge3$, and for $W\ge6$ the right
  side exceeds $3/2$.
* At $b=3$, $B_i\le2W+2$, $C_1\le3W+3$ give
  $h\ge 5W/6-1$, and again $h\le W-2$.

Put $y=\lfloor W/2\rfloor+2$. Finish one triple on $1,2,3$
and give each column $4,\ldots,y-1$ to a fixed triple. Use the
following $W-y+2$ long triples.
$$
 \begin{aligned}
   &(v,W+v+1,2W+v+b-1) && (y\le v\le W-b+1),\\
   &(W+1-b+i,2W+2-b+i,3W+i) && (1\le i\le b).
 \end{aligned}
$$
The waits are at most $W+1$. The free offsets are $2,3,y$ in
row two and $3,y,\ldots,y+b-2$ in row three. Only $T$ is
free in the tail. Place the pairs at
$$
   (W+1+i,2W+y+i-1)\quad (1\le i<b),\qquad (W+y,T).
$$
Their first waits and gaps fit by $2B_1\ge3W+b+1$ and
$2B_b\ge3W+2b$. Use $2W+3$ for a single and, at $b=2$,
$W+3$ for the other, taking them in date order. This accounts
for all dates. In each construction restore the omitted visits
in the original bound order. $\square$

## Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_long_horizon.py --limit 54 --stride 1000
~~~

The [checker](../../scripts/mixed_horizon/check_long_horizon.py)
enumerates counts with $3\le W\le54$, $2\le a\le W$ and
either hypothesis. It uses the joint bound $c\le3a-2$ from
the [omitted ranks](adjacent_singles.md#1-setup), the pair
rank at the largest possible pair deadline, and density with
one minimum and all other deadlines as late as possible.
The 98 cases at $r=0$ only check the count reduction. For the
other counts the program checks every date and gap at the smallest
deadlines allowed by the **separate** rank bounds (1), lowering
the triple deadlines to match the construction. These test lists
need not have density at most one.

All 129,981 calendars passed. Of these, 120,763 used the count
reduction, 8,660 used Section 2, 459 used Section 3 (169 with
a positive shift) and 99 used Section 4. Starting at zero, every
thousandth calendar within each program branch also underwent
full restoration with the largest deadlines, including a fresh
calculation of the mixed horizon. All 135 passed. These are finite
tests, separate from the proof above.
