# An arbitrary singleton beside periods g and kg ± 1

**Theorem.** Let there be $m$ tasks of deadline $g$, $n$ tasks of deadline
$f=kg+s$, and one task $X$ of arbitrary positive deadline $e$, where
$k\ge 2$ is an integer and $s\in\{-1,1\}$. If $m/g+n/f+1/e\le 1$,
there is a three-visit word for arbitrary multiplicities. With either ordinary
class empty, the two-period construction applies directly.

For $k=2$ and $\min(m,g-m)\le2$, an [independent construction using
residues modulo the long deadline](../binary_bands/near_binary_sparse.md) also gives
explicit schedules.

Distinguish the $m$ short labels $A$ and the $n$ long labels $B$.
A string denoted by $A$ or $B$ below lists its entire class once in a
fixed order. Unless specified otherwise, choose $r$ free residues out of
$1,\ldots,g$. Assign one short label to each complementary residue for the
first three periods of length $g$. Put $X$ at three specified dates and
fill all other available dates, including those after day $3g$, cyclically
with $B$ until each long label has three visits. Remove unused dates.
Removing dates only shortens first visits and gaps.

Write $r=g-m$ and $D=kr-n$. The density inequality is exactly

$$
   e(D+s r/g)\ \ge\ f .
$$

Thus $D\ge0$ on the plus side and $D\ge1$ on the minus side. In all
calculations below, a reference to a date of a visit means the date before
unused dates are removed.

## Reductions and the case f = 3g − 1

The [separated-period theorem and balanced calendar](separated_period_outlier.md)
cover all $f\ge3g$ and all counts $n+3\le\lceil fr/g\rceil$. The latter
condition is $D\ge2$ on the plus side or $D\ge3$ on the minus side.
If $n\le r$, every ordinary deadline is at least $g\ge m+n=N-1$, so the
[second-smallest-deadline theorem](../fixed_count/second_minimum.md) applies with the
single exceptional deadline $e$. Below assume $n>r$.

For $f=3g-1$ only $D=1,2$ remain. If $D=1$, then $e>f$. Schedule $A$
three times, then $BX$ three times. The last ordinary long first is on day
$3m+n=f$, and the first exceptional visit is on day $f+1\le e$.
Subsequent gaps for these labels are $n+1\le f$.

If $D=2$ and $m=1$, use three copies of $A$ and then three copies of $XB$.
Here $n=3g-5$ and $g\ge3$ because $n>r$. We have
$e\ge g(3g-1)/(g+1)\ge\max(4,n+1)$. The first $X$ is on day 4,
the last long first is on day $4+n=f$, and later gaps are $n+1$.

In the remaining $D=2$ case we have $m,r\ge2$, since $n=3r-2>r$.
Set $L=f+2=3g+1$ and give $X$ dates
$$
       1,\quad 1+\lfloor(L-1)/2\rfloor,\quad L.
$$
Its gaps fit $e$ because $(3g-1)/(2-r/g)>3g/2=(L-1)/2$ when $3r>2$.
Include the residues of the first two $X$ dates among the $r$ free
residues, and make residues 2 and $g$ short. This is possible because
$g\ge4$ and the middle residue is $1+\lfloor g/2\rfloor$.
There are exactly $3r-2=n$ ordinary long dates through $f$, as day $3g$
is short. All second and third visits of $B$ occupy consecutive days
starting at $L+1$. The $j$th long first visit occurs at least on day
$j+2$, because days 1 and 2 hold $X$ and a short task. Its second occurs
on day $L+j$ within $f$, as does its remaining gap $n$.

## Two short periods per long period

Four cases remain for $k=2$. In the calendar cases below, a consecutive
sequence of second or third visits has a simple monotonicity property. If
successive endpoints are one day apart and their corresponding starts
are strictly increasing, their gaps are nonincreasing.

### Plus side, D = 0

Here $n=2r$ and $e\ge g(2g+1)/r\ge 2g+m+1$. Give the first row of
$g$ days to $A$ and the first $r$ long labels, and the second row to
$A$ and the remaining $r$ long labels. Append $A,X,B,X,B,X$.
The first $X$ is on day $2g+m+1$. A long label from the first row has
first gap exactly $2g+1$, and labels from the second row have smaller
first gaps. All subsequent gaps of the long labels and $X$ are
$n+1\le 2g+1\le e$.

### Plus side, D = 1

Here $n=2r-1$. Put $u=\min(m,e-g)$ and $p=g+1-u$. The density
bound gives $e-g\ge g(m+1)/(2g-m)>(m+1)/2$. Thus $2u\ge m+2$ if $m\ge2$, and always $r<p\le g$. Use free residues $1,\ldots,r-1,p$ and give $X$
the dates $r-1,g+p,3g+1$. Its gaps are $g+m+2-u\le g+u$ and
$g+u\le e$ when $m\ge2$. For $m=1$ the same dates give gaps
$g+2,g+1$, both at most $e$ because $g(2g+1)/(2g-1)>g+1$.

The row-one long first visits occur on $1,\ldots,r-2,p$. Their seconds
are on $2g+2,\ldots,2g+r-1,2g+p$. Row-two firsts on $g+j$,
$1\le j\le r-1$, have seconds on $3g+1+j$. The final long first
visit is exactly $2g+1=f$, with second on $3g+r+1$. Thus first gaps
are at most $f$. All thirds are consecutive, starting at $3g+r+2$.
The earliest second was at least $2g+2$, so the maximum second gap
is at most $g+r\le f$.

### Minus side, D = 2

Here $n=2r-2$ and $e-g\ge g(r-1)/(2g-r)\ge(r-1)/2$.
If $m=1$, then $r=g-1$ and $e\ge 2g-2$ because
$g(2g-1)/(g+1)=2g-3+3/(g+1)$.
Use free residues $1,\ldots,r$ and exceptional dates $1,g+1,2g+r$,
whose gaps are $g,2g-2$. Row-one firsts $2,\ldots,r$ have seconds at
$2g+1,\ldots,2g+r-1$. Row-two firsts $g+2,\ldots,g+r$ have seconds
at $3g+1,\ldots,3g+r-1$. Both first gaps are exactly $f$, and all thirds
are consecutive starting at $3g+r$. The largest second gap is
$(3g+r)-(2g+1)=g+r-1\le f$.

For $m\ge2$, take free residues $u_i=i+1$ for $1\le i\le r$. Put $X$ at

$$
 u_1,\quad g+u_{1+\lfloor(r-1)/2\rfloor},\quad 2g+u_r.
$$

Its largest gap is $g+\lceil(r-1)/2\rceil\le e$.
The row-one long firsts $u_2,\ldots,u_r$ have seconds on
$2g+u_1,\ldots,2g+u_{r-1}$, a gap of $2g-1$. The $j$th row-two
first occurs no earlier than $g+j+1$ and its second occurs on $3g+j$.
All first visits are by $2g-1$, since $u_r<g$. The thirds are
consecutive starting at $3g+r$. Their maximum second gap is
$(3g+r)-(2g+2)=g+r-2\le f$.

### Minus side, D = 1

Here $n=2r-1$. Density gives $e\ge g(2g-1)/m\ge 2g+r+1$;
the second inequality follows from $g(r-2)+r^2+r\ge0$.
Again take free residues $u_i=i+1$. Give $X$ dates
$2g+r+1,3g+n+1,3g+2n+2$. Its two gaps are $g+r-1,n+1\le e$.

All long first visits occur in the first two rows by day $2g-1$.
The first long label has dates $2,g+r+1,3g+r$. Long labels
$2,\ldots,r$ have firsts $u_2,\ldots,u_r$ and seconds
$2g+u_1,\ldots,2g+u_{r-1}$, a gap of $2g-1=f$. The remaining
$r-1$ labels have firsts $g+u_1,\ldots,g+u_{r-1}$ and seconds
$3g+1,\ldots,3g+r-1$, also within $f$. The first $r$ long
thirds are consecutive starting at $3g+r$, so their second gaps are
at most the first label's $2g-1$. For the remaining labels both visits
fall after day $3g$, with a gap of at most $n+1\le f$.

## Replay

`python3 scripts/calendars/check_near_harmonic_outlier.py` checks each actual date and gap at
the smallest admissible $e$ for every $2\le g\le25$, $1\le m<g$,
$2\le k\le8$, both signs, and every positive admissible $n$. This covers 179,900 profiles.
