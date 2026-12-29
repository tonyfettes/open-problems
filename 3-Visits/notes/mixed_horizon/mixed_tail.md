# A variable cut for the last visits

[Three visits](../../README.md) · [Mixed horizon](mixed_horizon.md) · [Earlier constructions](extra_horizon.md) · [Calendar checks](../../scripts/mixed_horizon/check_mixed_tail.py)

Use the [restoration bounds](second_visit_exchange.md)
$d,\lceil3d/2\rceil,2d+1$. Let $W$ be the minimum deadline and
$T$ the last rank with a strictly smaller bound, zero if absent.
Suppose $T=3W+e$ with $e>0$. Keep the visits of bound less than $T$.
Write $a,b,c$ for the counts of tasks retaining three, two and one
visits respectively and $p=W-a$.

**Theorem (analytic).** At density at most one, each of the following
conditions suffices for the full three-visit schedule.

* $c\ge e$ and $p\ge12e$.
* $c<e$ and $b\ge3e$.

In particular, **every counterexample has $p<12e$**, since
$c<e$ gives $2b>3p$. Thus the number of retained tasks is
$a+b+c=W+2p+e-b<W+25e$. When $a\le W/2$ the two conditions cover
the entire range $0<e\le W/24$. No multiplicity at the minimum is
required. The proof uses density only on the tasks with positive
retained counts. In fact the few-singles branch needs no density at all.

Within each group write deadlines in nondecreasing order as
$D_i,B_i,C_i$. From the retained bounds and the ranks of the omitted
visits, as in [the one-day proof](extra_horizon.md), we have
$$
 \begin{gathered}
 2b+c=3p+e,\qquad 2D_i\le T-2,\quad
 3B_i\le2T-2,\quad C_i<T,\\
 2B_i\ge T+i-1,\qquad 3C_i\ge2(T+i)-1.                    \tag{1}
 \end{gathered}
$$
A column $x$ means $x,W+x,2W+x$. All omitted visits can be restored
after scheduling this mixed instance.

## Few singles

### Shifting the endpoint

Here is a more general rule. Suppose $c<e$, $h$ triples qualify,
meaning $D_{a-h+i}\ge W+i$ for $1\le i\le h$, and
$$
 r=e-h>0,\qquad b\ge3r,\qquad 2(b-2r)\le W-h.             \tag{2}
$$
For $b\ge3e$ and $2(b-2e)\le W$ simply take $h=0$.
The paired columns below adapt the
[three-halves construction](../sparse_bands/sparse_slow_pair.md#endpoint-with-a-source)
to the exact ranks (1). Only two visits per pair are needed here.

Put $s=b-p-r=(b+e-c)/3-r\ge0$ and $v=b-3r\ge0$.
Finish the first $s$ triples in consecutive threes, then take all
$c$ singles. These dates end at
$$
             3s+c=b+h-2r=v+e\le(W+h)/2\le W .
$$
Use three intervals
$$
           (v+e+jW,W+e+jW]\qquad (j=0,1,2)
$$
separated by two gaps of length $v$. For $1\le i\le v$ put pair $i$
on $W+e+i,2W+e+i$. The first date is legal by $e+i\le W-1$
and (1). At the ends of the three intervals give the qualifying
triples $W+i,2W+i,3W+i$ for $1\le i\le h$.

For each $1\le i\le r$ use the columns with first dates
$l_i=\lfloor(W+h)/2\rfloor+i$ and $u_i=W+h+i$ in the intervals.
Here $l_r\le W$ follows from $2r\le W-h$. Use three pairs
$$
              (l_i,W+u_i),\quad (u_i,2W+l_i),\quad
              (W+l_i,2W+u_i).
$$
Use the last $r$ pairs in order for the last type, and the remaining
$2r$ pairs in any order for the other two. The gaps are at most
$\lceil(3W+h)/2\rceil$. The only first date that might exceed
$\lceil T/2\rceil$ is $W+l_i$, and
$2B_{b-r+i}\ge3W+h+b+i-1\ge3W+h+2i$ suffices.

There are $W-v-h-2r=a-s-h\ge0$ unused columns of the intervals,
since $W-h\ge2(v+r)$. Each has first date at most $W$ and gaps
$W$. Use them for the remaining triples. This covers the calendar.

### Evenly spaced free columns

Suppose $c<e$, $b\ge3e$ and $2(b-2e)>W$. Then
$$
     p\ge(5e+c)/3>e+c,\qquad W<3p-3e-c,\qquad
     3p^2>4eW ,
$$
where the last inequality uses $(p-2e)^2\ge0$.
Keep free the $p$ columns
$1+\lfloor (j-1)W/p\rfloor$ for $1\le j\le p$. Use the other columns for
the triples. The free dates in order are
$$
 t_j=1+\lfloor (j-1)W/p\rfloor\quad(1\le j\le3p),\qquad
 t_{3p+i}=3W+i\quad(1\le i\le e).
$$
Let $u=\lceil(e+c)/2\rceil$. Use consecutive dates in the **free
list** for the first $u$ pairs, taking indices $2i-1,2i$ for pair
$i$. These end by $W$. For each $u<i\le b$ use indices
$$
                        u+i,\qquad b+c+i .
$$
Give the singles the intervening indices $b+u+1,\ldots,b+u+c$.
For single $i$, $2(b+u+i-1)\le3p+2e+2i-1$. Put
$Y=(2e+2i-1)/p$. We have $W<p(3-Y)$, since $3e+c\ge2e+2i$.
Consequently
$$
              W(Y-1)<2pY/3
$$
by $(3-Y)(Y-1)<2Y/3$ for $Y>1$, and directly for $Y\le1$.
Hence $(b+u+i-1)W/p<2W+(2e+2i-1)/3\le C_i$. This suffices as
$b+u+c\le3p/2+e+c+1/2\le3p$.
The first date of each remaining pair fits since
$$
 W(2u+2i-2-3p)<p(e+i-1).
$$
Indeed the hardest index is $b$, where the left side is at most
$(2e-1)W$ and the right side exceeds $3p^2/2$ by $b>3p/2$.
For both indices through $3p$ the gap is at most
$\lceil (b+c-u)W/p\rceil\le\lceil3W/2\rceil$. For a second index
$3p+j$, $1\le j\le e$, the first index is at least $3p/2+j$.
Its date exceeds $3W/2+(j-1)W/p\ge3W/2+j-1$, so the gap is
strictly less than $3W/2+1$, again sufficient by (1).
This argument for the mixed instance needs no density hypothesis.

## Many singles

Suppose $c\ge e$ and $p\ge12e$. If $b\ge2e$, use
[the split construction](extra_horizon.md#2-splitting-the-extra-dates-between-triples-and-pairs)
with no qualifying triples required. Hence $b<2e$.
Now $c\ge3p-3e$ and $2c\le T-2$ by (1), so
$$
            p\le W/2+7e/6,\qquad W\ge21e,\qquad a\ge4W/9 .
$$
In particular $b+e\le W$. If $D_{a-e+i}\ge W+i$ throughout
$1\le i\le e$, use [the long-triple construction](extra_horizon.md#1-using-long-triples).
Otherwise some $0\le y<e$ has
$$
                         D_{a-e+y+1}\le W+y .                   \tag{3}
$$

### Choosing the cut

Let $H$ count singles with $C_i\le8W/3$. Measure density in
units of $W/d$. By (3) the loss on triples relative to $a$ is at most
$$
    ay/W+(e-1-y)(1-2W/T)\le ea/W ,
$$
using $1-2W/T\le a/W$. The pairs cost at least $3W/(2T)$ each,
the singles at least $W/T$ each, with an extra $3/8-W/T$
for each of the $H$ singles. Hence
$$
 H(3/8-W/T)
 \le \frac{ea}{W}+p-\frac{(3p+e-b/2)W}{T}
 \le \frac{ea}{W}+\frac{pe}{T}\le e.
$$
As $3/8-W/T>1/24$, we have $H<24e$ and $c-H>e$.

Temporarily mark the singles, placing them in reverse order at
the latest distinct dates by their deadlines. Such dates exist
by (1). At every **unmarked** date $w$, all marks before it have
deadline less than $w$, by the latest placement. At least $e$ marks
lie strictly after $8W/3-e$ since at least $e$ deadlines exceed
$8W/3$. Put $F$ just before the $e$-th latest mark. Then
$$
 F=3W-L,\qquad 1\le L\le W/3+e\le\min(a,(W-e)/2) .
$$
Indeed no mark is on $T$. Keep the $e$ marks beyond $F$, and
use the $L$ unmarked dates there as follows.

### Matching and separating the matched visits

For each triple or pair of deadline $d$ order its retained jobs
by the nominal bounds $hd$, $h=1,2,\ldots$, merging all lists
in increasing order, breaking ties by label. Match the last $L$
jobs to the unmarked dates beyond $F$ in order. Each matched job
has $hd$ at least its date $w$. Otherwise through $w-1$ there
are more than $w-1$ jobs due, counting the earlier marks, contrary
to $\sum\lfloor(w-1)/d\rfloor\le w-1$. Explicitly the jobs before
this match in the merged list and the earlier singles already
number $w-1$.

No first is matched, since $B_i,D_i\le2T/3<F$. Each matched label
has a suffix matched. For $k=2,3$ put in group $G_k$ the labels
whose first matched job has number $k$. Write $m_k=|G_k|$ and
let $g$ triples belong to $G_2$. Then
$$
          g<e,\qquad m_2\le g+b<3e,\qquad L=m_3+m_2+g.        \tag{4}
$$
Indeed a matched second needs $2d>F\ge5W/2$, excluding all but
fewer than $e$ triples by (3). A triple with two matches has last
gap at most $L+e\le W$.

Within $G_k$ order labels by first matched date $w_i$, with
deadlines $d_i$ nondecreasing. We need
$$
            w_i+j-i\le(k-1)d_i+d_j \quad(i\le j).             \tag{5}
$$
This extends the [separation argument](late_slots.md#separating-the-earlier-visits)
by excluding the singles from the remaining weight.

If (5) fails, put $f=w_i-1$, $s=j-i+1$, $z=kd_i-f$ and
$\Delta=d_j-d_i$. Then $1\le z$ and $z+\Delta\le s-1$.
Assign every retained job $h$ of deadline $d$ weight
$\min(1,(h-f/d)_+)$, where $x_+=\max(x,0)$. The total is at least
$T-f$ by density, summing per label. Discard the jobs on dates
$w_i,\ldots,T$ except the $s$ first matches in question. This
leaves weight at least $s$. Earlier single marks have weight zero.

Every remaining nominal bound is at most $kd_i=f+z$ except for
the $s$ designated jobs, whose bounds are at most $f+z+k\Delta$.
For a label whose last remaining index is $h$, the remaining weight
is at most $(h-f/d)_+$, by summing through $h$. Thus with $R$ the
density of the triples and pairs the total is at most
$$
                     zR+k\Delta s/W .
$$
For $k=2$, $2s\le 2m_2<W$ and $R\le1$ give a contradiction.
For $k=3$, failure implies $3W+\Delta\le 3d_i+\Delta<T$ since
$w_i+j-i\le T$. But $R\le a/W+2b/T\le1-3e/W$.
Using $z<s$ and $\Delta<e$ gives a contradiction again.

### Filling the calendar

Put $v_i=\min(d_i,\lceil T/k\rceil)$ within each group. Use
$$
 x_0=\begin{cases}
 W-m_3 & k=3,\\
 \lfloor F/2\rfloor+1-m_2 & k=2,
 \end{cases}
 \qquad x_i=\max(x_{i-1}+1,w_i-(k-1)v_i).
$$
Give these labels first visits $x_i$ and for $G_3$ second visits
$x_i+v_i$. Inequality (5) still holds replacing $(k-1)d_i$
by $(k-1)v_i$, since if capped the right side is at least $T$.
It gives $x_j\le d_j$ by the recurrence. The term from $x_0$
also fits by $d_j\ge W$ or $2d_j>F$, respectively. The gap to
the first match is at most $v_i$.

These earlier visits are strictly increasing in each list. They
are disjoint and through $F$ by the following bounds.

* The $G_3$ firsts lie in $(W-m_3,W+e]$. For the upper bound
  use $w_i+j-i\le T$ and $v_i\ge W$. Their seconds lie in
  $(2W-m_3,2W+2e]$.
* The $G_2$ firsts exceed $F/2-m_2>W+e$ and are at most
  $T/2+m_2\le2W-m_3$. Indeed $w_i-v_i\le T/2$, and
  $m_2+m_3\le L\le(W-e)/2$.

Release all marks through $F$. Give the still unplaced pairs
two consecutive dates each at the start, using at most $2b$ days.
For the $a-m_3-g$ remaining triples use the **last** intact columns
through $W-L$. More explicitly put $h=p-2m_2\ge6e$.
In $(h,W-L]$ only the $G_2$ firsts can block columns. Indeed
the $G_3$ firsts and seconds avoid the first $W-L$ positions of
their respective rows and any overflow into the next row is in
columns through $2e$. Hence there are at least
$$
                 W-L-h-m_2=a-m_3-g
$$
available columns by (4). All columns in $(2W/3,W-L]$ are used
for triples, since $h+m_2\le p<2W/3$ and every $G_2$ first
is by $T/2+m_2\le5W/3$.

Give the remaining $c-e$ singles the remaining dates in order.
All these dates are at most $8W/3$ by the last observation.
At least
$$
 (2W+h)-(2a+2b-m_2)=3p-2b-m_2>24e
$$
are by $2W+h$, since no triple has a third visit by then and
each $G_2$ label has its second visit beyond $F$. Thus every
remaining single with $C_i\le8W/3$ gets a date by $2W+h$.
Its date is at most $2a+2b-m_2+i$, which is at most $C_i$
by (1) and $i\le3p-2b$, $p\ge12e$, $b<2e$. This verifies all
the released marks and closes the construction.

## Checks

Run from the repository root.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_mixed_tail.py --width 75 --trials 30000 --stride 20
~~~

The calendar auditor checks all waits and the entire set of days.
The first loop uses the smallest deadlines in (1) for every feasible
choice of counts in the few-singles branch with $W\le75$ and $a\ge1$.
It checks 44,426 calendars using the shifted endpoint and 18,721
using evenly spaced dates, without a density filter. It also checks
12,883 cases of (2) using $0<p<W$, $e\le3p/5$, $3\le b<3e$,
$r=\lfloor b/3\rfloor$, $a>h$, $2(W+h)\le T-2$, and the smallest
qualifying deadlines. Two
targeted mixed profiles exercise a triple with both returns matched
and a cut with $L>W/16$. Two further examples replay every omitted
visit, one in each construction.

The seeded loop yields 19,550 density-eligible mixed profiles in
30,000 trials, including 15,644 using the variable cut. The loop
tries full restoration at every twentieth eligible index starting
at zero if $W\le125$, checking the actual retained counts first.
It restores 42 such profiles. Tests with prescribed mixed counts
do not require those counts to arise as the last violating rank.
These are finite checks only.
