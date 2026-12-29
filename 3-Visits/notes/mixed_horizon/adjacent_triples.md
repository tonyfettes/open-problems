# Two adjacent triple deadlines and a band of pairs

[Three visits](../../README.md) · [Splitting off pairs](splitting_pairs.md) · [Moving pair dates](moving_pair_slots.md) · [Constructor and checks](../../scripts/mixed_horizon/check_adjacent_triples.py)

**Theorem (analytic).** At density at most one, take the
[mixed horizon](second_visit_exchange.md) $T$ and let $W$ be
the minimum deadline. Three visits are possible if

* the retained triples have deadlines in $\{W,W+1\}$,
* every retained pair has deadline at most $2W$, and
* there are no retained singles.

Tasks retaining nothing may have arbitrary deadlines. In particular
$W$ can be arbitrary, both triple classes can be large, and there
is no bound on the number of pair classes. The proof below only uses
the density of the retained labels. The [late pair extension](late_pairs.md) removes the bound on
the pair deadlines, using finite certificates for small widths.

The [one-deadline theorem](splitting_pairs.md) solves a single triple
class even with arbitrary pairs and singles. Its fixed grid can
fail when applied to two adjacent triple deadlines. For example,
give $(W,W+1)$ their exact rate $\lambda=1/W+1/(W+1)$ on days
$\lceil j/\lambda\rceil$. For odd $W\ge3$ the first three dates are
$(W+1)/2,W+1,3(W+1)/2$. The first two must be the two first visits
in order. The next date misses the short return by one. This only
rules out the specified grid. A [four-class family](moving_pair_slots.md)
within the theorem also obstructs one extra opening on a different
grid.

## 1. Counts and costs

By the [mixed horizon theorem](mixed_horizon.md) assume $T=3W+e$
with $e>0$. By the one-deadline result assume that both triple classes
occur. Write $W-r$ for the number of triples, of which $h$ have
deadline $W+1$. In increasing order of the pair deadlines $B_j$, put
$$
 b=\#\text{pairs},\quad v=2r-b,\quad
 e=2b-3r=r-2v,\quad u_j=2W-B_j,\quad f(x)=x/(2-x).
$$
The third visits omitted from the pairs have bounds $2B_j+1\ge T+j$.
Consequently
$$
 0\le 2u_j\le W-e-j+1,\qquad W\ge e+b-1=3r-3v-1 .                \tag{1}
$$
In units of $2W/d$, the density inequality reads
$$
     \sum_{j=1}^b f(u_j/W)\le v+\frac{2h}{W+1}.                    \tag{2}
$$
Indeed the triples cost $2(W-r)-2h/(W+1)$ and each pair costs
$1+f(u_j/W)$. Each triple costs at least $2W/(W+1)$, so $r\ge0$ since a
deadline $W$ occurs. By $h\le W-r-1$ we have $v\ge-1$.
When $r=0$ this gives $b=1$, so there are only $W+1$ active
tasks. Use the [minimum at least one below the count](../fixed_count/fixed_count_threshold.md)
on these tasks and delete the extra visit. Henceforth $r\ge1$.

For $r\le5v$ we have $b\ge3e$. Use the few-singles case of the
[variable cut](mixed_tail.md). If $v\ge0$ and $5v<r\le5v+3$,
then $b\ge3(e-1)$. At $e=1$ use the
[one-extra-day result](extra_horizon.md). Otherwise $W\ge6v+5$
by (1), using $r\ge2$ for $v=0$. Thus
$2(b-2(e-1))=6v+4\le W-1$, and one qualifying triple suffices
in the [shifted endpoint](mixed_tail.md#shifting-the-endpoint)
with $h=1$ in that result's notation.

## 2. Two ways of releasing dates

There remain $v=-1$ and $v\ge0$ with $r\ge5v+4$. In the latter
case
$$
 W\ge12v+11,\qquad e\ge3v+4 .
$$
Let $d=1$ if $3h\le W+1$ and $d=2$ otherwise. At $v=-1$ we
necessarily have $d=2$ by (2). Define
$$
 t=v+d,\quad s=3t,\quad G=s-d=3v+2d,\quad m=e-2d+1 .
$$
Then $t,G>0$, $m\ge0$, $e=m+2d-1$ and $b=G+2m+2d-2$.
Use three rows of width $W$ plus the $e$ tail dates $3W+j$.

Finish $t$ triples in the first $s$ dates by giving each three
consecutive dates. We will specify $m$ step columns $p>s$ below.
A column has the same offset in each of the three rows unless
we explicitly move it.

* For $d=1$ give a long triple the dates $(W+1,2W+1,3W+1)$.
  Use every column in $(s,W]$ outside the steps for a triple in
  all three rows. Put $y=W+1$.
* For $d=2$ give two long triples the dates
  $$
           (W,2W+1,3W+1),\qquad (W+1,2W+2,3W+2).
  $$
  Set $j=1$ for $v=-1$ and $j=b-1$ otherwise. Use
  $y=W-u_j$ and give pairs $j,j+1$ respectively
  $$
                 (W+y,3W+e),\qquad (W+s,2W+y).
  $$
  Use columns in $(s,W)$ outside the steps for triples. For
  every column $p\ge y$ increase its offsets in **both** later
  rows by one, using a long triple there. Apply this change also
  to step columns. The free offset in each later row is exactly
  $y$. In row two it serves the first of the two displayed
  pairs, in row three the second.

Here and below a long triple is a task of deadline $W+1$. In
the second case $s<y$ and $y\ge e+u_j$ by (1) and the size
bounds. These prove both first waits and the gaps of the two
displayed pairs. In particular, for $v=-1$ we have $s=3$,
$W\ge3r+2$, $e=r+2$ and $y\ge(W+e)/2\ge4$. For $v\ge0$,
$s\le(W+1)/2$ and $y\ge(W+e)/2$.

There are enough long triples. At $v=-1$, (2) gives
$h\ge(W+1)/2$ and (1) gives $u_1+2\le(W+1)/2$. For $d=2$
and $v\ge0$ put $H=2h/(W+1)>2/3$. By (2) and
$b-1\ge9v+7$,
$$
 \frac{u_{b-1}}h
 \le\frac{2W(v+H)}{h(b-1+v+H)}
 \le\frac{6v+4}{10v+7}\le\frac35 .
$$
Since $h\ge5$, $u_{b-1}+2\le h$. The number of triples used
in all cases is $t+d+W-(d-1)-s-m=W-r$. Assign the required
long labels first and then use the other labels arbitrarily.

## 3. The paths

After setting aside the two pairs when $d=2$, renumber the
remaining losses as $l_1\ge\cdots\ge l_{G+2m}$. The first $G$
labels are guards. Step $i$ uses the two labels with losses
$A_i=l_{G+2i-1}$ and $B'_i=l_{G+2i}$.

Guard $j$ starts at offset $1+j$ in row two with initial key
$d+j$ in row three. Assign steps to paths starting at these
keys. On a path with current key $k$, give a step with column
$p$ the dates
$$
                  (p,2W+k),\qquad (W+z,\text{tail}),
              \qquad z=p+{\bf1}_{p\ge y}.
$$
Pass the key $k$ to the second member for its tail date and
replace the path's key by $z$. At the end give each guard its
final key in row three. A step with $A_i=0$ can also stand
alone, using $k=z=p<y$ on just that step.

Put the $m$ tail appointments in increasing order of the passed
keys, at positions $d+1,\ldots,d+m$. All keys are distinct when
passed since the step offsets and initial keys are distinct.
Every passed key $k$ is at least $d$ plus its rank. Thus the
following tests suffice on a path of guard $j$.
$$
 \begin{gathered}
  p\ge k+A_i,\qquad z\le W-B'_i,\\
  \text{final key}\le W-l_j+1+j.                                \tag{3}
 \end{gathered}
$$
Indeed the tail position is at most $k\le z-B'_i$, so the last
gap of the second member fits. The first member's gap is at most
$2W-A_i$. The guard firsts fit by (1), and the last test gives
their second visits. Empty paths satisfy it too. These placements
use all the remaining slots of the three rows and the tail, since
the final and passed keys together are precisely the initial keys
and step offsets in row three. It remains to give the columns.

## 4. The extra pair at $v=-1$

There is one guard, with loss $u_3$, and $m=r-1$. Use all steps
on its path in order. From key $k$, starting at 3, take
$p=k+\max(1,A_i)$ and update the key as above. Even allowing
unbounded positions provisionally, the final key is at most
$$
                  3+2m+\sum A_i\le W-u_3 .
$$
To see this, $\sum u_j\ge u_1+u_2+2\sum A_i$ by pairing
each $A_i$ with its predecessor. With $f(x)\ge x/2$, (2) gives
$$
             u_3+\sum A_i\le W-2W(r+2)/(W+1)\le W-2r-2 .
$$
Thus every step fits through $W-1$ in row one, also when a
later-row offset is shifted across $y$. The keys increase and
(3) holds. This case allows more pair first visits than would
fit by day $2W$ if all triples had deadline $W$.

## 5. Ordinary counts $v\ge0$

Steps will use distinct columns $s<p<y$, so $z=p$. Write
$$
 K=(W-e-G)/2,\qquad X=\max(s,\lfloor K\rfloor+d).
$$
By (1),
$$
 A_i\le K+1-i,\qquad B'_i\le K+1/2-i,\qquad
 l_j\le K+G/2,\qquad W\ge3m+G+4d-4 .                           \tag{4}
$$
In the case $d=2$, $u_{b-1}\le K-m$. Also
$$
                  X\le W-K-1,\qquad X\le W-K-G/2+2.             \tag{5}
$$
For the term $s=G+d$ use $W\ge12v+11$ and $e\ge3v+4$.
For $K+d$ use $W=2K+e+G$.

Consequently a single step $i\ge j$ on guard $j$ can use
$p=X+j$. It satisfies (3) by (4) and (5) and is strictly below
$y$ (for $d=2$ use $j\le m$). This covers $m\le G$. Assume
$m>G$ henceforth.

### 5.1. Charging closed paths

Set
$$
 R=s+m-{\bf1}_{d=1},\qquad c=1-R/W,\qquad
 \mu=3f(c/3)=3(W-R)/(5W+R).
$$
Here $0<c<1$ by (4). We first handle
$$
                         \sum_i f(l_i/W)\le G\mu .                \tag{6}
$$
Take the positive steps ($A_i>0$) in order. On guard $j$ use
the longest remaining prefix with
$$
                          \sum A_i\le W-R-l_j .
$$
If no positive step fits and any remain, take just the next one
as a special step with column $X+j$. Its index is at least $j$.

Suppose a positive step remains after the last guard. Normalize
the loss of any guard and the two losses on each of its steps
by $W$, writing them as $l$ and $a_i,b_i'$ locally. Write $a_*$
for the first loss of the next waiting step, also normalized.
By maximality, even on special paths,
$$
                       l+\sum a_i+a_*>c.
$$
The cost of this guard and its assigned labels is strictly
greater than $\mu$. For one step use $b'_1\ge a_*$ and convexity.
For at least two put $Z=\sum_{i\ge2}a_i+a_*$. The losses
besides $l,a_1$ sum to at least $2Z-a_*\ge3Z/2$, since the
second losses cover $Z$. Their cost is at least $3Z/4$.

* For $Z\le2/3$, this covers $f(Z)$. Apply convexity to $l,a_1,Z$.
* Otherwise the full cost exceeds $c/2+Z/4>2c/3\ge\mu$.

Summing contradicts (6). Thus there are enough guards.

Mark the special columns first. For each ordinary path start a
virtual predecessor at $s$, no earlier than its actual key.
Take the least unused column at least the predecessor plus $A_i$
and replace the predecessor by this column. Along this increasing
path at most $m-1$ other columns can obstruct a search. The
endpoint is at most
$$
 s+m-1+\sum A_i\le W-l_j-{\bf1}_{d=2}.
$$
This ensures (3) by the loss order and puts every step below $y$.
Give the zero steps any remaining columns in $(s,y)$. There
are enough since $y>s+m$ by (4) and (5) for $d=2$ and (4) for
$d=1$.

### 5.2. When charging does not suffice

If (6) fails, we claim
$$
 \begin{split}
 G<m\le3G,\qquad K&\le3(m+G)/4+5/2,\\
 K&\le3(m+G)/4+1\quad\text{if }m>2G.                           \tag{7}
 \end{split}
$$
Write $J=2W-5R$. For $d=1$, (2) gives at most $v+2/3=G/3$.
Thus $\mu<1/3$, so $J<0$. Since $R=m+G$, (4) gives
$J\ge m-3G$, proving (7).

For $d=2$, $G\ge4$, $R=m+G+2$ and $J\ge m-3G-2$ by (4).
Using $h\le W-r-1$ in (2), failure of (6) implies
$$
                \left(\frac{2G(W+1)}{5W+R}-1\right)J<G+4-m .   \tag{8}
$$
Indeed $G(\mu-1/3)=2GJ/[3(5W+R)]$ and the budget in (2)
exceeds $G/3$ by at most $2(W-3r-2)/[3(W+1)]$, with
$2(W-3r-2)=J+G+4-m$.

The coefficient of $J$ in (8) is positive since $R<W$,
and is less than $G$. If $m>3G$, then $J\ge-1$ and the right
side is at most $3-2G\le-G$, a contradiction. If $m>2G$,
(8) gives $J<0$. In every case $J<7$, since for $J\ge0$
we have $R\le2W/5$, the coefficient is at least $13/27$
and the right side is at most 3. Now
$K=3(m+G)/4+1+J/4$ and $J$ is integral, proving (7).

### 5.3. At most three batches

Use guard $l$ for every step $i=jG+l$ with $1\le l\le G$,
in increasing order of $j=0,1,2$. Use columns
$$
 p_i=i+z_j,\qquad z_0=X,\qquad
 z_j=z_{j-1}+(A_{jG+1}-G)_+ ,
$$
where only nonempty batches are considered. The step columns
increase strictly. Their first displacement from the initial
key is at least $A_i$, and each later one is at least
$A_{jG+1}\ge A_i$. It suffices to show
$$
             z_j+jG\le W-K-G/2+2,\qquad z_j\le W-K-1 .          \tag{9}
$$
Indeed the first bound handles the final key of guard $l$, and
the second gives $p_i\le W-B'_i$ and $p_i<y$ by (4).

For $j=0$ use (5). When $j\ge1$ the first bound implies the
second since $G\ge2$. Also $K\ge m+d-3/2$ by (4), so
$X\le K+d$ as $m>G$. For $j=1$,
$$
 z_1+G\le K+d+\max(G,K-G)\le K+e+G/2+2=W-K-G/2+2 .
$$
This follows from $K\le3(m+G)/4+5/2$ and $e=m+2d-1$.
For $j=2$, $m>2G$ so $K\le3(m+G)/4+1\le3G+1$. Hence
$$
 z_2+2G\le K+d+\max(2G,K)+(K-3G)_+
          \le K+e+G/2+2 .
$$
For the last comparison, $2G<m$ and
$3(m+G)/4+2\le m+G/2+d+1$. This proves (9), completing
the construction. Restoring the omitted visits gives the
theorem. $\square$

## 6. Checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_adjacent_triples.py --limit 11 --trials 12000 --stride 100
~~~

The [checker](../../scripts/mixed_horizon/check_adjacent_triples.py) covers
the mixed constructions with $r\ge1$, $1\le h<W-r$ and $e>0$.
The grid uses all $2\le W\le11$ and all sorted pair lists meeting
(1) and (2) in that range. All 16,401 calendars passed the day,
wait and gap checks, including restoration. The seeded sample
uses $v=-1$ or $0\le v\le23$ with $r\ge5v+4$ for nonnegative
$v$. It biases the losses towards (2), filtering proposals by
exact arithmetic. All 12,000 calendars passed, including 1,715
with $v=-1$ and 693 using the batch construction. Every hundredth
sample also underwent restoration.

A separate regression has $W=330,r=14,h=315$ and pair deadlines
$528$ and 28 copies of $645$. Here $y=198$. At the final step
the first-row column is 198 itself, so the later rows must use
199 to leave 198 free in the displayed construction. The regression
checks the shift and restores all visits. These are finite tests.
