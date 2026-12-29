# Allowing deadlines up to 1.51 times the task count

[Fixed task counts](README.md) · [Cumulative capacities](cumulative_rows.md) · [Mixed tail](../mixed_horizon/mixed_tail.md) · [Constructor](../../scripts/fixed_count/check_near_minimum.py)

**Theorem (analytic).** For $n$ tasks of density at most one,
three visits are possible if
$$
          \frac{499}{500}n\le d_i\le\frac{151}{100}n .
$$
This includes the whole interval out to $3n/2$ when the minimum
is sufficiently close to $n$. The deadlines in the interval can
vary independently. This trades a narrower range below $n$ for
more room above $n$ than in [the earlier row theorem](extra_opening.md).
There is no asymptotic or computational qualification.

One can use this on just the nonempty tasks at the
[mixed horizon](../mixed_horizon/second_visit_exchange.md). A full schedule
on those tasks gives the mixed one by deletion and compaction. For
example, write $W$ for the minimum, $T=3W+e$ and $N$ for the
number of tasks retaining at least one visit. If $0<e\le W/12475$,
a density-one counterexample must retain a deadline above $1.51N$.
Indeed [the variable cut](../mixed_horizon/mixed_tail.md) gives
$N<W+25e\le500W/499$. Every triple has $2d\le T-2\le3N-2$,
so the obstruction must include a pair or a single. This implication
does not bound $e$ in general.

## 1. Choosing the scale

Let $u=n-\min_i d_i$. Use three identical rounds if $u\le0$,
so assume $n\ge500u$ and $u\ge1$. Call the $q$ deadlines at
least $n+3u$ long and the others ordinary. If $q\ge3u$, retire
$u$ tasks in consecutive triples at the start, avoiding $3u$
chosen long labels. Then use three identical rows of width
$n-u$ ending with the chosen labels. The others start by $n-u$,
and even the last start is by $n+2u$. If $q=0$ apply
[the ratio $6/5$ theorem](extra_opening.md).

Write
$$
       1\le q=3t+r<3u,\qquad 0\le r\le2,\qquad h=n-t .
$$
Thus $h\ge499u$. For ordinary labels put $x=d-h$ and for long
labels put $y=d-3h/2$. We have
$$
 -u\le x\le4u,\qquad y\le h/70 .
$$
Long labels are allowed to have very negative $y$. Their lower
bound $n+3u$ is enough for many of the placements. The tangent
bounds for reciprocals at $h$ and $3h/2$ give
$$
                \sum x+\tfrac49\sum y\ge -rh/3 .              \tag{1}
$$
In fact the density at the two centers is
$(n-q+2q/3)/h=1-r/(3h)$.

Take the largest $0\le k\le u-t$ satisfying at least one of

* at least $3k$ ordinary labels have $x\ge2k$,
* at least $9k$ long labels have $y\ge2k$.

Suppose $k<u-t$. With $\hat x=\min(x,2k+1)$ we have
$$
                \sum\hat x\ge-rh/3-9(k+1)h/100 .              \tag{2}
$$
Indeed clipping loses at most $12(k+1)u$ by maximality, and
$\sum y_+\le(k+1)(2q+9h/70)$. The sum of these two costs, the
second weighted by $4/9$, is below $9(k+1)h/100$. Here
$y_+=\max(0,y)$.

## 2. Filling intervals of columns

We use this consequence of the
[insertion lemma](cumulative_rows.md#1-placing-moving-tasks).
If integer allowed increases of rank in a list lie in $[-U,P]$
with $U,P\ge1$, a total of at least $2UP$ suffices for three
permutations meeting those increases on both steps. Indeed if
there is any negative entry and the largest demand is $Q\le U$,
there are at least $2Q$ positive capacities. Take all available
columns as the limit in the insertion lemma. Its initial offset
$A(2Q-1)-Q+1$ is at most $2UP$.
If all entries are nonnegative, simply keep the list stationary.

For two intervals of prescribed sizes we may split any list of
such bounds proportionally, with error at most $U+P$ in each
sum. Order by the bound and take positions $i$ where
$\lfloor iL/M\rfloor$ increases for a first interval of length
$L$ from a list of length $M$. The count error in every prefix
is less than one, so summation by parts gives the claim.

## 3. A positive value of k

Put $z=3k-r>0$. We use one of the following two arrangements.
The second adapts the
[terminal columns for three-halves deadlines](../sparse_bands/sparse_slow_pair.md#endpoint-with-a-source).
Take $j=0$ in the first arrangement and $j=z$ in the second.

Retire $t-j+k$ ordinary tasks in consecutive triples at the start,
avoiding any reserved ordinary labels. Then use three rows of
width $h-k$, followed by a tail of $3j$ days. Each row ends
with the same list of $q-3j$ long labels. The preceding active
part of each row ends on days
$$
             h+2k-r,\quad 2h+k-r,\quad 3h-r .
$$
These identities follow by adding the retirement prefix, the row
widths and subtracting $q-3j$. Every long label in the ending
lists starts by $n+2t+2k\le n+2u$ and has gaps $h-k$.

**Ordinary source.** When the first condition on $k$ holds, use
$z$ of those ordinary labels as the last $z$ active columns,
unchanged in each row. Their first visits are by $h+2k-r$
and return gaps are $h-k$. More generally it suffices to have
$z$ ordinary labels with deadlines at least
$$
                           h-k+i,\qquad 1\le i\le z            \tag{3}
$$
in order. The other ordinary labels fill the earlier active
columns.

**Long source.** When the second condition holds, reserve
$3z\le9k$ of those long labels, so $t\ge z$ and the retirement
count is nonnegative. Fix $z$ columns near the middle of the
active part and the last $z$ active columns. For index
$1\le i\le z$ their actual first-row dates are
$$
              l_1=\lfloor h/2\rfloor+i,\qquad v_1=h-k+i .
$$
Add $h-k$ per row to get $l_2,v_2,l_3,v_3$. Give three selected
long labels the visits
$$
                 (l_1,v_2),\qquad(v_1,l_3),\qquad(l_2,v_3)
$$
and one tail day each. These columns are available since the
retirement prefix is at most $3u$, $z\le3u$ and $h\ge499u$.
The first waits and gaps between the displayed dates are at most
$3h/2+2k$, including $l_2\le3h/2-k+z$. The earliest second
date is at least $2h-2k+1$, so the gap to the tail is at most
$h+3t+2k\le n+2u$. The other active columns are ordinary.

**Ordinary permutations.** In both arrangements, apart from
the reserved columns, all first dates are by $h-k$. If
$k=u-t$ use identical orders, since $h-k=n-u$. Otherwise
use the allowances $\hat x+k$ on the ordinary columns.
Their initial total over all ordinary labels is at least
$$
            k(n-q)-rh/3-9(k+1)h/100 .
$$
Every allowance is between $-u$ and $4k$. Reserve $u$ ordinary
labels of nonnegative allowance in fixed positions immediately
before the last $z$ active columns. Such labels exist even after
the retirements and endpoint choices, since removing any
$t+k+z+u\le5u$ labels still leaves total above $kh/10$.
For the latter bound use $n-q\ge h-3u$, $h\ge499u$,
$r\le2$ and $k\ge1$. These fixed labels start by $h-k$,
and all other ordinary first dates are by $h-k-u$.

The free ordinary positions form one interval, or two intervals
separated by the $l$ columns. In the latter case each has length
at least $2h/5$ by the displayed positions and the prefix bound.
Split proportionally as in Section 2 if necessary. Each interval
has total allowance at least $kh/25-(u+4k)>8uk$.
Use Section 2 with $U=u,P=4k$. Within an interval, each actual
gap is $h-k$ plus the rank increase. This proves the result
when $k>0$.

## 4. No source at scale one

Suppose $k=0$, so $\hat x=\min(x,1)$. We may still use the
ordinary-source arrangement of Section 3 with $k$ set to one if
(3) holds for $z=3-r$. Its argument only needs (3) and the
clipped lower bound, and (2) at zero is stronger than the bound
used there. In particular this covers $r=2$, since there are
at least $h/10$ ordinary labels with $x\ge0$. To check that count,
if $B$ ordinary labels are nonnegative, then
$\sum\hat x\le 2B-(n-q)$ by integrality. Apply (2) at zero.
For $r=1$ we can therefore assume that all ordinary deadlines
are at most $h$.

### One residual long label

Let $r=1$ and choose the largest long deadline $h+v$ for $X$.
Write $L$ for the total ordinary deficit $\sum(h-d)$.
Measuring density at scale $h$ gives
$$
 L\le \frac{hv}{h+v}
           + h\sum_{\text{other long}}(2/3-h/d)
 \le \frac{hv}{h+v}+\frac49\sum_{\text{other long}} y_+ .    \tag{4}
$$
Here the factor $h$ on the sum in the middle term converts
the reciprocal slack at scale $h$ to days.
We claim $3t+1+L\le v$. For $t=0$ use the strict inequality
$hv/(h+v)<v$ and integrality. If $t\ge1$, then $v\ge h/4$.
Otherwise the ordinary and long contributions to $h\rho$ would
exceed $h-2t-1+4(3t+1)/5>h$. When $v\le h/2$ the last sum in
(4) vanishes and $v^2/(h+v)\ge h/20>3t$. For $v>h/2$ the
last term in (4) is less than $9h/100$ by the bound after
(2), and $v^2/(h+v)>h/6$. This proves the claim.

Retire $t$ ordinary labels. Use three rows of width $h$ ending
with the same $3t$ other long labels. In the first $h-3t$ columns
use the [single-long chain](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline)
for the remaining ordinary labels and $X$. Explicitly, if the
positive remaining deficits are $b_1\ge\cdots\ge b_s$ of labels
$A_1,\ldots,A_s$, take columns $1,1+b_1,\ldots,1+\sum b_i$,
using the partial sums. Their orders are
$$
 (A_1,A_1,A_2,\ldots,A_s),\quad(A_1,A_2,\ldots,A_s,X),\quad
 (A_2,\ldots,A_s,X,X).
$$
Short first dates are by $3t+1+L\le v<n-u$, and the successive
cross-row gaps save at least the required deficit. The first date
of $X$ is by $h+3t+1+L\le h+v$. Its remaining gaps are at most
$h$. All other columns are stationary. When $s=0$ take stationary
columns for everyone after retirement.

### Three long labels with staggered visits

Now $r=0$, $q=3t\ge3$. Retire $t$ ordinary labels and reserve
$u$ ordinary labels with nonnegative $x$ at the end of the
ordinary list in all three rows. Each list has length $h-3t$.
All ordinary first dates are by $h$, and apart from the fixed
suffix they are by $h-u$.

If $\sum\hat x\ge h/50$, put the $q$ long labels at the end of
each row. The remaining ordinary allowances have sum at least
$h/50-2u>2u$, so Section 2 with $P=1$ suffices. Otherwise
at least three long deadlines are at least $4h/3$. Indeed, if
fewer, at least one $y\le-h/6$ and at most two are positive.
Then (1) and the loss at most $8u$ in clipping give
$$
        \sum\hat x\ge \tfrac49(h/6-2h/70)-8u>h/50 .
$$

Put $q-3$ long labels after each ordinary list. The three chosen
labels use the last three days for their third visits. Give them
first visits inside list two and second visits inside list three,
in order after the following counts of ordinary positions,
respectively:
$$
  l=(0,\lfloor h/5\rfloor,\lfloor h/4\rfloor),\qquad
  v=(\lfloor3h/10\rfloor,\lfloor9h/20\rfloor,\lfloor h/2\rfloor).
$$
The ordinary lists, including insertions, end at $h,2h,3h$.
Long label $i$ starts at $h+q-3+l_i+i$ and next appears
at $2h+q-3+v_i+i$. The first wait and both gaps are below
$4h/3$. The other long labels start by $h+q$ and have gaps $h$.

For ordinary rank $j$ let $P(j),Q(j)$ count the entries of
$l,v$ respectively strictly less than $j$. If a label has ranks
$i,j,k'$ in the lists, its gaps are
$$
 h-3+j-i+P(j),\qquad h+k'-j+Q(k')-P(j).
$$
If $k'-j\le1$, then $Q(k')\le P(j)$ by the cut separation.
Thus the usual rank allowance $\hat x$ suffices. In the first
$L_0=\lfloor h/5\rfloor$ positions both base gaps are at most
$h-1$ because $P=1,Q=0$. For labels staying there allow
$\hat x+1$ instead, with the gap formula valid also for an
increase of two.

It remains to split the free ordinary labels between this prefix
and the rest. The combined net including the bonus is at least
$L_0-9h/100-2u>h/10$ by (2). Start the prefix with the smallest
$L_0$ values of $\hat x$. If its net is already at least $4u$,
all other labels have nonnegative $\hat x$, since at least one
prefix value is nonnegative. Otherwise swap toward the largest
$L_0$ values until first reaching $4u$. This is possible by
averaging, since even before adding the bonus the free labels
have average greater than $-1/5$. A swap changes the sum by at
most $u+1$, so the complement still has net above $2u$.
Apply Section 2 to the two parts with $P=2$ and $P=1$,
respectively. This completes the proof.

## Finite checks

Run from the repository root.

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_near_minimum.py --trials 50000
~~~

Thirteen examples include the single-long chain after a nonempty
retirement prefix, both sources, and the staggered case requiring
swaps. Of 50,000 seeded profiles with $1\le u\le12$ and
$500u\le n\le500u+40$, 24,853 passed the exact density test.
The day-by-day verifier accepted the examples and all those profiles.
The construction and the verifier are separate. Sampling is not
used to justify the inequalities.
