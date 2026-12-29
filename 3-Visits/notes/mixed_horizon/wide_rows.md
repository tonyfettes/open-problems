# Wider rows and the eleven largest pair deadlines

[Four extra days](four_extra_days.md) · [Linear mixed horizon](narrow_horizon.md) · [Calendar checks](../../scripts/mixed_horizon/check_wide_rows.py)

Sort the restoration bounds $d_i,\lceil 3d_i/2\rceil,2d_i+1$ and let
$T$ be the last rank with a strictly smaller bound, zero if absent.
Write $W=\min_i d_i$ and $e=T-3W$. Keep the visits with bounds below
$T$. Let $a,b,c$ be the counts of triples, pairs and singles, with
sorted deadlines $D_i,B_i,C_i$ in the three groups.

**Theorem (analytic).** Suppose the input has density at most one,
$e\ge5$, and
$$
 p=W-a,\qquad F=e+\max(p,0),\qquad
 2b+c\ge5,\qquad W\ge512F ,
$$
with
$$
 R=\sum_{i=\max(1,b-10)}^b \left(\frac23-\frac W{B_i}\right)_+
 \le\frac14.                                                    \tag{1}
$$
Then there is a full three-visit schedule. For $a=W$ the width
hypothesis is simply $W\ge512e$ and $2b+c=e$ is automatic. There is no restriction
on the triple slacks $D_i-W$ or on the spacing of the single deadlines.
In particular (1) is automatic in either of these cases.

* There is at most one pair. Indeed $B_i\le 2W+2e/3$ gives each
  term at most $1/6+e/(6W)<0.168$.
* All pair deadlines are at most $31W/20$. Each term is at most
  $2/93$ and $22/93<1/4$, regardless of the count.

Together with the [four-day theorem](four_extra_days.md) this gives
$T\le3W+\max(4,\lfloor W/512\rfloor)$ under $a=W$ and (1), with
finite dependencies for small $e$. For $e\ge5$ and $a\le W$
it suffices that $W\ge6656e$ and (1) holds. Indeed
$2b+c=3p+e\ge5$, and by the
[variable cut](mixed_tail.md) one may take $p<12e$. The unrestricted
[linear extension](narrow_horizon.md) uses $10^{-22}$ in place
of $1/512$ and has no count or pair condition.

[Section 6](#6-many-pairs-near-twice-the-minimum) gives a separate
theorem for an even number of pairs close to twice the minimum
and no singles. A virtual column lets two pairs share the three
rows and one tail date.

The rows of width $W+1$ in the [four-day construction](four_extra_days.md#insertion-in-three-rows)
move minimum tasks left one place per step. Here the distance can
grow with $e$. We adapt the scale choice, boundary moves and chain
from Sections 4–8 of the linear extension. The new point is to count
only the largest pair terms left by a failed endpoint test. This
allows a direct use of cumulative insertion with explicit margins
and no paths of pair exchanges.

## 1. Choose the width

By the [mixed ranks](slack_chains.md#1-mixed-counts-and-slack),
$$
 2b+c=3p+e,\quad 2D_i\le T-2,\quad T+i-1\le2B_i,\quad
 3B_i\le2T-2,\quad 2(T+i)-1\le3C_i,\quad C_i<T .
$$
Keep the last visit of each of the $d$ triples with
$D_i\ge W+2F$ for a tail of length $d$. If $d\ge e$, instead
apply [long triples](extra_horizon.md#1-using-long-triples)
directly, since $b+e\le W$. Thus $d<e$. The $m=W-p-d$ remaining
triples are ordinary. The $d$ labels with a tail visit and the
$b$ actual pairs form a list $N$ of $q=d+b$ labels needing two
dates in the main rows. Write $d_X$ for the deadline of a label.
Set
$$
 3h-r=T-d,\qquad 0\le r\le2,\qquad U=h-W .
$$
In particular $1\le U\le(e+2)/3$, $q<3F/2$, $c\le3F$,
$m=h-U-p-d>h-1.47F$ and $m\le h+F/3$. These use
$-e/3\le p$ and $b\le(e+3p)/2$.
For each $1\le k\le U$ put $z=3k-r$ and test for any of

1. $z$ ordinary labels with $d_X\ge h+2k$,
2. $3z$ members of $N$ with $d_X\ge 3h/2+2k$,
3. $3z$ singles with $d_X\ge3h$.

Take the largest passing $k$, or zero if none passes. The row
width will be $w=h-k$. A passing test fills the last $z$ columns
of three intervals ending on $w+z,2w+z,3w+z=3h-r$.
If $k=0$, Sections 4 and 5 give the extra arrangements needed.

## 2. The cost of a failed test

Suppose $0\le k<U$ and all tests fail at $k+1$. For ordinary
labels put $x_X=d_X-h$, $\hat x_X=\min(x_X,2k+1)$. Define
$$
 V=\sum_{X\in N}(h/d_X-2/3)_+ + \sum_i(h/C_i-1/3)_+.
$$
Let $E_k$ be the sum of $(2/3-h/B_i)_+$ over actual pairs meeting
the threshold of test 2 at $k+1$. We have
$$
 \sum_{\rm ordinary}\hat x_X
 \ \ge\ h(V-r/3-E_k)-11(k+1)F .                                \tag{2}
$$

Indeed $m+2q/3+c/3=h-r/3$. Compare with the density cost
$h\sum_X1/d_X\le h$, using $h/d_X\ge1-x_X/h$ on ordinary
labels. After multiplication by $h$, the following are the losses.

* By test 1, fewer than $3(k+1)$ ordinary labels are clipped,
  each losing at most $2F$.
* Below the threshold of test 2, each saving relative to $2/3$
  costs at most $8(k+1)/9$ by the tangent at $3h/2$, over
  $q<3F/2$ labels. Above it the actual pairs cost $hE_k$.
  Any other such label satisfies $d_X-3h/2\le e/2$
  and costs at most $2e/9$, over fewer than $9(k+1)$ labels.
* Fewer than $9(k+1)$ singles can save relative to $1/3$ by
  test 3. Each costs at most $e/9$ by the tangent at $3h$.

The coefficients other than $E_k$ sum to less than 11.
There are at most $9(k+1)-3r-1$ terms of $E_k$. Every block
of at most eleven costs at most $1/4$ by (1), since $h\ge W$.
Thus $E_0\le1/4$ and for $k\ge1$,
$$
                   k-r/3-E_k\ge k/12.                           \tag{3}
$$
For $k=1,r=2$ there are at most eleven terms. For $k=1,r\le1$
use two blocks. For $k\ge2$ use $k+1$ blocks.
This is the reason for the number eleven in (1).

## 3. A positive value of k

Use the chosen $k\ge1$. We also allow $k=1$ after failure at
one if $z=3-r$ ordinary deadlines dominate $w+i$ for
$1\le i\le z$. In this weaker case use (2) at zero and the same
margin $1-r/3-E_0\ge1/12$. In all cases select the largest
deadlines of the chosen type.

For test 1 take the $z$ ordinary labels in order at $w+i,2w+i,3w+i$.
For test 3 take the selected $3z$ singles on these positions.
For test 2 also use $z$ columns near the middle. For each $i$
write $l=\lfloor h/2\rfloor+i$ and $v=w+i$. Give three selected
labels the dates
$$
                   (l,w+v),\quad(v,2w+l),\quad(w+l,2w+v).
$$
The first waits and gaps fit $3h/2+2k$ by $z\le3k$ and $k\ge1$.
All second dates are at least $2w$.

### The boundaries

Let $I$ be the remaining count in $N$ and $c'$ the remaining
single count. Put
$$
 s=(I+z-c')_+/3,\qquad L=(c'-I-z)_+/3 .
$$
These are integers since $3m+2q+c=3w+z$ and the counts were
reduced by multiples of three. Retire $s$ remaining ordinary
tasks in consecutive threes. Use the first $c'-2L$ singles next.
Before each of the other two intervals put $L$ more singles,
then the same ordered list of the $I$ labels. These three opening
blocks have lengths $I+L+z,I+L,I+L$. The remaining intervals
therefore have common length $w-I-L$ and the stated endpoints.
The paired columns near the middle, if used, are inside them
since $I+L+z<3F$ and $h\ge512F$. The positions left after all
these assignments give one column per remaining ordinary label.

A member of $N$ in a boundary block starts by $w+z+I+L$.
This is at most $W+2F$ since $w+z\le W+e-d+2$ and
$$
 I+L=\max(I,(2I+c')/3)\le\max(d+b,(2d+3p+e)/3)
       \le d+(e+3p_+)/2 .
$$
Here $p_+=\max(p,0)$, so $2\le e/2$ suffices. Its gap is $w$.
Every tail visit can be assigned in any order since $T-2w\le W+e$. The $L$ last
boundary singles have dates $2w+z+i$ and ranks $c'-L+i$.
When $L>0$, $c'=I+z+3L$ gives $2c'-2L-i\ge z+1$, sufficient
by the mixed ranks. All earlier singles fit as well.

### Inserting the ordinary labels

When $k=U$, all unassigned columns start by $w=W$, so use
stationary triples. Otherwise put $Q=w-W=U-k\le e/3$. Give
each ordinary label the rank allowance $\min(d_X-w,3k+1)$
on each transition. By (2) and (3) their sum, before removing
retirements or endpoints, is at least
$$
 kh/12-11(k+1)F-k(U+p+d)>19kF .
$$
For the weaker case at one, clipping at one before adding $k$
only lowers this bound. The allowances lie in $[-Q,4k]$.

Reserve $Q$ further ordinary labels of nonnegative allowance
in the last $Q$ columns ending at day $w$ in row one, fixed
on both transitions. They exist even after removals, since
$s+z+Q\le(5/6+1+1/3)F$ and each removal costs at most $4k$.
The remaining sum exceeds $10kF$. All moving labels now start
by $W$. If the middle columns from test 2 are present, the two
remaining intervals each have length at least $0.48h$. Split
the allowances proportionally with error at most $Q+4k$ as in
[short intervals](../fixed_count/near_minimum.md#2-filling-intervals-of-columns).
Each part has sum at least $4.8kF-Q-4k>2Q(4k)$. This last
test also holds with one interval. Apply the cumulative insertion
lemma there to realize both rank changes. The actual gaps are
$w$ plus the changes, as required.

## 4. No passing test and complete rows

From now on $k=0$. By (2), $\sum\hat x_X\ge-(r/3+1/4+11/512)h$,
where $\hat x_X=\min(x_X,1)$. If $M$ ordinary labels have $x_X\ge0$
then $\sum\hat x_X\le 2M-m$, so $M>0.02h$ even at $r=2$.
Consequently the weaker case of Section 3 handles $r=2$, and
also $r=1$ if any ordinary deadline exceeds $h$.

First treat $r=0$. Use the boundaries of Section 3 with $w=h$,
$z=0$, $I=q$, $c'=c$. Reserve $U$ stationary ordinary labels of
nonnegative allowance at the end, so all other columns start by
$W$. These and the $s$ retirements remove at most $2F$ labels.
If the original sum of $\hat x_X$ is at least $h/50$, the
remaining sum exceeds $2U$. Use cumulative insertion with caps
$[-U,1]$.

For a smaller sum, (2) gives
$$
 V<1/50+E_0+11/512 .
$$
In particular $V<0.042$ when $b=0$ and $V<0.21$ when $b=1$.
Choose
$$
 J=\begin{cases}
 \lfloor0.26h\rfloor& b\le1,\\
 \lfloor0.36h\rfloor& b\ge2 .
 \end{cases}
$$
Move one visit from the second opening block and two from the
third to just after the first $J$ moving columns in their respective
rows. Leave the rest of each opening block in order and close
the spaces to the left. The first $J$ columns now have base gap
$h-1$ on both steps. The other columns still have base gap $h$.

Here are the visits to move.

* For $b\ge2$ use the two largest pairs in row three and the
  largest also in row two. They have deadlines at least $3W/2$.
* For $b\le1$ and $q>0$ use the largest member of $N$ in both
  rows. If $L>0$ take the last single for the other third-row
  visit. Otherwise take the next largest member of $N$.
  When $b=0$ every member has deadline above $1.4h$ by the
  bound on $V$. When $b=1$ the actual pair is largest. If
  $L=0$ then $q\ge c\ge3$, and the largest of at least
  two other members has deadline at least
  $h/(2/3+0.21/2)>1.29h$.
* If $q=0$, then $c$ is a multiple of three at least six.
  Use the last single in row two and the last two in row three.

Indeed a moved member of $N$ needs at most $h+q+L+J$
for either wait. Unmoved members can gain at most one in
their gap and all second dates still exceed $2h$. A moved
single in row three needs at most $2h+q+L+J$. When $b=0$,
each single exceeds $2.6h$ by the bound on $V$. For $b=1$
the largest of $c\ge3$ singles exceeds $2.47h$ by averaging.
A moved second-row single also fits. These inequalities use
$q+L<2F$.

It remains to choose the $J$ labels. After adding one to each
of their allowances, the total over both groups exceeds $0.06h$,
since it is at least $J-hE_0-13F$ and $E_0<0.168$ for
$b\le1$, $E_0\le1/4$ otherwise. The largest $J$ free allowances
would give a first group with sum above $h/50$ after the bonus.
Indeed the free list has length above $0.99h$ and its average
before the bonus exceeds $-0.29$ by (2).

Start with the smallest $J$. If their sum after the bonus is
at least $h/50$, every remaining value is nonnegative by
integrality. Otherwise exchange the smallest inside for the
largest outside until reaching $h/50$. The overshoot is at
most $U+1$, leaving more than $h/50$ in the complement.
Apply cumulative insertion separately with bounds $[-U,2]$
and $[-U,1]$, since $h/50>4U$. The extra unit for the first
group is exactly the day saved in each gap.

## 5. A row short by one day

Let $r=1$, with every ordinary deadline at most $h$. Use the
[one-label chain](narrow_horizon.md#8-one-position-left-over).
Write $H=\sum_{\rm ordinary}(h-d_X)>0$, since $W<h$.
If $q>0$ remove the largest member $Z$ of $N$ from its list,
and otherwise remove the two largest singles to play the role
of $Z$. Count $Z$ as an extra ordinary column for now. This
increases the main length by one to $3h$. Take the boundaries
of Section 3 with $w=h,z=0$ and the reduced counts. Denote
the common opening length by $P<2F$. The remaining singles
still fit since $T\ge3h-1$ and, for $L>0$, their reduced count
$c'=I+3L$ gives $2c'-2L-i\ge3$ for $1\le i\le L$.

### Room for the chain

For a real $Z$ set $A=d_Z/h>1$. The density comparison used in
(2), without clipping, gives
$$
 H/h\le 1/3+\sum_{X\in N}(2/3-h/d_X)
               +\sum_i(1/3-h/C_i)\le 1/3+1/4+11/512<0.61.
$$
For $A\ge1.5$ the five largest terms matter, because the test
for six members at $3h/2+2$ failed. More precisely,
$$
 H/h\le 1/3+\min(1/4,5(2/3-1/A))+11/512 .
$$
This follows by bounding $E_0$ both ways in (2). It implies
$P+1+H\le d_Z-h$. Indeed
$A-1-1/3-\min(1/4,5(2/3-1/A))$ has minimum
$60/37-19/12>0.038$ at $A=60/37$,
whereas $(11F+P+1)/h<0.026$.

If $1.15\le A<1.5$, all other $N$ terms are nonpositive and
at most five singles have deadline at least $3h$. Thus
$H/h\le1-1/A+5e/(9h)$ and the same conclusion follows from
$(A-1)^2/A>0.019$.
For $A<1.15$ there can be no other member, as
$5/3-2/A+5e/(9h)<0$. Thus $b=0$, $d=1$, $T=3h$.
Now $H/h\le1-1/A<0.131$, $1+H\le d_Z-h$ by integrality,
and every single exceeds $2.15h$ since $h/C_i-1/3\le1-1/A$.
In this case move all three opening blocks of singles just
after the chain, making $P=0$ for its start. Their latest date
is at most $2h+1+H+c/3<2.15h$.

For two singles playing $Z$, put $A=C_c/h$. Here $T=3h-1$,
$2<A<3$ and $c\ge5$. The same density bound gives
$H/h\le1-2/A<1/3$. Also $A\ge2.1$, since otherwise
$c/A>(c+1)/3$, impossible even for $H=0$. Therefore
$P+1+H\le C_c-2h$ by $A-2-(1-2/A)>0.05$.

### Filling the rows

Use ordinary labels of deadline $h$ for retirements, available
since there are at most $H<0.61h$ shorter ones. List the
shorter labels $X_1,\ldots,X_l$ with deficits $f_i=h-d_{X_i}$.
On ordinary positions $1,1+f_1,\ldots,1+H$, take
$$
 (X_1,X_1,X_2,\ldots,X_l),\qquad
 (X_1,X_2,\ldots,X_l,Z),\qquad
 (X_2,\ldots,X_l,Z,*).
$$
The two $Z$ entries are a real label twice or the two singles
in deadline order. Fill all remaining positions with stationary
ordinary labels. The short labels start by $P+1+H<W$ and their
cross-row gaps equal $h-f_i$. The first $Z$ date is $h+P+1+H$,
and the second is at most $2h+P+1+H$. Both waits fit by the
bounds just proved. The asterisk is a dummy. Delete it and
compact before appending the tail. All members needing a tail
date have their second visit at or after $2h$, even after this
deletion. The tail gaps therefore fit. This completes the mixed
calendar in all cases. [Restore](second_visit_exchange.md) all
omitted visits in increasing rank order.

## 6. Many pairs near twice the minimum

The cost restriction (1) enters a real obstruction for the chosen
width. For example take $W=12288$, the following deadlines with
superscripts denoting multiplicities, and $T=3W+24$.
$$
          (W,(W+6)^{W-65},(W+7)^{64},(2W)^{12}).
$$
The retained counts are $W,12,0$. The savings on the triples
in units of $W/d$ are $6-426/(W+6)+448/(W+7)>6$, enough for
the twelve pairs. Here $R=11/6$, $h=W+8$, $r=0$ and the largest
passing test gives $k=1$ via nine pairs. In the resulting rows
of width $W+7$ every ordinary allowance is nonpositive and
many are strictly negative. Even after retiring a few labels
their sum is negative. Three permutations on the ordinary
columns are impossible since their rank changes sum to zero.
The instance itself is schedulable by the following result.

**Second theorem (analytic).** For this section assume density at
most one and
$$
 a=W,\quad b=2v,\quad c=0,\quad v\ge1,\quad e=4v,\quad W\ge128e,
 \qquad D_i\le W+2e,\quad 39W/20\le B_i\le2(W+v).
$$
Then a full schedule exists, without (1). This gives explicit
bounds for a subcase of the [sparse double-period construction](../single_band/single_sparse_double_period.md).
We only schedule the mixed counts here, and round the total
displacement of a virtual column down to two equal allowances.
This lets us use the same cumulative insertion as above.

Set $h=W+v$ afresh. Combine the $v$ largest pairs, called $X$,
with the $v$ others, called $Y$, in any bijection. Each combined
column takes $X$ in rows one and three, $Y$ in row two and a
second visit to $Y$ in a tail of $v$ days. Treat these as $v$
virtual labels alongside the $W$ ordinary triples. Give each
ordinary label offset $s_i=D_i-h$ and each virtual one offset
$t_X=\lfloor B_X/2\rfloor-h\le0$. Then
$$
                   \sum s_i+\sum t_X\ge-v/2.                   \tag{4}
$$
Indeed by the reciprocal tangents at $h,2h$,
$\sum s_i+\frac14\sum_{i=1}^{2v}(B_i-2h)\ge0$.
Taking the larger half and halving is at least as good before
rounding. Also some $s_i\ge1$, since otherwise the minimum
task makes the density strictly greater than one.

If at least $e$ triples have deadline at least $W+e$, apply
[long triples](extra_horizon.md#1-using-long-triples). Otherwise
let $j$ be the largest positive integer for which at least $3j$
ordinary offsets reach $2j$, or zero if none. Thus $j<3e/8$,
since $j\ge3e/8$ would imply both $3j\ge e$ and $h+2j\ge W+e$.
Set $k=\max(j,1)$, $w=h-k$, $g=\lceil h/16\rceil$.
Finish $k$ ordinary tasks in consecutive threes. The three
rows of width $w$ then end at $h+2k,2h+k,3h$.
Reserve $g$ stationary ordinary columns at the beginning and
a block of length $g+3k$ at the end.

* For $j>0$, take $3k$ qualifying labels at the very end.
  All other reserved positions are stationary ordinary labels
  with deadline at least $w$. These start by $w$.
* For $j=0$, choose an ordinary label $A$ with deadline at
  least $h+1$, and a virtual label. In row one put $A$ next
  to last and $X$ last. In rows two and three put $A$ last
  and the virtual label at rank $w-g$, taking $Y$ and $X$
  respectively. Fill the remaining $g+1$ positions of the
  block with the same ordered list of ordinary labels of
  deadline at least $h$. Use the same deadline floor for the
  $g$ stationary initial columns. The ordinary labels other
  than $A$ start by $h$ and move right at most one per step.
  The first date of $A$ is $h+1$ and its gaps are at most $h$.
  The two dates of $X$ have gap $2w-g$.

In both cases any $Y$ has its row-two date between
$h+2k+g+1$ and $2h+v-g$. Indeed for a middle column the
upper bound is $2h-2k-g$, while the special position at
$j=0$ gives $2h+1-g$. Both waits are at most
$2h+v-g\le39W/20$ since $v\le W/512$. All $X$ first dates
fit as well. For the middle columns, give ordinary labels
allowances $\min(s_i,2j+1)+k$ and virtual ones $t_X+k$.
The two rank changes of a virtual label add to at most
$2(t_X+k)$, giving its $X$ a gap at most $2w+2(t_X+k)\le B_X$.

To check that all these choices exist, failure at $j+1$ clips
fewer than $3(j+1)$ ordinary offsets, each losing at most $2e$.
By (4) the total allowance before removals is at least
$$
 kh-v/2-6(j+1)e\ge kh-12.125ke>0.9kh.
$$
Each allowance is at most $4k$ and each virtual one at most
$k$. Thus more than $0.22h$ ordinary labels have positive
allowance. This supplies the reserved positions even after
retirement and endpoint selection. In the case $j=0$ positive
ordinary allowance means deadline at least $h$.

At most $4k+2g$ labels were removed. With $k<3e/8$ and
$g\le h/16+1$ the middle sum is at least
$$
 kh-12.125ke-4k(4k+2g)>kh/3 .
$$
Here $e\ge4$. Every allowance is at least
$-M$ for $M=v+\lceil W/40\rceil<0.03h$.
Consequently $kh/3>2M(4k)$, so cumulative insertion supplies
the three middle permutations. All middle first dates in
row one are by $w-g\le W$. Append the tail in any order and
restore the omitted visits.

## 7. Reproduction

Run the [checker](../../scripts/mixed_horizon/check_wide_rows.py)
from the repository root with Python 3.10 or later.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_wide_rows.py --trials 1024
~~~

The checker recomputes the horizon and mixed counts, checks
density exactly, and audits every day and wait. It restores
all omitted visits on 18 targeted inputs for the first theorem,
including both boundary orders in Section 5 and a case needing
swaps in Section 4. The exact boundary $R=1/4$ is exercised
with $W=11305$, $e=22$ and eleven equal $B_i=132W/85$.
A further 50 restorations use Section 6,
including the twelve-pair example. The seeded run checks 998
additional mixed calendars, with 274 at $a<W$, 687 at $a=W$,
and 37 at $a>W$. These checks exercise the constructions and
are independent of the proof of the estimates.
