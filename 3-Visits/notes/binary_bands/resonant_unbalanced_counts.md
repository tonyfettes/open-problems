# Three bands near the ratios 2, 3 and 6 with a growing sparse first band

Let $g$ tend to infinity. There are $q$ tasks of deadlines $(2/3+o(1))g$, $m$ of deadlines $(1+o(1))g$, and $b$ of deadlines $(2+o(1))g$, with the errors uniform in each group. Suppose $m,b\ge\eta g$ for fixed $\eta>0$, $q\to\infty$, $q=o(g)$, and the density is at most one. Then all sufficiently large instances have a three-visit schedule. There is no count identity or divisibility assumption. In particular the spread of any of the bands can exceed $q$.

Write $H=3q+2m+b$, $G=H/2$, $b=2r+\epsilon$ with $\epsilon=0,1$, and $h=m+r$. The deadlines are denoted by $a_i,d_i,f_i$ in increasing order of band. The proof first bounds deviations for any putative counterexample. It then gives actual dates for the visits that protect the long tasks' first deadlines.

## Offsets in a putative counterexample

It suffices to contradict an infinite sequence of counterexamples. All counts are $O(g)$ by density. Put $p=\sum_i1/a_i=o(1)$. On the free calendar the [sparse reservation theorem](../sparse_bands/sparse_calendar_reservations.md#when-ordinary-tasks-can-pay-the-rounding-error) gives the following necessary condition. With at most $O(\log(q+2))$ exceptions, the effective ordinary deadlines $(1-p)d_i,(1-p)f_i$ exceed their count targets $h,2h+\epsilon$ by at most $O(\log(q+2))$ days. In this statement “exceed by at most” is a one-sided upper bound.

In particular some middle task has $(1-p)d_i\le h+O(\log(q+2))$, so $h\ge g-o(g)$. Conversely, $H$ is the number of entries in the list formed from three copies of $3a_i$, two copies of $2d_i$, and one copy of $f_i$ per respective task. The reciprocal sum of this list is the density. Hence $H\le\max_i(3a_i,2d_i,f_i)\le 2g+o(g)$. It follows that $G/g\to1$. Define
$$
s_i=d_i-G,\qquad z_i=f_i-H,\qquad u_i=a_i-H/3 .
$$
Let $W$ be an integer upper bound for their absolute values, chosen with $W=o(g)$ and $W\ge1$. Since $pG=(3/2+o(1))q$ and $h=G-(3q+\epsilon)/2$, each effective middle offset $(1-p)d_i-h$ differs from $s_i$ by $o(q)$. Similarly $(1-p)f_i-(2h+\epsilon)$ differs from $z_i$ by $o(q)$. Thus the sum of the positive parts of all ordinary offsets is $o(gq)$: the $O(\log(q+2))$ exceptions each contribute at most $W$, and all others contribute $o(q)$ apiece.

Tangents to the three reciprocal functions at $H/3,G,H$, respectively, give
$$
9\sum_i u_i+4\sum_i s_i+\sum_i z_i\ge0 ,
$$
because the nominal density there is $(3q+2m+b)/H=1$. The rare group contributes at most $9qW=o(gq)$ in absolute value. Consequently
$$
\sum_i |s_i|+\sum_i |z_i|=o(gq). \tag{1}
$$
Individual ordinary deadlines can still be much shorter than their centers.

## Reserving the last days before the horizon

Sort $f_1\le\cdots\le f_b$ and set
$$
K=\max\bigl(0,\max_{1\le j\le b}(H-b+j-f_j)\bigr).
$$
For $K>0$ choose a maximizing $j$, and set $t=b-j$, $\delta=K+t=H-f_j$. Since $\delta\le W$ we have $j\ge b-W=\Omega(g)$, and these $j$ tasks each have $z_i\le-K$. By (1), $K=o(q)$.

At least $K$ tasks among the first two groups satisfy $3a_i\ge H$ or $2d_i\ge H$, respectively. Here is the [terminal counting argument](../harmonic/fully_perturbed_tiers.md#how-many-positions-must-move) with the dependence on the group sizes made explicit. Let $S$ be the number of such eligible tasks, and let $M$ be the maximum of the $H$ list entries used above. In $H-(H-1)\rho=\sum_D(1-(H-1)/D)$ at most $3S+t$ terms are positive. The first $j$ long entries each contribute at most $-(\delta-1)/(H-1)$. Therefore
$$
1\le(3S+t)\frac{M-H+1}{M}-j\frac{\delta-1}{H-1}.
$$
We have $M\ge H$ and $M-H+1=O(W+1)=o(g)$. If $\delta\ge2$, then $3S+t\ge j(\delta-1)/(M-H+1)\ge6(\delta-1)\ge3K+t$ for large $g$. If $\delta=1$, then $K=1,t=0$ and the positive lower bound forces $S\ge1$. For $K=0$ no selection is needed.

Assign the selected tasks distinct dates $v=H-K+1,\ldots,H$. For a selected rare task use the three dates $v-2P,v-P,v$ with $P=\lceil H/3\rceil$. For a selected middle task use $v-Q,v,v+Q$ with $Q=\lceil H/2\rceil$. Their first waits and gaps are legal by eligibility. The five intervals translated from the terminal dates are disjoint, apart from the common terminal interval where every selected date has one owner. Their starts are separated by at least $H/6-O(1)$ and their widths are at most $K=o(g)$.

Write $A,C$ for the numbers of selected rare and middle tasks, with $A+C=K$. Finish all $q-A$ other rare tasks in the first $3(q-A)$ days, three consecutive dates per task. These dates precede all the selected dates and lie below every rare deadline. Remove the early and selected dates from the calendar. Put $m'=m-C$ and $l=m'+r$. Up to and including day $H$ exactly
$$
H-3q-2C=2l+\epsilon
$$
ordinary dates remain. Beyond the initial prefix a free-day gap expands by at most $3K$ real days.

## Two ordinary rows ending at the horizon

Use three permutations of $l$ symbols: one real symbol for each remaining middle task and $r$ virtual symbols. Split the longs into $r$ tasks $X$ with the smallest deadlines and $r+\epsilon$ tasks $Y$ with the largest. Rows one and three use $X$ at the virtual positions. In row two use $Y$ instead. If $\epsilon=1$, insert one extra $Y$ immediately after row two. Thus the first two rows, including the insertion, occupy exactly the $2l+\epsilon$ ordinary dates through $H$. After row three append the lists $Y,X,Y$. Order $Y$ throughout by increasing deadline and assign $X$ its tail order from row three.

It suffices to use the following integer displacement bounds: for real tasks $d_i-l-3K-1$ on each permutation step, and for virtual tasks $f_i-2l-3K-1$ from row one to row three. Indeed the extra insertion adds at most one date to any of these base gaps. Since $G-l=3q/2+C+\epsilon/2$ and $H-2l=3q+2C+\epsilon$, the bounds are $s_i+3q/2+O(K+1)$ and $z_i+3q+O(K+1)$.

Cap each positive displacement bound at $4q$. From (1), all but $o(g)$ ordinary offsets have absolute value at most $q/4$, and the total of the negative parts of the displacement bounds is $o(gq)$. Hence their net weighted sum, with real symbols counted twice, is at least a fixed positive multiple of $gq$. There are $\Omega(g)$ available virtual symbols in $X$ of nonnegative bound. Fix $L=\lceil 2W+10q+10\rceil=o(g)$ of them as a common suffix of the three rows. This costs at most $4qL=o(gq)$ positive capacity. Every first real visit is by real day $3(q-A)+l-L+3K\le G-W$ for large $g$. Every $X$ starts by $G+O(q)$, below every long deadline. The remaining central permutations have positive capacities bounded by $4q$ and negative demands of size $O(W+q)$. The [rank-sweep construction](binary_sublinear_width.md#filling-the-central-permutations) needs only $O(q(W+q))=o(gq)$ net capacity. It supplies both real return bounds and the first return for $X$.

For a $Y$ first deadline $f_{r+j}<H$, at least $\min(K,H-f_{r+j})$ of the $H-b$ possible nonlong visits up to $H$ have been reserved strictly after that deadline. All dates through $H$ are used and each long visit there is a first visit. Hence by $f_{r+j}$ there have been at least
$$
f_{r+j}-(H-b)+\min(K,H-f_{r+j})\ \ge\ r+j
$$
long first visits. The inequality follows from the definition of $K$ when the minimum is $K$, and from $r+j\le b$ otherwise. All $X$ start before any $Y$, and the $Y$ are in sorted order. This proves every first deadline, including those at least $H$.

The $j$th $Y$ is at some position $x\ge j$ in the enlarged second row. Its first return gap on the free calendar is $2l+\epsilon+j-x\le 2l+\epsilon$. In real days this is at most $H-3q-2C+3K$. The minimum deadline in the upper half $Y$ is at least $H-o(q)$ by (1), so this return is timely. The final gap for $Y$ is at most $2r+\epsilon+3K$; the final gap for $X$ is at most $l+r+\epsilon+3K$ since its rank among the $X$ does not exceed its position in row three. Both are below $H-W$ for large $g$ because $m=\Omega(g)$. This finishes every visit and contradicts the assumed counterexample sequence.

## Allowing earlier deadlines throughout the sparse group

More generally the same result holds when all the sparse deadlines satisfy $cg\le a_i\le(2/3+o(1))g$ for any fixed $c>0$. Their deviations below $H/3$ can now be linear in $g$. Keep $W=o(g)$ as a bound for the absolute *ordinary* offsets and the positive parts of $a_i-H/3$. The upper estimate for $H$ uses only the maximum scaled entry, and the lower estimate still holds since $p=O(q/g)$. Thus $H=2g+o(g)$ as before.

Let $S_i=(1-p)d_i-h$ and $Z_i=(1-p)f_i-(2h+\epsilon)$ be the effective ordinary offsets. They have size $o(g)$, and the sparse reservation condition again gives total positive part $o(gq)$. The effective ordinary periods have density at most one. Their own reciprocal tangent inequality is $2\sum S_i+\tfrac12\sum Z_i\ge\epsilon m$, so their negative parts also total $o(gq)$. Now
$$
(1-p)s_i=S_i+pG-(3q+\epsilon)/2,\qquad
(1-p)z_i=Z_i+2pG-3q .
$$
The upper bound on every $a_i$ gives $pG\ge(3/2-o(1))q$. It follows that the total **negative** part of the physical ordinary offsets is $o(gq)$. This one-sided estimate suffices everywhere (1) was used: $K=o(q)$, all but $o(g)$ offsets in each ordinary group exceed $-q/4$, and the least upper-half long deadline is at least $H-o(q)$. The terminal counting argument still has $M-H=o(g)$ and all the unselected sparse tasks still finish within their deadlines in the early prefix. The subsequent dates and displacement bounds are unchanged.

For bounded $q$ the same interval of sparse deadlines is covered by the [bounded-count construction](resonant_bounded_outliers.md). Given any infinite sequence with $q=o(g)$, a subsequence has bounded $q$ or has $q\to\infty$. Together the two proofs cover all sufficiently large instances under these hypotheses.

## Actual visit dates on either side of balance

Take $q=20,m=300,b=540$, so $H=1200$ and $G=600$. In both examples every long deadline is $1199$, so $K=1$: all long tasks must start before the final day of the horizon.

| $g$ | Rare deadline | Middle deadline | Task supplying day $1200$ | Its three dates |
|---:|---:|---:|---|---|
| $660$ | $440$ | $599$ | Rare task, third visit | $400,800,1200$ |
| $540$ | $360$ | $612$ | Middle task, second visit | $600,1200,1800$ |

In the first row $2\cdot599<1200\le3\cdot440$; in the second $3\cdot360<1200\le2\cdot612$. Thus even the type of task that can occupy the terminal day changes. The remaining rare tasks take three consecutive dates each at the start. For a full schedule in either example use the increasing list $M$ of remaining middle tasks, split the long tasks into two lists $X,Y$ of length 270 each, and fill the free dates in the order $(MX)(MY)(MX)YXY$. In the first example the first 57 days retire 19 rare tasks; in the second the first 60 days retire all 20. The respective densities are $1431611/1436402$ and $365473/366894$. Each resulting calendar contains 2,580 visits.

Unbalanced counts can also occur at density **exactly one** with the third deadline exactly $2g/3$. For an integer $u\equiv1\pmod3$ tending to infinity let $G=2u(u+1)$ and let $g,L$ be $G-u,G+u+1$ in either order. Both are multiples of three, and $1/g+1/L=2/G$. Take $1\le q=o(G)$, $m=G/2$, $b=G-3q$. Give the $q$ rare tasks deadline $2g/3$, the middle tasks deadline $G$, and $3q$ of the long tasks deadline $2L$ instead of $2G$. Then the $q$ rare tasks and these $3q$ long tasks have combined density $(3q/2)(1/g+1/L)=3q/G$, exactly their combined nominal contribution. The other tasks have nominal deadlines, proving density one for both signs of $G-g$.
