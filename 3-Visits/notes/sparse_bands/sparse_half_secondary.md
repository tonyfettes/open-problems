# A sparse half-period group absorbs a smaller arbitrary list

**Theorem.** Let $N$ be the number of tasks and let $\sum_i1/d_i\le1$. Suppose $q\to\infty$, $q=o(N)$, and $s=o(q)$. Of the $N$ tasks, $q$ have deadlines $N/2+o(N)$, and $N-q-s$ have deadlines $N+o(N)$, uniformly in each group. The other $s$ deadlines are arbitrary positive integers. Every sufficiently late instance admits three visits. The two band widths need no bound in terms of $q$ or $s$.

The density of the ordinary band is at least $(N-q-s)/(N+w)$ for a uniform width $w=o(N)$. Hence every additional deadline is at least $(N+w)/(q+s+w)\to\infty$. Apply the [extreme-deadline reduction](../single_band/single_band_sparse_reduction.md#reducing-the-range-of-exceptional-deadlines) at scale $N$: all the half-period tasks are retained, and the common shortening is $o(N)$. In the proof write $g=N/2$ on the original scale. There are now $q$ genuine short tasks near $g$, $m\sim2g$ genuine longs near $2g$ and at most $s=o(q)$ additional tasks. All deadlines are comparable to $g$. Integer rounding of a scale costs at most one day.

## Which additional deadlines must be scheduled separately

Work along a hypothetical failing sequence, taking subsequences as needed. For each fixed $\theta>0$ the number at distance at least $\theta$ from $\{1,2\}$ in units of $g$ is bounded. Here is the adaptation of the [two-anchor reduction](../binary_bands/binary_growing_outliers.md#only-finitely-many-outliers-can-stay-a-fixed-distance-away) to $q=o(g)$.

The [pure sparse-half theorem](../single_band/single_sparse_half_period.md) supplies a fixed small relative width for the last step of that reduction. More explicitly, for some $L$ the pure problem is feasible whenever $g',q'\ge L$, $q'/g'\le1/L$, $|m'/(2g')-1|\le1/L$, the two relative widths are at most $1/L$, and density is at most one. Failure for every $L$ would contradict the sequential theorem. Choose a fixed $\theta<1/(4L)$, also less than $1/8$. Reclassify the additional tasks within $\theta$ of a center. Suppose $v\to\infty$ remain and at least $\delta v$ of them stay a fixed distance from $2/3$. Transfer $v$ **original** tasks from each band to join these $v$ tasks in the reservation set, of density $p$. There are enough since $v\le s=o(q)$. For $P=\lceil g+w_0\rceil$, where $w_0=o(g)$ bounds the original widths, the [price bound and rounding](../binary_bands/off_resonance_outliers.md#choosing-and-rounding-the-reservations) give $9v$ initially free dates, at most $I$ reservations in the first $P$ days and at most $J$ in any $P$ days, with
$$
 I\le J\le9v,\qquad (I+2J)/3\le gp-\xi v
$$
for a fixed $\xi>0$. Finish $r=\lfloor(J-I)/3\rfloor$ other original shorts first. On the free calendar shorten the remaining original periods of type $t=1,2$ by $tJ$, and the reclassified periods by $(t+1)J$. These bounds cover the first window including the early retirements and every subsequent window. The original periods incur density cost at most $(1+o(1))J/g$, the reclassified ones $O(sJ/g^2)$, and the retirements save $r/P$. The new density is at most $1-p+(J-r+o(v))/g\le1$. At scale $g'=g-J$ the widths satisfy the fixed-width criterion, the short count is $q+O(s)$ and $m'\sim2g'$. A pure schedule lifts.

If the count away from both centers grew at some fixed distance, it would grow at every sufficiently small fixed $\theta$. By what we just proved, all but $o(v)$ of those $v$ ratios must approach $2/3$ on a slowly shrinking choice of neighborhoods (first fix the two radii, then diagonalize). This gives a growing group near $2g/3$, still of size $o(q)$, with only a lower-order residual list. In units of $N$ this is a growing one-third group. The [third-period construction with a larger half-period group](../single_band/single_sparse_thirds_and_halves.md#when-the-one-third-group-is-smaller-than-the-half-period-group) schedules it. This proves the fixed-distance assertion.

Give every task type $t=1,2$ at its nearer center, and put $H_0=\sum_i2/t_i\sim2g$. For some fixed $C$ at most $C$ deadlines exceed $t_iH_0/2+C$. Otherwise pass to levels $K\to\infty$ with at least $80K$ witnesses of offset at least $80K$ in one type (increase the constants before splitting types). Choose shrinking neighborhoods of the two centers slowly enough that the number $b$ outside is $o(K)$, using the fixed-distance assertion and retaining both original groups. Retire those $b$ tasks in the first $3b$ days. The remaining raw periods have density at most one, their count horizon is at most $H_0$, and they retain at least $80K-b$ witnesses. The [additive tightening theorem](../single_band/single_sparse_half_period.md#additive-tightening-when-a-source-size-grows) permits subtracting $3b$ from their periods, since its qualifying source size is at least $K$. The result lifts after the prefix. This establishes the cap. Also
$$
 \sum_i |d_i-t_iH_0/2|=O(g).
 \tag{1}
$$
Indeed the sum of positive physical offsets is $O(g)$ by the cap and comparability. In $\sum_i(H_0/d_i-2/t_i)\le0$ each term is the negative physical offset times $2/(t_i d_i)$, a factor between fixed multiples of $1/g$. This bounds the total negative physical offset as well.

Order the original additional tasks by decreasing distance from $\{1,2\}$. Extract limits $\alpha_j$ and fixed nearest types $t_j$ rank by rank, passing to fixed length or diverging length. Write $a_j=|\alpha_j-t_j|$. By (1), $\sum a_j<\infty$ and only finitely many ratios exceed their assigned centers. If only $\ell$ limiting distances are positive, set those tasks aside and merge the rest into the bands. For $\ell=0$ the pure theorem applies. Otherwise, in the infinite case take a slowly growing cutoff $\ell$ with
$$
 \ell^2=o(q),\quad \ell(q+s)=o(g),\quad
 \ell|H_0/(2g)-1|=o(1),\quad
 \max_{j\le\ell}|d_j/g-\alpha_j|=o(1/\ell).
$$
As in the [ordered-profile argument](../binary_bands/binary_outlier_profile.md), $\ell a_{\ell+1}\to0$ by summability and monotonicity. On the same diagonal all retained relative deviations are at most $a_{\ell+1}+o(1/\ell)$, including the original widths. Denote the new true ordinary counts by $Q\sim q$ (short) and $M\sim2g$ (long). We have set aside $\ell=o(Q)$ tasks, with the same convention for bounded nonzero $\ell$.

## Exceptional dates, their charge and the density bound

Use the locations of exceptional visits from the [finite return chains](../binary_bands/binary_bounded_outliers.md#the-two-sets-of-exceptional-visits) or the [summable infinite profile](../binary_bands/binary_growing_return_chains.md). We use only their prescriptions of cells. An $X$ placeholder gives a first- and a third-row cell at the same interior rank, a $Y$ placeholder a second-row cell. A canceled $X$ third cell can remove a previous one-day insertion. Additional tail visits occur near day $3h$, for the half-row scale $h$ below. Each unused placeholder visit later in the padded word is an idle cell. Write $J=O(\ell)$ for the number of charged placeholders, $\sigma$ for a bound on cumulative third-row delay at any surviving cell and at the row end, and $G=\lim(\sum_{j\le\ell}2/\alpha_j-J)$. The choices we need are as follows.

* The original positive-gain choice has $G>0$ and $0\le\sigma\le1$. Every infinite profile admits this choice by the [uniform-margin construction](../binary_bands/binary_growing_return_chains.md#positive-limiting-margin).
* For a finite nontrivial zero-gain chain, [opening a closed slow chain](../binary_bands/binary_mid_slow_chains.md#zero-gain-and-the-ordinary-source) or [replacing an equal-ratio fast root](../binary_bands/binary_fast_chains.md#equal-ratios-at-total-gain-one-without-a-genuine-source) lowers $J$ by one. Use the resulting $G=1$ and $\sigma\le2$. The prescribed dates and the bound on simultaneous delays are independent of the supply of genuine tasks. The [finite list case split](slow_majority_secondary.md#the-exceptional-dates-retained-from-the-two-band-constructions) also permits finite mixtures, keeping the other closed chains and early placements stationary.
* The remaining nonempty zero-gain list consists entirely of $\alpha_j=2/3$. Use three early $X$ cells per task, with $J=3\ell$, $G=\sigma=0$. Indeed for the independent early, middle and late placements the charges are $3,1,0$ for $\alpha\le2/3$, $3/2<\alpha<2$ and $3<\alpha<\infty$, respectively. Only the first placement at equality has zero gain. Any other stationary zero-gain contribution uses a replaceable chain as above.

In the finite case the interior dates have strict limiting first and return inequalities. In the growing case all prescribed points have fixed fractional separation from the row ends, and distinct points and the fast return margins are separated on scale $h/\ell$. Intentional sharing across rows counts as one point. These are the [spaced prescriptions](../binary_bands/binary_growing_return_chains.md#spacing-all-prescribed-columns-at-once).

Set
$$
 H=2Q+M+J=2h+\epsilon,\qquad \epsilon\in\{0,1\}.
$$
The count identity $H-H_0=J-\sum_{j\le\ell}2/t_j$ is bounded, since the gain is bounded and $|2/\alpha_j-2/t_j|=O(a_j)$. Thus the genuine short offsets $x=e-h$ and long offsets $z=d-H$ have common integer width $W=o(h/\ell)$ and the same positive cap apart from boundedly many tasks. Enlarge $W$ to at least ten. The cutoff gives $\sum_{j\le\ell}H/d_j-J=G+o(1)$ for the exceptional tasks. Write $D=\sum_{\rm short}(-x)_+$. The reciprocal tangents at $H/2,H$ give
$$
 \sum z+4\sum x\ \ge\ 2\epsilon Q+
 H\left(\sum_{j\le\ell}H/d_j-J\right).
$$
The sum of the positive short offsets is $O(Q+W)=o(h)$. Thus
$$
 \sum z\ge4D+GH-o(h),\qquad D=O(h).
 \tag{2}
$$
The latter follows by the cap and $M=O(h)$.

## Four rows with exceptional cells

Let $k_L$ be the largest integer $j\ge1$ with at least $20j$ genuine longs of $z\ge j$, or zero. Put $k=\max(1,k_L)$, bounded by the cap already proved. Capping each $z$ at $k$ costs only $O(W)$ in (2), since fewer than $20(k+1)$ offsets exceed $k$. With $G>0$ a positive fraction of all genuine longs have positive offsets by (2) and the cap. In general we use the following calendar if $k_L>0$, or if a long of $z\ge1$ is available and, in even parity, a second one of $z\ge0$ is available. The only outstanding case then has $G=\sigma=0$.

Retire any $k$ genuine shorts $A$ first. Put $u=2k-\epsilon$ true longs in $P$, using offsets at least $k$ when $k_L>0$. In the fallback use two longs in increasing offset order at least $0,1$ for even parity, or one at least $1$ for odd parity. Set
$$
 r'=(M+J-\epsilon)/2-k+\epsilon,\qquad B=h-2k+\epsilon=r'+Q-k .
$$
The other true and placeholder longs split into $r'$ of class $X$ and $r'$ of class $Y$. Fix the types of the placeholders first, then put the smallest available true long deadlines into the required number of $X$ positions. Thus every true $X$ offset is at most every true $Y$ offset. Use the padded word
$$
 A\,A\,A\ I_1\ I_2\ P\ I_3\ Y\,P\,P\ I_4\ Y .
 \tag{3}
$$
Each $I$ has $B$ reference positions. A surviving short uses all first three rows and leaves an idle cell in the fourth. A virtual position carries $X$ in rows one, three and four, and $Y$ in row two. Both $Y$ lists follow the middle-row order, including idle placeholder entries in the lists. Prescribed third-row insertions and cancellations affect only the physical dates. Insert the $F\le3\ell$ extra tail visits within the first $Y$ list as specified below.

Here are the fixed-rank dates before insertions. For $Y$, $p$ is its reference rank in $I_2$ and $j$ is its index among the virtual cells of that row.

| Task | Latest first visit or first dates | First return gap | Second return gap |
|---|---:|---:|---:|
| Short | $3k+B=h+k+\epsilon$ before the suffix restriction | $B$ | $h$ |
| $X$ | $3k+B$ | $H-2k$ | $H-Q+k-\epsilon$ |
| $Y$ | $H-k+\epsilon$ | $H-2k+j-p$ | $H-Q+k-\epsilon$ |
| $P_i$, $1\le i\le u$ | $H-k+\epsilon+i$ | $H-Q-k$ | $u$ |

For a short use the per-step rank bound $x-\sigma$ (a nonpositive shift suffices when $x\ge\sigma$). For each true $X$ use the same bound
$$
 v_i=\min(z_i,k)+2k-\sigma
$$
for its $I_1\to I_3$ and $I_3\to I_4$ rank changes. The first return pays at most $\sigma$ added days. The second base gap is smaller than $H-2k$ by $Q-3k+\epsilon$, which absorbs $F+\sigma$ since $\ell=o(Q)$. The $P$ first dates meet their selected deadlines; their returns absorb the $O(\ell+1)$ extra days by the same $Q$ margin (the last gap stays $u$). The last $Y$ gap also has room for $F+\sigma$ once its lower offset bound below is used.

Write $d_a=(h+\sigma-e_a)_+$ for the per-step demand of an active short. Then $\sum d_a\le D+\sigma Q$. From (2), the genuine $Y$ capped offsets total at most $kr'=kh+o(h)$, $P$ has bounded capped offsets, and there are $h+o(h)$ true $X$ slots. Hence
$$
 \sum_{X\ {\rm true}} v_i\ge4D+(2G+k-\sigma)h-o(h).
 \tag{4}
$$
The coefficient is strictly positive in all three template choices. Consequently $\sum v_i-2\sum d_a\ge c h$ for some $c>0$, and a positive fraction of the $X$ have $v_i\ge1$, with uniformly bounded positive capacities.

If $z_{\min}$ is the least true $Y$ offset, the true $X$ capped sum is at most $|X_{\rm true}|z_{\min}$. From (2) and the capped upper-half bound we get $z_{\min}\ge 2G-k-o(1)$ (first the same inequality bounds its negative part by a constant). By integrality $z_{\min}\ge-k$ when $G=0$, and $z_{\min}\ge1-k$ for $G>0$. For the replacement $G=1$ it is at least $2-k$. These bounds give $z_{\min}\ge-2k+\sigma$ in all cases. They also suffice for all first waits unless $G=0,\epsilon=1$ at the last middle slot. There are linearly many $Y$ of $z\ge1-k$ in that case: otherwise all but $o(h)$ genuine longs would have $z\le-k$ and the capped total would be negative of order $h$, contradicting (2). Reserve one such $Y$ at the last slot.

### Protecting the first returns at the tail

Each prescribed $X$ occupies a fixed virtual symbol with an independent true $Y$ partner. Use stationary true $X$ of $v_i\ge1$ as holders of prescribed $Y$ positions. All prescribed ranks lie in the interior, and there are only $O(\ell)$ of them. Reserve a stationary suffix of $W+3k+5$ further such $X$ symbols so that the latest short first date in (3) is at most $h-W$; its final middle slot is available for the preceding parity choice. Every true $X$ first date lies well before $H-W$.

Use $F+\sigma+1$ active shorts at the very beginning of the rows. They can be chosen with $d_a=O(1+h/Q)$ by (2) and averaging. For each such short take two private lists $U,V$ of $d_a$ positive-capacity true $X$ donors. Give this block the three orders $UVa,\ UaV,\ aUV$ in rows one to three; repeat the third order with the short cell idle in row four. The short moves left by $d_a$ twice, and each donor moves right by one overall on its first return, then stays fixed. This initial segment has length
$$
 O((\ell+1)(1+h/Q))=o(h/\ell).
$$
There are enough donors by (4), and the segment precedes every prescribed column. In the first $Y$ list insert the $F$ exceptional tail visits just after all the virtual positions of this initial segment. Earlier $Y$ first returns have the surcharge at most $\sigma$ and $j-p\le0$. Later ones have $p-j\ge F+\sigma+1$, covering all the extra visits and third-row delay. The table and the median bound now check every $Y$ return. The inserted dates themselves lie at $3h+o(h/\ell)$, inside all the prescribed exceptional margins.

### Filling the intervals between prescribed ranks

Round the prescribed ranks to the nearest reference column, separating cuts and slots in their prescribed order. Interior ranks differ from their target dates by $O(k+\sigma+1)$ in the first three physical rows of (3), apart from the intentionally inserted visits at the tail. This, the cutoff approximation and the tail bound preserve the strict exceptional constraints. After reserving the initial segment, holders and suffix, the remaining intervals between cuts and fixed slots have length $\Omega(h/\ell)$: distinct interior points were spaced on that scale and the two end gaps are macroscopic. The aggregate loss of positive capacity on fixed positions is $o(h)$ since each removed donor has bounded capacity. Removing the short demands already served can only help.

Assign scalars $v_i$ to the remaining true $X$ and $-2d_a$ to the remaining shorts. Their sum is at least a fixed positive multiple of $h$ and their range is $O(W)$. Use [proportional allocation by a matching](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) to give each interval exactly its prescribed number of symbols. Its scalar sum differs from its proportional share by at most the range. Each interval therefore has positive net $\Omega(h/\ell)$, dominating $W$. No moving symbol crosses a prescribed rank.

In an interval place zero-demand shorts as stationary symbols. For positive demands use the [shared donor blocks](../single_band/single_sparse_half_period.md#sharing-positive-long-capacities-among-the-short-tasks): sort decreasing demands and positive capacities separately. For the largest remaining demand $d$ take two lists of $d$ donors each, let $p$ be their smallest capacity and take up to $p$ successive shorts $T$. The orders $UVT,UTV,TUV$ cover every demand in $T$. Donors move right by at most $p$ before row three and stay fixed in row four. Across all blocks in this interval the consumed positive capacity is at most $2\sum d_a+O(W)$. This follows by summing the disjoint ranges in the two sorted lists, since positive capacities are bounded. A shortage of donors would leave only $O(W)$ positive capacity, contrary to the interval net. Put the other $X$ in three permutations in the remaining slots of rows one, three and four using the [all-real three-permutation bound](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows). It requires net at most six times the largest positive capacity times the largest demand, hence $O(W)$. The middle row carries the corresponding number of virtual $Y$ cells. This completes (3).

## The stationary one-third list when no suitable long exists

It remains that $\ell\ge1$ is fixed, $\alpha_j=2/3$ for every separate task, $J=3\ell$ and $G=\sigma=0$. Failure of the long fallback means there are no positive long offsets in odd parity; in even parity a positive one would have to be the only nonnegative one. The latter is impossible by (2), since its size is $O(W)=o(h)$ and every other true long would contribute at most $-1$. Thus all $z\le0$, and (2) gives $D+\sum|z|=o(h)$. All but $o(h)$ true longs have deadline exactly $H$.

Finish all $\ell$ exceptional triples on the first $3\ell$ days. Write $H'=M+2Q=H-3\ell=2h'+\epsilon'$, $\epsilon'\in\{0,1\}$. On the remaining days use the [four-row word with no early ordinary retirements](../single_band/single_sparse_thirds_and_halves.md#when-the-one-third-group-is-smaller-than-the-half-period-group), $I_1 I'_2 I_3\,Y I_4 Y$. Its ordinary row length is $h'$, with $Q$ short cells and $\lfloor M/2\rfloor$ virtual cells. Add one last $Y$ cell to row two if $\epsilon'=1$. Choose every $Y$ from the exact longs. Their first dates including the prefix are at most $H'+3\ell=H$, and both return gaps are at most $H'$. The two same-rank $X$ gaps are at most $H'$, so each true $X$ can use the capacity $3\ell+z$. The short base gaps are at most $h'+1$ and their total positive demand $\sum(h'+1-e)_+$ is $o(h)$. Place all shorts first with private pairs of donor lists as above, using $o(h)$ exact $X$ donors. All their first visits occur within $o(h)$ days. The remaining $X$ capacities have linear net, positive cap $3\ell$ and absolute width $O(W)$. The three-permutation bound finishes their rows. Removing idle days throughout a finished calendar only shortens waits and gaps. This excludes the last failing subsequence.

## An exact-density family with infinitely many limiting ratios

For integers $t\ge2$ take $q=t^2$, $L=2t^3\prod_{j=1}^t(2^{j+1}+1)$ and $s=t+1$. Give $q$ tasks deadline $L/2$ and $M=L-2q-2s-1$ tasks deadline $L$. Use the $t$ additional deadlines $L2^j/(2^{j+1}+1)$, $1\le j\le t$, and repeat the last one. Their reciprocal weights in units of $1/L$ sum to $2s+\sum_{j=1}^t2^{-j}+2^{-t}=2s+1$. The density is exactly one, $N=M+q+s\sim L$ and $s=o(q)$. For every fixed rank there is a limiting deadline ratio strictly below $1/2$ of the main period. Thus shrinking the half-period band need not reduce the separate list to bounded size.

For the general one-band problem, the [structural reduction](../single_band/single_band_sparse_reduction.md) allowed three candidate pairs for a growing count of outliers a fixed relative distance from the main band. For $\{1/3,1/2\}$, a positive proportion near $1/3$ is covered by the third-period construction. Otherwise the half-period count is asymptotic to the outlier count and this theorem absorbs the rest. Together with the two other pair results, only the locally finite alternative of that reduction remains. [Finite calendar checks](../../scripts/calendars/check_sparse_half_secondary.py)
