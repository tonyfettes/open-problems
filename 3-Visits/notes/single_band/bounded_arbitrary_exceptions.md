# A bounded number of arbitrary exceptions to one ordinary band

**Theorem.** Fix an integer $B\ge0$. Consider any sequence of density-at-most-one 3-Visits instances of sizes $N\to\infty$. Suppose that, after deleting at most $B$ labels from each instance, the remaining deadlines satisfy $\max_i |d_i-N|=o(N)$. Every sufficiently late instance has a schedule. The exceptional deadlines can vary independently with the instance, as can all the ordinary deadlines.

Assume there is a sequence of failures. Pass to a subsequence on which the exceptional count is constant and its ordered ratios have limits in $[0,\infty]$. Ratios tending to one join the ordinary band. Since the ordinary density tends to one, all exceptional deadlines tend to infinity. If some ratio tends to zero, finish all exceptional tasks on the first $3B$ days, then use the [pure single-band theorem](single_cluster_frame.md#width-proportional-to-the-number-of-tasks) on the ordinary deadlines shortened by $3B$. Shortening them costs $O(1/N)$ density whereas deleting that one exception saves $\omega(1/N)$. An infinite limiting ratio can be removed and its three visits appended after compaction since the whole schedule has length $3N$. The change of count is bounded. Thus it suffices to treat finitely many fast ratios $0<\alpha<1$ and slow ratios $1<\beta<\infty$. If neither occurs, apply the pure single-band theorem directly.

## Paying for visits between ordinary dates

Use three permutations of ordinary labels, with finitely many additional dates and stationary columns. The reference length $H$ used in each construction is $N+O(1)$. If there are $m$ genuine ordinary labels, put $z_i=d_i-H$ and $W=\max(1,\max_i|z_i|)=o(H)$. Density and the tangent inequality at $H$ give
$$
 \frac1H\sum_{i=1}^m z_i
 \ \ge\ m-H+\sum_{\rm exceptional} H/e_i.                 \tag{1}
$$
A label borrowed from the ordinary band as a fast-chain link is counted among the exceptional labels in (1). On a failing sequence the [positive-offset bound](single_band_sparse_reduction.md#the-locally-finite-alternative) permits capping the $z_i$ above at a sufficiently large fixed integer at total loss $O(W)$. This uses only boundedly many labels outside every fixed relative neighborhood of one.

We use the [three-permutation allocation](single_band_carries.md#ordinary-dates-and-available-displacement) as follows. Divide the ordinary ranks into finitely many intervals with fixed positive limiting lengths. If the two returns within an interval are bounded by $H+g$ plus the change of rank, call $g$ its charge. If the charges take two adjacent integer values and their length-weighted average is strictly below the lower limiting capped budget in (1), the allocation gives every label in its interval rank increases of at most $z_i-g$ on both returns. The same holds for a single charge by proportional allocation. This follows by subtracting the lower charge, allocating the largest offsets first to the charged group, and exchanging towards the other group until both have positive linear net allowance or one can stay stationary. Sorted proportional allocation within each group has error $O(W)$ per interval, which the positive linear net covers. All constructions below specify a sufficient deadline for the last ordinary first visits and for stationary ranks in that suffix. An average at least $l-o(1)$ for capped integer offsets gives linearly many offsets at least $l$ when $l$ is an integer. Fix $W+O(1)$ eligible labels in order at the end. All earlier first visits then occur by $H-W$, and the suffix uses $O(W)$ capped allowance. The same estimate pays for a bounded number of eligible special labels.

Represent the three rows by $[0,1),[1,2),[2,3)$. Map shared fractional cuts to the same ordinary rank in every row, bundle equal insertions, and put boundary appointments between rows. Take account of those boundary dates separately for the special labels. An ordinary label moving inside a cut interval pays exactly its change of rank in addition to the fixed-rank gap. Finitely many prescriptions with strict limiting margins therefore survive integer rounding and the $O(1)$ inserted days. An idle date can be deleted. We write $E_x(t)=\mathbf1_{t\ge x}$ for the cut at $x$.

## Slow lattice dates with a movable initial phase

Put $R=\sum_j1/\beta_j>0$. Increase the true weights by a common factor arbitrarily close to one, obtaining $1>p_1\ge\cdots\ge p_q>0$, $\sigma=\sum p_j$, $k=\lfloor\sigma\rfloor=\lfloor R\rfloor$, $v=1-\{\sigma\}$. Choose the factor with $\sigma$ nonintegral. In the [slow lattice construction](fixed_slow_carry.md#an-insertion-schedule-on-three-rows), allow any initial phase $p_1v\le a_0<v$. Put $a_i=\{a_{i-1}+p_i\}$. For label $i$ take the first three positive lattice dates $(n+a_i)/p_i$, clipping at 3 and ordering the clipped visits after the rows. Each wait is at most $1/p_i<\beta_i$ in normalized time. The number $M(s)$ of *full* lattice dates in $(s,s+1]$ satisfies, for $s\ge0$,
$$
 M(s)\le k+\lfloor sp_1-a_0\rfloor-\lfloor sp_q-a_q\rfloor,\qquad
 a_q=1-v+a_0>p_q.                                            \tag{2}
$$
Indeed the individual floor differences telescope with nonpositive intermediate terms, since the weights decrease. With $y=\min(1,a_0/p_1)$, for $0\le t<1$ this yields
$$
 M(t)\le k+E_y(t),\qquad M(1+t)\le k+1+E_y(t).
 \tag{3}
$$
The count in the first row is at most $k$. Each additional unit step increases the top floor in (2) by at most one, so $M(1)\le k+1$ and $M(2)\le k+2$. Taking a subset of the dates only helps before the tail. When $R$ is nonintegral we can obtain a **strict** saving
$$
 k+1-y<R.                                                     \tag{4}
$$
In the limit of zero tightening $v\to v_* =1-\{R\}\in(0,1)$ and $p_1\to w_1<1$. By taking $a_0$ sufficiently close to $v$ from below, $y$ approaches $\min(1,v_*/w_1)>v_*$. Phases may be chosen generically to avoid appointments exactly on integer boundaries whenever needed.

With **only slow tasks and nonintegral $R$**, take $H=m$, the ordinary count, and use the rows $AA\,I_1\mid CA\,I_2\mid C\,I_3\,C$ of length $H$. Between matching $I$-ranks the gaps before insertion are $H,H-1$. By (3) both charges are at most $k+E_y$, whose mean is strictly below the budget $R$ by (4). The latest ordinary first is at most $H+k$ in row one. The special label $A$ uses days 1, 2 and the second base day of row two, with last gap at most $H+k$. Label $C$ starts at most at $H+k+1$ and its returns are at most $H+M(1)$ and $H-1+M(2)$, both at most $H+k+1$. Choose $A,C$ and the suffix with offsets at least $k+1$, available since $R>k$.

## A finite fast chain

If there is a fast task, order the fast ratios $\alpha_0\le\cdots<1$ and attach two ordinary labels of limiting ratio 1 to the end as links. Let $\alpha_m=1$ denote the final limit. The root has ratio $\alpha_0$. For the other links set
$$
 t_i=\left\lfloor(1+x_{i-1})/\alpha_i\right\rfloor,\quad
 x_i=1+x_{i-1}-t_i\alpha_i,\quad C=\sum_{i=1}^m(t_i-1),\quad
 G=\sum_{i=0}^m(1/\alpha_i-1)-C .
$$
Use the [fast-chain columns and seed cells](single_band_carries.md#exceptional-visits-on-three-rows). Each link consumes $t_i$ columns. Its three visits use first-row dates spaced by $\alpha_i$ and, as necessary, the first dates of its predecessor translated one row later. For $\alpha_0>1/2$ use the split root, with seed initially $s=x_0=1-\alpha_0$; otherwise use the early retirement root, with $s=0$. Before perturbation the identity is
$$
 G-x_m = (1/\alpha_0-1)-s/\alpha_1
        +\sum_{i=1}^{m-1}x_i(1/\alpha_i-1/\alpha_{i+1}).     \tag{5}
$$
Here $\alpha_m=1$. The right side is nonnegative in the split case and at least one in the early case. Equality with the respective lower bound occurs precisely if $\alpha_0\ge1/2$ and, for **every** distinct true fast ratio $\alpha$ of multiplicity $n_\alpha$,
$$
                         n_\alpha/\alpha\in\mathbb Z.           \tag{6}
$$
In fact all last remainders before strict increases must vanish, including the one before the dummy links. Each block adds 1 modulo $\alpha$ per step. In the first split block the $n_\alpha-1$ remaining steps start at $1-\alpha$, the residue of 1, giving final residue $n_\alpha\bmod\alpha$. If that block has only the root, its positive initial term $(1-\alpha_0)(1/\alpha_0-1/\alpha_1)$ rules out equality. The early case requires $\alpha_0=1/2$, and its first block is then automatically integral. All subsequent blocks start at zero in the equality case. At equality the terminal phase is zero, and $G$ is respectively zero or one.

Increase $s$ by a small fixed positive amount, preserving the floor decisions (floors are right-continuous here). All remainders can be made nonzero. Tighten every nonroot period slightly, keeping periods nondecreasing, preserving floors and making every link strictly legal for its true limiting deadline; tighten the two ratio-one links also. They now take one column each, and their phases increase strictly, giving penultimate and final cuts $P<X$. Coincident distinct columns may be separated by a much smaller perturbation inside the strict margins. Use the physical shifts derived in the [three-row calculation](single_band_carries.md#ordinary-dates-and-available-displacement). With $M$ genuine ordinary labels after selecting the links, the horizon is $H=M+(m+1+C)$. The two fixed-rank gaps are bounded by $H+1-E_X,H-E_P$, and the latest ordinary first by $H+1$ for the split root or $H+2$ for the early root. In the early case these bounds follow from the exact shifts there: the two differences relative to $H$ are $-1+2E_s-E_X$ and $-E_s-E_P$. In the split case the root uses $0,s,1$ with both limiting returns strictly legal after increasing $s$.

With any slow list, (1) now gives budget $G+R+o(1)$. By (3) and $P<X$, both charges are at most
$$
                 g(t)=k+1-E_X(t)+E_y(t),\qquad
                 \int g=X+k+1-y.                              \tag{7}
$$
These are two adjacent levels or a constant. If (5) has strict surplus, take $a_0=p_1v$ so that $k+1-y=\sigma$; choose all perturbations smaller than that surplus. If (6) holds and $R$ is nonintegral, use (4) and make $X$ arbitrarily small by choosing the right perturbation of the fast seed sufficiently small. In each case the capped budget strictly exceeds (7). It also exceeds $k$ for the split root or $k+1$ for the early root, supplying the suffix deadlines $H+k+1$ or $H+k+2$. For the strict-surplus case with **no slow tasks**, simply use $1-E_X$ as charge and $G$ as budget, and the same first-visit check. For (6) with no slow tasks, use the [finite resonant fast construction](finite_resonant_fast.md).

## Resonant fast tasks and a positive integer slow sum

Suppose (6) and $K=R\in\mathbb Z_{>0}$. Here a change of the fast seed saves an entire column. Use a split root even when $\alpha_0=1/2$, and take
$$
 s=1-\alpha_0-\varepsilon,\qquad z=1-2\varepsilon .
$$
Move the root's third date from 1 to $z$ and the second translated seed from 2 to $1+z$. The root and the seed now use the gap $z-s=\alpha_0-\varepsilon$, and $0<s<\alpha_0$. The first block ends with residue $\alpha_0-\varepsilon$, since $n_{\alpha_0}/\alpha_0$ is integral. Each later block adds an integer multiple of its period to this starting residue, which is smaller than that period. Thus $x_m=\alpha_0-\varepsilon$. Also $G=1$: summing $t_i$ over each block after the first gives $n_\alpha/\alpha$, and the first block gives $n_{\alpha_0}/\alpha_0-2$ over its nonroot links by subtracting its terminal phase from $s+n_{\alpha_0}-1$. The two dummy links have no cost. Choose $\varepsilon$ generically small and then tighten the periods as before, giving $P<X<1$ with $X$ arbitrarily close to $\alpha_0$. The two moved events add $E_z$ to each of the first and second row shifts, and zero to the third. Thus the old gap bounds $H+1-E_X,H-E_P$ still hold. The latest first date bound increases by one.

Put a slow label of largest weight $w$ in the **last** ordinary rank in every row. Its three dates near $H,2H,3H$ meet its deadline strictly. This increases the horizon to $H=M+1+(m+1+C)$. The true ordinary budget in (1) is now $G+K-1=K$ in the limit. The remaining slow weights have total $K-w$ with integer part $k=K-1$. This list is nonempty because $0<w<1$. Their largest weight is at most $w$, so in (3) we can make $y$ arbitrarily close to one: $v\to w$ and $a_0$ can approach $v$. Consequently (7) has average arbitrarily close to $K-1+\alpha_0<K$. The last guard alone can need $H+k+2$ for its first visit; every genuine ordinary first occurs by $H+k+1=H+K$. The final ordinary charge is at most $K$ (choose the suffix beyond the interior cuts). Thus (1) supplies enough high labels even at exact density one.

For example, take $D$ a large multiple of three, two fast deadlines $2D/3$, two slow deadlines $2D$, and $D-4$ ordinary deadlines $D$. The density is exactly one. The fast group has $n/\alpha=3$ and the slow sum is $K=1$. The guard takes the last rank. The other slow label can make $y$ approach one, while the shifted fast chain makes $X$ approach $2/3$. Formula (7) charges an average approaching $2/3$ against an ordinary budget of one. The last genuine ordinary visit in row one is due by $H+1=D$. The checker below replays this configuration at $D=6000$.

## Pure slow tasks of integer total weight

Let $K=\sum_j1/\beta_j$ be a positive integer. If $\min\beta_j<2$, the [integer slow-sum construction](finite_integral_slow.md) covers arbitrary multiplicities and ties. If every $\beta_j=2$, the [double-period theorem](single_sparse_double_period.md) applies. If every $\beta_j>2$, the [slow-chain theorem](single_band_slow_chains.md) applies. It remains to treat the mixed endpoint $\min\beta_j=2<\max\beta_j$.

Choose a label $T$ of ratio 2 and a label $S$ of ratio $\beta_S>2$. Put $w=1/\beta_S$, $H=m+2$ with $m$ ordinary labels, $k=K-2$ and $n=K-1$. The remaining slow weights sum to $K-1/2-w\in(n,n+1)$, and their largest weight is at most $1/2$. In (2) for that list the integer part is $n$ and $v\to1/2+w$. Choose a small tightening and $p_1<a_0<v$ with $a_0\ge p_1v$. Then
$$
 M(t)\le n,\qquad M(1+t)\le n+1,\qquad
 M(1+t)\le n\quad\hbox{for }0\le t<a_0/p_1-1 .
$$
The top floor in (2) is negative for the last bound, and below one everywhere needed for the middle bound. Take $0<u<y<\min(1,\beta_S-2,a_0/p_1-1)$. Prescribe $T$ at $1+u,3,3$ and $S$ at $2+y,3,3$. All waits have strict margins.

One genuine ordinary label $A$ takes days 1, 2 and the first day after row one. Use the other $m-1=H-3$ labels in three permutation rows. Before the extra slow dates the visits at common position $j=1,\ldots,H-3$ are $2+j,H+j,2H-3+j$. With $T,S$ added, their two base gaps are $H-2+E_u$ and $H-2+E_y-E_u$. The lattice bounds thus give both gaps at most $H+k$ everywhere and at most $H+k-1$ on a fixed short interval before $u$. The latest ordinary first occurs by $H-1+n=H+k$. Label $A$'s final gap is at most $H-2+n$. Formula (1) gives $k+o(1)$ for the normalized budget; a charge of $k-1$ on the short interval and $k$ elsewhere is strictly affordable. This works also for $K=1$, where $k=-1$.

The [exact-arithmetic checker](../../scripts/calendars/check_finite_exceptions.py) tests the lattice bounds and replays density-one calendars for slow and mixed integer profiles, including the half-period fast root and the mixed double-period endpoint.

All limiting profiles of a putative failing sequence have now been excluded. This proves the theorem. Combined with the [one-band reduction](single_band_sparse_reduction.md#the-locally-finite-alternative) and the [infinite summable-profile construction](fixed_slow_carry.md), it also shows there is an absolute $a_0$ such that every density-at-most-one 3-Visits instance with minimum deadline at least $a_0$ is schedulable. The [effective single-band proof](../large_minimum/computable_large_minimum.md) gives a computable upper bound on this cutoff. Its numerical value has not been evaluated, and the remaining finite cases have not been exhausted.
