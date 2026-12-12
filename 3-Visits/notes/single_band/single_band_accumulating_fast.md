# A chain of faster deadlines accumulating at the ordinary period

The [single-chain construction](#retiring-the-fastest-task-first) covers finite and infinite profiles whose summed relative deficits are strictly below one. For a profile with infinitely many positive limiting deficits and no limiting ratio above one, the [carry construction](single_band_carries.md) allows any finite sum.

Let there be $N$ tasks of density at most one, of which all but $o(N)$ have deadlines $N+o(N)$ uniformly. Suppose the designated exceptions have deadlines $e_i\le N$ (any additional deadlines $N+o(N)$ can be included in the ordinary group). Write $b_i=1-e_i/N$. If
$$
\limsup_{N\to\infty}\left(\max_i b_i+\sum_i b_i\right)<1,
\tag{1}
$$
every sufficiently large instance has a three-visit schedule. An empty maximum is zero. The number and the number of distinct deadlines of the faster tasks can both tend to infinity. The condition only measures the designated exceptions. Ordinary deadlines can be on either side of $N$ with arbitrary sublinear width.

More generally, sort the deficits in nonincreasing order and pad them by zeros. It suffices that **on every subsequence on which each fixed coordinate converges**, the resulting profile $b_j^*$ satisfies $b_1^*+\sum_{j\ge1}b_j^*<1$. Condition (1) implies this by taking finite partial sums first. Under the profile version, many individually vanishing deficits may have large total in the actual instances.

The [two shortened return gaps below](#shortening-both-ordinary-return-gaps) give the further sufficient condition $\sum_j b_j^*/(1-b_j^*)<1$ on every such limiting profile.

**An example at density exactly one.** For each $t$, take $k_j=4^j$ and one deadline $Nk_j/(k_j+1)$ for each $1\le j\le t$. Choose $N$ arbitrarily large, divisible by every $k_j+1$ with $N+2$ divisible by $6\cdot4^t$. These congruences are compatible since all $4^j+1$ are coprime to six. Write $U_t=\sum_{j=1}^t1/k_j$. Among the $N-t$ ordinary tasks give
$$
 (N-1)/3\text{ deadline }N-1,\qquad
 (N+2)(U_t+1/3)/2\text{ deadline }N+2
$$
and give the rest deadline $N$. Both counts are integers and their sum is at most $(2N+1)/3$. Relative to all deadlines equal to $N$, the exceptional tasks add $U_t/N$ to density, the tasks of deadline $N-1$ add $1/(3N)$, and the tasks of deadline $N+2$ save exactly their sum. The minimum is $4N/5$ and the density is one. The largest relative deficit is $1/5$ and their sum is less than $\sum_j 4^{-j}=1/3$. Removing any fixed number of exceptional tasks still leaves a deadline a fixed relative distance below $N$ as $t\to\infty$.

## Choosing the length of the chain

Work along a putative counterexample sequence and extract coordinatewise limits $b_j^*$ by compactness. If $b_1^*=0$ all tasks form a [single band](single_cluster_frame.md#width-proportional-to-the-number-of-tasks). Otherwise put $B=b_1^*>0$ and $S=\sum_{j\ge1}b_j^*$. By hypothesis $B+S<1$, so $B<1/2$. Since $b_j^*\to0$ and the lists are sorted, for every fixed relative distance only boundedly many tasks lie that far from $N$ along this subsequence. The exceptional deadlines are uniformly bounded below by a fixed multiple of $N$ as well. The [locally finite reduction](single_band_sparse_reduction.md#the-locally-finite-alternative) shows that for some constant $A$ at most $A$ deadlines exceed $N+A$.

If just $n$ limiting deficits are positive, keep these $n$ exceptional tasks in the chain. If infinitely many are positive, choose $n\to\infty$ slowly. Since $\sum b_j^*<\infty$, $nb_{n+1}^*\to0$. By passing diagonally we can arrange $n^2=o(N)$, the designated ordinary width is $o(N/n)$ and $n\max_{j\le n+1}|b_j-b_j^*|=o(1)$. In both cases all tasks outside the selected $n$ have offsets $s_i=d_i-N$ bounded in absolute value by an integer $W\ge2$ with $nW=o(N)$. Furthermore the retained first $n$ deficits converge in sum to $S$. With $G=\sum_{i\le n}(N/e_i-1)$ the reciprocal tangent gives
$$
\sum_{\rm remaining}s_i\ge NG,\qquad
G-\sum_{i\le n}b_i=\sum_{i\le n}\frac{b_i^2}{1-b_i}\ge c>0.
\tag{2}
$$
Indeed $1/d_i\ge 1/N-s_i/N^2$ and the counted exceptions take the place of exactly $n$ labels at period $N$. The difference in (2) tends to $\Delta=\sum_j(b_j^*)^2/(1-b_j^*)>0$, by the diagonal choice and the bounded derivative of $b^2/(1-b)$ on our interval. All $G$ are bounded. Cap the remaining offsets above at $A$, losing only $O(W)=o(N)$ by the preceding count bound. The resulting sum is positive by a fixed multiple of $N$, so a positive fraction of ordinary labels have offset at least one.

## Actual dates at the two ends of the chain

Use $n$ stationary placeholder columns, one per selected exception, to make $N$ labels in three rows. Choose two positive-offset ordinary labels $A_0,C_0$. With $I_j$ permutations of the other $N-2$ labels, the reference word is
$$
 A_0 A_0\ I_1\mid C_0 A_0\ I_2\mid C_0\ I_3\ C_0 .
$$
Every row has length $N$. For slots in $I_1,I_2,I_3$ the base gaps at identical column indices are $N,N-1$.

Let $S_i=\sum_{j\le i}b_j^*$ and $F=\sup_i(B+S_i+b_i^*-1)$. We can choose a constant $r$ with
$$
\max(0,F)<r<\min(B,\Delta).
$$
Indeed $B+S_i+b_i^*-1\le B-(1-B-S)<B$. To prove the bound by $\Delta$, put $u=b_i^*$ and $D_i=\sum_{j\le i}(b_j^*)^2/(1-b_j^*)$. Monotonicity of $b/(1-b)$ gives
$$
D_i\ge S_i\frac{u}{1-u}+B\left(\frac B{1-B}-\frac u{1-u}\right).
$$
Subtracting $B+S_i+u-1$ and collecting terms gives the lower bound
$$
(1-B-S_i)\frac{1-2u}{1-u}
+\frac{B-u}{1-u}\left(\frac B{1-B}-u\right).
$$
Its first term is uniformly positive by $B+S<1$ and $u\le B<1/2$. The second is nonnegative. Thus $F<\Delta$, with a strict margin uniform in $i$, as required.

Take a fixed $\beta>0$ small enough compared with the margins just obtained and $1-B-S$. Use phases
$$
 x_{-1}=-r,\qquad x_0=b_1-r+\beta,\qquad
 x_i=x_{i-1}+b_i+\beta/n\quad(1\le i\le n).
$$
Write $a=1-r$. The diagonal choice gives $0<x_0<x_n<a<1$ with fixed margins between $0,x_0$, between $x_n,a$, and between $a,1$. Indeed $x_n-a=b_1+\sum_{j\le n} b_j-1+2\beta$. Also $x_i<1-b_i$ with a fixed margin for every selected $i$, because $r>F$ and the partial sums approximate $S_i$ uniformly. Consecutive nonnegative phases differ by at least $\beta/n$. The placeholders occupy phases $x_1,\ldots,x_n$ in every row. Assign task $i$ its three visits at the following phases, giving absolute time in units of $N$:
$$
 x_i,\qquad 1+x_{i-1},\qquad 2+x_{i-2}.
\tag{3}
$$
Its first wait is below $1-b_i$ by a fixed margin. Each successive phase difference is at most $1-b_i-\beta/n$, since $b_{i-1}\ge b_i$ and $x_0-x_{-1}=b_1+\beta$. Round each phase to the nearest common column of the $I_j$. Rounding, the row prefixes, and the insertions below give only $O(1)$ days of error per visit, while $N/n\to\infty$.

Task one's last visit at $2+x_{-1}=1+a$ belongs to the end portion of row two. Relative to the placeholder dates, row two therefore has insertions at $x_0,a$ and a deletion at $x_n$. Row three has an insertion at $x_0$ and deletions at $x_{n-1},x_n$. For $n=1$ the two formal operations at $x_0=x_{n-1}$ cancel. The physical row lengths are $N,N+1,N-1$; in particular row three now starts one day later. At nonplaceholder positions the delays relative to the reference dates, incorporating this change of row start, are exactly
$$
 D_2(x)=\mathbf 1_{[x_0,x_n)}(x)+\mathbf 1_{[a,1]}(x),\qquad
 D_3(x)=1+\mathbf 1_{x\ge x_0}-\mathbf 1_{x\ge x_{n-1}}-\mathbf 1_{x\ge x_n}.
$$
At inserted cuts use the gap immediately before the specified column. At deleted cuts the placeholder itself disappears. Shared dates at all other placeholder columns are occupied by the labels prescribed in (3). The first return gains at most one day since its two charged intervals are disjoint. The second return's extra delay is $D_3-D_2=1-\mathbf 1_{x\ge x_{n-1}}-\mathbf 1_{x\ge a}\le1$, covered by its base gap $N-1$. For a moving label these formulas apply when its three column indices stay on the same side of every cut, as enforced below. The special visits are $A_0:(1,2,N+2)$ and $C_0:(N+1,2N+2,3N)$. In particular $C_0$'s first return has length $N+1$, allowed by its positive offset.

## Filling the ordinary positions

Fix $W+3$ ordinary labels with positive offsets at the right end of the three permutations. This suffix fits wholly after $a$ and tolerates the one extra day on its first return. It meets its own first deadlines, and every earlier ordinary first visit is by $N-W$. Partition the remaining columns at $x_0,\ldots,x_n,a$ and at the fixed suffix. Keep every genuine symbol within the same component in the three rows. On the charged components within $[x_0,x_n)\cup[a,1]$ use the per-step rank bound $s_i-1$ and elsewhere use $s_i$. The delay formulas above then check both physical returns even when the ordinary labels move.

The charged length in units of $N$ is $x_n-x_0+1-a=\sum_{i\le n}b_i+\beta+r$. Since $r<\Delta$, choose $\beta$ also smaller than half of $\Delta-r$. Removing the fixed suffix and the two special labels costs $O(W)$ positive capacity. By (2) the total capped ordinary allowance minus the number of charged positions is at least a fixed multiple of $N$. Both groups have linear size: the charged group includes most of the last $rN$ columns and the uncharged group includes the first $x_0N+O(1)$. Every component has $\Omega(N/n)$ free positions after rounding and removing the fixed cells.

For clarity, allocate the exact charged count to the largest offsets first. If the complement already has sum at least $\varepsilon N$, the charged tasks can stay stationary: any negative charged allowance would have left only nonpositive offsets in the complement. Otherwise exchange labels toward the complement having the largest offsets, whose total is a positive multiple of $N$ by averaging. Stop when its sum first reaches $\varepsilon N$. A single exchange costs $O(W)$, so for sufficiently small fixed $\varepsilon>0$ both groups now have linear net allowance after charges. In each positive-net group, [sorted proportional sampling](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) allocates the exact interval sizes, with sum error $O(W)$ per interval. Each interval thus either stays stationary or has net $\Omega(N/n)-O(W)$. The [three-permutation rank bound](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) costs only $O(W)$ there, since the positive cap is constant. This is covered by $nW=o(N)$. Filling the three rows by these permutations verifies all first visits and returns.

## Shortening both ordinary return gaps

Under the same ordinary-band, exceptional-count and density hypotheses, it suffices that every coordinatewise limiting profile satisfy
$$
 \sup_{i\ge1}\left(S_i+b_i^*\right)<1,
 \qquad S_i=\sum_{j\le i} b_j^* .
 \tag{4}
$$
In particular the conclusion holds if every such profile satisfies $G_*:=\sum_j b_j^*/(1-b_j^*)<1$. Indeed $S_i\le(1-b_i^*)G_*$ by monotonicity, so $S_i+b_i^*\le1-(1-b_i^*)(1-G_*)$ uniformly. The preceding hypothesis $B+S<1$ implies this reciprocal-sum condition since $G_*\le S/(1-B)$. The formulation (4) also handles some profiles with larger reciprocal sum.

Work on a putative failing subsequence as before. The zero profile is already settled. For a nonzero profile, (4) gives $0<B<1/2$, $S\le1$ and $F=\sup_i(B+S_i+b_i^*-1)<B$. The diagonal selection, the bounded positive caps and (2) therefore still apply: $nW=o(N)$, the capped total ordinary offset is at least $(G_*-o(1))N$, $G_*>0$, and linearly many ordinary labels have positive offset. Take $\max(0,F)<r<B$ and then small fixed $\beta>0$, using the same $x_{-1},x_0,\ldots,x_n$ and $a=1-r$ as in (3). The first waits retain their fixed strict margin, all $x_0,\ldots,x_n$ stay away from the row ends, and neighboring $x_i$ are still at distance at least $\beta/n$. We now allow $a$ to lie before $x_n$.

Move only the first task's final date from $1+a$ to $1+a'$ in row two, with $a'\in[a-2\zeta,a-\zeta]$ for a sufficiently small fixed $\zeta>0$. This shortens its final gap. We still have $a'>x_0$ by a fixed amount because $a-x_0=1-b_1-\beta$, so its order of visits is preserved. Choose $a'$ at distance at least $\zeta/8$ from $x_n$ and at distance at least $\zeta/(10(n+1))$ from each of $x_0,\ldots,x_n$. Such a point exists in this interval of length $\zeta$: the excluded intervals have total length at most $\zeta/4+\zeta/5$. This choice is possible separately at each $N$. All cuts and endpoints then have the required $\Omega(1/n)$ separation, and the intersection $[x_0,x_n)\cap[a',1]$ is empty or has length at least $\zeta/8$.

If all deadlines are at most $N+1$, apply the [maximum-deadline theorem](../fixed_count/upper_deadline.md). Otherwise the actual ordinary tasks supply a label $P$ of deadline at least $N+2$, since all designated exceptions have deadline at most $N$. Choose two other genuine labels $C_1,C_2$ of positive offset and another genuine label $A$ for days $1,2,3$. Use the [one-day gain on both steps](single_cluster_frame.md#gaining-one-day-of-slack-between-visits) with these labels. The reference dates of $C_1,C_2$ are $(N,2N,3N-1),(N+1,2N+1,3N)$. The remaining $N-3$ columns occupy days $4,\ldots,N-1,N+2$ in row one, $N+3,\ldots,2N-1$ in row two and $2N+2,\ldots,3N-2$ in row three. Fix $P$ at the last column and place a fixed suffix of $W+3$ genuine positive-offset labels there, including $P$. This puts every genuine first visit outside the suffix by $N-W$, every other suffix first visit by $N-1$, and the first visit of $P$ on its allowed day $N+2$. For rank increase $v$ the reference return gaps are each at most $N-1+v$; the last position of row one can only shorten the first return of its fixed occupant.

Round the interior cuts to these columns and do the same insertions and deletions as above with $a'$ replacing $a$. Physical exceptional visits retain $O(1)$-day rounding errors against their $\Omega(N/n)$ margins. The formula for $D_2$ now takes values up to two, and $D_3-D_2=1-\mathbf1_{x\ge x_{n-1}}-\mathbf1_{x\ge a'}\le1$ still holds. For a genuine task confined to the same cut interval throughout, the uniform rank bound $s_i$ is therefore legal everywhere except on the intersection, where $s_i-1$ suffices. The fixed suffix is beyond $x_n,a'$, hence its $D_2$ is one and its $D_3$ zero. The actual $C_1,C_2$ visits are
$$
(N,2N+1,3N-1),\qquad (N+1,2N+2,3N).
$$
Indeed both reference middle visits follow all the row-two changes, gaining one day, and the total changes to rows two and three cancel before their last visits. Each first return has length $N+1$ and each last return has length $N-2$, within their genuine deadlines. The fixed $P$ visits are $N+2,2N,3N-2$. Thus the special and suffix deadlines also hold when $n=1$, in which case the opposite formal row-three operations at $x_0$ cancel as before.

The normalized length of the intersection is
$$
(x_n-a')_+\le (B+S-1)_++2\beta+2\zeta+o(1).
$$
There is fixed capacity to spare: $G_*-(B+S-1)_+\ge\min(G_*,1-B)>0$ since $G_*\ge S$. Choose $\beta,\zeta$ small enough to preserve this margin. Capping and the fixed special and suffix labels lose only $O(W)$ positive capacity in total. If the intersection is present, both it and its complement have linear size and the charged/uncharged assignment above applies; if it is empty, allocate the full positive net directly. Every intervening free interval has $\Omega(N/n)$ positions, so the same exact-size proportional allocation and $O(W)$ rank sweep finish the schedule.

For a strict increase in coverage, take $N=5\cdot2^t$ with designated deficits $2/5$ and $1/(5\cdot2^{j-1})$ for $2\le j\le t+1$, and give $L=\lfloor(N-t-1)/2\rfloor$ ordinary tasks deadline $N+2$ and the rest deadline $N$. All deadlines are integral. The limiting profile has $B+S=1$ but $G_*\le2/3+(1/5)/(1-1/10)=8/9<1$. Relative to the instance with all deadlines $N$, the normalized extra density $N\,\Delta\rho$ of the exceptional tasks is at most $8/9$, while the ordinary labels save $2L/(N+2)\to1$ in the same units. This family therefore satisfies the density hypothesis and the new condition.

## Retiring the fastest task first

In particular, a simpler sufficient condition is
$$
\limsup_{N\to\infty}\sum_{\rm exceptions}(1-e_i/N)<1. \tag{5}
$$
The same conclusion holds if the sum of each coordinatewise limiting profile is strictly less than one. Indeed the frame in the preceding section places its label $A$ on days $1,2,3$. Give these dates to the task of largest deficit $b_1$, and use the chain only for the remaining selected tasks. Its first visit and its gaps are all one day. The ordinary task count in the frame is still correct: if $n$ exceptions remain in the chain, the $N$ symbols comprise the $N-n-1$ genuine ordinary labels (including the absorbed tail), the early task $A$, and $n$ stationary placeholders. If no nonzero limiting deficit remains after the largest, use the [single arbitrary outlier theorem](single_outlier.md); all other deadlines are then $N+o(N)$ uniformly.

To verify the bounds when the residual chain is nonempty, put $S=\sum_j b_j^*<1$. With $B=b_1^*$, its ordered deficits obey
$$
 \sup_{i\ge2}\left(\sum_{j=2}^i b_j^*+b_i^*\right)
 \le S ,
$$
since $b_i^*\le B$. These are precisely the inequalities (4) for the labels still requiring chain visits. The same slowly growing cutoff gives $nW=o(N)$. In the reciprocal tangent, the early task contributes its full positive excess $N/e_1-1$ in addition to the excess of the chain, so the lower bound on the genuine ordinary displacement used above still holds. Since all exceptional deadlines are bounded below by a fixed multiple of $N$ on this subsequence, the same positive cap applies. If needed $P,C_1,C_2$ are chosen from the ordinary labels exactly as before. No other part of the construction uses the identity or deadline of $A$. This proves (5), including cases with a single large deficit and infinitely many smaller nonzero limiting deficits.
