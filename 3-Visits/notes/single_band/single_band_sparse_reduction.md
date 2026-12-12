# A structural reduction for one populated band with sparse exceptional deadlines

Let $g\to\infty$. Suppose $m\ge\beta g$ ordinary tasks have integer deadlines $g\pm w$ with $w=o(g)$, where $\beta>0$ is fixed. Add $q=o(g)$ tasks of arbitrary deadlines, assume density at most one, and let the global minimum deadline tend to infinity. On a reduced counterexample sequence, each fixed relative neighborhood of one contains all but boundedly many deadline ratios $d_i/g$. In a limiting profile only finitely many ratios can exceed one and the deviations below one are summable.

## Reducing the range of exceptional deadlines

Remove the $k$ exceptional labels of deadline at most $g/4$ and the labels of deadline at least $4g$. The ordinary density is at least $m/(g+w)\ge\beta/2$ for large $g$. Hence the low-deadline group alone has density at most $1-\beta/2$ and its minimum tends to infinity if it is nonempty. The [large-minimum density bound](../large_minimum/logarithmic_concentration.md) schedules this group; compact its schedule to the first $3k$ days. In the remaining instance shorten every deadline by $3k$. All retained deadlines are at least $g/5$ eventually. Before shortening,
$$
g\sum_{\rm retained}\frac1{d_i^2}\le1+o(1).
$$
Indeed on original ordinary labels $g/d_i=1+o(1)$ uniformly and their density is at most one. The retained additional labels contribute $O(q/g)=o(1)$ to the displayed sum. Thus the total density increase upon shortening is at most $(3+o(1))k/g$, whereas the removed low-deadline labels had density at least $4k/g$. The new density is at most one, including when $k=0$. The ordinary width remains $o(g)$. Prepending the low-deadline schedule preserves first and return bounds, and the removed late labels may be appended because the entire compacted word has length $3(m+q)\le3g+o(g)<4g$. We may therefore work with all exceptional deadlines in $[cg,Bg]$ for fixed $0<c<B$ (for example $c=1/5$, $B=4$).

Below write $m,q$ and $d_i$ for this reduced instance. On a counterexample sequence $m/g\to1$. Otherwise pass to a subsequence with $m$ below $g$ by a fixed fraction, put all $q$ exceptional triples first in $3q<cg$ days, and follow them by three identical rounds of the $m$ genuine tasks. The largest first wait of those tasks is then at most $m+3q<g-w$, and their return gaps are $m$. Density already gives $m\le g+o(g)$.

## Reclassifying at a fixed positive distance

Write $R_g(\theta)$ for the additional tasks with $|d_i/g-1|>\theta$ and $s=|R_g(\theta)|$. There is a fixed $\theta_0>0$ such that for every fixed $0<\theta<\theta_0$ the following holds. Suppose, along a counterexample subsequence, $s\to\infty$. For every fixed $v>0$,
$$
\min_{T\in\mathcal T}
\frac{\#\{i\in R_g(\theta):\operatorname{dist}(d_i/g,T)\ge v\}}{s}\ \longrightarrow\ 0,
\qquad
\mathcal T=\bigl\{\{1/3,1/2\},\{2/3,2\},\{3/2,3\}\bigr\}.
\tag{1}
$$

To see this, suppose that on a subsequence each of the three pairs has at least $\delta s$ outliers at distance at least $v$ for fixed $\delta>0$. Those labels are separated from the corresponding three-element set $T\cup\{1\}$ by at least $\min(v,\theta)$. Reclassify all the $q-s$ additional labels outside $R_g(\theta)$ as ordinary. Transfer $s$ labels from the **original** ordinary band to the reservation problem alongside $R_g(\theta)$, giving a set $X$ of $2s$ labels and density $p=\sum_{i\in X}1/d_i$. Use window size $P=\lceil g+w\rceil$ based on the original band. The [one-anchor price estimate and its integral rounding](../binary_bands/off_resonance_outliers.md#the-shared-price-distribution-restricts-the-compatible-ratios) concern only $X$ and $P$, whose transferred anchors have ratios tending uniformly to one. They give distinct valid dates for $X$, a vacant initial block of $6s$ days, a first $P$-day window with at most $I$ reservations and every $P$-day window with at most $J$ reservations, where for some fixed $\xi>0$
$$
0\le I\le J\le6s,\qquad (I+2J)/3\le gp-\xi s.
$$
The constant may depend on $\theta,v,\delta,c,B$. Retire $r=\lfloor(J-I)/3\rfloor$ more genuine ordinary labels in the first $3r$ days. There are enough genuine labels since $m/g\to1$ and $s=o(g)$.

After removing the reservations and retirements, tighten the remaining genuine ordinary deadlines $d$ to $d-J$. Their first windows have length at most $P$ and lose at most $3r+I\le J$ days, and later return windows after the retirements lose at most $J$ days. Tighten each newly reclassified label to $d-2J$. Taking $\theta_0<1/4$ ensures $d\le2P$. Its initial window then loses at most $3r+I+J\le2J$ days and any subsequent window at most $2J$ days. Thus a schedule at the tightened deadlines lifts to the original calendar.

The genuine ordinary labels incur density inflation at most $(J/g)(1+o(1))$, because $d=g+o(g)$ there and their density is at most one. The additional cost over **all** $q-s$ reclassified labels is $O(qJ/g^2)=o(s/g)$, using their fixed positive lower bound and $J=O(s)$. This estimate avoids a term of order $\theta s/g$ even though $\theta$ was chosen before the saving $\xi$. The $r$ early retirements free density at least $r/(g+w)$. Hence the tightened density is at most
$$
1-p+(J-r+o(s))/g
\le 1-p+((I+2J)/3+1+o(s))/g\le1
$$
for sufficiently large $g$. Its task count is $m'=m+q-2s-r=g+o(g)$. Every tightened deadline differs from $m'$ by at most $\theta g+o(g)$. For example choose $\theta_0=10^{-7}$. With $W'$ the ceiling of the maximum of these differences in absolute value, enlarged to at least one, we have $m'\ge2{,}000{,}000W'$ eventually. The [single-band theorem at fixed relative width](single_cluster_frame.md#width-proportional-to-the-number-of-tasks) supplies a schedule. This contradiction proves (1).

If the number outside some fixed neighborhood of one is unbounded, pass to a subsequence on which that count tends to infinity. For each successively smaller fixed $\theta>0$, $s\to\infty$ also. Apply (1) at $v\downarrow0$ and let $\theta\downarrow0$ sufficiently slowly on a diagonal. There is an infinite subsequence with the same minimizing pair $T$, since there are only three pairs. We obtain an ordinary band of width $o(g)$ and $s\to\infty$, $s=o(g)$ further labels, of which all but $o(s)$ have distance $o(1)$ from this fixed pair in ratio. The remaining $o(s)$ labels may have arbitrary deadlines in $[cg,Bg]$. For $T=\{1/3,1/2\}$ pass to a subsequence on which the proportion near $1/3$ has a limit. A positive limit gives a growing third-period group whose size dominates the $o(s)$ residual list, so the [third- and half-period construction](single_sparse_thirds_and_halves.md) applies. A zero limit leaves $s-o(s)$ labels near $1/2$. All the remaining labels outside the ordinary band, including those near $1/3$, then fit by the [half-period absorption theorem](../sparse_bands/sparse_half_secondary.md).

For $T=\{2/3,2\}$, the [theorem for two sparse outer bands with arbitrary secondary deadlines](../sparse_bands/sparse_outer_secondary.md) applies with the $s-o(s)$ labels near these two centers as the growing outer population. Their remaining $o(s)$ companions meet its secondary-count condition. This excludes the pair for every split, even when one outer population is empty.

For $T=\{3/2,3\}$ the [sparse slow-pair construction](../sparse_bands/sparse_slow_pair.md) absorbs the remaining $o(s)$ arbitrary labels for every split of the two sparse groups. All three choices for $T$ therefore contradict unschedulability.

## The locally finite alternative

It follows that for each fixed $v>0$ only $O_v(1)$ labels are outside $[(1-v)g,(1+v)g]$. Write $N=m+q$, so $N/g\to1$ on a counterexample sequence. There is a constant $A$ along this sequence with
$$
\#\{i:d_i>N+A\}\le A,\qquad \sum_i(N-d_i)_+\le Ag. \tag{2}
$$
These are bounds on the finite instances, including the genuine ordinary tasks.

For the first bound let $K$ be the largest positive integer for which at least $8K$ labels have $d_i\ge N+8K$, using $K=0$ when there is none. More generally, $K\to\infty$ suffices for a schedule if the number outside each fixed $v$ is $o(K)$. Choose $v_g\to0$ sufficiently slowly so the number $l$ outside the $v_g$ window is $o(K)$ and the remaining deadlines are uniformly $g+o(g)$. There are $N=O(g)$ tasks and $K\le N/8$. Along a subsequence with $l=0$ the pure single-band theorem already applies. Otherwise reserve the $l$ tasks; their density $p_l$ is $O(l/g)$. At least $8K-l\ge3K$ retained tasks still have $d_i\ge N+8K$. Uniformly $d_i=O(g)$, so these tasks have effective periods $(1-p_l)d_i\ge N+8K-O(l)\ge(N-l)+4K$. Their effective density is at most one. Since $K/\log(l+2)\to\infty$, the [single-band sparse reservation criterion](../sparse_bands/sparse_calendar_reservations.md#one-populated-band) constructs the original schedule. In the locally finite case an unbounded $K$ would have a subsequence satisfying this condition. Thus $K$ is bounded, which gives the count assertion in (2) with a large enough $A$.

Density gives $\sum_i(N/d_i-1)\le0$. Each label with $d_i>N+A$ contributes less than one to $\sum_i(1-N/d_i)_+$. Every other positive contribution is at most $A/N$. By the count bound, their total is $O(1)$, and hence $\sum_i(N/d_i-1)_+=O(1)$. For $d_i<N$ one has $N-d_i=d_i(N/d_i-1)\le N(N/d_i-1)$. Summing gives the second bound in (2).

If $q\to\infty$, list the exceptional labels by nonincreasing $|d_i/g-1|$. Pass to limits $\alpha_j$ at each fixed rank $j$ and let $a_j=|\alpha_j-1|$. Local finiteness makes $a_j\downarrow0$. By (2) only finitely many $\alpha_j>1$ are possible. Applying (2) to any finite list of limiting negative deviations and using $N/g\to1$ gives $\sum_j(1-\alpha_j)_+<\infty$. Thus
$$
\sum_{j\ge1}a_j<\infty,\qquad n a_{n+1}\longrightarrow0.
$$
The last limit follows by summing the $\lfloor n/2\rfloor$ terms immediately before $a_{n+1}$. If only finitely many $a_j$ are positive, all labels after a fixed cutoff join a single ordinary band of width $o(g)$, leaving a bounded exception list. If infinitely many are positive, only finitely many lie above one, and the rest approach one from below with summable deviations. Choose a cutoff $n\to\infty$ sufficiently slowly so $n^2=o(g)$, $n|N/g-1|=o(1)$, the original ordinary width is $o(g/n)$, all retained deviations are at most $a_{n+1}+1/n^2$ in ratio, and $\max_{j\le n}|d_j/g-\alpha_j|=o(1/n)$. These hold by imposing the corresponding fixed-$n$ limits before increasing $n$. The remaining ordinary offsets from $N$ then have width $W=o(g/n)$ and still satisfy (2).

If a proposed construction gives the first $n$ exceptional tasks $J_n$ ordinary placeholders with bounded total gain $\sum_{j\le n}1/\alpha_j-J_n=O(1)$, the new count center is $N'=N-n+J_n=N+O(1)$. Indeed the ratios are bounded below and $\sum_j|1/\alpha_j-1|<\infty$. The upper cap therefore changes by only $O(1)$, and enforcing it loses at most $O(W)$ in all from the bounded number of exceptional positive offsets. The [carry construction](single_band_carries.md) uses these bounds to schedule every profile with infinitely many $\alpha_j<1$ and no $\alpha_j>1$, for any finite sum of deficits. The [fixed slow-task theorem](fixed_slow_carry.md) also covers every such infinite profile alongside the finitely many $\alpha_j>1$. Hence only finitely many limiting ratios can differ from one on the reduced counterexample sequence. If there are $B$ of them, the deviation at rank $B+1$ tends to zero and bounds all later deviations. Deleting the first $B$ labels therefore leaves deadlines uniformly $N+o(N)$; $B$ can depend on the chosen sequence. The [bounded-exception construction](bounded_arbitrary_exceptions.md) excludes this last case.
