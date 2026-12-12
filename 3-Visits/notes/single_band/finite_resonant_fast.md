# Finite resonant groups of faster tasks

**Theorem.** Let the density be at most one, and let the number $h$ of ordinary tasks tend to infinity. Their deadlines are uniformly $h+o(h)$. The remaining tasks form fixed groups of sizes $m_j$, with deadline ratios tending to distinct limits $\alpha_j\in[1/2,1)$ in units of $h$. Suppose each $J_j=m_j/\alpha_j$ is an integer. Every sufficiently late instance admits three visits.

These groups arise when the finite faster-task carry calculation has zero surplus at every strict increase of the limiting deadline, including the final increase to one. A group starting and ending at phase zero satisfies $m_j(1-\alpha_j)=C_j\alpha_j$, where $C_j$ is its number of extra columns. The same identity holds for a first group with a split root: its initial phase $1-\alpha_1$ accounts for the root, and the other $m_1-1$ tasks complete the group. A first group of ratio $1/2$ already has integral reciprocal weight. [Carry identity](single_band_carries.md#the-phases-and-their-cost)

Write $J=\sum_jJ_j$ and $D=h+J$. If there is a single group with $J_j-m_j=1$, its total relative deficit is $m_j(1-\alpha_j)=\alpha_j<1$, so the [finite sum-below-one theorem](single_band_accumulating_fast.md#retiring-the-fastest-task-first) applies. The empty list follows from the [ordinary one-band theorem](single_cluster_frame.md).

## Two return windows

For a group write $m=m_j$, $K=J_j$ and $\alpha=m/K$. Choose $0<a\le1/K$. On the two-sided regular grid of spacing $1/K$, take just the dates
$$
             a+n/K,\qquad 0\le n<3m,
$$
assigning label $n\bmod m$. Each unit window contains at most $K$ visits. These dates are in units of $h$.

Choose one active group with $a+\alpha<1$. Move the three visits of label zero, originally at $a,a+\alpha,a+2\alpha$, to the first three physical days, before every ordinary first visit. Every unit window of the two-sided grid contains exactly $K$ points, and at least one of them has index divisible by $m$, since these points are spaced by $\alpha<1$. The retained visits of the active group omit this entire residue class. Consequently both $(s,1+s]$ and $(1+s,2+s]$ contain at most $K-1$ active visits for $0<s<1$. The three initial visits precede the lower endpoints. Summing over all groups bounds both windows by $J-1$.

## The end of the first row

A grid with $0<a<1/K$ has $K$ visits strictly before one. Retiring the active root increases that count by one because $a+\alpha<1<a+2\alpha$. A grid with $a=1/K$ supplies one visit exactly at one and has only $K-1$ strictly before it. Put this boundary visit **after every ordinary first visit**. If the boundary visit survives retirement, the final number of exceptional visits preceding the last ordinary first visit is $J$, giving physical day $D$ for that ordinary visit.

With multiple groups, use a nonactive group with $\alpha>1/2$ to supply the boundary visit. This is possible since the limiting ratios are distinct: if there is a half-period group choose it as the active group. Choose the other grid origins in their open intervals, with the active origin also below $1-\alpha$, so different groups have disjoint sets of phases modulo one. With a single group of ratio above $1/2$, the case still to handle has $K-m\ge2$. Taking $a=1/K$ gives $a+\alpha<1$, and the visit at one belongs to a label other than the retired root. Its index $K-1$ lies strictly between $m$ and $2m$.

To make the fast deadlines strict, replace the dates $f,f+\alpha,f+2\alpha$ of each nonroot, nonboundary label by $f-\varepsilon,f+\alpha-2\varepsilon,f+2\alpha-3\varepsilon$, using sufficiently small fixed $\varepsilon>0$. Originally $0<f\le\alpha$. For the boundary label use $1-\alpha+\varepsilon,1,1+\alpha-\varepsilon$ instead, since $1-\alpha<\alpha$. These choices leave fixed normalized margins in the first and return inequalities. Preserve the side of the first-row boundary for all dates originally different from one.

## When the only group has ratio one half

Here $m\ge2$, $K=2m$ and $D=h+2m$. If an ordinary deadline is at least $D+1$, take $0<a<1/K$ and put that ordinary label last. The last ordinary first date is at most $D+1$, and every preceding one is at most $D$.

Otherwise every ordinary deadline is at most $D$. Density gives
$$
       \sum_{\rm fast}\frac1e \ \le\ 1-\frac hD=\frac{2m}{D}.
$$
If every fast task has $2e<D+1$, this inequality forces $D$ even, all fast deadlines equal to $D/2$, and every ordinary deadline equal to $D$. In a cycle of $D$ positions give each fast task two positions a half-cycle apart, and each ordinary task one of the other positions. Keep the first three appearances of each task and delete idle days.

In every other case choose a fast label with $2e_*\ge D+1$ to own the boundary visit. Set $a=1/(2m)$. The boundary label's visits have ideal dates $1/2,1,3/2$. Its label is $m-1$, distinct from the retired root. Put its first visit on physical day $\lfloor(D+1)/2\rfloor$, its second immediately after the last ordinary first visit on day $D+1$, and its third at normalized time $3/2-\varepsilon$. The first day and the first return are at most $\lceil(D+1)/2\rceil\le e_*$. The last return has a fixed normalized margin. Pin the first visit by subtracting the number of earlier exceptional insertions from its specified day to determine its place among the ordinary ranks. This changes the rounded midpoint by only $O(1)$, and no other first-row grid point lies in its small neighborhood. Shorten the other nonroot triples as above.

## Ordinary ranks and physical dates

Use three rows of $h$ ordinary ranks each. Insert a visit at an interior phase just after its rounded rank in the corresponding row. The boundary visit follows the last ordinary rank of row one. The unmodified gap between ranks $i,j$ in successive rows is $h+j-i$. Its change is the number of intervening exceptional visits.

Take disjoint fixed neighborhoods of the distinct unperturbed grid phases, of total length less than $1/2$, treating the two ends of a row as separate one-sided intervals. Choose all perturbations small enough to stay in their neighborhoods. Outside them, two ranks in the same component incur at most $J-1$ extra days on either return. Inside one neighborhood they incur at most $J$, even if their ranks straddle a perturbed insertion. At each end of the unperturbed window only one grid point can change inclusion. The largest count for both ranks in the neighborhood is at most the count immediately to its left plus one: the upper endpoint can include one new point, and the lower one need exclude no new point. In the initial one-sided neighborhood use the right-hand baseline, allowing the lower endpoint to retain one point. The three initial visits always precede all ordinary ranks. This argument allows the $O(1)$ modification of the exact midpoint in the half-period case. All other physical exceptional dates differ from their prescribed phases times $h$ by $O(1)$, since the number of insertions is fixed.

Write $z_i=d_i-h$ for ordinary tasks and $W=o(h)$ for a bound on $|z_i|$. Density and $1/d_i\ge1/h-z_i/h^2$ give
$$
       \sum_{\rm ordinary}z_i\ \ge\ h\sum_{\rm fast}h/e
                              \ =\ (J+o(1))h.
$$
On a hypothetical failing subsequence the [positive-offset bound](single_band_sparse_reduction.md#the-locally-finite-alternative) permits a fixed upper cap on these offsets at a loss of $O(W)$, since the task count differs from $h$ by a constant. Take the cap above $J+1$. By integrality a positive fraction of ordinary labels then have offset at least $J$. Fix a suffix of $\lceil W\rceil+J+4$ such labels at the same ranks in each row. In the half-period case requiring a deadline of $D+1$, choose that label for the final rank. These labels meet both returns and their first deadlines. Every other ordinary first date is at most $h-W$.

The two charges on the remaining ranks are $J-1$ and $J$. After paying them the capped offsets still have a net sum bounded below by a fixed positive multiple of $h$, because the higher charge occupies less than half the row. Subtract $J-1$ from the capped offsets and apply the [charged and uncharged allocation](single_band_accumulating_fast.md#filling-the-ordinary-positions). In each group the labels can stay stationary or have positive linear net displacement after its charge. Divide a moving group among its finitely many interval components in their exact sizes with sum error $O(W)$ per component. Each component has fixed positive limiting length and enough net displacement for the [three-permutation rank bound](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations). These permutations keep each label in its component, so both return-window estimates apply. This gives all three visits.

The [standalone checker](../../scripts/large_minimum/check_finite_resonant_fast.py) verifies the two window counts on rational grids and replays complete integer schedules, including odd and even values of D at the half-period boundary. Run it with Python 3 from the repository root.

~~~sh
python3 -B 3-Visits/scripts/large_minimum/check_finite_resonant_fast.py
~~~
