# The remaining deadline ratios near two populated binary bands

Suppose, along a sequence of counterexamples, the two original bands $g+o(g),2g+o(g)$ each contain at least $\beta g$ tasks. There are $q=o(g)$ other tasks with $cg\le e_i\le Bg$ for fixed $0<c<B$. Assume that for every fixed $\delta>0$ only boundedly many ratios stay distance at least $\delta$ from $\{1,2\}$. This property has been established for counterexamples in the [fixed-distance reduction](binary_growing_outliers.md#only-finitely-many-outliers-can-stay-a-fixed-distance-away).

## Ordering the outliers

Assign each additional deadline to its nearer center $t_i g$ with $t_i\in\{1,2\}$, breaking ties arbitrarily. Rank them in nonincreasing order of $|e_i/g-t_i|$. The [bounded-exception theorem](binary_bounded_outliers.md) allows us to take $q\to\infty$. By subsequence selection the ratio at each fixed rank $j$ converges to some $\alpha_j$ and its assigned center $t_j$ is constant. Set $a_j=|\alpha_j-t_j|$. The $a_j$ decrease to zero by the assumed bound at every fixed distance. If $a_{n+1}=0$ for some finite $n$, all tasks after that rank can join the ordinary bands of width $o(g)$ and the bounded-exception theorem gives a schedule.

Count all tasks, including the newly assigned ones, with their ordinary weights $2/t_i$, where the original short and long tasks have $t_i=1,2$ as well. Write $H_0$ for this total. Ordinary density gives $H_0\le2g+o(g)$. On a failing sequence $H_0/(2g)\to1$. Otherwise a fixed fractional margin below $2g$ allows the $q$ original outliers to finish in the first $3q$ days, followed by the two original bands in fixed short and long residues.

The [positive-offset criterion](binary_accumulating_outliers.md#reserving-the-tasks-with-the-largest-deviations) implies that all but a bounded number of tasks have $e_i\le t_iH_0/2+C$ for a fixed $C$. Indeed, if the number of tasks beating their count centers by successively larger integer amounts also grew, that criterion would allow all the finitely separated tasks to finish first. Moreover,
$$
 \sum_i(t_iH_0/2-e_i)_+=O(g).
$$
This follows directly from density and the positive-offset count, as shown in the [negative-offset estimate](binary_accumulating_outliers.md#deriving-the-restriction-on-negative-offsets). Thus at most finitely many $\alpha_j$ strictly exceed $t_j$. Any fixed collection with $\alpha_j<t_j$ has total $\sum(t_j-\alpha_j)$ bounded by the same constant, by dividing the last inequality by $g$ and taking its limit. Taking the supremum over finite collections gives
$$
 \sum_{j\ge1}a_j<\infty,\qquad n a_{n+1}\longrightarrow0 .
$$
For the second assertion, the block of about $n/2$ terms immediately preceding $a_{n+1}$ dominates $(n/2)a_{n+1}$ and its sum tends to zero. This argument permits further labels with small individual deviations whose total does not converge to the sum of the limiting deviations.

## Uniformity of the positive caps as the cutoff grows

Keep the first $n$ additional tasks apart and treat the rest as ordinary. At fixed $n$ the limsup of the greatest relative deviation of the retained tasks is at most $a_{n+1}$, including both original bands. Let $n\to\infty$ sufficiently slowly along the sequence that
$$
 n^2=o(g),\qquad n|H_0/(2g)-1|=o(1),\qquad
 \max_{j\le n}|e_j/g-\alpha_j|=o(1/n).
$$
Require also that the retained relative deviation be at most $a_{n+1}+1/n^2$. All these requirements hold by choosing successively large scales for each fixed $n$. They retain both original populations. The absolute offset of any retained ordinary task from its count center $t_iH_0/2$ is then bounded by an integer $W$ with $nW=o(g)$.

For a template with $J_n$ long-task placeholders for the first $n$ labels, the new weighted count $H$ satisfies the exact identity
$$
 H-H_0=J_n-\sum_{j\le n}2/t_j .
$$
If the gain $\sum_{j\le n}2/\alpha_j-J_n$ is bounded, then $|H-H_0|=O(1)$ uniformly, since $|2/\alpha_j-2/t_j|\le C_c a_j$. In particular the ordinary physical offsets from $h=\lfloor H/2\rfloor,H$ still have width $W=o(g/n)$ after increasing $W$ by a constant. The upper cap established at $H_0$ shifts by only a constant. Enforcing this cap loses $O(W)=o(g)$ in total since only a bounded number exceed it. These are the width and capacity bounds used by the [construction of return dates](binary_growing_return_chains.md).
