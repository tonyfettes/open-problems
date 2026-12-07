# Offsets accumulating at the two binary periods

Take $m,b\ge\eta g$ ordinary tasks in the two uniform bands $g+o(g)$ and $2g+o(g)$, and $q=o(g)$ further deadlines, all at least $cg$ for a fixed $c>0$. Assume total density at most one. Assign the further deadlines to the nearest of $g,2g$, breaking ties arbitrarily. Give a task in the first enlarged group weight $j_i=2$ and one in the second weight $j_i=1$. Write $M,N$ for these enlarged counts and $H=2M+N$, so the associated count center is $H/j_i$. For $v>0$ let $L_g(v)$ be the number of tasks with $|e_i-2g/j_i|>vg$. This counts ordinary tasks as well, though none contribute for fixed $v$ and sufficiently large $g$.

Let $K$ be the largest positive integer for which at least $40K$ tasks in *one* group have $e_i-H/j_i\ge 80K$, taking $K=0$ if there is none. The following two statements hold.

1. If $K\to\infty$ and $L_g(v)=o(K)$ for every fixed $v>0$, all sufficiently late instances have three visits. The deadlines need no common upper bound.
2. Suppose $L_g(v)=O_v(1)$ for every fixed $v>0$. On any sequence of counterexamples there is a fixed constant $C$ such that all but at most $C$ tasks satisfy $e_i\le H/j_i+C$, and
   $$\sum_i (H/j_i-e_i)_+\le Cg.$$
   Consequently in any limiting multiset of normalized macroscopic deviations from the two centers, only finitely many can be positive, and the magnitudes of all negative deviations are summable, counting multiplicity.

In particular the criterion covers the hierarchy $1+2^{-j}$, $1\le j\le q\to\infty$, which survives the [empirical concentration test](off_resonance_outliers.md#moving-outliers-into-the-two-ordinary-bands). It also excludes a nonsummable hierarchy approaching a center from below, such as $1-1/j$ for $j\ge3$, in combination with any other tasks satisfying the local count assumption of statement 2. A summable negative hierarchy such as $1-2^{-j}$ is not decided by this criterion alone.

## Reserving the tasks with the largest deviations

Ordinary density gives $H\le2g+o(g)$ because the original ordinary weighted count is at most $(2g+o(g))$ times the ordinary density, and the remaining weights sum to $O(q)$. If $H/(2g)$ stays below one by a fixed margin on a subsequence, finish all $q$ original additional jobs in the first $3q$ days and use fixed ordinary periods $p,2p$ with $p=m+\lceil b/2\rceil$. The ordinary deadlines have linear margin, so three visits fit for every task. Thus for a hypothetical counterexample sequence $H/(2g)\to1$.

Under statement 1 choose $v_g\to0$ sufficiently slowly that $l=L_g(v_g)=o(K)$. This follows by diagonalizing the assumptions at $v=1,1/2,1/3,\ldots$. The total task count is $O(g)$, since the original ordinary bands have $O(g)$ members by density, so $K=O(g)$ and $3l=o(g)$. Finish all $l$ selected tasks in the first $3l$ days. Their deadlines all exceed $3l$ eventually. The retained ideal deadlines have density at most one and widths $v_g g=o(g)$. Their ordinary count center $H'\le H$ can only decrease. At least $40K-l\ge20K$ tasks in the previously qualifying group still exceed $H'/j_i+80K$. With $h'=\lfloor H'/2\rfloor$, these exceed the required ideal bounds $h'+40K$ or $H'+40K$. Each group still contains $\Omega(g)$ tasks.

Apply the [two-band additive tightening theorem](binary_sublinear_width.md#additive-tightening-when-many-tasks-have-long-deadlines) with $k_*=K$ and $B=\max(1,3l)=o(K)$. The resulting ordinary schedule tolerates the $3l$ preceding days in every first deadline, and its returns satisfy the original deadlines. This proves statement 1.

## Deriving the restriction on negative offsets

Under statement 2 a counterexample sequence must have bounded $K$. Otherwise a subsequence with $K\to\infty$ satisfies statement 1. Put $a=\sup K+1$. In each group fewer than $40a$ labels have $e_i-H/j_i\ge80a$, by maximality. All other positive deviations are bounded by $80a$. This proves the count assertion, including tasks whose ratio tends to infinity.

To control the negative side directly, use $\sum_i j_i=H$. Density gives $\sum_i(H/e_i-j_i)\le0$. For $e_i>H/j_i$, the contribution to $\sum_i(j_i-H/e_i)_+$ is at most $j_i\le2$ per exceptional large positive offset. For every remaining positive offset it is at most $j_i(80a)/e_i=O(a/g)$. The number of tasks is $O(g)$, hence $\sum_i(H/e_i-j_i)_+=O(a)$. For $e_i<H/j_i$ one has
$$
H/j_i-e_i=(e_i/j_i)(H/e_i-j_i)\le H(H/e_i-j_i).
$$
Summing proves the asserted $O(g)$ bound. Finally $H/(2g)\to1$ along a counterexample sequence, so every fixed nonzero limiting deviation from the nominal center has the same sign and magnitude as its limiting count-centered deviation. Applying the bounds to arbitrary finite selections and then taking their supremum gives the multiplicity and summability statements without requiring convergence of the total masses.
