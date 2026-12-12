# How far can two populated deadlines depart from an exact ratio?

Fix $\sigma>0$. Two groups of ordinary tasks have deadlines $d\le f$ and counts $a,b$. Each contributes density at least $\sigma$. A further $k\ge1$ tasks share a deadline $e$. Assume total density at most 1. The lower bounds on scale used below depend only on $\sigma$.

**Theorem.** If $d$ is sufficiently large and the instance is infeasible, then $e>d/3$ and there exists
$$
 r\in\{1,3/2,2,3\},\qquad 0<|f-rd|\le C_\sigma .
$$
Thus for every fixed integer ratio $p:q$, taking $d=pg,f=qg$ gives feasibility for all sufficiently large $g$, with arbitrary third deadline and multiplicity. Two deadlines approaching a fixed ratio with a discrepancy of a few days require a separate argument.

**A very short third deadline.** If $e\le d/3$, cycle the exceptional class three times first. The ordinary classes are nonempty, so $k<e$ and hence $3k<d$. After tightening both ordinary deadlines by $3k$, the density is at most
$$
  (1-k/e)\frac d{d-3k}\le1 .
$$
Append a schedule from the [two virtual clocks](../fixed_count/upper_deadline.md). Henceforth the minimum deadline is at least $d/3$.

**Bounding the discrepancy.** Apply [price concentration on the actual dates](../large_minimum/harmonic_concentration.md#error-in-days-for-a-fixed-number-of-distinct-deadlines) to the three deadlines. In a counterexample there is a common scale $L$ such that the two ordinary deadlines satisfy
$$
 d/L=u+O_\sigma(1/d),\qquad f/L=v+O_\sigma(1/d),
$$
where $u,v$ both belong to $\{1,2\}$ or both belong to $\{1,3/2,3\}$. Indeed, each ordinary class contributes density at least $\sigma$, whereas the weighted sum of the truncated distances is only $O(1/d)$. Thus $L$ is of the same order as $d$ and $f-(v/u)d=O_\sigma(1)$. Since $f\ge d$ and distinct labels are separated by a fixed gap, for sufficiently large scales $v/u\in\{1,3/2,2,3\}$. The bounded error intervals for distinct ratios are then disjoint.

**Ruling out exact alignment.** When $f=d$ there are only two distinct deadlines. If $f=qd$ with $q=2$ or $3$, and $k/e\le\sigma/q$, then $fk/e\le\sigma d\le d-a$, using $b/f\ge\sigma$ in the last step. Since $d-a$ is an integer, $\lceil fk/e\rceil\le d-a$. The [evenly spaced reserved phases](../two_three/two_three_exchange.md) give an infinite schedule. Keep the first three visits to each task. If $k/e>\sigma/q$, all three classes have density bounded below by a positive constant and the minimum deadline is at least $d/3$. The [positive-density class theorem](../counterexamples/rare_deadline_class.md) gives feasibility.

If $f=3d/2$, write $d=2g,f=3g$. When $4k\le\min(a,b)$, the [four small schedules](../two_three/sparse_exact_two_three.md) give a construction directly. Otherwise $k>\sigma g/2$. If $e\ge3(a+b)+k$, schedule the ordinary tasks first, then cycle the exceptional class three times. Otherwise $e<9g+k$, so $k/e>\sigma/(18+\sigma)$, and the positive-density class theorem applies again. This excludes all zero-discrepancy cases.

If $d=pg,f=qg$ has a fixed ratio different from all those listed above, $|f-rd|=|q-rp|g$ tends to infinity for each $r$. This also rules out a counterexample.

**Excluding entire neighborhoods of two ratios.** For each fixed discrepancy bound, if $|3d-2f|$ or $|3d-f|$ is within that bound, apply the [nine-row 2-to-3 schedule](../two_three/two_three_nine_rows.md) or the [1-to-3 reserved dates](../harmonic/ternary_rare.md), respectively. Both constructions require only that the two multiplicities exceed a constant times the sum of $k$ and the discrepancy. If this fails, $k$ is at least a fixed positive fraction of $d$. If $e\ge3(a+b)+k$, schedule the ordinary classes first. Otherwise $e<3(a+b)+k=O(d)+k$, so the third class also has positive density bounded away from zero, and the positive-density theorem rules it out. Thus with both ordinary densities bounded below, a sufficiently large three-deadline counterexample must satisfy
$$
 0<f-d\le C_\sigma\quad\text{or}\quad 0<|f-2d|\le C_\sigma .
$$
For a single task in the third class, the [linear bound on ordinary deadline span](../single_band/single_outlier.md) also excludes the first case, since there are at least $\sigma d$ ordinary tasks.

With one exception the [one-day offset schedule](../harmonic/near_harmonic_outlier.md) also excludes $|f-2d|=1$. For any given third multiplicity $k$ and lower density bound $\sigma$ on each ordinary class, a [three-row scan and a quadratic inequality](binary_rare_decision.md) give a terminating decision algorithm with unbounded deadlines.
