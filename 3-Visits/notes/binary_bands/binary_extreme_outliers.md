# Removing extreme deadlines from two populated binary bands

Let $g\to\infty$. Two groups of $m,b\ge\eta g$ tasks, for fixed $\eta>0$, have deadlines $g+o(g)$ and $2g+o(g)$, uniformly within each group. There are $q=o(g)$ other tasks of arbitrary deadlines $e_i$. Assume density $\rho\le1$ and minimum deadline tending to infinity.

Write $S=\{i:e_i\le g/3\}$, $L=\{i:e_i\ge7g\}$, $k=|S|$ and $r=q-|S|-|L|$. There is a constant $c_\eta>0$ such that it suffices to schedule a new instance with the same ordinary populations, only the $r$ remaining outliers, all deadlines between $g/4$ and $7g$, and density $\rho'$ satisfying
$$
g(1-\rho')\ge g(1-\rho)
+\sum_{i\in L}g/e_i+\sum_{i\in S}(g/e_i-3)+c_\eta k.\tag{1}
$$
The ordinary deadlines still lie in $g+o(g),2g+o(g)$. In particular the construction works on given instances of growing exceptional count, without assuming minimality of a counterexample.

Let $T$ denote the right side of (1). Every sufficiently late instance is feasible if $T\gg\log(r+2)$. Independently, $T\gg\log\log(g+3)$ suffices irrespective of $r$. For example, a single exceptional deadline $e=o(g/\log\log g)$ guarantees feasibility even if the other $o(g)$ exceptional deadlines are unrestricted. The same conclusion holds if $k\gg\log\log g$.

## Scheduling the removed tasks

The genuine ordinary density is bounded below by a positive constant depending only on $\eta$. Consequently the tasks in $S$ alone have density at most $1-c$ for a fixed $c>0$. Their minimum tends to infinity. The [large-minimum density bound](../large_minimum/logarithmic_concentration.md) gives a schedule of their three visits whenever $S$ is nonempty and $g$ is large. Compact their schedule to exactly $3k$ days.

Delete $S,L$ and subtract $3k$ from every retained deadline. Each retained outlier has original deadline greater than $g/3$, and $3k=o(g)$. Thus every remaining deadline is at least $g/4$ eventually, and the ordinary bands keep their stated centers and sublinear widths. For the original ordinary deadlines $d_i$, uniformity in the two bands gives
$$
g\sum_{\rm ord}\frac1{d_i^2}
=\rho_{\rm ord}-\frac b{4g}+o(1)
\le1-\eta/4+o(1).
$$
Indeed each short task contributes $o(1/g)$ to the difference and each long task contributes $-1/(4g)+o(1/g)$. There are $O(g)$ ordinary tasks by density. The $r$ retained outliers add $O(q/g)=o(1)$ to the normalized sum of squares. Hence the total density inflation from shortening is
$$
\sum_{\rm retained}\left(\frac1{d_i-3k}-\frac1{d_i}\right)
=3k\sum_{\rm retained}\frac{1/d_i^2}{1-3k/d_i}
\le (3-c_\eta)k/g
$$
for large $g$, for example with $c_\eta=\eta/4$. This proves (1), including $k=0$.

Append any schedule at the shortened deadlines to the $3k$-day prefix. The prefix adds at most $3k$ to first waits and does not increase later gaps. Then append three consecutive visits per task of $L$. Density and the ordinary deadline upper bound give $m+b\le2g+o(g)$, hence the entire compacted word has length $3(m+b+q)\le6g+o(g)<7g$. The appended tasks meet their deadlines even at the last date.

## Paying for the remaining outliers

The [sparse reservation theorem with unused density](../sparse_bands/sparse_calendar_reservations.md#an-alternative-condition-using-the-unused-density) applies to the shortened instance, whose remaining outliers all have deadlines at least $g/4$. It gives feasibility if $g(1-\rho')\ge C_\eta\log(r+2)$ with a sufficiently large constant. The logarithm can be replaced by the smaller of this quantity and the number of distinct remaining exceptional deadlines, using the same note's reservation by deadline class. If $r=0$ the pure two-band theorem also applies directly.

For the bound involving only $g$, suppose a sequence of shortened instances still fails. Its minimum and maximum are comparable to $g$. The [logarithmic concentration theorem](../large_minimum/logarithmic_concentration.md) gives a scale $D$ and multipliers from $P=\{1,2\}$ or $P=\{1,3/2,3\}$ such that
$$
\sum_i \frac1{d_i}\min\{1,\min_{p\in P}|\log(d_i/(Dp))|\}
=O(\log g/g)
$$
at the shortened deadlines, denoted here by $d_i$. Thus at most $O((\log g)^2)$ labels lie outside the logarithmic neighborhoods of radius $1/\log g$ of these centers, since each such label contributes at least $1/(7g\log g)$. The populated ordinary groups force centers at $(1+o(1))g$ and $(2+o(1))g$. For if some fixed neighborhood of one of these two ratios omitted all centers along a subsequence, its ordinary group alone would contribute a fixed positive amount to the sum. After passing to a fixed choice of $P$, the only possible additional center is $(2/3+o(1))g$, since $3/2,3$ form the unique pair of multipliers in the three-element set with ratio two.

Enlarge the ordinary bands to include every outlier in the two corresponding neighborhoods. Their new widths remain $o(g)$. If present, let $Q$ count outliers in the third neighborhood. The other exceptional count is $O((\log g)^2)$. A subsequence with $Q/(\log g)^2\to\infty$ would be feasible by the [growing band near $2g/3$ with additional outliers](resonant_secondary_outliers.md), since $Q\le q=o(g)$, the other exceptional count is $o(Q)$ and its minimum is at least $g/4$. There can be no such subsequence. The failing sequence therefore has $Q=O((\log g)^2)$, so in this new presentation its entire exceptional count is $O((\log g)^2)$. Reclassification retains all deadlines and the same density. The sufficient threshold $C_\eta\log(r_{\rm new}+2)$ from sparse reservations is therefore $O(\log\log g)$ in the new presentation. This contradicts $T\gg\log\log(g+3)$ and proves the claim.
