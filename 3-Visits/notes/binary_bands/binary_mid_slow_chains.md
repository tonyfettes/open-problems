# Bounded exceptional tasks above the shorter binary period

Let two populated groups of integer deadlines be uniformly $g+o(g)$ and $2g+o(g)$, with at least $\eta g$ members each for fixed $\eta>0$ and $g\to\infty$. Add a bounded number of tasks whose limiting deadline ratios $\alpha=e/g$ belong to $(1,3/2]$ or $(2,3]$. At density at most one all sufficiently late instances have three visits. Ratios here and below denote limits along a subsequence. The [middle-row and tail theorem](binary_midpoint_outliers.md) adds any bounded number of tasks with ratios in $(3/2,2)$ or $(3,\infty]$, or in $[c,2/3]$ for fixed $c>0$, as detailed below. Ratios $1,2$ can join the two original groups.

## Assigning the exceptional visits

Call the two intermediate ranges $B,C$, respectively. For each task put
$$
(J,p)=(2,2\alpha-2)\quad(B),\qquad (J,p)=(1,\alpha-2)\quad(C),\qquad f=p/\alpha=J-2/\alpha .
$$
In both ranges $0<p\le1$. Order the tasks by nonincreasing $\alpha$. The construction fixes a bounded number $Q$ of additional long-task placeholders in the [binary rows](binary_sublinear_width.md). An $X$ placeholder supplies a day at phase $y$ in row one and a day at phase $2+y$ in row three. A $Y$ placeholder supplies a day in row two. Phases are in units of the row scale $h=\lfloor H/2\rfloor$, where $H=2m+b+Q$ for the genuine ordinary counts $m,b$. Rows one through three have phases $[0,1],[1,2],[2,3]$ up to $o(1)$. The tail permits a bounded number of additional visits at phase $3+o(1)$.

Start a chain at $y=0$. A positive $y$ denotes an $X$ placeholder supplying its row-one date to the current task and its row-three date to the previous task. At the start this placeholder is omitted. At a regular step a $B$ task has dates $y,s,2+x$, where $1<s<2$ is a $Y$ position. A $C$ task has dates $y,2+x,3$. At a chain start discard the putative day zero and add one tail visit, giving $s,2+x,3$ or $2+x,3,3$. Distinct visits written at phase $3$ occupy distinct days. Set the ideal output phase by the following rule.

* If $y+p\le1$, continue with $x=y+p$. The next task's $X$ will supply the day at $2+x$.
* If $1<y+p\le\alpha$, close the chain. Give the task its pending visit in the tail at phase $3$, using the regular-step formulas with $x=1$. Start the next chain at zero.
* If $y+p>\alpha$, continue with $x=y+p-\alpha$. Only $B$ allows this case, since $y+p\le2<\alpha$ for $C$. Use dates $y,2+x,3$, omitting the $Y$ placeholder. Here $0<x<1$ and $y>0$.

After the last job, if its chain is still open with output $t$, insert its pending visit in row three at phase $2+t$. All following dates in that row then gain one day. No other change to a row length is needed.

All these operations can be performed with strict margins at the limiting exceptional deadlines. Keep each continued output slightly below its stated maximum computed from the already perturbed input. Finitely many choices give actual limiting coordinates arbitrarily close to the original ones, positive and strictly below one even at an ideal output of one. The cheap step had strictly positive ideal output and the closing step had $y+p>1$, so both remain available. At a regular $B$ step there is a middle position satisfying
$$
\max(1,2+x-\alpha)<s<\min(2,y+\alpha).
$$
This follows from $x<y+p$, $\alpha>1$, $y\ge0$ and $x\le1$. At a starting step the upper bound includes $s<\alpha$. A regular $C$ has $2+x<y+\alpha$ and a cheap $B$ has the same strict inequality by its definition. Any subsequent gap from $2+x$ to the tail is at most $1+o(1)$ in row units. A finite perturbation within these strict choices also makes distinct prescribed columns distinct in the limit, except for the deliberate use of one $X$ in two rows. This leaves a positive distance from both ends of each ordinary row.

## The displacement budget

Let $K$ be the number of closings plus the number of cheap steps, and let $t=0$ if the last chain closed. Write $F=\sum f_i$. Each chain start saves one $X$ and each cheap step saves one $Y$, so
$$
Q=\sum J_i-K-\mathbf 1_{t>0},\qquad G=\sum 2/\alpha_i-Q=K+\mathbf 1_{t>0}-F.
$$
For each ideal step write $y_i$ for its input and $y_{i+1}$ for its output, using zero after a closing. With $k_i=1$ for a closing or cheap step and zero otherwise,
$$
p_i\le y_{i+1}-y_i+\alpha_i k_i.
$$
Equality holds on every step except possibly a closing. Since $1/\alpha_i$ is nondecreasing and $y_1=0$, summation by parts gives
$$
F\le K+\sum_i (y_{i+1}-y_i)/\alpha_i\le K+t/\alpha_{\rm last}.
$$
If $t>0$ this gives $G>1-t$. Small strict perturbations preserve this margin. If $t=0$ we have $G\ge0$ and every row-three date comes from an existing slot.

For clarity, the ordinary construction in the strict cases is the [one-inserted-day argument](binary_one_arbitrary_outlier.md#source-selection-and-displacement-capacity). Put $\epsilon=H-2h$, $s_i=d_i-h$, $z_i=f_i-H$, with zero offsets for placeholders. The density assumption gives $H\le2g+o(g)$. If $h/g$ stays below one by a fixed margin, use the fixed-period construction after performing the bounded exceptional visits at the beginning. Otherwise $h/g\to1$. All offsets are bounded by $W=o(g)$, and tangency of the two ordinary reciprocal sums yields
$$
2\sum s_i+\tfrac12\sum z_i\ge\epsilon m+\frac H2\sum_{\rm exceptional}(H/e_i-j_i)=\epsilon m+Gg+o(g),
$$
where $j_i$ counts the placeholders used by task $i$. The one-inserted-day argument uses only that the tangent gain strictly exceeds the normalized length of the affected set, here the one suffix or the empty set. It permits boundedly many prescribed interior $X$ and $Y$ cells. Put every required $X$ in a stationary column, and supply prescribed $Y$ cells by the genuine holders in that argument. All swaps and blocks cost $O(W)$ when the positive-offset scale is bounded. An unbounded scale already schedules the actual exceptional list by [sparse reservation](../sparse_bands/sparse_calendar_reservations.md#when-ordinary-tasks-can-pay-the-rounding-error). The finitely many mutually separated cuts leave macroscopic intervals. Allocate the affected and unaffected symbols and split each group by sorted proportional sampling as there. Enlarge the endpoint guards by three times the bounded exceptional count plus four. The tail insertions follow the early genuine $Y$ returns, giving all later $Y$ their required margin. The final genuine $X,Y$ gaps and the late long-source returns have linear margin. Suppress the unused placeholder dates after checking bounds.

The auxiliary ranges in the statement may be handled at the same time by the [middle-row and tail construction](binary_midpoint_outliers.md). Use three early $X$ placeholders for ratios in $[c,2/3]$, one middle $Y$ for $(3/2,2)$, and none for ratios above $3$. Their contributions to $G$ are nonnegative. They add finitely many interior cuts and tail visits and do not insert a day within row three. Unbounded ratios may be appended at the end. It remains to handle $G=0$ with no row-three insertion.

## Zero gain and the ordinary source

When $t=0$ and $G=0$, the tangent lower bound is $\epsilon m-o(g)$. If the ordinary tasks supply either binary source, the [bounded faster-exception argument](resonant_bounded_outliers.md#when-ordinary-tasks-can-supply-the-early-and-late-visits) constructs the unchanged rows with a net surplus $\Omega(gk)$ at source size $k\ge1$. The prescribed $X$ positions can be fixed at constant-separated columns. A prescribed $Y$ in endpoint case 1 uses the block of positive real donors in the middle-row construction. In case 2 or 3 its genuine fixed $X$ can be chosen from the qualifying labels there. The cost $O(k(W+1))$ for finitely many such blocks is $o(gk)$. Genuine $Y$ are guarded for the tail insertions as in that construction. Hence suppose no genuine source exists. The [no-source deduction](resonant_bounded_outliers.md#when-neither-pattern-is-available-from-genuine-tasks) gives $\epsilon=0$, all genuine offsets nonpositive, and their total absolute value $o(g)$. In particular all but $o(g)$ genuine tasks in each group have offset zero.

We may assume at least one intermediate task is present. Otherwise the auxiliary-range theorem applies directly. If $G=0$, all auxiliary gains vanish and the chain bound is an equality. Every closing must then have had $y+p=\alpha$. In particular the last task was a closing $B$, because $y+p\le2<\alpha$ for $C$. Its input was $y=2-\alpha>0$, so its $X$ was shared with a predecessor. Remove this one $X$ and break the chain immediately before the last task. Leave its predecessor's pending visit open at the previous coordinate $y$. The last task is a fresh starting $B$ with its own pending visit at $p>0$. Insert these two pending visits into row three. All other chains are unchanged. The coordinates can be perturbed into $(0,1)$ with strict margins by the preceding construction, and separated from each other. There is a positive-length initial interval before both insertions, and the delay of a column in row three is now $0,1$ or $2$.

The new count is $H'=H-1=2h'+1$ with $h'=h-1$. Almost all genuine ordinary tasks now have offsets $s'_i=d_i-h'=1$ and $z'_i=f_i-H'=1$, and the sum of their deficits from one is $o(g)$. Use the short-source pattern of size one with genuine $A,C$ of $s'_i=1$. For ordinary real columns before the extra odd $Y$, the first and second base gaps both equal $h'$. For ordinary $X$ the overall base gap is $H'-1$. Take all genuine $Y$ of offset one, reserving the exceptional $Y$ positions separately. Put $B_0=W+3q+20$ genuine real labels of offset one at both ends of the ordinary columns, where $q$ counts all exceptions and $W$ also bounds the new offsets. Place the extra odd $Y$ just before the suffix. Its genuine first and return deadlines, and those of the other genuine $Y$, hold by the endpoint calculation below.

Assign every nonunit genuine real or $X$ offset to a single unprescribed interval of length $\Theta(g)$ in the initial, zero-delay part. Such an interval exists since the cuts are finite and stay away from zero. There are $o(g)$ exceptional offsets and their total deficit from one is $o(g)$. Fill the interval's remaining positions with unit-offset genuine real or $X$ symbols. Real symbols there have scalar capacity $2s'_i$, and virtual symbols $z'_i+1$. Their sum is twice the interval length minus $o(g)$, with bounded positive caps and negative demands at most $O(W)$. The [rank sweep](binary_sublinear_width.md#filling-the-central-permutations) fills the three permutations on that interval. All other symbols may be placed freely in the remaining positions subject to the prescribed $X,Y$ cells, endpoint blocks, and the pivots specified next, using the linear supply of both ordinary types. Assign a genuine offset-one $X$ to every prescribed middle $Y$ cell that needs a holder.

On a zero- or one-delay interior region keep all remaining ranks fixed. On each two-delay interval reserve one genuine unit-offset $X$ at its last column in rows one and three, and put it first in row two, moving every other symbol one place later in row two. Thus an ordinary real there has both return gaps exactly $h'+1$, and a genuine $X$, including the pivot, has overall gap $H'-1+2=H'+1$. Prescribed stationary or holder columns may be left as singleton virtual columns, with this rotation on the remaining intervals between them. A fixed genuine $X$ also accommodates that overall gap. The choices move the physical date of any middle holder by at most a constant on the scale of the intended strictly feasible exceptional dates, or its prescribed singleton can be kept fixed. All nonempty moving intervals between distinct limiting cuts have length $\Theta(g)$. The rotation changes the order of the genuine $Y$ labels only through their available middle-row slots, and the tail follows this actual order.

All real first visits are protected by the fixed suffix. The fixed suffix after the extra odd $Y$ had second base gap $h'-1$, and can absorb both inserted days. The special $C$ also had last gap $h'-1$ and its earlier dates precede the insertion. Every genuine $Y$ starts by $H'$, and its original first return gap is $H'-2+j-x$ for the $j$th $Y$ in physical middle-row slot $x$. All of them have at least $B_0$ preceding real symbols, so the two inserted days and at most $3q$ tail days keep the return below $H'$. All final genuine $X,Y$ gaps retain their linear margin because $m=\Omega(g)$. This checks the remaining dates after removing one placeholder. Compact the unused dates to finish.
