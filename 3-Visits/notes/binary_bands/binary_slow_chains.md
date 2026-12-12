# Bounded heterogeneous slow tasks beside perturbed binary bands

Let $g\to\infty$ and suppose $m,b=\Omega(g)$ tasks have integer deadlines $g+o(g)$ and $2g+o(g)$, respectively, uniformly within their groups. Add a bounded number of tasks with deadlines $e_i\ge(2-o(1))g$. If the total density is at most one, all sufficiently late instances have three-visit schedules. The additional deadlines can all differ and have no upper bound. The theorem also allows a bounded number of further tasks of deadlines in $[cg,(2/3+o(1))g]$ or $[(3/2+\eta)g,(2+o(1))g]$ for fixed $c,\eta>0$.

The proof uses stationary long-task placeholders to share dates between slow tasks. One group may use an extra date during the third ordinary row. We include a sufficient condition that permits some deadlines strictly between $g$ and $3g/2$ to join these groups.

## Choosing the charge for each group

Pass from a putative counterexample sequence to fixed exceptional counts and limits $e_i/g\to\alpha_i$ in the extended real line. Ratios $1$ and $2$ can join the ordinary bands. Ratios tending to infinity can be appended after a schedule of $O(g)$ days. The [early, middle and tail construction](binary_midpoint_outliers.md) handles the indicated further ranges as well as every fixed finite ratio greater than $3$. Keep these labels as additional tasks with charges $3,1,0$ respectively. If no other task remains, that construction suffices.

For the main theorem the remaining $n\ge1$ tasks have $2<\alpha_i\le3$. For the mixed sufficient condition also allow $1<\alpha_i\le3/2$. Use the following numbers for these two types.

| Type | Limiting ratio | Baseline charge $j_i$ | Maximum advance $p_i$ | Saving $f_i=j_i-2/\alpha_i$ |
|---|---|---:|---|---|
| Slow | $2<\alpha_i\le3$ | 1 | $\alpha_i-2$ | $p_i/\alpha_i$ |
| Middle | $1<\alpha_i\le3/2$ | 2 | $2(\alpha_i-1)$ | $p_i/\alpha_i$ |

In particular $0<p_i\le1$. Put $F=\sum_i f_i$, $d=\lfloor F\rfloor$, and $u=F-d\in[0,1)$. We shall partition the $n$ tasks into $d+1$ nonempty groups. Require $d$ groups with $\sum p_i>1$ in each and a final group with $\sum p_i>u$. These finite strict inequalities are the sufficient condition for the mixed case.

**For exclusively slow tasks the partition always exists.** Form each of the first $d$ groups by taking tasks until their cumulative $p_i$ first exceeds one. Immediately before taking the last task, the sum of the $f_i$ already taken for this group is at most $1/2$ since $f_i=p_i/\alpha_i$ and $\alpha_i>2$. This last task contributes at most $1/3$. Thus each group uses at most $5/6$ of the total $F$. Before the $k$th group, $1\le k\le d$, the remaining $f_i$ sum is at least $F-5(k-1)/6\ge1$, so its $p_i$ sum exceeds one and the group can be formed. If $d>0$ the remaining $f_i$ sum after all $d$ groups is at least $u+d/6>u$. If $d=0$ the full nonempty list has $\sum p_i>\sum f_i=u$. This proves the required strict last-group bound also when $F$ is an integer.

## Visits along a group

For each of the first $d$ groups take the endpoint $z=1$. Also use this endpoint for the final group if its total $P=\sum p_i$ is strictly greater than one. Otherwise choose $u<z<P\le1$ for the final group. For a group of $k$ tasks choose coordinates
$$
0=x_0<x_1<\cdots<x_k=z,\qquad x_i-x_{i-1}<p_i.
$$
They exist by taking increments $zp_i/P$. Each of the $k-1$ interior coordinates pays for one stationary $X$ placeholder. Such a placeholder supplies dates near $x_i g$ in row one and $(2+x_i)g$ in row three. A middle task additionally pays for one row-two $Y$ placeholder. For its link $(x,y)=(x_{i-1},x_i)$ prescribe the $Y$ date near $[1+(x+y)/2]g$. This is strictly inside row two, and its two gaps from $xg$ to $(2+y)g$ are both $[1+(y-x)/2]g$, strictly below $\alpha_i g$. A slow task needs no midpoint, since the gap from $xg$ to $(2+y)g$ is $(2+y-x)g<\alpha_i g$.

Use the following endpoint conventions, writing dates in units of $g$ and allowing $o(1)$ coordinate errors once the actual rows are built.

* If $x>0$, the link begins with its row-one date $x$. If $x=0$, omit this date. A slow task then starts at $2+y<\alpha_i$, and a middle task starts at $1+y/2<\alpha_i$.
* When $y<z$, the link ends at its placeholder's row-three date $2+y$. When $y=z=1$, use a date in the tail at $3+o(1)$ instead. When $y=z<1$, insert a single date in row three at $2+z+o(1)$. Only the final group can require this insertion. If a middle task ends at $z=1$, its last gap is still $1+(1-x)/2<\alpha_i$. The corresponding slow-task gap is $3-x<\alpha_i$.
* Give each task any still missing visits at the common tail near $3$. All links have already reached $2+y$ with $y>0$, so their later gaps are at most $1+o(1)$. Tail visits of the same task use distinct days in increasing order. For a singleton final group with $z<1$ a slow task starts on the inserted day, while a middle task uses its midpoint, the inserted day and a tail day.

Thus the row-one date of an interior placeholder belongs to the following link, and its row-three date belongs to the preceding link. Every link consumes at most three visits by the time it reaches $2+y$. All first waits and required gaps have a fixed positive margin in units of $g$. The strict inequalities for the finitely many coordinates permit small independent perturbations of all interior $X$ coordinates, and of the row-two $Y$ coordinates inside their open date margins, so that they and the optional insertion cut are all distinct. In particular an accidental equality between two groups never forces their visits to occupy the same date. Each prescribed coordinate remains a fixed positive distance from the ends of its row.

## Lifting these visits to the perturbed ordinary rows

Let $J$ denote the total number of placeholders from the groups. The above count gives
$$
J=\sum_i j_i-(d+1),\qquad
\sum_i 2/\alpha_i-J=d+1-F=1-u>0.
$$
Write $J_0$ for the total charge of the further early, middle and tail tasks and set $H=2m+b+J+J_0$. Write $h=\lfloor H/2\rfloor$, $\epsilon=H-2h$. The ordinary density comparison gives $h\le g+o(g)$ as usual. If $h/g$ has a limit below one, all exceptions can finish in a bounded initial block (each has deadline at least a fixed multiple of $g$) and the ordinary tasks use periods $m+\lceil b/2\rceil$ and its double. Otherwise $h/g\to1$. In this case use offsets $s_i=d_i-h$ and $z_i=f_i-H$ for the genuine short and long ordinary deadlines, and zero for the placeholder long offsets. Their absolute values are bounded by $W=o(g)$. The [ordinary reciprocal tangent](binary_one_arbitrary_outlier.md#reduction-to-three-open-ranges-of-ratios) gives
$$
2\sum s_i+\tfrac12\sum z_i\ge \epsilon m+(1-u)g-o(g).
$$
The further charges have nonnegative limiting tangent contributions by their specified ranges. A partial final group causes one physical day of delay on a row-three suffix of limiting length $1-z<1-u$. If every group closes at $1$, no row-three position incurs any delay.

Apply the [one-day interval construction](binary_one_arbitrary_outlier.md#source-selection-and-displacement-capacity) with this strict linear margin. Its proof requires a bounded number of exceptions of total density $O(1/g)$, boundedly many stationary $X$ and row-two $Y$ placeholders at prescribed interior coordinates, a delay of one on a single interval or suffix, and a tangent gain strictly greater than the affected length. Here the effective high-offset reduction, the genuine short-source pair or alternative long-source selection, and the integer two-group allocation therefore apply unchanged. If the affected length is zero, simply divide the whole positive net capacity among the fixed intervals by sorted proportional sampling.

Each stationary $X$ has offset zero and the reference pattern's overall displacement allowance is at least one, so its fixed column also tolerates a delay of one if needed. Assign the middle-task $Y$ placeholders to the prescribed row-two dates using the [genuine $X$ holder or the three-block holder](binary_one_arbitrary_outlier.md#choosing-the-middle-row-holder-and-allocating-the-intervals). These holders meet their own returns even inside the delayed suffix. The actual principal dates are within $o(g)$ of the coordinates above since $h/g\to1$ and each holder uses $O(W)$ columns. The further early, middle and tail tasks use their own distinct suitable coordinates as in the [mixed-range corollary](binary_one_arbitrary_outlier.md#additional-exceptions-in-the-early-middle-and-tail-ranges). Use the tail after the first returns of the left endpoint's $Y$ labels, choosing the guard larger by three times the total exceptional count plus four. All later $Y$ first returns then tolerate the bounded additional tail dates and the possible row-three day. The other final long gaps have linear margin. Delete the unused placeholder dates and compact. This completes the promised schedules for all sufficiently late instances.
