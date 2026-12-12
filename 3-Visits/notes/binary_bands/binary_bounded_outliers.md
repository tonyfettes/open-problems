# Two populated binary bands with boundedly many arbitrary extra deadlines

Consider a sequence of three-visit instances with density at most one. For $g\to\infty$, suppose two groups of $m,b=\Omega(g)$ tasks have deadlines $g+o(g),2g+o(g)$ respectively, with uniform errors. There are at most a fixed number $q$ of further tasks, whose deadlines may differ arbitrarily. If the minimum deadline tends to infinity, every sufficiently late instance admits a three-visit schedule. There is no parity condition or upper bound on the additional deadlines.

We first prove the assertion when every exceptional deadline is at least $cg$ for some fixed $c>0$. Pass from a putative counterexample sequence to fixed exceptional counts and limits $\alpha_i=\lim e_i/g$ in the extended reals. Absorb the tasks of limiting ratios $1,2$ into their respective ordinary bands. Append those of infinite limiting ratio after compaction, since the schedule for the remaining tasks has $O(g)$ days. An exceptional task with $0<\alpha_i\le2/3$ can use three early first-row dates, one with $3/2<\alpha_i<2$ can use a middle-row date and two tail dates, and one with $3<\alpha_i<\infty$ can use three tail dates. Charge these three types $3,1,0$ long-task placeholders respectively. Their contributions $2/\alpha_i-j_i$ at these charges $j_i$ are nonnegative. These placements and their strict limiting date margins are proved in the [early, middle and tail construction](binary_midpoint_outliers.md).

## The two sets of exceptional visits

Call the tasks with $2/3<\alpha_i<1$ the fast tasks. Initially charge each two long-task placeholders. Write
$$
\gamma_i=2/\alpha_i-2,\qquad \ell_i=2(1-\alpha_i)=\alpha_i\gamma_i,\qquad S=\sum_{\rm fast}\gamma_i,\qquad d=\sum_{\rm fast}\ell_i .
$$
Thus $0<\gamma_i<1$ and, if there are any fast tasks, $d<S$. We use two placements from the [fast-chain construction](binary_fast_chains.md). In the first, a fast task uses a day in each of rows one, two and three. In row three this delays by one the positions in an interval of length arbitrarily close to $\ell_i g$ and cancels the delay at the right endpoint. In the second, some fast tasks pay for a third placeholder and finish on three distinct first-row dates at small positive phases. Call these tasks roots. Each such placeholder at phase $x$ then supplies a spare row-three date at $(2+x)g+o(g)$. A list with total $\gamma$ strictly less than one, served in order of increasing $\alpha_i$, can start at any sufficiently small root phase. Each item uses the preceding item's spare date and supplies a new one. These lists use no insertions. All exceptional waits and gaps in these placements have positive limiting margins.

The remaining tasks have $1<\alpha_i\le3/2$ or $2<\alpha_i\le3$. Use the [decreasing-ratio construction](binary_mid_slow_chains.md) on these tasks, calling their total $2/\alpha_i$ minus their combined placeholder charge $u$. Its stationary chains have finitely many prescribed $X$ columns (dates near $xg,(2+x)g$), $Y$ columns (dates near $(1+x)g$), and visits near $3g$. Its output has one of the following forms.

* All chains close and $u\ge0$. Use $t=1$ for this case, which has no row-three insertion.
* One chain needs a final date at $(2+t)g+o(g)$, $0<t<1$, and $u>1-t$. Inserting this date would delay one row-three suffix. Every earlier visit of the task needing that date is in the first two rows. Any following visit is near $3g$. Consequently that same date can be supplied at $(2+\delta)g+o(g)$ for any sufficiently small fixed $0<\delta<t$. Moving the date earlier shortens its preceding wait or gap and preserves its bound. Its next gap, if present, is at most $(1-\delta)g+o(g)$, below the deadline. In the singleton case this change can advance a first visit. The other visits of all chains keep their positions.

The slow templates used here admit small perturbations of their internal phases within their strict visit inequalities. This includes their stationary zero-gain case. Empty sets of these tasks count as closed with $u=0$. When all these ratios exceed two, a [direct grouping by the excess above two](binary_slow_chains.md) gives a shorter construction for this step.

For any of the charge choices let $J$ be the total number of placeholders and write $H=2m+b+J=2h+\epsilon$ with $\epsilon=0,1$. The usual ordinary density bound gives $H\le2g+o(g)$. If $h/g$ stays a fixed amount below one, all true exceptional visits fit in an initial block of bounded size and fixed residues of periods $p,2p$ for $p=m+\lceil b/2\rceil$ suffice for the ordinary tasks. Otherwise pass to $h/g\to1$, put $s=d_i-h,z=f_i-H$ for ordinary short and long tasks and give the placeholders offset zero. Their absolute values are bounded by $W=o(g)$, enlarged to at least two. If $C$ fast tasks paid for a third placeholder, the sum of the reciprocal tangents at $H/2,H$ gives
$$
2\sum s+\tfrac12\sum z\ge\epsilon m+(S+u-C)g-o(g).
\tag{1}
$$
This uses $H/(2g)\to1$, the bounded number of exceptions, and the nonnegative limiting contributions of the early, middle and tail tasks. Coordinates stated in units of $g$ may equivalently be prescribed in units of $h$.

## A positive gain from the slower tasks

First suppose $u>0$. If there are no fast tasks, use the decreasing-ratio construction with the optional early, middle and tail placements. If $0<S<1$ and $d<t$, use two placeholders per fast task. In increasing order of $\alpha_i$, every prefix satisfies $\sum_{j\le i}\ell_j\le\alpha_i\sum_{j\le i}\gamma_j<\alpha_i$. Since also $d<t$, the fast intervals with lengths slightly above $\ell_i$ can be placed with positive gaps before $t$ and with each right endpoint below its own $\alpha_i$. This is the [disjoint interval proof](binary_one_arbitrary_outlier.md#several-intervals-with-disjoint-interiors-and-positive-separation). When a slow suffix is needed, it begins at $t$ after all fast intervals. The row-three surcharge is everywhere at most one, and its total limiting length can be taken arbitrarily close to $d+1-t$. By $d<S$ and the slow bound (or $t=1$), this length is strictly below $S+u$.

The [one-day interval argument](binary_one_arbitrary_outlier.md#source-selection-and-displacement-capacity) now applies with $C=0$ in (1). Its proof uses only the positive limiting gap between the tangent gain and the length of the union bearing the one-day charge. The integer capacity assignment selects the exact size of that union, then sorted proportional sampling distributes symbols into its finitely many components and the components of its complement. The genuine $X$ holders of middle-row $Y$ dates tolerate the one-day charge also when a slow-chain coordinate lies in a fast interval, and stationary $X$ placeholders have capacity at least one. Choose all prescribed phases away from cuts and from each other using their strict margins. Endpoint guards, enlarged by three times the total exceptional count plus four, protect the bounded number of visits added to the tail after the first returns of the left-end $Y$ labels.

If $0<S<1$ but $d\ge t$, the slow suffix is open, since $d<S<1$. Here $S+u>1$. Pay for one fast root. All remaining fast tasks fit in a single list since their total $\gamma$ is less than one. Use one of the root's three small-phase $X$ returns for that list if it is nonempty and another for the slow chain's requested terminal date. Choose the latter's phase $\delta<t$. Every row-three date is now stationary, and the tangent gain $S+u-1$ is positive.

For $S\ge1$ take $C=\lfloor S\rfloor$ fast roots of largest $\gamma$. Since every $\gamma_i<1$, at least one task remains. Distribute the others into $C+1$ lists by putting each item into a currently lightest list. If $P$ is the total remaining weight and $M$ the largest remaining item, the final load of every list is at most
$$
 (P+C M)/(C+1)\le S/(C+1)<1.
$$
Just before the last item of a given list was assigned, that list’s load was at most the then-current average, hence at most $(P-\gamma_i)/(C+1)$. Each selected root had weight at least $M$, giving the displayed inequality. Sorting each nonempty list by increasing $\alpha_i$ then permits a root date for every list. There are $3C$ root dates and at most $C+1$ lists, leaving at least $2C-1\ge1$ spare. Use a spare for the slower terminal date if its chain is open. The gain $S+u-C$ is strictly positive even when $S$ is an integer, and all row-three dates are stationary.

In both stationary cases the positive right-hand gain in (1) provides a genuine short or long source for the [binary frame](binary_fast_chains.md#realizing-the-prescribed-columns-with-a-genuine-source). All prescribed $X$ and $Y$ coordinates and their holders can be chosen jointly. The finitely many placements each have strict date margins, and the spare root phase for the slower terminal date can be chosen independently of its other two early phases. The resulting $O(W)$-wide prescribed blocks cost $O(kW)$ capacity at source size $k$. Exact-size proportional allocation leaves each intervening interval its $\Omega(gk)$ capacity. Inserting all missing tail visits at the same guarded position, then compaction, gives a schedule.

## Stationary slower chains with zero gain

If $u=0$, the slower chains are closed. If there are no fast tasks the result of the decreasing-ratio construction applies, with the optional early, middle and tail groups. Otherwise run the [fast-chain proof](binary_fast_chains.md) with all the slower placeholders included in the counts, since (1) gives exactly the required fast tangent bound. Its ordinary-source arguments accept the additional finitely many stationary $X$ columns and $Y$ holders. In the disjoint-interval case use the one-day-tolerant holders above. In every stationary-source case use the ordinary holders. Enlarging the end guards by a bounded amount protects all additional tail visits.

There is one double-covered interval in the [zero-gain fast construction without a genuine source](binary_fast_chains.md#equal-ratios-at-total-gain-one-without-a-genuine-source). There the augmented count is even, $H=2G$, and all but $o(g)$ genuine tasks have exact deadlines $G,2G$ with total absolute deficit $o(g)$. The replacement frame has $H'=2G-1,h'=G-1$. The slower chains keep their placeholder counts, and the change by a single day in the centers does not affect their limiting coordinates. Put genuine exact $X$ holders in all their prescribed $Y$ columns, including any in the double-covered interval. A stationary slower $X$ placeholder whose own column is double-covered can be assigned there directly because its row-one and row-three dates serve slower exceptional tasks with strict limiting margins, so delaying its row-three date by at most two days meets their actual deadlines. Its reference deadline is fictitious. Assign a genuine exact $Y$ to its row-two position where needed. Move the finitely many slower columns away from fast cut endpoints and from each other using their open date margins. Choose the uncovered interval that receives all nonexact ordinary symbols away from these additional columns. All other genuine labels on the doubled part are exact $X$, so none of the genuine short tasks require two extra days. Its total length can be taken sufficiently small for this assignment, as in the fast proof. The ordinary first waits, row gaps and guarded tail estimates thus continue to hold. This disposes of every relative placement of the two sets of exceptional tasks.

## Exceptional deadlines much smaller than the short period

Return to arbitrary positive integer exceptional deadlines under the assumption that the minimum deadline tends to infinity. On the chosen subsequence let $q_0$ of the exceptional deadlines satisfy $e_i/g\to0$. If $q_0>0$, schedule these tasks consecutively in the first $K=3q_0$ days. Eventually every one of their deadlines exceeds $K$. Every remaining deadline $D$ is at least $c'g$ for some fixed $c'>0$. Replace each by $D-K$ for the remaining instance. There are $O(g)$ tasks and
$$
0\le\sum_D\left(\frac1{D-K}-\frac1D\right)
=\sum_D\frac{K}{D(D-K)}=O(1/g).
$$
The deleted reciprocal mass $\sum_{i\le q_0}1/e_i$ is $\omega(1/g)$. Hence the remaining density after tightening is at most one, the two bands still have widths $o(g)$ and every remaining exceptional deadline is at least a fixed positive multiple of $g$. The first part of the theorem supplies the remaining schedule. Starting it after the $K$ early visits meets every original first deadline and return bound. This excludes any infinite counterexample sequence and proves the assertion.

## A density-one example with a shared date

For any positive multiple $g$ of 30, take $m=g/2$ tasks of deadline $g$, $b=g-4$ of deadline $2g$, and two further deadlines $4g/5$ and $4g/3$. Their combined density is exactly one, since the two further tasks contribute $2/g$. Here the two exceptional triples can be written down directly.

| Deadline | First day | Second day | Third day |
|---|---:|---:|---:|
| $4g/5$ | $1$ | $2$ | $3$ |
| $4g/3$ | $g+4$ | $2g+1$ | $3g+5$ |

Assign the short tasks columns $5,\ldots,4+m$ modulo $g$, using the first three dates in each column. Within the first $2g$ days their columns exclude $2m$ phases. Set aside four more phases $1,2,3,g+4$. Assign one genuine long task to each of the $2g-2m-4=b$ remaining phases and use its first three dates modulo $2g$. The fast task finishes on the first occurrences of phases $1,2,3$. Its unused return at $2g+1$ goes to the other exception. Day $3g+5$ is free because the short task in column 5 has already finished. The slower exception's gaps are $g-3$ and $g+4$, both within its deadline.
