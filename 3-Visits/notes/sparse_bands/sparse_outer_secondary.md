# Closing the sparse outer pair at ratios two thirds and two

**Theorem.** Let $g\to\infty$. The ordinary band has $m=\Omega(g)$ deadlines $g+o(g)$. The two outer bands have $a$ deadlines $(2/3+o(1))g$ and $c$ deadlines $(2+o(1))g$, uniformly within each band. Suppose $q=a+c\to\infty$, $q=o(g)$, and allow $s=o(q)$ further tasks with arbitrary deadlines. If the global minimum deadline tends to infinity and reciprocal density is at most one, every sufficiently late instance has a three-visit schedule. There is no condition on the smaller population or on the widths relative to $q$ or $s$.

Apply the [range reduction](../single_band/single_band_sparse_reduction.md#reducing-the-range-of-exceptional-deadlines) to work with deadlines between fixed positive multiples of $g$. Its removed labels are additional and its shift is $o(g)$. If $m/g$ stays below one by a fixed margin, put all sparse labels first and follow by three ordinary rounds. Thus $m/g\to1$ on a putative failing sequence. Pass to a subsequence on which $a/q$ converges. A limit of one is settled by the [fast-majority construction](fast_majority_secondary.md), and any interior limit by the [two-outer-group calendar](mixed_outer_secondary.md). The [two-anchor reduction](secondary_outer_profile.md) also handles a limit of zero whenever both outer counts diverge. We give the remaining argument at a slow majority.

## The limiting list about the two surviving centers

By the two-anchor reduction, on a failing subsequence some fixed neighborhood of one outer center contains only boundedly many labels, while every fixed neighborhood of the three centers contains all but boundedly many. Since $c/q\to1$ the deficient neighborhood must be the one about $2/3$. In fact only boundedly many tasks have $2g/3$ as their nearest center: those outside its deficient neighborhood stay a fixed positive distance from all three. Reassign these boundedly many to their nearest center in $\{g,2g\}$. Give *every* task its resulting binary weight $j=2$ or $1$, and let $H_0=\sum j$. Reassignment moves the count horizon by $O(1)$. By the [three-center offset bounds](secondary_outer_profile.md#positive-offsets-and-the-sum-of-the-shortfalls), for a fixed $C$ the new coordinates still satisfy
$$
 H_0/(2g)\to1,\qquad
 \#\{i:d_i>H_0/j_i+C\}\le C,\qquad
 \sum_i(H_0/j_i-d_i)_+\le Cg .
$$
The finitely many reassigned tasks cost $O(g)$ in the last estimate; all other centers move by only $O(1)$ per task. Also only boundedly many tasks stay outside any fixed neighborhood of the two surviving centers.

Keep the original middle and slow bands. Order the other $a+s=o(c)$ tasks by decreasing distance of $e/g$ to $\{1,2\}$. On a subsequence their center at each fixed rank $i$ is constant, say $t_i\in\{1,2\}$, and their ratio converges to $\alpha_i$. Use a further subsequence of constant list length or length tending to infinity. The limiting distances $b_i=|\alpha_i-t_i|$ decrease to zero in the infinite case. Only boundedly many of their deviations can be positive by the cap above. The sum of all negative limiting distances is finite: divide the shortfall estimate by $g$, pass to the limit on any finite selection, and take the supremum. In particular $\sum b_i<\infty$. If the nonzero limiting list is finite, keep just those labels aside and put the rest in their assigned bands. The maximum relative error of this remainder tends to zero by the ordering. The [sparse slow-majority theorem with boundedly many additional labels](slow_majority_secondary.md) applies, including when no fast band remains.

Assume now infinitely many $b_i>0$. Then $n b_{n+1}\to0$ by monotonicity and summability. Take an integer cutoff $n\to\infty$ sufficiently slowly that
$$
 n=o(c),\quad n(c+n)=o(g),\quad
 n|H_0/(2g)-1|=o(1),\quad
 \max_{i\le n}|e_i/g-\alpha_i|=o(1/n).
$$
Also require that every relative deviation of the retained labels after rank $n$, including the original bands, be at most $b_{n+1}+1/n^2$. These are simultaneous diagonal choices: for each fixed $n$ the original widths vanish and the next ranked deviation tends to $b_{n+1}$. Thus the retained labels form two bands of absolute width $W=o(g/n)$ about their count centers $H_0/j_i$. Their slow count $c'=c+O(a+s)\sim c$ remains divergent and sublinear.

## The exceptional return dates

Use the [visit templates with a growing list and uniformly spaced phases](../binary_bands/binary_growing_return_chains.md#positive-limiting-margin) on the first $n$ limiting ratios. This part of that construction depends only on the ratios and their summable deviations. We record how it applies here, since its original final calendar required two populated bands.

All but finitely many of the ratios approach one or two from below. The ratios $2/3<\alpha<1$ use a row-one slot at phase $x$, a row-two slot at $1+(x+y)/2$, and a third-row date at $2+y$. Requiring $x-y>2(1-\alpha)$ makes both returns legal. The placements either transfer an earlier task's available third-row date to the next task, or insert a visit at $y$ and cancel a row-three slot at $x$. Ratios $3/2<\alpha<2$ take a middle-row slot near $1.5$ and two tail dates near three. The finite list at other ratios uses the early triples, the intermediate and slow chains or the tail placements in the cited construction. This includes finite ratios equal to $2/3,3/2,3$. Let $J_n$ be the resulting number of long placeholders, each specifying either rows one and three at a single column ($X$) or a row-two cell ($Y$). The proof there gives the following properties simultaneously:

* $J_n=O(n)$. The gains $G_n=\sum_{i\le n}2/\alpha_i-J_n$ are bounded above and bounded below by a fixed $\delta>0$. In fact the gain exceeds the normalized length carrying a row-three insertion delay by a fixed margin. If there are infinitely many labels approaching two from below, they can have a finite but strictly positive total gain. If the open fast list is infinite, the disjoint-interval or rooted-list construction supplies the strictly positive limiting margin, including when its reciprocal excess tends to an integer.
* The cumulative delay in the third row is always zero or one. The prescribed columns and cuts occupy $O(n)$ interior phases, separated by at least $\lambda/n$ in row units, and stay a fixed distance from both ends. Intentionally shared cells count once. Fast returns have margin at least $\lambda/n$ after spacing; the other waits with strict limiting inequalities keep fixed positive margins. There are $O(n)$ terminal visits near time $3g$.

The estimates follow from the [spacing step](../binary_bands/binary_growing_return_chains.md#spacing-all-prescribed-columns-at-once), prior to any assignment of genuine tasks. Set $H=2m'+c'+J_n=2h+\epsilon$ with $\epsilon\in\{0,1\}$, where $m',c'$ are the retained middle and slow counts. Then
$$
 H-H_0=J_n-\sum_{i\le n}2/t_i=O(1)
$$
since $G_n$ is bounded and $\sum_i|2/\alpha_i-2/t_i|<\infty$. After an $O(1)$ enlargement the same $W=o(g/n)$ bounds the retained offsets $u=d-h$, $z=f-2h$. All but a bounded number remain capped above by a fixed constant. Replacing the limiting ratios in the gain by the real quantities $2h/e_i$ changes its sum by $o(1)$ by the diagonal choice and the fixed positive lower bound. The reciprocal tangent on the retained labels gives
$$
 2\sum u+\tfrac12\sum z
 \ \ge\ \epsilon h+h\left(\sum_{i\le n}2h/e_i-J_n\right)
 \ \ge\ (\epsilon+\delta/2)h .
$$
Capping loses $O(W)=o(h)$. The capped positive slow offsets total only $O(c')=o(h)$. In particular a fixed positive fraction of the true ordinary labels have integer $u\ge1$.

## Realizing the templates with a sublinear slow population

Use the positive-gain construction in the [bounded-list proof](slow_majority_secondary.md#a-source-or-positive-limiting-gain) with one true ordinary retirement in the first three days and three rows of length $h-1$. For odd parity insert one genuine slow first visit in row two at a fixed small phase $\zeta>0$ strictly before all prescribed phases, separated from them by a fixed margin. The [ordinary-positive endpoint](../single_band/single_sparse_double_period.md#the-fallback-at-scale-one) uses a genuine $R$ with $u_R\ge1$ and one slow pair. Protect both ends by $O(W+c'+n)$ ranks, large enough to cover the entire tail in the slow return estimates. The scarcity of slow labels affects only the fixed column assignments: there are $O(n)=o(c')$ of those.

Give every prescribed $X$ a genuine slow $Y$ in the middle cell. Give every prescribed $Y$ a genuine slow $X$ partner. For the latter use the three local blocks $D X,X D,X D$ with $W+10$ genuine ordinary guards in $D$. Its genuine row-one visit is $W+10$ ranks later than its third-row rank. The gap fits even for $z=-W$. Each guard moves right once on its first return and stays in place on the second. Use $u\ge1$ labels for all these guards and the endpoints. There are $O(n(W+1)+W+c')=o(g)$ of them. All block widths, endpoint sizes and tail length are $o(g/n)$, so each block fits without meeting another cut. The physical date errors, including moving from $g$ to $h$, are $o(g/n)$ by the diagonal conditions; the template margins persist.

Choose the larger capped offsets of the remaining slow pool for its $X$ half and the others for its $Y$ half. The number agrees because the $J_n$ prescribed halves and the $c'$ real slow labels fill $2\lfloor(c'+J_n)/2\rfloor+\epsilon$ principal slots. The moving $Y$ labels start between the end guards, so their first dates and their waits to the tail meet $2h-W$. The optional odd $Y$ and the $Y$ partners of prescribed $X$ have fixed fractional margins. The final $X$ gaps are at most $h+o(h)$. Put the exceptional terminal visits and the unfinished slow visits after row three; the entire tail has $O(c'+n)$ days. The endpoint checks for $R$ and its guards allow the single extra third-row day, as in the bounded-list construction.

For every moving ordinary label allow the signed rank increase $u$ on each step; a moving $X$ may increase its rank by $z$ overall. Split also at $\zeta$, so both positions in a comparison lie on the same side of the odd-day insertion. The base gaps for stationary ordinary positions are at most $h$ on each step: a third-row delay occurs only after $\zeta$, where row two already includes the odd day if present. A stationary $X$ has total base gap at most $2(h-1)+\epsilon+1\le2h$. The cited allowances therefore suffice, using capped values for positive offsets. The weighted net $2\sum u+\sum_X z$ after the upper-half choice is at least $(\epsilon+\delta/2)h-o(h)$. The fixed ordinary labels cost $o(h)$ positive caps and the fixed slow labels cost $o(h)$; dropping negative offsets can only help.

Each remaining interval has length $\Omega(g/n)$. Allocate the exact sizes in one [sorted proportional assignment](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) on the weighted bounds ($2u$ or $z$). The discrepancy in the sum for **each** interval is at most the range $O(W)$, independent of the number of intervals. Thus every interval has $\Omega(g/n)-O(W)$ net, with a fixed positive cap and maximum demand $O(W)$. Since $nW=o(g)$, its [rank sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) realizes the three permutations. Compaction gives the required schedule. This rules out the infinite limiting list and completes the proof.

In the [single-band structural reduction](../single_band/single_band_sparse_reduction.md) a growing exceptional population concentrated on the pair $\{2/3,2\}$ would satisfy this theorem, even with a residual $o(q)$ of other deadlines. That pair is therefore eliminated. For additional deadlines beyond $2g$ separated from it by a fixed fraction, a [direct construction with slow helpers](slow_outer_secondary_chains.md#a-group-that-starts-one-job-in-the-third-row) gives explicit third-row dates. The other limiting pairs and the case with only boundedly many deviations outside each fixed neighborhood of the *middle band alone* remain separate questions.

## Explicit dates at density one with no fast band

For an integer $t\ge2$, take $a=0$, $c=2t^2$, and $m=g-t^2-2t$. Choose $g\ge10t^2$ divisible by every $4t+i$ and $2t+i$ for $1\le i\le t$, for example $g=(5t)!$. The $m$ ordinary deadlines are $g$ and the $c$ slow deadlines are $2g$. Add $2t$ tasks in pairs with respective deadlines
$$
 e_i=g\frac{3t+i}{4t+i},\qquad f_i=g\frac{3t+i}{2t+i},
 \qquad 1\le i\le t .
$$
These deadlines are integers, are distinct within each class, and satisfy $1/e_i+1/f_i=2/g$. The total density is exactly one. The additional count diverges while the fast band is empty.

| Task | First visit | Second visit | Third visit |
|---|---:|---:|---:|
| Deadline $e_i$ | $3i-2$ | $3i-1$ | $3i$ |
| Deadline $f_i$ | $g+i$ | $2g+i$ | $3g+3t+i$ |

Assign the ordinary labels the phases $p=3t+1,\ldots,3t+m$ modulo $g$, with dates $p,g+p,2g+p$. These phases fit since $t^2\ge t$. Within $1,\ldots,2g$, discard their $2m$ phases and reserve $1,\ldots,3t$ and $g+1,\ldots,g+t$ for the displayed pairs. Exactly $2g-2m-4t=c$ phases remain. Each gives one genuine slow label its first three dates at period $2g$. In the table, $2g+i$ is free at the reserved phase $i$ modulo $2g$, and $3g+3t+i$ is free at a phase belonging to an ordinary label that has already finished. These are distinct from all other displayed dates. The $f_i$ first wait and two gaps are $g+i,g,g+3t$, each below $4g/3\le f_i$. The $e_i$ labels finish by $3t<e_i$. This gives all three dates for every label in the family. For $t=2$ one can take $g=90$: the $82$ ordinary labels, eight slow labels and four additional labels use $282$ distinct dates. For $t=3$, $g=32760$ gives $98{,}307$ distinct visits.
