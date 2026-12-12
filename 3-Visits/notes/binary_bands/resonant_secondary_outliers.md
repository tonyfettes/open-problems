# A growing sparse band near $2g/3$ with further arbitrary deadlines

**Theorem.** Let $g\to\infty$. Suppose $q\to\infty$, $q=o(g)$ tasks have deadlines $(2/3+o(1))g$, and two groups of at least $\eta g$ tasks each have deadlines $(1+o(1))g$ and $(2+o(1))g$, respectively. The errors within each group are uniform and $\eta>0$ is fixed. There may also be $s=o(q)$ additional tasks, each of deadline at least $cg$ for fixed $c>0$, with no upper bound. Density at most one guarantees three visits for all sufficiently large instances.

The [three-band construction](resonant_unbalanced_counts.md) completes essentially all of the first group in an early prefix and uses the last few positions of a horizon $H$ to protect first visits in the longest ordinary band. We choose $H$ together with the number of additional visits to place by that day.

## Choosing which visits precede the horizon

Suppose there is a counterexample sequence. Let $m,b$ be the initial counts near $g,2g$ and put $H_0=3q+2m+b$, $v=q+s+1$. For each additional deadline $e$ set
$$
j_e(t)=\min(3,\lfloor(t+1000v)/e\rfloor).
$$
Iterate $t\mapsto H_0+\sum_e j_e(t)$ starting at $H_0$. The integer iterates increase weakly and stay at most $H_0+3s$, so reach a fixed point $H$. Write $j_e=j_e(H)$.

We have $H/g\to2$. Indeed, the $H_0$ entries comprising three copies of $3a$ for each deadline $a$ near $2g/3$, two of $2d$ for each deadline $d$ near $g$, and one of each deadline near $2g$, have reciprocal sum at most one and maximum $2g+o(g)$. This gives the upper bound on $H$. For the lower bound apply the [sparse reservation condition](../sparse_bands/sparse_calendar_reservations.md#when-ordinary-tasks-can-pay-the-rounding-error) to the $q+s$ tasks outside the two populated bands. Their density is $o(1)$. Except for $O(\log(q+s+2))$ middle tasks, their effective deadlines are at most $m+\lfloor b/2\rfloor+O(\log(q+s+2))$ along the counterexample sequence. Each effective middle deadline is $g+o(g)$, so $m+\lfloor b/2\rfloor\ge g-o(g)$.

If $j_e>0$ and $j_e e\ge H$, transfer this task into the band of weight $j_e$ (the bands near $2g/3,g,2g$ have weights $3,2,1$). Since $H\le j_e e\le H+1000v$, every transferred task meets its new band's uniform asymptotic deadline condition. Write $Q,M,B$ for the resulting counts, $X$ for the remaining additional tasks and $J=\sum_{e\in X}j_e$. We have
$$
H=3Q+2M+B+J,\qquad Q=q+O(s),\qquad J\le3s=o(q).
$$
For every $e\in X$ with $j_e>0$ we have $j_e e<H$.

## The ordinary offsets and terminal dates

Put $G=H/2$, write $B=2r+\epsilon$ with $\epsilon\in\{0,1\}$ and let $h=M+r$. Let $a_i,d_i,f_i$ denote the deadlines in the three enlarged bands. Write $u_i=a_i-H/3$, $x_i=d_i-G$, $z_i=f_i-H$ and let $W=o(g)$ be an integer bound on their absolute values. The sparse reservation condition still applies with the $Q$ first-band tasks and $X$ as exceptions, since their total count is $O(q)$. If $p$ is their combined density, then $pG=(3/2+o(1))Q$. Also $h=G-(3Q+J+\epsilon)/2$. It follows that the effective ordinary offsets from $h,2h+\epsilon$ differ from $x_i,z_i$ by $o(q)$ uniformly. Thus the ordinary positive offsets have total $o(gq)$: all but $O(\log(q+2))$ of them are at most $o(q)+O(\log(q+2))$ and the remainder are at most $W$.

Applying the reciprocal tangent bounds at $H/3,G,H$ to the enlarged bands gives
$$
9\sum_i u_i +4\sum_i x_i+\sum_i z_i
\ \ge\ \sum_{e\in X}(H^2/e-Hj_e)\ \ge\ 0.
$$
The last comparison uses $j_e e<H$ when $j_e>0$, and positive deadlines when $j_e=0$. Since $QW=o(gq)$, we obtain $\sum|x_i|+\sum|z_i|=o(gq)$.

Sort the $f_i$ and let $K=\max(0,\max_t(H-B+t-f_t))$. At a positive maximum $t\ge B-W=\Omega(g)$ and at least $t$ long offsets are at most $-K$, so $K=o(q)$. To check that enough terminal tasks qualify, use the length-$H$ list of ordinary scaled entries and $j_e$ copies of $j_e e$ for each $e\in X$. Its reciprocal sum is at most one, and its maximum $D_{\max}$ satisfies $H\le D_{\max}=H+o(g)$. No $X$ entry contributes positively to $\sum_D(1-(H-1)/D)$. Thus the [terminal counting inequality](resonant_unbalanced_counts.md#reserving-the-last-days-before-the-horizon) holds unchanged. In detail, at a positive maximizer set $t'=B-t$ and $d=K+t'=H-f_t$. If $N$ first- and middle-band tasks are eligible ($3a_i\ge H$ or $2d_i\ge H$), then
$$
3N+t'\ge\frac{D_{\max}+t(d-1)}{D_{\max}-H+1}.
$$
For $d\ge2$ this is at least $6(d-1)\ge3K+t'$ at large scales, and for $d=1$ it gives $N\ge1=K$.

Give $K$ eligible tasks distinct terminal days $H-K+1,\ldots,H$, as in the three-band construction. A selected first-band task with terminal day $t$ uses $t-2\lceil H/3\rceil,t-\lceil H/3\rceil,t$. A selected middle task uses $t-\lceil H/2\rceil,t,t+\lceil H/2\rceil$. Eligibility gives all deadline bounds, and the translated terminal intervals are separated by at least $H/6-O(1)$ between starts. Write $A,C$ for the selected counts from the first and middle bands. Finish the other $Q-A$ first-band tasks in the first $3(Q-A)$ days.

## Reserving the remaining additional tasks

Put $L=20v$. For each $e\in X$ reserve its $i$th visit, $1\le i\le j_e$, on a free day in
$$
[i(e-2L),\ i(e-2L)+L-1].
$$
All these windows start after the early prefix because $e\ge cg$ and $v=o(g)$. For a fixed task they are ordered and disjoint, their initial and return gaps are at most $e$, and the last window ends before $H$ since $j_e e<H$. Each window has more days than the $3K+3s$ other reserved visits outside the early prefix, so a free day always exists.

Give the $3-j_e$ remaining visits of each task consecutive, distinct days in $[H+1,H+3s]$, which precedes the selected middle tasks' post-horizon visits. If $j_e<3$, its definition gives $(j_e+1)e>H+1000v$. For $j_e=0$ even the last tail day is before $e$. For $1\le j_e<3$ the gap to the first tail day is at most $H+3s-j_e(e-2L)<e$, since $3s+2j_eL<1000v$.

## Completing both ordinary rows and the tail

Remove all reservations. Put $M'=M-C$ and $l=M'+r$. The number of free dates through day $H$ is
$$
H-3Q-2C-J=2l+\epsilon .
$$
Beyond the early prefix at most $D_0=3K+3s=o(q)$ days in total are reserved. Use the [three-row construction and its tail](resonant_unbalanced_counts.md#two-ordinary-rows-ending-at-the-horizon) on the free days, with the same split of long labels into the lower $r$ and upper $r+\epsilon$ by deadline. The displacement bounds for middle and lower-half long labels become $d_i-l-D_0-1$ per step and $f_i-2l-D_0-1$ overall, respectively. Here
$$
G-l=(3Q+J+\epsilon)/2+C,\qquad H-2l=3Q+J+\epsilon+2C.
$$
Thus all but $o(g)$ offsets exceed $-q/4$ in each group and the total negative displacement demand is $o(gq)$. Capping positive capacities at $4q$ leaves net capacity $\Omega(gq)$, even after fixing a suffix of $\lceil 2W+20q+20\rceil$ lower-half long symbols of nonnegative capacity. The suffix protects the middle first visits, since the latest is by day $3(Q-A)+l-\lceil2W+20q+20\rceil+D_0\le G-W$. Lower-half longs start in the first row by $G+O(q)$. The rank-sweep cost $O(q(W+q))$ is $o(gq)$.

The first two rows, including the extra upper-half long when $\epsilon=1$, fill the $2l+\epsilon$ free dates up through $H$. There are exactly $H-B$ nonlong visits by that day, including $J$ from $X$. At least $\min(K,H-f_t)$ terminal nonlong visits occur after each deadline $f_t<H$. Consequently there are at least $f_t-(H-B)+\min(K,H-f_t)\ge t$ long first visits by that day. The lower half all start in row one and the upper half start in sorted order in row two. This gives the upper half's first deadlines. Their first return gaps are at most $2l+\epsilon+D_0=H-3Q-J-2C+D_0$, within their minimum deadline $H-o(q)$ by the ordinary offset bound. The final gaps for the upper and lower halves are bounded by $2r+\epsilon+D_0$ and $l+r+\epsilon+D_0$, respectively, as in the original construction. Both are below $H-W$ since $M=\Omega(g)$. Every task is now scheduled.

**Consequence for two populated bands.** In the [two-band reclassification argument](off_resonance_outliers.md#moving-outliers-into-the-two-ordinary-bands), a positive limiting fraction of outliers near $2g/3$ would give a growing group there and only a lower-order number of remaining outliers. The theorem therefore excludes this branch without any bound on width in terms of the sparse count. In particular, on the bounded-span counterexample sequences considered there, for each fixed $\varepsilon>0$ the fraction of outlier ratios at distance at least $\varepsilon$ from $\{1,2\}$ must tend to zero. A nonvanishing fraction along a subsequence would, by compactness and the preceding off-resonance theorem, give positive limiting mass at $2/3$.
