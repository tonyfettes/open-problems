# Reserving a sparse set of tasks with logarithmic window error

Let the exceptional tasks have integer deadlines $e_1,\ldots,e_q$, with $e_i\ge cg$ for some fixed $c>0$, $g\to\infty$, and $1\le q=o(g)$. Put $p=\sum_i1/e_i$. There is a calendar of legal visits to these tasks such that **every interval of $d\le3g$ consecutive days contains at most $pd+C_c\log(q+2)$ reservations**. The constant is independent of the maximum exceptional deadline and of the number of ordinary tasks.

Consequently, a task of deadline $d\le3g$ can use deadline $\lfloor(1-p)d-B\rfloor$ on the calendar of unreserved dates, where the same $B=O_c(\log(q+2))$ works for all tasks. Comparing occupied days with $pd$ preserves the correct density contribution even when every exceptional deadline differs.

## Rounding triples while controlling every prefix

Consider any finite set of triples of days for each of $q$ labels and any initial distribution of total weight one on each label's triples. All prefixes of days can be rounded with absolute error at most
$$
A=2+12\left\lceil\log_{4/3}(4q+2)\right\rceil .
$$
Here one triple per label is retained, and errors refer to the total number of visits on the prefix, counted with multiplicity.

Omit zero-weight triples. List one occurrence for each of the three visits of each remaining triple, treating its weight as the weight of every occurrence. Sort by day and break ties in a fixed way. Form consecutive blocks by stopping as soon as their weight reaches one. Every block has weight less than two, and only the last block may have weight less than one. There are at most $3q+1$ blocks. Keep each block's total and each label's total fixed and choose a vertex of the resulting polytope of triple weights in $[0,1]$. At most $4q+1$ variables can be strictly between zero and one. Otherwise their columns in these equalities would be linearly dependent, allowing a perturbation in both directions. Every prefix ends inside at most one block. Its contribution from that block before and after the move is between zero and the same block total, so its error is less than two.

Freeze integral variables. If $m$ variables remain fractional, each label involving one involves at least two, since its total is integral. There are at most $m/2$ active labels. In the sorted list restricted to the $3m$ active occurrences, keep the totals of each consecutive full block of 12 occurrences fixed. Leave the last incomplete block unconstrained. Again preserve the label totals and move to a vertex of the cube with these equalities. At most $m/2+\lfloor3m/12\rfloor\le3m/4$ variables remain fractional. Each prefix changes by at most 12 because only a partial block contributes to its change. Iterating gives the stated bound, including the first vertex step. Subtracting two prefixes bounds the error on any interval by $2A$.

## Turning the rounded triples into legal reservations

Take $K=\lceil 2A+2\rceil$, so eventually $K<cg/2$. For label $i$ give weight $1/E_i$ to each equally spaced triple
$$
(t,t+E_i,t+2E_i),\qquad 1\le t\le E_i=e_i-K .
$$
Its fractional load on any day is at most $1/E_i$. Put $p'=\sum_i1/E_i\le 2q/(cg)<1$ for large $g$. The rounding result gives arrivals with at most $p'd+2A$ visits in any interval of $d$ days.

In order of arrival, assign each visit its earliest unused date at or after arrival and after all visits assigned earlier in this order. To see that no visit waits more than $2A$ days, let $t_j$ denote sorted arrivals and $T_j$ their assigned days. The recurrence $T_j=\max(t_j,T_{j-1}+1)$ gives
$$
T_j=\max_{1\le l\le j}(t_l+j-l).
$$
There are at least $j-l+1$ arrivals in $[t_l,t_j]$, at most $p'(t_j-t_l+1)+2A$. Since $p'\le1$, the displayed maximum is at most $t_j+2A$. A first visit and each return gap can increase by at most $K$, hence all three visits meet the original deadlines.

Every reservation in a real interval of length $d$ arose in an interval of length at most $d+K$. Its count is therefore at most $p'(d+K)+2A$. We have
$$
0\le p'-p=\sum_i\frac{K}{e_i(e_i-K)}\le \frac{2qK}{c^2g^2}.
$$
For $d\le3g$ this proves the stated bound. Every initial or subsequent window of $d$ days now contains at least $\lfloor(1-p)d-B\rfloor$ unreserved dates, proving the lifting assertion.

If the exceptions use just $s$ distinct deadlines, the window error can also be bounded by $O_c(s)$. Shorten each exceptional period to $E=e-s$ and write $m$ for its class count. Within each $E$-day period choose the days where $\lfloor tm/E\rfloor$ increases. Eventually $m<E$, so these are $m$ distinct residues, one per task. Retain the first three occurrences of each. Any interval of length $d$ contains at most $dm/E+1$ visits from this class. Over all classes the total is at most $p'd+s$, where $p'=\sum_i1/(e_i-s)<1$ for large $g$. The same queue delays each visit by at most $s$, preserving the original deadlines. The interval estimate above, now with $K=s$, gives $pd+O_c(s)$. Thus every occurrence of $\log(q+2)$ in the sufficient conditions below may be replaced by $\min(s,\log(q+2))$. When $s=1$ the balanced residues can be used directly at the original period with no collisions: every $d$-day window then has at least $\lfloor(1-p)d\rfloor$ free dates. [Balanced reservation of one deadline class](../counterexamples/dilations.md#fixing-one-deadline-class-and-releasing-dates-after-its-third-visits)

## When ordinary tasks can pay the rounding error

Suppose the remaining tasks occupy two bands $g\pm w,2g\pm w$ of width $w=o(g)$, each with at least $\eta g$ members for fixed $\eta>0$. Assume total density at most one. Write the ordinary counts as $m,2r+\epsilon$, $\epsilon\in\{0,1\}$, and put $h=m+r,\ R=2h+\epsilon$. The ideal periods $d_i^*=(1-p)d_i$ of the ordinary tasks have density at most one and centers $(1-p)g,2(1-p)g$.

Suppose some integers $k=k(g)$ satisfy $k/\log(q+2)\to\infty$, and at least one of the following holds on each instance:

* At least $20k$ short tasks have $d_i^*\ge h+40k$.
* At least $20k$ long tasks have $d_i^*\ge R+40k$.

Then the original instances are schedulable for all sufficiently large $g$. Indeed $p=o(1)$ and the centered widths stay sublinear. The [two-band construction with shortened real ideal periods](../binary_bands/binary_sublinear_width.md#additive-tightening-when-many-tasks-have-long-deadlines) schedules the ordinary tasks with deadlines $\lfloor d_i^*-B\rfloor$, since $B=o(k)$. Lifting through the reservations gives a single schedule, regardless of the ratios or multiplicities of the exceptional deadlines.

Equivalently, along a sequence of counterexamples with these two populated bands, the largest $k$ meeting either count condition must be $O_c(\log(q+2))$ (with constants also allowed to depend on the band population bounds). Otherwise take a subsequence on which the ratio diverges. In particular all but $O(\log(q+2))$ ordinary tasks have effective *positive* displacement from their own $h$ or $R$ bounded by $O(\log(q+2))$. This conclusion alone does not bound the greatest negative displacement or solve the case where all ordinary periods are exactly their two target values.

### One populated band

If the $n$ ordinary deadlines all lie in $g\pm w$, $w=o(g)$, it suffices that at least $3k_*$ of their ideal periods $d_i^*=(1-p)d_i$ are at least $n+4k_*$, where $k_*/\log(q+2)\to\infty$. To verify this, set $d'_i=\lfloor d_i^*-B\rfloor$. If all $d'_i\ge n$, use three identical rounds. Otherwise $n\le\max_i d_i^*$ by ideal density, and $n>\min_i d'_i$. Thus $n$ is comparable to $g$ and all $s_i=d'_i-n$ satisfy $|s_i|\le W=o(n)$.

Let $k$ be the largest integer for which at least $3k$ actual offsets $s_i$ reach $2k$. Then $k\ge k_*$ eventually. The reciprocal tangent bound on the ideal periods gives $\sum_i s_i\ge-n(B+1)$. Cap each $s_i$ at $2k+1$, writing $s'_i$ for its capped value. Fewer than $3k+3$ tasks exceed this cap. Thus $\sum s'_i\ge-n(B+1)-O(kW)=-o(nk)$. A positive fraction of all tasks have $s'_i\ge-k$, since the positive cap is $2k+1$.

Use the [single-band early retirements and three rows](../single_band/single_cluster_frame.md#choosing-how-many-tasks-retire-early). Of the $3k$ high tasks, $2k$ take the special positions between the rows and $k$ go at the end of the fixed suffix. The suffix's other $W-k$ positions require only $s'_i\ge-k$, and $k$ other tasks retire at the start. The remaining row prefix tolerates increases $s'_i+k$ at both steps. After removing these $W+3k$ labels, its total displacement allowance is at least $nk-O(nB+kW)$. Its individual upper capacities are at most $3k+1$, and negative demands are at most $W$. The [rank-sweep bound with different positive and negative limits](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) therefore costs only $O(kW)=o(nk)$. The constructed rows meet the tightened integer deadlines and lift to the required calendar.

### An alternative condition using the unused density

For either one band or two populated bands as above, $1-\rho\ge C'_c\log(q+2)/g$ also suffices for large $g$, without a condition on the number of long ordinary deadlines. In fact the ideal density of the ordinary tasks is $(\rho-p)/(1-p)$, whose distance below one is $(1-\rho)/(1-p)$. All their ideal periods are bounded below by a fixed multiple of $g$. Replacing them by $\lfloor d_i^*-B\rfloor$ increases their density by at most $O((B+1)/g)$, since the increase in each term is at most $O((B+1)/g)$ times that term. Choose $C'_c$ large enough that the tightened density stays at most one, and use the pure two-band or single-band theorem. For the latter, if the task count exceeds the smallest tightened deadline then it lies between the smallest and largest by density, as in the preceding argument.
