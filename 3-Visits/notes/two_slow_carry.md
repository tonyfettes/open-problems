# Two slower deadlines with an infinite summable profile from below

**Theorem.** Consider a sequence of 3-Visits instances with $N\to\infty$ and $\sum_i1/d_i\le1$. Suppose the ordinary deadlines are uniformly $N+o(N)$. There are two slow tasks with limiting deadline ratios $1<\beta_1\le\beta_2\le\infty$, and $o(N)$ fast tasks whose deadlines, in increasing order, have fixed-rank limits
$$
0<\alpha_0\le\alpha_1\le\cdots<1,\qquad
\alpha_i\to1,\qquad \sum_{i\ge0}(1-\alpha_i)<\infty.
$$
Infinitely many ranks have a positive limiting deficit. Every sufficiently late instance has a schedule. The sum of the deficits may be arbitrarily large.

For an infinite slow ratio, set that task aside. Changing the task count by one preserves all fixed-rank limits and the ordinary width assumption. A fast deadline that now exceeds the new count belongs to the ordinary band. Apply the [one-slow theorem](single_slow_carry.md) or the [fast-only theorem](single_band_carries.md) to the remaining instance, then append the removed visits. Their first dates are at most $3N$, within the removed deadlines for all sufficiently large $N$. Henceforth both ratios are finite.

## The available days

Keep the three rows from the [fast construction](single_band_carries.md#ordinary-dates-and-available-displacement). Insert all six slow visits without reserving any new columns. As in that construction, $A$ is the fastest task, $m$ further fast tasks use $m+C_m$ columns, and their last two columns have increasing phases $P<X$. There are $N-m-3$ ordinary tasks after the cutoff, including the unselected fast tail. Each row therefore has $H-1$ reference positions with $H=N+C_m-2=N+O(1)$. Times below are in units of $H$. For an ordinary rank $t$, put $E_x(t)=\mathbf1_{t\ge x}$, taking insertion cuts immediately before the indicated reference position.

Write $G_m=\sum_{i=0}^m(1/\alpha_i-1)-C_m$. The [terminal-phase estimate](single_slow_carry.md#preparing-the-fast-chain) gives $G_m\ge X+a$ for a fixed $a>0$ when $\alpha_0>1/2$ (the split case), and $G_m\ge1+X+a$ when $\alpha_0\le1/2$ (the early case). These bounds persist with smaller $a$ after separating and rounding the cuts. In the split case the two fixed-rank gaps, relative to $H$, are exactly $1-E_X$ and $-E_P$. In the early case these are upper bounds for the corresponding gaps. The latest ordinary first date is at most $H+1$ in the split case and $H+2$ in the early case before the slow insertions.

Put $f_i=1-1/\beta_i$ and $F=f_1+f_2$. For ordinary offsets $z=d-H$, the tangent inequality $1/d\ge 1/H-z/H^2$ and the density hypothesis give
$$
\frac1H\sum_{\rm ordinary}z
\ \ge\ \sum_{i=0}^m\frac H{e_i}+\sum_{j=1}^2\frac H{d_{s_j}}-(m+1+C_m)
\ =\ G_m+2-F+o(1).
$$
Here $e_i$ are the selected fast deadlines. On a putative failing subsequence the [locally finite reduction](single_band_sparse_reduction.md#the-locally-finite-alternative) bounds the number of positive offsets exceeding a fixed constant. It applies since adding two finite ratios preserves comparability and the bounded count outside each fixed relative neighborhood of one. Use the same diagonal cutoff as in the fast proof, with $m^2=o(N)$, ordinary width $W=o(H/m)$ and $m\max_{i\le m}|e_i/N-\alpha_i|=o(1)$. Capping positive offsets at a fixed constant of at least three loses $O(W)$ in the sum.

## Six visits

A date $r+x$ denotes an insertion in row $r+1$ at phase $x$. A date $3$ denotes an insertion after all three rows. Multiple insertions at a common cut or at the end occupy consecutive days. The six insertions change any old date by at most six days.

| Condition | Slow task 1 | Slow task 2 | Increases of the two ordinary gaps at fixed rank |
|---|---|---|---|
| $F\le1$ | $u,\ 1+v,\ 2+v$ | $1+u,\ 2+u,\ 3$ | $1+E_v,\ 2$ |
| $F>1$ | $1+u,\ 2+u,\ 3$ | $2+u,\ 3,\ 3$ | $E_u,\ 1+E_u$ |

For $F\le1$, choose $u=(1-\varepsilon)f_2$ and $v=(1-\varepsilon)F$ with a sufficiently small fixed $\varepsilon>0$. Then $0<u<v<1$ even at $F=1$. Task 1 has first date $u$ and gaps $1+v-u,\ 1$. Task 2 has first date $1+u$ and gaps $1,\ 1-u$. Each inequality is strict because $f_i<\beta_i-1$. At cut $u$ all three rows gain a day. At $v$ only the last two rows gain one. In particular $E_u$ cancels from both gap increments.

For $F>1$, $\beta_2>2$. Since $f_1\le f_2$, we have $F\le2f_2<\beta_2-1$; also $F-1<f_1<\beta_1-1$. Choose
$$
 F-1<u<\min(1,\beta_1-1,\beta_2-2).
$$
Both first visits meet their deadlines strictly, and all limiting return gaps are at most one. Row two gains one day at $u$ and row three gains two there. The second return therefore gains one day from the preceding row as well as $E_u$ inside row three.

Since $P<X$, we have $-E_P\le-E_X$. Adding the gap increments in the table gives a common upper bound $H+g(t)$ for **both** fixed-rank returns, where
$$
 g(t)=
 \begin{cases}
 2-E_X(t)+E_v(t), & F\le1,\\
 1-E_X(t)+E_u(t), & F>1 .
 \end{cases}
$$
Its average over $0\le t\le1$ is $2+X-v$ or $1+X-u$, respectively. In the first case choose $\varepsilon F<a/4$. In the second case $u>F-1$. Thus the capped density budget exceeds the total ordinary charge by a fixed positive multiple of $H$ in both cases. Counts of excluded placeholder positions contribute only $o(H)$ to this comparison.

## Filling the ordinary positions

Choose the new interior cuts away from the limiting terminal phase and the other prescribed fast phases, using the strict inequalities above. Include them when separating the fast columns. The perturbations can be made smaller than every fixed date and budget margin; at a cut used in more than one row use the same rounded rank in every row. Distinct ranks remain $\Omega(H/m)$ apart. The old fast return margins of order $H/m$ absorb the bounded changes to dates. The new slow visits have margins of order $H$.

Write $b=2$ for $F\le1$ and $b=1$ for $F>1$. After the insertions the latest ordinary first visit is at most $H+b$ in the split case and $H+b+1$ in the early case. On the final suffix $g=b$. In the split case the average capped offset is strictly greater than $b-1$ by a fixed amount. For $F\le1$ this uses $G_m+2-F\ge X+a+1$, and for $F>1$ it uses $G_m+2-F\ge X+a+2-F>0$. The early case has one further unit of budget. By integrality and the fixed positive cap, linearly many ordinary labels have offset at least $b$ or $b+1$, respectively. Fix $W+8$ of them at the end. This meets their first and return deadlines, puts every other ordinary first visit by $H-W$, and costs $O(W)$ in capped allowance.

The values of $g$ form two adjacent integers: $E_y-E_X$ has constant sign between its two cuts and vanishes elsewhere. Subtract $\min g$ from every remaining capped offset. The ordinary allocation is now exactly the [two-group allocation of the fast proof](single_band_carries.md#ordinary-dates-and-available-displacement), with charge zero or one and a positive linear net allowance. Both groups have positive limiting length by the choice of distinct cuts. Its exact-size allocation and three permutations keep each ordinary task in the same interval of cuts and bound its rank increase at each return by its capped offset minus $g$. Each interval needing movement has net $\Omega(H/m)$ after an $O(W)$ allocation error. This suffices since $W=o(H/m)$. Consequently every actual return meets its own deadline. Deleting idle dates yields exactly three visits per task. $\square$

At the boundary $F=1$, one finite check uses five tasks of deadline 2010, one each of deadlines 2412 and 2680, 366 of deadline 3015, 2639 of deadline 3016, and two of deadline 6030. These 3014 tasks have density exactly one. With $H=3014$, the two slow tasks use physical dates $(1509,6023,9038)$ and $(4525,7541,9048)$ before idle days are deleted; their largest waits are 4514 and 4525 days, respectively.
