# Two variable deadline bands with heterogeneous exceptions

There are $a$ ordinary short tasks with deadlines in $2g\pm w$ and $b$ ordinary long tasks with deadlines in $3g\pm w$. A further $k\ge1$ exceptional tasks have arbitrary, possibly distinct deadlines $e_i$. All deadlines are positive integers and $w\ge1$. Set $h=w+k+1$.

**Theorem.** Suppose $g\ge100000h^2$, $a,b\ge1000h$, the total density is at most 1, and the $k$ exceptional tasks are feasible on their own. Then all tasks admit a three-visit schedule. The exceptions are automatically feasible if every $e_i\ge k$ or if all exceptional deadlines coincide. Every proper subset of a counterexample with the fewest tasks is feasible, so the numerical conditions alone rule out such a counterexample. [Construction and day-by-day check](../../scripts/calendars/check_two_three_heterogeneous.py)

Write $T=3a+2b,\ U=T+3k,\ L=5(w+1),\ B=30h$ and let $\rho_o$ be the density of the ordinary tasks. If some $e_i\le B$, then $\rho_o\le1-1/B$. Tightening each ordinary deadline by $3k$ days still gives density at most 1 since $3kB\le2g-w$. If $U\le5g$, the same tightened density is at most $T/(6g-3w-9k)\le1$. Write the contribution of a short task as $3/[3(d_i-3k)]$ and that of a long task as $2/[2(d_i-3k)]$. In either case schedule all exceptions first, then apply the [two-band construction](two_three_frame.md) to the tightened ordinary tasks. Its width is $w+3k$ and the assumed scale meets its explicit conditions.

Henceforth $U>5g$ and every $e_i>B$. For exception $i$ choose the following allocation in the inner table.
$$
j_i=\min\{3,\lfloor U/(e_i-B)\rfloor\},\quad S=\sum_i j_i,\quad V=T+S .
$$
If $j_i<3$ then $e_i>U/(j_i+1)+B$. If $j_i=3$ then $e_i>B$. Thus each exception scheduled by the [nine-row construction](two_three_nine_rows.md) meets its actual deadline, since its general date bound has $3L+3k+6\le B$ and $V\le U$. It remains to find the ordinary tasks required by that construction.

**Rounding the allocations loses less than half a unit.** For every $e_i\le(V-1)/3$ we have $j_i\le (V-1)/e_i$. All other tasks satisfy $e_i>U/4$, since $V\ge U-3k$ and $U>5g$. Similarly $e_i-B>U/5$. Hence
$$
 j_i-(V-1)/e_i
 \le (U-V+1)/e_i+ UB/[e_i(e_i-B)]
 \le 24B/U .
$$
Summing gives $S-(V-1)\sum_i1/e_i\le24kB/U<1/2$. Together with the total density condition this gives the following bound for ordinary tasks.
$$
 T-(V-1)\rho_o\ \ge\ 1-S+(V-1)\sum_i1/e_i\ >1/2 .
$$

**Choosing the outer table.** Replace each ordinary short deadline $d$ with three copies of $3d$ and each long deadline $f$ with two copies of $2f$. The resulting integer list has length $T$, reciprocal sum $\rho_o$ and maximum $M\le6g+3w$. The preceding inequality implies $V\le M$, since its left side is nonpositive if every entry is below $V$. Call an original task eligible if its scaled value is at least $V$. If $V\le6g-3w$ all tasks are eligible. Otherwise let $E$ be the number of eligible tasks. Only they can contribute positively to the left side, so
$$
 1/2 < 3E(M-V+1)/M\le 3E(6w+1)/M .
$$
Since $M\ge6g-3w$ (every actual deadline gives this lower bound), the hypotheses give $E\ge15L$. Thus either $6L$ eligible short tasks are available for the first outer table, or $9L$ eligible long tasks for the second. Choose the other group arbitrarily. The inner tables need at most $4k$ further labels per class and both groups are large enough.

For the chosen outer table the group requiring longer deadlines has deadlines at least $\lceil pV/6\rceil$. For all other ordinary tasks use the nine-row bounds. A return spanning the full number of rows takes at most $\lceil pV/6\rceil-L+1\le pg-w$. With fewer cuts or rows the respective bounds are $45L+(p-1)(G+2)$ and $(p-1)G+4+3L+3k$, where $G\le M/6\le g+w/2$. Both are at most $pg-w$. The same outer-table bound and the slack at the ends of ordinary rows ensure timely first visits. This verifies every task. The number of ordinary deadline values is unrestricted, and exceptional deadlines may lie in the ordinary bands.
