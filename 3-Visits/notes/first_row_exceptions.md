# Few exceptional tasks relative to the number of vacant columns

Let $D-r$ tasks have the positive integer deadline $D$, and let $k$ further tasks have arbitrary positive integer deadlines $e_i$, with $1\le r<D$ and $\sum_i D/e_i\le r$.

**Theorem.** If $9k\le4r$ and $D>12kr$, there is a three-visit schedule keeping all $D-r$ common tasks in fixed columns. The exceptional deadlines have no upper bound.

Draw three rows of $D$ days. We will use at most $r$ distinct column indices for the exceptional visits. Place each common task in one of the other columns in all three rows. If $3k\le r$, the exceptional tasks can simply finish on the first $3k$ days, since $e_i\ge D/r>12k$. This includes the empty exceptional list.

Now $s=3k-r>0$. We need to move at least $s$ visits out of row one. For each task let
$$
 q_i=\min\left(3,\left\lfloor (D+12k)/e_i\right\rfloor\right).
$$
Since $\sum_i q_i\le (D+12k)r/D<r+1$, integrality gives $\sum_i(3-q_i)\ge s$. Choose tasks with $q_i<3$ until the sum of their $3-q_i$ first reaches or exceeds $s$. There are $t\le s$ selected tasks. Write $Z$ for the sum of their $q_i$ and $L=3t-Z$. Then $L\ge s$, and $3t\le3s\le r$ by $9k\le4r$.

Finish the $k-t$ unselected tasks with three consecutive visits each at the beginning of row one. Index the selected tasks by $i=1,\ldots,t$. Give them the following row-one dates.

| $q_i$ | Dates |
|---:|---|
| 0 | None |
| 1 | $\lfloor D/2\rfloor+i$ |
| 2 | $\lfloor D/3\rfloor+i$ and $\lfloor2D/3\rfloor+i$ |

Give those same tasks their outstanding $L$ visits on days $D+1,\ldots,D+L$, in any order with the right multiplicities. These dates reuse the left end of row one as column indices. The number of distinct reserved columns is at most
$$
 \max\{3(k-t),L\}+Z
 =\max\{3k-L,3t\}\le r.
$$
The first-row date ranges in the table are disjoint from each other and the initial $3(k-t)$ days. Indeed $s>0$ implies $r\ge3$, and $D>12kr$ separates consecutive anchor groups by at least $D/6-1>t-1$ and the first group from the initial prefix.

For each selected task, $q_i<3$ gives $e_i>(D+12k)/(q_i+1)$. Its first wait, its gaps in row one, and the wait to its first visit in row two are all at most $D/(q_i+1)+3k+1$ by the displayed dates. This is at most $(D+12k)/(q_i+1)$ for $q_i\le2$ and $k\ge1$. Every gap inside row two is at most $L\le3k<e_i$. Unselected tasks finish by $3k$, and the fixed columns give the common tasks first visits by $D$ and return gaps exactly $D$. This proves the theorem.

For a density-one boundary family take $r=9u$, $k=4u$, $D=600u^2$, with $u$ copies of each of $D/3,2D/5,D/2,2D/3$, for positive integers $u$. The four ratios $D/e_i$ sum to nine per group, and $9k=4r$. At this boundary $3k>r$, so the exceptional visits exceed the available space in the first row by $3u$ days.
