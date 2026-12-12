# Two exact common deadlines $2g,3g$ accommodate an arbitrary third deadline

**Theorem.** Suppose $a$ tasks have deadline $2g$, $b$ have deadline $3g$, and $k$ have deadline $e$, with $g,e,k$ positive integers. If $a,b\ge4k$ and
$$
\frac a{2g}+\frac b{3g}+\frac{k}{e}\le1,
$$
then a three-visit schedule exists. This holds for all $g,e,k$, even when the third deadline is shorter than both common deadlines. For $k=1$ there is also a [construction without lower bounds on ordinary multiplicities](two_three_one_rare.md). [Full program and day-by-day checks](../../scripts/calendars/check_sparse_exact_two_three.py)

## Four column blocks with different slack costs

Put $D=6g-3a-2b$. The density condition is equivalent to $De\ge6gk$. Since $D\le6g$, we have $e\ge k$, and $a,b\ge4k$ implies $g\ge10k/3\ge3k$. In a calendar with exactly $g$ columns per row choose one small schedule from the table for each third-class task. Read each word by rows. Lowercase letters denote distinct $2g$ tasks, uppercase letters other than $X$ denote distinct $3g$ tasks, and $X$ denotes the third-class task.

| Cost $j$ | Columns $h_j$ | Ordinary counts $(a_j,b_j)$ | Small schedule word | Positions of $X$ (row, column) |
|---:|---:|---|---|---|
| 0 | 1 | $(2,0)$ | `abababXXX` | $(7,1),(8,1),(9,1)$ |
| 1 | 3 | $(3,4)$ | `aaaAbcBCDXbcABCbDcXXABCD` | $(4,1),(7,1),(7,2)$ |
| 2 | 3 | $(4,2)$ | `aaabcdXABbcdXbAcBdXAB` | $(3,1),(5,1),(7,1)$ |
| 3 | 3 | $(3,3)$ | `XXXabcABCabcAaBbCcABC` | $(1,1),(1,2),(1,3)$ |

The cost is $6h_j-3a_j-2b_j=j$. Direct inspection shows that each ordinary task appears exactly three times, with first visit and return gaps at most $p h_j$ at original width $h_j$, where $p$ is 2 or 3 for the respective classes.

To juxtapose $m$ copies of one small schedule, replace each original column by $m$ columns, one per copy in order among the $m$ copies. Then put different types side by side. Each ordinary gap, including from day zero, is still at most $p g$. If the row difference is below $p$, even the row's final slot is on time. If it equals $p$ the task's column did not increase and still does not after insertion. The first visit still falls no later than row $p$.

## Selecting adjacent costs using density

If $D\ge3k$, use only cost-3 schedules. Place them at the front of each row. Cycle through the $k$ third-class tasks three times in fixed order within the first $3k$ days. This is precisely the placement above, so first visits and return gaps are at most $k\le e$.

If $D<3k$ put $j=\lfloor D/k\rfloor\in\{0,1,2\}$ and $s=(j+1)k-D$, so $1\le s\le k$. Place $s$ copies of cost $j$ first, then $k-s$ of cost $j+1$. Total cost is exactly $D$. Write $P=6g/(j+1)$. Then $P\ge2g\ge D$, hence
$$
e\ge 6gk/D=P+Ps/D\ge P+s.
$$
The first three table rows share a property. In the leading $s$ copies the $X$ tasks first appear on days $P+1,\ldots,P+s$. Read the return gaps from the table. At cost 0 both equal $g$, at cost 1 they are $3g,s$, and at cost 2 both equal $2g$. All are at most $e$.

The higher-cost schedules further back lie within the first $3k$ columns of each row. At costs 1 and 2 the $X$ tasks first appear by $3g+3k,2g+3k$ respectively, and at cost 3 the $X$ tasks finish in row one. For $j=0$ we have $e>6g$, for $j=1$ we have $e>3g$, and for $j=2$ we have $e>2g$. Together with $g\ge3k$, all first and return visits are on time. In particular, return gaps at higher costs 1 and 2 are at most $3g,2g$ respectively, and at cost 3 at most $k$.

## Restoring the remaining ordinary tasks

The small schedules use at most $4k$ ordinary tasks of each class. Let $a',b'$ count the remaining ordinary tasks and $h$ the remaining columns. The selected small schedules have total cost at most $D$, so by definition $3a'+2b'\le6h$. The remaining ordinary tasks fit these columns.

Alternate two short tasks or cycle through three long tasks per column. If the remainders of both classes would need two columns but only one remains, they must be one short and one long task, since one short and two long would require $3+2\cdot2>6$. Alternate the short and long tasks in that column. Otherwise assign separate columns to each class. Give every task exactly three visits and delete empty days. The proof uses only the four words and integer inequalities.
