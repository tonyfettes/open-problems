# A unit-density construction when all deadlines are near the task count

**Subsequent result.** [Cumulative capacities](../fixed_count/cumulative_rows.md) give the sufficient condition $n\ge7W$ at density one. The constructions below also supply ingredients for other proofs.

**Theorem.** Suppose $n$ tasks have positive integer deadlines satisfying $|d_i-n|\le W$ with $W\ge1$. Let $C(u)$ be the explicit threshold from the [three-round construction for bounded offsets](../fixed_count/fixed_width_packets.md) and set
$$
N(W)=C(W+1)+(W+3)(W+1).
$$
If $n\ge N(W)$ and density $\rho\le1$, all tasks admit three visits. Multiplicities are arbitrary, and as few as one or two tasks may have deadline above $n$. For fixed $W$ only the finite range $n<N(W)$ needs separate treatment. Since $C(W)=O(W^4)$ the theorem also covers $W=o(n^{1/4})$. [Construction and day-by-day verification](../../scripts/calendars/check_single_cluster_frame.py)

## Gaining one day of slack between visits

Write $s_i=d_i-n$. From
$$
\sum_i s_i\ge\sum_i\frac{s_i^2}{d_i}\ge0
$$
we see that if $b$ offsets are nonnegative then $n-b\le bW$, hence $b\ge n/(W+1)\ge W+2$. The first inequality follows by expanding $1/(n+s_i)$ termwise and using $\rho\le1$.

If every deadline is at least $n$, use round robin. If the maximum is at most $n+1$ apply the [maximum-deadline theorem](../fixed_count/upper_deadline.md). If just one deadline exceeds $n$ use the [single-long-deadline construction](one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline). Otherwise select $P$ with deadline at least $n+2$ and another task $C_2$ with deadline at least $n+1$. Choose $C_1$ of deadline at least $n$ and a negative-offset task $A$ to finish early. Besides $P,C_1,C_2$ reserve $W-1$ nonnegative-offset tasks to form, with $P$, an ordered list $F$ of length $W$ ending in $P$. The lower bound on $b$ ensures these choices exist.

Fix days for the three special tasks as follows.
$$
A:(1,2,3),\qquad C_1:(n,2n,3n-1),\qquad C_2:(n+1,2n+1,3n).
$$
Their first visits and both gaps meet the respective deadlines. Divide the remaining days into three rows, each of $n-3$ slots.

| Row | Actual days |
|---|---|
| First | $4,5,\ldots,n-1$, followed by $n+2$ |
| Second | $n+3,n+4,\ldots,2n-1$ |
| Third | $2n+2,2n+3,\ldots,3n-2$ |

In each row list the tasks outside $A,C_1,C_2,F$, then append the same $F$. If a task moves right by $u$ columns between rows, its actual gap is at most $n-1+u$. Ordinary slot $i$ of row one is day $3+i$, with the last slot two days later than that rule. Slot $j$ of rows two and three is respectively day $n+2+j$ or $2n+1+j$. Thus the allowed increase in column index is $d_i-(n-1)=s_i+1$, one more day than in an ordinary three-row permutation. In particular every task in $F$ may stay put.

## Filling the remaining positions in the three rows

Let $q=n-3-W$ be the row length after removing $F$. The $W+3$ removed tasks have total offset at most $W(W+3)$, so the remaining effective offsets satisfy
$$
\sum_{i\ \text{retained}}(s_i+1)
\ge q-W(W+3)=n-(W+3)(W+1)\ge C(W+1).
$$
Apply the bounded-offset three-round construction to these $q$ tasks with virtual deadlines $q+s_i+1$. Each effective offset has absolute value at most $W+1$, giving three permutations in which rightward movement in each step is at most $s_i+1$. Place these permutations in the actual calendar for the required visit gaps.

Before $F$ in row one, first visits occur by day $3+q=n-W$. Within $F$ all except $P$ first appear by day $n-1$. The last task $P$ first appears on day $n+2$, as its chosen deadline allows. All first visits and returns are on time and the three rows together with the special tasks use exactly $3n$ days.

The checker uses exact integer arithmetic for density and checks each task in the generated word day by day. Examples include the unit-density family for $W=2,\ldots,11$ with $(n-W)/2$ tasks of deadline $n-W$ and $(n+W)/2$ of deadline $n+W$. They also cover just two positive offsets, an instance with every offset type present, and degenerate branches. The proof is independent of the sample enumeration.

## Width proportional to the number of tasks

**Stronger theorem.** For any $W\ge1$, if $n\ge2\,000\,000W$, $|d_i-n|\le W$, and $\rho\le1$, a three-visit schedule exists with no bound on class multiplicities. Thus single-cluster instances whose offsets are all $o(n)$ have schedules for sufficiently large $n$. The constant follows from the uniform bounds below. The earlier $N(W)$ may be smaller for small widths. [Full construction and checker](../../scripts/calendars/check_linear_single_cluster.py)

### Choosing how many tasks retire early

Use the preceding constructions for round robin, maximum deadline at most $n+1$, and a single long deadline. Otherwise choose the largest positive integer $t$ such that at least $3t$ tasks satisfy $s_i\ge 2t$, and set $k=t$. If none exists take $k=1$. We have $1\le k\le W$ and fewer than $3k+3$ tasks with $s_i>2k+1$. Truncate all offsets to $s'_i=\min(s_i,2k+1)$. By $\sum_i s_i\ge0$,
$$
\sum_i s'_i\ge -(3k+3)W\ge-6kW.
$$
If $b$ tasks satisfy $s_i\ge-k$, this sum is at most $(2k+1)b-k(n-b)$, hence $b\ge(n-6W)/4$.

Choose $2k$ tasks for list $C$ and another $k$ for list $P$. If a qualifying $t$ existed, choose all $3k$ with offset at least $2k$. Otherwise choose $C_1,C_2,P$ as above, with first offset nonnegative, second at least $1$ and last at least $2$. A third nonnegative offset exists because at least $n/(W+1)>3$ offsets are nonnegative.

Outside $C,P$ choose $W-k$ tasks of offset at least $-k$. Together with $P$ they form a fixed suffix $F$ of length $W$ whose last $k$ entries are $P$. The bound on $b$ suffices. Choose any $k$ other tasks and give each three consecutive visits within the first $3k$ days. All appear before $n-W$. Put task $i$ of $C$ on
$$
n-k+i,\qquad 2n-k+i,\qquad 3n-2k+i\qquad(1\le i\le2k).
$$
Each of these tasks meets its deadline, including the special choice for $k=1$.

Put the other tasks in three rows of length $n-3k$, each ending with $F$. The first $n-4k$ positions of row one are days $3k+1,\ldots,n-k$, and its last $k$ are days $n+k+1,\ldots,n+2k$. Rows two and three occupy consecutive days $[n+2k+1,2n-k]$ and $[2n+k+1,3n-2k]$. Thus a column increase of $v$ gives a gap at most $n-k+v$, so a task tolerates an increase of $s_i+k$. All ordinary prefix tasks appear by $n-W$. The first $W-k$ suffix tasks appear by $n-k$ and the last $k$ by $n+2k$. It remains to control column increases in the ordinary prefix.

### Partitioning the ordinary prefix into equally spaced columns

The ordinary prefix has $m=n-W-3k$ tasks. Write $b_i=s'_i+k$ and $B=\sum_{\rm ordinary}b_i$. Each of the $W+3k$ removed tasks satisfies $s'_i\le2k+1$, giving
$$
B\ge nk-6kW-(W+3k)(3k+1)\ge nk-22kW\ge 3nk/4.
$$
Take $L=\max(1,\lfloor k/2\rfloor)$ and partition the prefix into $L$ groups by column index modulo $L$. Task $i$ permits local rank increase $u_i=\lfloor b_i/L\rfloor$ in its group. Actual column movement is local movement times $L$, so this is legal. Let $Q=\lceil W/L\rceil$. We have
$$
-Q\le u_i\le 10,\qquad Z=\sum_i u_i\ge\frac{B-m(L-1)}L\ge\frac{nk}{4L}.
$$
The upper bound uses $(3k+1)/L\le10$. Sort $u_i$ in descending order and distribute tasks cyclically among the groups. Group sizes then match the numbers of slots in the residue classes. Group sums differ by at most $2(10+Q)$. To see this, pad the last incomplete round with $-Q$. In the decreasing row order, the sum of termwise differences between any two groups is at most the largest value minus the smallest, since a term of one group is at least the next term of the other. Removing padding changes a group's sum by at most $Q$. Each group sum is therefore at least $nk/(4L^2)-2(10+Q)>0$.

### Grouping nearby negative offsets

In each group round every negative $u_i=-q$ down to $-\widehat q$. For $2^j\le q<2^{j+1}$ choose $\widehat q$ to be the smallest multiple of $\max(1,2^{j-7})$ at least $q$. Thus
$$
0\le\widehat q-q\le q/128,\qquad
\max\widehat q\le 2Q,\qquad R=\sum_{\text{distinct }\widehat q}\widehat q\le 520Q.
$$
Each dyadic interval produces at most 129 distinct values, all at most $2^{j+1}$. Summing over intervals gives the bound on $R$. The sum counts distinct values, so a repeated negative offset contributes only once.

Each group sum is positive before rounding, so its total absolute negative offset is at most its total positive offset, at most $10(n/L+1)$. After geometric rounding its offset sum $S$ therefore satisfies
$$
S\ge\frac{nk}{4L^2}-2(10+Q)-\frac{10}{128}(n/L+1)
\ge\frac n{8L}-21-2Q\ge120\,000Q+1.
$$
The last step uses $Q\le2W/L$ and $n\ge2\,000\,000W$.

Apply the exchange blocks of the [bounded-offset construction](../fixed_count/fixed_width_packets.md#repeating-the-same-exchange-in-succession) group by group. The actual calendar already has a fixed suffix, so no further suffix is needed within a group. We verify the task counts below.

1. For each positive offset $p\le10$, reserve $R$ tasks (or all if fewer exist) for the initial groups of exchange blocks. Their total positive offset is at most $55R$.
2. For each $(\widehat q,p)$ remove as many full batches of $\widehat q$ positive tasks and $p$ negative tasks as possible. Each removes equal positive and negative totals. All batches of the same pair share an initial group of length $\widehat q$. For each $p$ the combined initial length is at most $R$. If fewer than $R$ were reserved for a type, there are no remaining positive tasks of that type for batching.
3. Let $V$ be the remaining unreserved positive total and $D$ the absolute negative total. Then $V-D\ge S-55R>110Q$. If any negative type had at least 10 tasks remaining, each positive type could have at most $\widehat q-1$, or another batch could be removed. This would give $V\le55\cdot2Q$, a contradiction. Thus every negative type has at most 9 remaining and $D\le9R$.
4. Also $S\ge226R+1$, so $V-D\ge171R\ge19D$. Each positive task has offset at most $10$, leaving at least $2D$ unreserved positive tasks. For each task of offset $-\widehat q$ use two groups of $\widehat q$ arbitrary positive tasks each, moving the task $\widehat q$ slots earlier per row as in the original construction. All other tasks stay in place.

This gives three legal local permutations per group. Interleave the groups by column residue in the prefix and append the fixed suffix to obtain the entire $3n$-day schedule. The checker verifies the full visit word and separately checks large negative offsets requiring geometric rounding and the three-row displacements within groups.
