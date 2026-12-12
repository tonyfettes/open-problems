# Three rounds with bounded deadline offsets

Let $n$ tasks have deadlines $d_i=n+s_i$ with $|s_i|\le W$, where $W\ge1$ is an integer. Put

$$
K=\sum_i s_i,\qquad
R=\frac{W(W+1)}2,\qquad T=(W-1)R,\qquad
C(W)=W^2+R^2+(2W+1)T+1.
$$

**Theorem.** If $K\ge C(W)$, a 3-Visits schedule exists. It can consist of three rounds of length $n$, each visiting every task exactly once. Given the deadlines, the schedule takes $O(n+W^2)$ time to construct.

Between consecutive rounds a task of offset $-q$ must move forward at least $q$ positions, while a task of offset $s>0$ can move back by up to $s$ positions.

## Repeating the same exchange in succession

Take $k$ ordered lists of size $q$ called $D_1,\ldots,D_k$ and $k$ ordered lists of size $s$ called $N_1,\ldots,N_k$. Each task in $D_j$ has offset $+s$ and each in $N_j$ has offset $-q$. Select another $q$ tasks with offset $+s$ as list $D_0$. In the same segment of the three rounds use

$$
\begin{aligned}
&D_0\ (D_1N_1)(D_2N_2)\cdots(D_kN_k),\\
&D_0\ (N_1D_1)(N_2D_2)\cdots(N_kD_k),\\
&(N_1D_0)(N_2D_1)\cdots(N_kD_{k-1})\ D_k.
\end{aligned}
$$

Each $N_j$ moves earlier by $q$ positions twice. Each $D_j$ either stays at its rank or moves later by $s$ per step. Regardless of $k$, only one copy of $D_0$ is required. The rows have equal length, so the segments can be concatenated.

For a single remaining task of offset $-q$ called $X$, take two lists each containing $q$ tasks of **any positive offset**, denoted $P,Q$, and use rows $PQX,PXQ,XPQ$. Task $X$ moves earlier by $q$ each step and the others move later by at most one.

## Allocating the deadline types

1. Reserve $W$ positive-offset tasks for the last $W$ positions of all three rounds. There are enough because $K\ge C(W)>W^2$. This removes at most $W^2$ units of positive offset.
2. For each positive offset $s$, reserve up to $R$ remaining tasks of that type, taking all if fewer than $R$ remain. These supply the $D_0$ lists for the segments and cost at most $R\sum_{s=1}^W s=R^2$ total positive offset.
3. For each pair $q,s$ extract as many batches as possible of $q$ tasks with offset $+s$ and $s$ with offset $-q$. Combine all batches for a given pair into one segment. If a segment exists, step 2 reserved for that $s$ the full $R$ tasks since some $+s$ tasks remained for allocation. Across all segments for a given $s$ the total length of $D_0$ is at most $\sum_{q=1}^W q=R$. A type too small to leave any tasks after reservation produces no segment.
4. After that step let the unused, unreserved total positive offset be $P$ and total absolute negative offset $D$. Each batch in step 3 uses equal totals on the two sides, so

   $$
   P-D\ \ge\ K-W^2-R^2\ \ge\ (2W+1)T+1.
   $$

   If some offset $-q$ still had at least $W$ tasks, no positive type $+s$ could still have at least $q$ tasks, or step 3 could extract another batch. Remaining counts only decrease, so one pass per pair guarantees this property. Thus every positive type would have at most $W-1$ tasks, giving $P\le(W-1)R=T$, a contradiction. Every negative type therefore has at most $W-1$ tasks left and $D\le T$.
5. Since $P\ge D+(2W+1)T+1\ge 2WD$, at least $2D$ unreserved positive-offset tasks are still unused, enough to handle every remaining short task by the $PQX$ construction. Fix the ranks of other tasks and put the $W$ tasks reserved in step 1 at the end.

All negative-offset tasks occur before the last $W$ cells of round one, so their first visit is by $n-W\le d_i$. The others start by $n$. Rank changes within the segments bound the successive gaps. The construction traverses $W^2$ type pairs and performs a constant number of list insertions and removals per task.

## Relation to unit density

The identity

$$
\rho
=1-\frac{K}{n^2}
 +\frac1{n^2}\sum_i\frac{s_i^2}{n+s_i}
$$

shows that $\rho\le 1-C(W)/n^2$ suffices for $K\ge C(W)$. Thus for fixed $W$ this result covers densities within $O_W(n^{-2})$ of one from below at the stated bound. At $\rho=1$, however, $K=\sum_i s_i^2/(n+s_i)$. For fixed $W$ and sufficiently large $n$, this is at most about $W^2$, so the theorem leaves open the small-total-offset case at unit density.

**Verification.** Run [check_width_packets.py](../../scripts/calendars/check_width_packets.py) to generate complete schedules for fixed-seed mixed-multiplicity samples with $1\le W\le8$ and an enumerated sample for $W=2$. Across 1,536 instances it checks first visits, successive gaps and round multiplicities day by day.
