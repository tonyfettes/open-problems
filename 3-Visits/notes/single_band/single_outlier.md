# One arbitrary deadline and a group of nearby deadlines

**Theorem.** Among $N$ tasks one has arbitrary positive integer deadline $e$. The other deadlines differ by at most $w$. Take $W=\max(2,w)$. If $N\ge200(W+2)$ and density is at most 1, a 3-Visits schedule exists. The ordinary tasks may have arbitrarily many distinct deadlines. In particular, two ordinary deadlines of arbitrary multiplicity differing by $o(N)$ can accommodate a single task of any deadline for sufficiently large $N$ under the same density bound.

If all ordinary deadlines are at least $N-1$, apply the [second-smallest deadline theorem](../fixed_count/second_minimum.md). Otherwise the largest ordinary deadline is at least $N$, since at only $N-1$ the $N-1$ ordinary tasks would already exhaust the available density. The span implies that each ordinary deadline differs from $N$ by at most $W$. First assume $e<3N-2$.

## Displacement lost to an outlying deadline

Write $s_i=d_i-N$ and clip only the exceptional task's $s_i$ to $[-W,W]$. Apply $1/(N+s)\ge1/N-s/N^2$ to the ordinary deadlines and use $\rho\le1$ to obtain
$$\sum_{\rm ordinary}s_i\ge -N+N^2/e\ge-2N/3.$$
Including the clipped exception, the sum is at least $-2N/3-W$. Handle three cases using actual deadlines. If all deadlines are at least $N$ use round robin. If the maximum is at most $N+1$ use the [maximum-deadline theorem](../fixed_count/upper_deadline.md). If only one deadline exceeds $N$ use the [single-long-deadline theorem](one_fast_one_slow.md). Otherwise some deadline reaches $N+2$ and another exceeds $N$.

Choose the largest integer $k\ge1$ for which at least $3k$ tasks have $s_i\ge2k$. If there is none, take $k=1$. Let $u_i=\min(s_i,2k+1)$. Since at most $3k+2$ offsets strictly exceed $2k+1$,
$$\sum_i u_i\ge-2N/3-6kW.$$
Suppose $b$ tasks have $s_i\ge-k$. The last inequality and $\sum_i u_i\le(3k+1)b-kN$ give $b\ge N/12-3W/2$. Without a qualifying $k$, similarly at least $N/12-3W/2$ tasks have nonnegative offsets because all negative offsets are then at most $-1$ and all clipped positive offsets at most 3.

## Early retirements and positions in three rows

Use the [single-group early-retirement construction](single_cluster_frame.md). Choose $2k$ tasks for list $C$ and $k$ for list $P$. If a qualifying $k$ exists, choose all $3k$ with offsets at least $2k$. Otherwise give $C$ two tasks with offsets at least 0 and 1 respectively and reserve one of offset at least 2 for $P$. Reserve another $W-k$ tasks of offset at least $-k$ to form, with $P$, the fixed suffix $F$. The preceding counts guarantee all choices.

Choose another $k$ tasks to retire in the first $3k$ days, with three consecutive visits each. If $e<N-W$, let the exceptional task go first on days 1, 2, and 3. Its visits then do not depend on the clipped deadline. All other chosen tasks appear before their deadlines even at the end of this segment. Place task $i$ of $C$ on $N-k+i,2N-k+i,3N-2k+i$. Each remaining task appears in three rows of length $N-3k$ ending with the fixed $F$. The last $k$ slots of row one follow the first visits to $C$. Thus ordinary prefix tasks first appear by $N-W$ and a column displacement of $j$ gives an actual gap at most $N-k+j$. The actual suffix dates and both bounds follow directly from the referenced construction's date table.

Each prefix task may use $u_i+k$ as its displacement bound. Each of the $W+3k$ removed tasks loses at most $3k+1$, so the total slack is at least
$$kN-2N/3-6kW-(W+3k)(3k+1)\ge kN/3-22kW.$$
For $N\ge200W$ this exceeds $6W(3k+1)$. Apply the [three-row displacement construction](../binary_bands/binary_rank_sweep.md) with all symbols real. If the largest leftward requirement is $Q$ and largest rightward allowance $P_0$, the construction needs only unweighted net capacity $6P_0Q$. The initial group consumes at most $P_0Q$. Sorting positive and negative entries separately in descending order and taking within-block extrema loses at most $P_0Q$ on each side. An incomplete final group loses at most $P_0Q$, and positive entries left over below a full group lose at most another $2P_0Q$. Here $P_0\le3k+1$ and $Q\le W$, so the three-row permutations exist. Partitioning columns by residue is unnecessary.

If $e\ge3N-2$, first finish all $N-1$ ordinary tasks, then visit the exception three consecutive times. The ordinary deadlines differ from $N-1$ by at most $W+1$ and have density at most 1, so their unclipped offsets have nonnegative sum. Apply the same construction without specifying an exception. The estimate before removing $W+3k$ tasks can only improve. Since $N-1\ge200(W+1)$, this branch is schedulable. The exceptional task appears exactly on day $3N-2$. [Construction and daily verification](../../scripts/calendars/check_single_outlier.py)

## Two ordinary deadlines with an arbitrary integer ratio

**Theorem.** For any positive integers $G,K,e$ suppose $m$ tasks have deadline $G$, $n$ have deadline $KG$, and one task has deadline $e$. Density at most 1 guarantees a 3-Visits schedule at every scale. If an ordinary group is empty or $K=1$, use the two-deadline clocks. Otherwise put $r=G-m$ and $D=Kr-n$. Density gives $D\ge1$ and $e\ge\lceil KG/D\rceil$.

- If $D\ge3$, choose $r$ evenly distributed residues modulo $G$ with days $1+\lfloor jG/r\rfloor$ for $j\ge0$. Give the first three to the exception, with gaps at most $\lceil G/r\rceil\le e$. Give each ordinary short task a distinct other residue modulo $G$. The $r$ selected residues provide $Kr$ positions modulo $KG$, at most three of which are used by the exception. Assign a distinct fixed position to each of the $n=Kr-D$ long tasks.
- If $D=1$, then $e\ge KG$. Treat the exception as an ordinary long task.
- If $D=2$, then $e\ge\lceil KG/2\rceil$. Visit the exception on $1,1+\lfloor KG/2\rfloor,1+KG$, using just two positions modulo $KG$. If $r\ge2$ these use at most two residues modulo $G$. If $K$ is even they use only one. Assign the other tasks as above.

This leaves the case $D=2,r=1,K$ odd, with $m=G-1,n=K-2$. For $K=3$ there are $G+1$ tasks, all of deadline at least $G$, so use the [second-smallest deadline theorem](../fixed_count/second_minimum.md). For $K\ge5$ the exception's deadline suffices for it to be treated as $G$. Cycle through it and the $G-1$ ordinary short tasks three times, then through the $K-2$ long tasks. Their last first visit is on time because $3G+K-2\le KG$. This inequality holds for $G\ge2,K\ge5$, and for $G=1$ the ordinary short group is empty. In every fixed-residue construction keep the first three visits per task and remove empty days. [Checker for both theorems](../../scripts/calendars/check_single_outlier.py)
