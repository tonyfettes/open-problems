# Rounding with all external pairs fixed can fail for four deadlines

The three-deadline proof uses a local statement. Suppose two perfect matchings differ on one alternating cycle and a fractional mixture of them meets all integer quotas. The pairs outside the cycle can be fixed while rematching its rows and columns to meet the same quotas. The counterexample below refutes this statement for four deadlines. It occurs in an actual schedulable 2-Visits instance of density exactly 1.

## 1. A 16-cycle that cannot be rounded in isolation

Take deadlines $(34,36,40,42)$ with multiplicities $(17,3,10,7)$. There are 37 tasks and the density is $1/2+1/12+1/4+1/6=1$. The backward recurrence from the reserved-day lemma gives rows $A=\{6,\ldots,42\}$ and slots $T=\{1,\ldots,5\}\cup\{43,\ldots,74\}$. Edge $(p,t)$ can be labeled with deadline $d$ when $p\le d$ and $t-p\le d$. [ICALP 2026, Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

The table shows eight rows and their two matchings. An edge usable for a shorter deadline can also serve a task with a longer deadline.

| Reserved day $p$ | 7 | 9 | 15 | 21 | 27 | 25 | 19 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Slot in $M_-$ | 47 | 43 | 51 | 57 | 63 | 67 | 59 | 53 |
| Slot in $M_+$ | 43 | 51 | 57 | 63 | 67 | 59 | 53 | 47 |

To reconstruct the shared pairs on the other 29 rows, match the remaining reserved days and slots in increasing order, then exchange the slots on each of these seven pairs of reserved days.

$$
(6,16),\ (8,20),\ (10,23),\ (11,22),\ (12,24),\ (17,28),\ (35,40).
$$

Counting each edge by its shortest eligible deadline gives $(15,1,8,5)$ external edges in the four respective classes. Even if external edges can be relabeled, the cycle therefore needs at least 2 edges eligible for 34, 4 for 36, and 6 for 40. These cumulative conditions are equivalent to assigning two cycle edges to each of the four deadlines.

| Cycle matching | Edge counts by shortest eligible deadline 34, 36, 40, 42 | First three cumulative counts |
|---|---|---|
| $M_-$ | $(1,3,3,1)$ | $(1,4,7)$ |
| $M_+$ | $(3,1,1,3)$ | $(3,4,5)$ |
| Half of each | $(2,2,2,2)$ | $(2,4,6)$ |

Any two cumulative quotas can be met integrally within the cycle. Use $M_+$ for the first two, or $M_-$ for the last two. For the first and third alone, choose $(47,43,57,63,67,51,59,53)$ in table order to obtain $(2,2,6)$.

**Why arbitrarily many internal chords cannot help.** For these eight rows and eight columns, the sum of all $t-p$ is the column sum minus the row sum, or 304, for every pairing. Assigning two edges to each class gives a deadline sum of $2(34+36+40+42)=304$ as well. Since $t-p\le d$ holds edge by edge, every edge must satisfy $t-p=d$ with equality. Inspect the eight slots in the table. For each row the only two choices with differences in $\{34,36,40,42\}$ are precisely its two listed choices. These equality edges form a 16-cycle with just two perfect matchings, obtained by taking alternate edges. Both miss the target counts. This proves infeasibility without enumeration.

**Changing one external edge suffices.** Start from $M_+$. Internal edge $(9,51)$ has shortest deadline 42 and external edge $(14,44)$ has shortest deadline 34. After exchanging slots, $(9,44)$ needs 36 and $(14,51)$ needs 40. The four counts on the whole graph change from $(18,2,9,8)$ to exactly the required $(17,3,10,7)$. The old external edge had $14+34-44=4$ days of slack, and the new edges have 1 and 3 days of slack respectively.

The two full matchings differ on this cycle alone, so they are adjacent in the ordinary assignment polytope. Their midpoint is also a vertex after adding the first two cumulative quotas. The first quota cuts the edge at its midpoint and the second holds with equality at both endpoints. The third cumulative count there is 30. Matching the whole graph in increasing order of reserved days and slots gives $(29,31,35)$, and the two reserved days after day 40 can only use 42. Thus the global optimum on this input is 35. This rules out starting from an arbitrary qualifying fractional segment and rounding with all external pairs fixed throughout. Choosing a special global optimum or using a fractional solution constructed from density remains a separate approach.

## 2. Two dimension restrictions in the three-deadline proof

With $q$ deadlines, let $R_j$ count the edges eligible for the $j$-th shortest deadline. The largest deadline is automatic for a perfect matching, leaving $q-1$ cumulative quotas. Turning the last one into a maximization objective leaves $q-2$ half-spaces. With three deadlines there is just one cut, so a fractional optimal vertex can lie on an edge of the original polytope. With four deadlines there are two cuts, and a vertex can lie in the interior of a two-dimensional face. Even if a cycle is additionally specified, the preceding section exhibits a possible rounding obstruction. [Single quota and the assignment polytope](../special_cases/matching.md)

The four labels contribute $(1,1,1),(0,1,1),(0,0,1),(0,0,0)$ to the three counts. The displacement from $M_-$ to $M_+$ in the example is $D=(2,0,-2)$. To decide whether two cumulative changes differ by an integer multiple of the primitive vector $(1,0,-1)$ requires comparing both integers $y$ and $x+z$. Switching each row from $M_-$ to $M_+$ in table order gives the following eight pairs $(y,x+z)$, from the start to just before returning.

$$
(0,0),\ (1,0),\ (0,-2),\ (-1,-3),\ (-2,-4),\ (-3,-4),\ (-2,-2),\ (-1,-1).
$$

They are pairwise distinct, returning to $(0,0)$ only after a full circuit. In the original planar triangular lattice, winding twice in a primitive direction forces a previous height to recur early. Identifying points periodically in the primitive direction in the three-dimensional lattice yields $S^1\times\mathbb R^2$, where a simple closed curve can wind twice. This lattice path, realized by actual dates, exhibits the failing step of the original cut-point lemma. [Three-deadline cut-point lemma](../special_cases/cycle_rounding.md#3-a-cut-point-lemma-on-the-triangular-lattice)

## 3. What still generalizes

- **Density at most 1 still guarantees fractional feasibility.** Scale all deadlines and multiplicities by a common multiple of the deadlines. All clock ceilings in the required half-open intervals then disappear. Projecting to the original dates gives a fractional matching. Both steps work for any finite number of deadlines. Moving a row to an earlier slot also preserves its label for any number of deadlines. [Scaling and projection](../special_cases/cycle_rounding.md#5-return-to-2-visits)
- **Local problems involving only three labels still admit rounding.** If both endpoints have the same pairs and labels outside the cycle and together use at most three labels on it, apply the original theorem to those labels. Cumulative quotas between the same two used labels now constrain the same count, so retain the strongest.
- **Density gives slack on the whole graph.** For any deadline assignment and pairing, total slack equals $\sum_i d_i+\sum_{p\in A}p-\sum_{t\in T}t$. By Cauchy–Schwarz, $\sum_i d_i\ge n^2/\rho$, with strict inequality unless all deadlines are equal. Also, the $i$-th reserved day is at least day $i$, so $\sum_T t-\sum_A p\le n^2$. Thus when density is at most 1 and deadlines differ, total slack is strictly positive, although a local cycle can exhaust its own slack. An exchange argument must identify which external edges can be used and how the exchange meets all quotas simultaneously. Positive total slack alone does not establish this.

There is also a complexity limit for arbitrary numbers of deadlines. If this polynomial-size matching LP exactly decided integer feasibility at **every density**, it would give a polynomial-time algorithm for general 2-Visits. The general decision problem is strongly NP-complete even when each deadline occurs at most twice. An existence proof restricted to density at most 1 is consistent with this hardness result. [ICALP 2026, Section 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)
