# Quadratic displacement slack suffices for three permutations

**Theorem.** Give each real symbol $i$ and virtual symbol $j$ integer displacement bounds $s_i,v_j$ respectively, all of absolute value at most $W\ge1$. If
$$2\sum_i s_i+\sum_j v_j\ge80W^2,$$
then there are three permutations of the same symbols such that each real symbol increases its rank by at most $s_i$ on either step and each virtual symbol increases its rank by at most $v_j$ overall.

**Scheduling corollary.** For [two deadline bands near a base and its double](binary_bands.md), choosing end blocks according to the actual short-task deficit requires only $\min(m,r)\ge85(W+3)^2$ and allows an odd number of long tasks. Thus when both groups have size at least a fixed fraction of the scale, the construction handles $w=o(\sqrt g)$. Quadratic order is necessary for a permutation theorem based solely on net capacity. Take $W$ virtual symbols, one with bound $-W$ and the other $W-1$ with bound $W$. Net slack is $W^2-2W$, yet among $W$ positions no symbol can move left by $W$.

## Choosing blocks by capacity and demand

Real and virtual symbols have weights two and one respectively. For each type sort the positive-offset symbols by decreasing capacity and the negative-offset symbols by decreasing demand (absolute offset). Process the four combinations of negative and positive types in turn. In one pairing let $s$ be the next demand. Take the indicated number of positive symbols as block $D$ and write $v$ for its minimum capacity. Then take the indicated number of negative symbols as $N$, using all if fewer remain. Zero-offset symbols and surplus positive symbols can stay fixed.

| Positive, negative | $\lvert D\rvert$ | Maximum $\lvert N\rvert$ | Row one | Row two | Row three |
|---|---:|---:|---|---|---|
| Virtual, virtual | $s$ | $v$ | $DN$ | $DN$ | $ND$ |
| Virtual, real | $2s$ | $v$ | $D_1D_2N$ | $D_1ND_2$ | $ND_1D_2$ |
| Real, virtual | $s$ | $2v$ | $DN_1N_2$ | $N_1DN_2$ | $N_1N_2D$ |
| Real, real | $s$ | $v$ | See below | See below | See below |

In the second case take $|D_1|=|D_2|=s$, and in the third take $|N_1|=\min(v,|N|)$. Even if $N$ is short, its negative symbols move left by the amount determined by the size of $D$, and the positive symbols move a shorter distance to the right.

For the real-real pairing first take $s$ positive symbols as $D_0$, then take successive pairs $D_i,N_i$ as in the table, for $k$ pairs in total. The rows are

$$
\begin{array}{l}
D_0\ (D_1N_1)\ (D_2N_2)\cdots(D_kN_k),\\
D_0\ (N_1D_1)\ (N_2D_2)\cdots(N_kD_k),\\
(N_1D_0)\ (N_2D_1)\cdots(N_kD_{k-1})\ D_k .
\end{array}
$$

Each $N_i$ crosses $D_i,D_{i-1}$ respectively on its two moves. Taking blocks by decreasing demand ensures both contain enough positive symbols. The rightward moves of each $D_i$ are at most $|N_i|,|N_{i+1}|$ respectively. Decreasing capacities ensure that the latter block also fits the minimum capacity in $D_i$. The missing exchanges at the ends only reduce displacement.

## Bounding the loss by the square of the width

If too few positive symbols remain to form the required $D$, put them all in a fixed suffix. Do the same if the real-real pairing lacks enough for its initial $D_0,D_1$. For a fixed combination of types, positive capacity consumed minus negative demand processed is at most $18W^2$:

- In each positive block the weighted excess over the minimum capacity is at most $4W$ times its capacity range. The blocks form disjoint intervals in the same sorted list, so these ranges sum to at most $W$, for a total of at most $4W^2$.
- Counting every demand in a negative block at its maximum likewise overcounts by at most $4W^2$ in total.
- For full blocks evaluated at these uniform values, each table row uses equal weighted capacity and weighted demand. Only the final negative block per pairing can fall short of its specified maximum, losing at most $4W^2$ weighted demand.
- Fewer than $2W$ positive symbols are discarded, costing at most $4W^2$. The starting block of a real-real pairing, if used, costs at most another $2W^2$.

If any negative type remains unfinished, both positive types paired with it have been exhausted or discarded to the suffix. No unused positive capacity remains, while all four pairings together lost at most $72W^2$, contradicting initial net capacity at least $80W^2$. Concatenating the segments gives the permutations. [Construction and symbol-by-symbol check](../../scripts/calendars/check_binary_rank_sweep.py)
