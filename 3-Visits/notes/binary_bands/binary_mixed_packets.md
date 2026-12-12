# Three permutations with bounds on successive and overall displacements

Give every real symbol an integer $s_i$ and every virtual symbol an integer $v_i$, all of absolute value at most $W\ge1$. We seek three permutations of all symbols such that each real symbol increases its rank by at most $s_i$ on either step and each virtual symbol increases its rank by at most $v_i$ overall. Put
$$
N=2\sum_i s_i+\sum_i v_i .
$$
**Lemma.** If $N\ge100(W+1)^4$, such permutations exist. [Construction routine `packet_rows`](../../scripts/calendars/check_binary_mixed_packets.py)

Give real symbols signed capacities $2s_i$ and virtual symbols signed capacities $v_i$. It suffices to match positive capacity $P$ with negative capacity $-Q$. For each positive real type with capacity $2s$, first reserve up to $J=W(W+1)/2$ symbols, or all of them if fewer exist. For each pair of opposite-sign types, extract as many whole batches of $Q$ positive and $P$ negative symbols as possible from the unreserved symbols. Denote these lists by $D,B$.

* If both types are virtual, take rows $DB,DB,BD$. The respective overall displacements are exactly $P,-Q$.
* If the positive type is real and the negative virtual, split $B=B_1B_2$ equally and use $B_1DB_2$ for the middle row. Each positive symbol moves right by $P/2$ per step.
* If the positive type is virtual and the negative real, split $D=D_1D_2$ equally and use $D_1BD_2$ for the middle row. Each negative symbol moves left by $Q/2$ per step.
* If both types are real, write $P=2s,Q=2q$. Split each batch into two groups, each with $q$ positive and $s$ negative symbols. All groups of this pair of types share one reserve of $q$ positive symbols. Use [successive exchanges in three rows](../fixed_count/fixed_width_packets.md). Every negative symbol moves left by $q$ twice, and every positive symbol moves right by at most $s$ per step. The total reserve needed per positive real type is at most $\sum_{q=1}^W q=J$. If it participates in a whole batch, some symbols were left after reserving, so its original reserve was the full $J$.

Each segment has equal lengths in all three rows, so concatenate them. After processing all type pairs, let $P_0,D_0$ be the remaining unreserved positive capacity and absolute negative capacity. Then $P_0-D_0\ge N-2J^2$ because each batch consumes equal amounts of both signs. If at least $2W$ symbols of one negative type remain, fewer than $2W$ symbols of every positive type remain, since otherwise another batch of that pair could have been extracted. The sum of the capacities of the distinct positive types is at most $3J$, hence $P_0\le3(2W-1)J$, a contradiction. Therefore $D_0\le3(2W-1)J$, and the lower bound on $N$ gives $P_0\ge 2W D_0$. Each positive capacity is at most $2W$, leaving at least $D_0$ positive symbols.

For each remaining negative real symbol $i$ take two lists of $-s_i$ positive symbols called $L,R$ and use rows $LRi,LiR,iLR$. For each negative virtual symbol take $-v_i$ positive symbols as $L$ and use rows $Li,Li,iL$. Each positive symbol moves right by only one position once. Fix all remaining symbols in place to finish.

With $2r$ long tasks and $m$ short tasks, put $h=m+r$. Use the $r$ largest-deadline long tasks as virtual symbols. The remaining $r$ start in the virtual positions of row two. Real symbols occur in every row and virtual symbols in rows one and three. After the three rows, visit the long tasks from row two, then those from row three, then those from row two again, preserving the respective row orders. With $s_i=d_i-h,v_i=e_i-2h$, the displacements bound both short-task gaps in the rows and the first return of each virtual symbol. The row boundaries still need attention. The [two-band theorem](binary_bands.md) places a few tasks individually to handle both the boundaries and inputs whose initial $N$ is small.
