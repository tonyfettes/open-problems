# Two deadline bands near 2 to 3 with a fixed short deadline

**Theorem.** Let $g=p+q$. There are $2p$ short tasks with exact deadline $2g$ and $3q$ long tasks with deadlines in $[3g-w,3g+w]$. If $w\ge1$, $p\ge2w+1$ and $q\ge Q(w)=O(w^5)$, then density at most one guarantees a 3-Visits schedule. Multiplicities within the long band are arbitrary. The two group counts satisfy $3(2p)+2(3q)=6g$. The construction only needs the arithmetic mean of the long deadlines to be at least $3g$.

Write each long deadline as $3g+v_i$. From $1/(3g+v_i)\ge1/(3g)-v_i/(3g)^2$, the density condition and $2p/(2g)+3q/(3g)=1$ we get $\sum_i v_i\ge0$. Only this inequality is used below.

## Three independent permutation problems in six rows

Schedule six rows of $g$ days, numbered 0 through 5. Half the short tasks appear once in each even row, the rest once in each odd row, with each task in the same column across its three rows. Divide the long tasks into three groups of $q$. Group $j$ visits once in each of rows $j,j+3$. After all six rows, visit every long task once more in second-visit order.

Choose an integer $0\le L\le q$. In even rows the long tasks occupy columns $w+2,\ldots,w+1+q$, numbered from one. In odd rows shift each of the first $L$ such columns one slot left. Assign the other columns to short tasks. For a long task using the first $L$ positions on both visits, the baseline return gap is $3g-1$ in groups 0 and 2 and $3g+1$ in group 1. In the last $q-L$ positions the baseline is $3g$ in every group. The actual gap is the baseline plus the change in rank within the corresponding position lists.

The boundary conditions handle all other constraints. Short tasks start by $2g$ and recur after exactly $2g$. Long tasks start by $2g+w+1+q\le3g-w$. In group $j$ ($0\le j\le2$), the $k$-th task to finish its second visit does so no earlier than $(3+j)g+w+k$. Its third visit is on $6g+jq+k$, a gap of at most $3g-w$.

## Putting all negative deviations in one group when they are scarce

Let $D=\sum_{v_i<0}(-v_i)$. If $2D\le q$ take $L=0$. Put the negative deviations in one group and choose enough positive deviations to offset them. Reduce the last positive deviation as needed so the chosen positives sum to exactly $D$. There are two permutations in which each chosen task moves by its assigned deviation and each unchosen task stays put.

To see this, form a closed walk from 0 using the chosen nonzero integers as steps. Extract a simple cycle whenever a vertex repeats to decompose the walk into simple cycles. For each directed edge put its label's first visit at the source and its second at the target. Translate the cycles into disjoint integer intervals. A cycle needs at most one plus the sum of its positive steps in positions, and there are at most $D$ cycles. The total length is at most $2D\le q$. Fill unused vertices and other positions with unchosen tasks. All deviations in the other two groups are nonnegative, so leave their orders unchanged.

## Advancing returns in two groups when negative deviations are numerous

Take
$$
S=3(w+2)^3,\qquad M=6(S+4w),\qquad Q(w)=6w^2 M.
$$
If $q\ge Q(w)$ and $2D>q$ there are more than $q/(2w)$ negative deviations. There are also more than $q/(2w)$ positive deviations because their sum is at least $D$. Hence some negative and positive values $u<0<v$ each occur at least $3M$ times.

Choose $L$ as the smallest multiple of $6(v-u)$ that is at least $6(S+2w)$, so $L\le M$. In the first $L$ positions of each group use only tasks with deviations $u,v$. Set the average deviation in groups 0 and 2 to $-5/6$. If $v\ge2$ use average $7/6$ in group 1. If $v=1$ use only tasks with deviation 1 there. These averages lie in $[u,v]$, and divisibility gives integer multiplicities.

In this segment of groups 0 and 2 every task gains one day, so its allowed rank increment is $v_i+1$, averaging $1/6$. In group 1 it is $v_i-1$, averaging $1/6$ or identically zero. Together the three segments consume original deviations totaling at most $-L/2$, leaving a total of at least $L/2$ for the remaining tasks. Sort the remaining deviations and deal the tasks cyclically into the three group tails. The groups receive equal numbers and their deviation sums differ pairwise by at most $2w$. Indeed, summing round-by-round differences gives at most the range of the entire sorted list. Thus each tail has total allowed increment at least $L/6-2w\ge S$.

In each segment the allowed rank increments are therefore either all zero or bounded in absolute value by $U=w+1$ with sum at least $S$. In the latter case construct two permutations as follows. Sort positive increments in decreasing order and group negative demands by their absolute value $k$. Take $k$ consecutive positive items, followed by as many demand items as the smallest positive increment in the batch allows. Swapping the blocks moves each demand item left by $k$. Across all batches the waste from positives exceeding the batch minimum is at most $U^2$, since the batches come from disjoint descending intervals. For the last incomplete or unavailable batch of each demand size allow another $kU$ of waste. Total waste is at most $U^2+U\sum_{k=1}^U k<S$, so the available increments suffice. These permutations determine the first and second orders of each segment, hence all six rows and the third visits. [Construction and per-task verification](../../scripts/binary_bands/check_two_three_long_band.py)
