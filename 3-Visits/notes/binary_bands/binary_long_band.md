# How long tasks make room for each other when the short deadline is fixed

**Theorem.** Suppose $m$ tasks have deadline $g$ and $2r$ tasks have deadlines in $[2g-w,2g+w]$, where $r=g-m$, $1\le w<g$ and the total density is at most one. Either condition below gives an explicit 3-Visits schedule.

- $m\ge2w$ and $r\ge5w$.
- $m\ge27w$, allowing arbitrarily small $r$.

In particular, if short tasks account for a fixed positive fraction of $g$, any $w=o(g)$ is allowed, including when the number of long tasks is bounded. With no long tasks, cycle through the short tasks three times. Below assume $r\ge1$.

## Giving the longer-deadline half freedom to move between rows

Put $H=2g$. Sort the $2r$ long tasks by deadline, calling the first half $Y$ and the second $X$. Give each of the first three rows length $g$ and reserve $r$ equally spaced positions for long tasks. Leave at least $w$ short tasks at each end. Fill the remaining positions with short tasks, identically in all rows. Use a first ordering of $X$, a fixed ordering of $Y$ and a second ordering of $X$ for the long positions in the three rows. Append the consecutive lists $Y,X,Y$, retaining the second ordering of $X$.

Each short task is visited every $g$ days. Within $Y$ the task of rank $j$ starts in column $p_j$ of row two, where $j+w\le p_j\le g-w$. It starts by $H-w$, has first return gap $H+j-p_j\le H-w$ and final gap $2r=H-2m\le H-w$. Tasks in $X$ start in row one and have gap $g+r+j-p_j\le H-w$ from row three to their final visits. Thus each $X_i$ need only increase its column from row one to row three by at most $v_i=e_i-H$.

If all members of $X$ have $v_i\ge0$, repeat the same order. Otherwise put $K=-\min_{i\in X}v_i>0$. Among $X$, call positive offsets capacities and the absolute values of negative offsets demands. Write $P$ for total capacity and $D$ for total demand. Since $m/g+2r/H=1$, unit density and $1/(H+v)\ge 1/H-v/H^2$ imply that the sum of all long-task offsets is nonnegative. Every member of $Y$ has offset at most $-K$, so

$$P\ge D+rK. \tag{1}$$

## Moving batches of positive-offset tasks

For now work with indices of the equally spaced positions. With step size $L$ days, capacity becomes $\lfloor v_i/L\rfloor$ and demand becomes $\lceil -v_i/L\rceil$. If $k$ capacity tasks can each move right by $h$ positions, then $h$ tasks of demand at most $k$ can each move left by $k$ positions. Put the $k$ capacity tasks first in row one, then reverse the order of the two groups in row three.

Sort capacities in decreasing order. Round demands up to one of a few specified levels $k$, then process one level at a time. Take the next $k$ capacity tasks for each batch. It can serve the smaller of its minimum capacity and the number of demands remaining at this level. Let the maximum level be $B$ and the maximum individual capacity $U$. If the algorithm runs out of capacity before finishing, the wasted capacity is at most

$$\bigl(B+\textstyle\sum_{\text{levels }k}k\bigr)U. \tag{2}$$

Indeed, within each batch the sum of capacities above its minimum is at most $B$ times the difference between its largest and smallest capacities. The batches occupy disjoint intervals in one sorted list, so this waste totals at most $BU$. Also the last batch at each level may not be fully used, or fewer than $k$ tasks may remain at failure, wasting at most another $kU$ at that level. Thus total capacity at least the total rounded demand plus (2) guarantees success. Zero-offset tasks and unused capacity tasks stay fixed.

If $r\ge5w$, use $L=1$ and round demands to the two levels $\lfloor K/2\rfloor,K$, ignoring a zero level. Each demand rises by at most $K/2$ and their total by at most $rK/2$. Bound (2) is at most $(5/2)Kw\le rK/2$, so (1) ensures success. Use $r$ consecutive columns for the long tasks. Since $m\ge2w$, at least $w$ columns remain at each end.

## Spacing out columns with fixed short tasks when long tasks are scarce

Suppose $r<5w$ and $m\ge27w$. Put $L_0=\lceil10w/r\rceil$. If $K\le2L_0$, choose spacing $L=K$ so every demand is one position. Let $p$ and $q$ count positive-capacity and negative-offset tasks. The scaled capacity is at least $P/K-p\ge r-p\ge q$, so each capacity task can take as many successive demands as its capacity permits. The number of short tasks required between adjacent long-task columns is

$$(r-1)(K-1)<20w+r\le25w.$$

Enough short tasks remain after reserving another $w$ at each end.

If $K>2L_0$, take $L=L_0$. Spacing then uses at most $10w$ short tasks. Write $B=\lceil K/L\rceil\ge3$ and $U=\lfloor w/L\rfloor$, so $r\ge10U$. Scaling incurs a rounding loss below one for each $X$ task with nonzero offset. By (1), the scaled capacity minus demand is at least $r(K/L-1)$.

If $B=3$, use levels $1,2,3$, requiring no further demand increase. Bound (2) is at most $9U\le r$, and $K/L>2$. If $B\ge4$, use the two levels $\lfloor B/2\rfloor,B$, adding at most $\lfloor(B-1)/2\rfloor$ to each demand. After scaling and rounding to levels, the average remaining capacity per task is at least

$$B-2-\lfloor(B-1)/2\rfloor\ge B/4$$

The total remaining capacity is at least $rB/4\ge(5/2)BU$, covering (2). This gives both orderings. Every day of the schedule and each task's first visit and return gaps can be verified directly. [Construction and checker](../../scripts/binary_bands/check_binary_long_band.py)
