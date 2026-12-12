# Exact threshold for one short and one long deadline

There are $n\ge3$ tasks. Task $A$ has deadline $n-h$, the $n-2$ tasks $B_1,\ldots,B_{n-2}$ have deadline $n$, and the last task $D$ has deadline $M$. Each needs three visits. Its first day and the gaps between consecutive visits must not exceed its deadline. Call $A,B_1,\ldots,B_{n-2}$ the regular tasks, and say a task retires on its third visit. Removing empty days only shortens gaps, so we may use $3n$ consecutive days.

**Theorem.** If $1\le h\le\lfloor n/2\rfloor$, the instance is schedulable if and only if

$$
M\ge n+h+1.
$$

This covers all positive integers $h$ in the family that can satisfy unit density, since for $h\ge n/2$ the regular tasks alone already have density at least 1. If $h<n/2$, total density at most 1 is equivalent to

$$
M\ge \frac{n(n-h)}{n-2h}
  =n+h+\frac{2h^2}{n-2h}.
$$

Since $M$ is an integer, this suffices to reach the exact schedulability threshold. One unit below it, $M=n+h$ gives an unschedulable instance of density

$$
\frac1{n-h}+\frac{n-2}{n}+\frac1{n+h}
=1+\frac{2h^2}{n(n^2-h^2)}.
$$

In particular, $h=1$ gives an unschedulable family whose density exceeds 1 by just $2/[n(n^2-1)]$. For $n=3,h=1$ the theorem gives threshold 5 for $(2,3,M)$.

## A construction attaining the threshold

Divide $3n$ days into three rounds of $n$ days each. Choose positions $1,h+1$ in each round. Of their six occurrences give the first three to $A$ and the last three to $D$. Give each $B_i$ one of the remaining positions in all three rounds. Thus

$$
A=(1,h+1,n+1),\qquad
D=(n+h+1,2n+1,2n+h+1).
$$

The two tasks have consecutive gaps in $\{h,n-h\}$, all at most $n-h$. Every $B_i$ has gaps $n$. Hence a schedule exists if $D$ can wait until day $n+h+1$.

## Why $D$ must wait for a task to retire

We first prove a lemma valid for all $h\ge1$ with $n-h\ge1$.

**Lemma.** If $M<2n$, every legal schedule retires some regular task before the first visit to $D$.

Suppose $D$ first appears on day $s$ and all regular tasks still require visits at that time. Their preceding visits occurred by $s-1$ (use day 0 for an unvisited task), and all have deadlines at most $n$. Hence the $n-1$ slots of $[s+1,s+n-1]$ must form a permutation of all regular tasks.

If $s\ge n$, the interval $[s-n+1,s-1]$ also contains all regular tasks. Otherwise one was last visited by $s-n$ and is due by $s$. Let a task's ranks in the two permutations be $p,q$. Its visits are $n+q-p$ days apart. Thus every task satisfies $q\le p$, and $A$ satisfies $q<p$. This contradicts equality of rank sums.

It remains to consider $s<n$. Every regular task must appear by day $n$, so the first $n$ days visit every task exactly once. The $s-1$ tasks first visited before $D$ must all receive a second visit in $[n+1,n+s-1]$ since they must appear in the permutation of $[s+1,s+n-1]$ above. Their second-visit ranks within that segment cannot exceed their respective first-visit ranks in $[1,s-1]$. The intervals have equal length, so every rank is preserved. None of these tasks can be $A$.

Write $k=n-s$ and index the other $k$ regular tasks by first-visit day $s+i$ for $1\le i\le k$. These include $A$. By day $s+n-1$ every regular task has received at most two visits. The next segment

$$
W=[s+n,s+2n-1]
$$

has $n$ days. Every regular task appeared in the preceding permutation and still needs a visit, so each must appear in $W$. Task $D$ also needs its second visit in $W$, since the preceding segment was full of regular tasks and $M<2n$. Thus $W$ contains each task exactly once.

For task $i$ among the last $k$ regular tasks, write its second visit in $W$ as $s+n+w_i$ and its third visit after $W$ as $s+2n+z_i$. The $w_i$ are distinct nonnegative integers, as are the $z_i$. The gap condition gives

$$
z_i\le w_i\le i,
$$

with both inequalities strict for $A$. Let $A$ have index $a$. For the first $a$ tasks, the $w_i$ must occupy precisely $0,\ldots,a-1$ because for $i<a$ we have $w_i\le i$, and $w_a<a$. The same number of $z_i$ must fit in these $a$ slots, with each rank weakly decreasing and at least one strictly decreasing. This contradicts the sum of the ranks and proves the lemma.

## A lower bound on $M$ from the retirement day

It suffices to consider $M<2n$ since $n+h+1\le2n$. By the lemma, some regular task retires before the first visit to $D$. If $s\le n+1$, by day $n+1$ there must be first visits to all $n-1$ regular tasks, two extra visits to the retired task, and the first visit to $D$, totaling $n+2$. Thus $s=n+u$ with $2\le u<n$.

The first $n$ days contain exactly the first visits to all regular tasks and one extra visit, so no task retires by day $n$. The $n-1$ days immediately before the first visit to $D$,

$$
P=[u+1,n+u-1]
$$

again form a permutation of all regular tasks. For an active task, a last visit by $u$ would require another by day $n+u$. For a retired task the last visit is after $n$ and before $s$, hence in $P$.

Thus every retired task was visited twice in $[1,u]$. The first $n$ days allow only one extra visit, so exactly one such task $X$ exists. Its position in $P$ is its final visit day, at least $n+1$.

If $A$ occurs in $P$ before $X$, then all tasks from the beginning of $P$ through $A$ are still active. Their next visits after $s$ must have ranks in $[s+1,s+n-1]$ no larger than their ranks in $P$, and $A$ must move strictly earlier. If the first $r$ tasks must occupy the first $r$ slots with weakly decreasing ranks, equality of rank sums precludes a strict decrease. Thus $A$ occurs in $P$ at or after $X$, on day at least $n+1$. Before this visit $A$ had already appeared and occurs just once in $P$, so its preceding visit is at most $u$. Hence

$$
n-h\ge(n+1)-u,\qquad M\ge s=n+u\ge n+h+1.
$$

This proves necessity.

## Two thresholds and a forced prefix for $h=1$

If **all tasks must appear before any task retires**, the exact threshold for $h=1$ is $2n$. The lemma proves necessity. For sufficiency choose one task $C$ of deadline $n$ and list the other $n-3$ in $E$. Expand the list in the same order each time. The following word is legal at $M=2n$ and its first $n$ days visit each task once.

$$
E\ D\ A\ C\ E\ A\ C\ E\ A\ D\ C\ D .
$$

Task $A$ uses days $n-1,2n-2,3n-3$, $C$ uses $n,2n-1,3n-1$, and $D$ uses $n-2,3n-2,3n$. Task $j$ in $E$ uses $j,n+j,2n+j-1$. When $n=3$, $E$ is empty and the dates still apply.

At the ordinary schedulability threshold $M=n+2$ the first $2n$ days have stronger structure. Let $B$ be a permutation of all tasks of deadline $n$. Every legal schedule has the prefix

$$
A\ A\ B\ A\ D\ B .
$$

Indeed $D$ must first appear on day $n+2$. The unique early retiree $X$ receives its third visit on day $n+1$. The other $n-2$ regular tasks each appear only once before $D$. Their second visits are at least $n+3$ and their deadlines at most $n$, so their first visits are all at least day 3 and fill exactly $3,\ldots,n$. Subtract $n$ from their second-visit dates. The resulting distinct integers are all at least 3 and each is at most the corresponding first-visit date. This forces every task to keep its position within the round. Task $A$ has deadline one less than $n$, so it must be $X$, taking days $1,2,n+1$. The two $B$ lists must have the same order.

For example $n=4$ gives $(3,4,4,6)$, where $D$ must first appear on day 6 and $A$ must retire on day 5. For general $n\ge4$ the density at $M=n+2$ is $1-(n-4)/[n(n-1)(n+2)]$. Thus even when the shortest deadline grows with $n$, there need not be a cut by which every task has appeared and none has retired. Constructing 3-Visits schedules requires allowing some tasks to retire before long tasks appear.

The forced prefix also gives an exact count. For $n\ge4$, distinguishing all tasks $B$ gives $(n-2)!\,9(2^{n-3}-1)$ legal schedules. Once the $B$ order in the prefix is fixed, the final $n$ days need one visit to each $B_j$ and two to $D$. Renumber these days $1,\ldots,n$. The due date for $B_j$ is $j+2$, and the two days $u<v$ for $D$ need only satisfy $u\le4$. For fixed $u,v$ choose the dates of $B_1,\ldots,B_{n-2}$ in order. The product of the numbers of choices is

$$
\prod_{t=3}^n \bigl(3-\mathbf 1_{u\le t}-\mathbf 1_{v\le t}\bigr).
$$

Summing over $u$, the contributions for $v=2,3,4$ are $1,2,6$ respectively, and for $v\ge5$ the contribution is $9\cdot2^{v-4}$. Sum and multiply by the $(n-2)!$ choices of prefix to obtain the formula. When $n=3$ only $v=2,3$ occur, giving 3 schedules.

## Arbitrarily many short tasks and a single long deadline

Now allow arbitrarily many tasks with deadline below $n$, but still only one task $D$ whose deadline $M$ exceeds $n$. The other tasks have deadline exactly $n$. Unit density suffices throughout this larger family.

Index the short tasks $A_1,\ldots,A_r$ by increasing deadline $n-h_i$, so $h_1\ge\cdots\ge h_r\ge1$. For $r=0$ give each task a position and repeat for three rounds. Assume $r\ge1$. Comparing with the density when every deadline is $n$, unit density is equivalent to

$$
U=\sum_{i=1}^r\frac{h_i}{n-h_i}\ \le\ 1-\frac nM<1.
$$

Put $p_0=1$ and $p_i=1+\sum_{j=1}^i h_j$. The first $i$ denominators are at most $n-h_i$, so $(p_i-1)/(n-h_i)\le U<1$ and hence $p_i\le n-h_i$. In particular $h_1<n/2$. Write $H=\sum_i h_i$. From $nU>H$ we obtain

$$
M\ge\frac n{1-U}=n+\frac{nU}{1-U}>n+H.
$$

Thus $p_r=1+H\le M-n$. All the selected $p_i$ lie within the $n$ positions of round one.

Fill the positions $p_0,\ldots,p_r$ of each round, in increasing order, according to the table. Give every other position to one task of deadline $n$ for all three rounds.

| Round | Order at $p_0,\ldots,p_r$ |
| --- | --- |
| First | $A_1,A_1,A_2,\ldots,A_r$ |
| Second | $A_1,A_2,\ldots,A_r,D$ |
| Third | $A_2,\ldots,A_r,D,D$ |

For $r=1$, both positions in round three go to $D$. Task $A_1$ uses days $p_0,p_1,n+p_0$ with gaps $h_1,n-h_1$. For $i\ge2$, task $A_i$ first appears at $p_i\le n-h_i$ and the next two gaps are $n-h_i,n-h_{i-1}$, both within its deadline. Task $D$ first appears at $n+p_r\le M$ with subsequent gaps $n-h_r,h_r$. This gives a concrete schedule and explains why the smaller deficits come after the larger ones.

### How two long deadlines jointly make up one day

With several long deadlines, every partition pairing a group of short tasks with a single long task may fail. For example take any $n\ge4$, one task $A$ of deadline $n-1$, two tasks $D_1,D_2$ of deadline $n+1$, and $n-3$ other tasks of deadline $n$. The family has density

$$
1+\frac1n\left(\frac1{n-1}-\frac2{n+1}\right)\le1.
$$

Any such single-long-task construction containing $A$ needs two distinct positions in the round and requires the second to be at most $M-n=1$. Neither long task works alone. Use them together by assigning the first three positions of the successive rounds to $D_1,D_2,A$, $D_1,A,D_2$, and $A,D_1,D_2$. All other tasks keep fixed positions. Task $A$ starts on day 3 and moves one slot earlier in each subsequent round, giving gaps $n-1$. Task $D_2$ allows a gap of $n+1$ from round one to two, and $D_1$ allows another from round two to three. An extension of unit-density scheduling to multiple long deadlines must account for this case.

The [independent checker](../../scripts/calendars/check_one_long.py) verifies these constructions day by day and exhaustively searches from an empty calendar for both exact thresholds in small instances. Run `python3 scripts/calendars/check_one_long.py` to reproduce the checks.
