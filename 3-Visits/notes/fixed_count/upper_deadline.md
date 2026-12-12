# Maximum deadline at most one more than the number of tasks

**Theorem.** Suppose $n$ tasks have positive integer deadlines, $\rho=\sum_i1/d_i\le1$, and each deadline satisfies $d_i\le n+1$. Then there exists a schedule of length $3n$ in which each task appears exactly three times, and the first visit day and both return gaps satisfy its deadline.

Use the empty schedule for an empty instance. If every deadline is at least $n$, repeat all tasks in fixed order for three rounds. Henceforth some task has deadline below $n$.

## A three-round construction

Write the short deadlines as $n-q_i$ and order their deficits as $q_0=H\ge q_1\ge\cdots\ge q_m\ge1$. Call the corresponding tasks $A,S_1,\ldots,S_m$. Set $Q=\sum_{i=0}^m q_i$. Write $\ell,z$ for the respective numbers of tasks with deadlines $n+1$ and $n$. Comparing with the density when every task has deadline $n$, the condition $\rho\le1$ is equivalent to
$$
\ell\ge \sum_{i=0}^m \frac{(n+1)q_i}{n-q_i}
= Q+\sum_{i=0}^m\frac{q_i(q_i+1)}{n-q_i}.
$$
Thus there are at least $Q+1$ tasks of deadline $n+1$. Choose one as $C$. From the other tasks of that same deadline select disjoint ordered lists $U,L_1,\ldots,L_m$ of lengths $H,q_1,\ldots,q_m$ respectively. Put the unused nonshort tasks in $V$, with $v=|V|=z+\ell-Q-1$.

The first two rounds each take $n$ days, in orders

```text
A U A (L₁ S₁) ... (Lₘ Sₘ) V
C A U (S₁ L₁) ... (Sₘ Lₘ) V
```

To obtain round three, remove $A$ from round two and append $C$. Shift each $S_i$ left past the last $q_i-1$ entries of the preceding list. That list is $U$ for $i=1$ and $L_{i-1}$ otherwise. Since $q_{i-1}\ge q_i$, all shifts are possible and involve disjoint tasks.

Every task has exactly three visits in total. From $1/(n-H)+(n-1)/(n+1)\le1$ we get $H+1\le n-H$, so the three visits to $A$ on $1,H+2,n+2$ are legal. The three dates for $C$ are $n+1,2n+1,3n$. Each $S_i$ moves $q_i$ places earlier at both transitions, giving gap exactly $n-q_i$. Members of $U$ and $L_i$ move one slot later from round one to round two. From round two to three, deleting $A$ moves them one slot earlier and each member crossed by $S_i$ then moves one later. Members of $V$ retain their positions in round two and move one earlier in round three. Thus starts and gaps are legal for all tasks in these lists.

## Short tasks in round one

After $S_i$ in round one there are $v+W$ cells, where $W=\sum_{j>i}(q_j+1)$. To prove that it is visited by day $n-q_i$ it suffices to show $v+W\ge q_i$.

Set $q=q_i$. Suppose $v+W\le q-1$. From $\sum_{j\le i}(q_j+1)=n-1-v-W$ and $q_j\ge q$ we obtain
$$
v+1\ge\ell-Q
\ge\sum_j\frac{q_j(q_j+1)}{n-q_j}
\ge\frac{q(n-1-v-W)}{n-q}\ge q.
$$
Thus $v=q-1, W=0$ and all the preceding inequalities are equalities. This requires $z=0$ and all $q_j=q$, leaving only deadlines $n-q$ and $n+1$. With three or more deadlines every $S_i$ thus starts on time, completing the construction.

For two deadlines a direct construction works. Let deadlines $a,b$ have multiplicities $x,y$. Merge the events at virtual times $ka/x$ and $kb/y$ ($k=1,2,\dots$), breaking ties by a fixed class order. Cycle the labels within each class. For the first class the virtual gap between successive visits to one label is $a$. Through the next visit there are exactly $x$ first-class events and at most $\lceil ay/b\rceil$ second-class events, since the tie rule corresponds to a half-open interval of length $a$. From $x/a+y/b\le1$ we obtain $x+\lceil ay/b\rceil\le a$. By virtual time $a$ there are likewise at most $a$ events and every first-class label has started. The second class is symmetric. Keep each label's first three visits and compact.

**Corollary.** If $d_{\max}-d_{\min}\le3$, density at most 1 guarantees a 3-Visits schedule. For $d_{\min}\ge n-1$ use the minimum-deadline theorem. Otherwise $d_{\max}\le d_{\min}+3\le n+1$, so the present theorem applies. [Minimum-deadline construction, Theorem 2](../density_bounds/three_visits.md)

The [Python constructor and checker](../../scripts/calendars/check_upper_deadline.py) accepts positive integer deadlines in any order and returns zero-based task indices in the original input. Run `python3 -B scripts/calendars/check_upper_deadline.py` to exhaust all qualifying multisets with $1\le n\le29$ and check larger instances day by day.
