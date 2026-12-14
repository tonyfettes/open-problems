# First failed horizons and a zero-sum obstruction

[Fixed-count results](README.md) · [Horizon checker](../../scripts/fixed_count/check_critical_horizon.py)

This note tests induction on the length of a feasible prefix. It
gives a family with an exactly determined first failure arbitrarily
close to density one **from above**. It gives no counterexample to
the density-one conjecture.

For prefixes that pass every mandatory count but have no extension, see the [simultaneous horizon obstruction](../counterexamples/future_demand.md).

Say a calendar **survives through $t$** if it assigns at most one
visit per day through $t$, at most three per task, meeting all initial
and return waits so far. For every unfinished task its last date
(zero if unvisited) plus its deadline must be strictly greater than
$t$. Idle days are allowed. Every full schedule survives through
every horizon, extending by idle days if necessary. Conversely
survival through $3n$ suffices. Replace any idle day while some task
is unfinished by an extra visit to such a task, dropping its last
visit if it would now have four. The insertion splits a legal gap
or takes place before the next due date. Repeating this operation
fills all $3n$ dates.

## All tasks active at a cut

If every task has a visit on both sides of a cut between days, the
sum of its crossing gaps over all tasks is at least $n^2$. Indeed the
left dates are at best the last $n$ slots and the right dates the
first $n$ slots. If $\sum d_i\le n^2$, equality forces both blocks
to be full and every crossing gap to equal its deadline.

**Lemma.** In a complete schedule with $\sum d_i\le n^2$ and some
deadline below $n$, some task must finish before the last task starts.

Let $F$ be the last first visit. Otherwise the cut just after $F$
has all tasks active. In particular the label starting at $F$ must
return by $F+n$, with exact gap its deadline. Thus $F\le n$, forcing
$F=n$ and making the first two blocks permutations. At the cut after
day $2n$ the same argument forces the third block to be a permutation
with exact gaps. Write $s_i=d_i-n$ and $p_i$ for first positions.
Then $p_i,p_i+s_i,p_i+2s_i$ are three permutations. Their sums of
squares are equal. Taking the second difference gives
$2\sum_i s_i^2=0$, contradicting a short deadline.

In particular if $\max d_i\le n+1$ and any deadline is below $n$,
schedulability requires $\sum d_i\ge n^2+1$. Starting every label
and finishing one needs at least $n+2$ dates. At density at most one
the necessary strict sum inequality already follows from Cauchy's
inequality.

## Exact horizon formula near the end

Suppose $\max d_i=n+1$ and $\sum d_i=n^2$. There are $r\ge1$
short tasks of deficits $h_i=n-d_i>0$, exactly $\sum h_i$ tasks of
deadline $n+1$ called long, and $z=n-r-\sum h_i$ neutral ones of
deadline $n$. For an ordering $h$ of the deficits set
$$
 L(h)=\max_i\left(h_i-\sum_{j<i}(h_j+1)\right),\qquad
 R(h)=L(\operatorname{reverse}(h)),\qquad
 W=\min_h\{L(h)+R(h)\}.
$$

**Theorem.** For integer $u\ge1$, survival through $2n+u$ is possible
if and only if $u\le z-W$. If $z\ge W$, the first failed horizon is
exactly $2n+z-W+1$. If $z<W$, this only proves failure by $2n+1$.

To reach $2n+1$, the first $n$ days must contain a first visit of
every task. Otherwise the last start is a long task on day $n+1$.
Each of the other $n-1$ tasks has started and none has finished.
Each must return by day $2n+1$. Their gaps across the start total
at least $2(1+\cdots+(n-1))=n(n-1)$, but their deadlines sum to
$n^2-(n+1)$. This is impossible.

With all starts in the first $n$ days, every second visit is due by
$2n+1$. The cut argument forces a second permutation with column
$q_i=p_i+s_i$. A neutral task stays at its column and a long task
moves one step right. Consequently the first permutation consists of
neutral singletons and blocks
$$
 \underbrace{L\ L\ \cdots\ L}_{h_i}\ A_i ,
$$
where $A_i$ is short. To see this, take the leftmost nonneutral
column in either permutation. The first row must start this block
with a long task, and the second row with a short $A_i$ from $h_i$
positions later. While the block is open, the next column already
has its second-row occupant from one step left. The first-row
occupant cannot be neutral and cannot move left into an occupied
column. Hence it is long until $A_i$ closes the block. Iterate.

Let $B_i=\sum_{j<i}(h_j+1)$ and $N_i$ count neutrals before block $i$.
Then $p_i=B_i+N_i+1+h_i$ and $q_i=B_i+N_i+1$ for its short task.
Meeting its first deadline requires at least
$h_i-\sum_{j>i}(h_j+1)$ neutrals after the block. Its third date
is due at $2n+q_i-h_i$. The earliest such relative due date
$e=\min_i(q_i-h_i)$ is at most $N_1$ by the first block.
If $e\le0$, the two permutations already preclude a timely third.
If $1\le e\le u$, the first $e$ neutral tasks also need their third
visits by $2n+e$, leaving no room for the extra short demand.
Thus every $N_i$ must be at least $u+h_i-B_i$.

Choose indices $i,j$ attaining $L(h),R(h)$ respectively. Necessarily
$i\le j$, since $i>j$ and positivity of both maxima would force
$h_i>h_j$ and $h_j>h_i$. The needed $u+L(h)$ neutrals before $i$
and $R(h)$ after $j$ are therefore disjoint. This proves necessity.

Conversely choose a minimizing ordering. Put $R(h)$ neutrals last and
all others first. These placements give all the first and third bounds
just derived. Use the two forced permutations and visit the first
$u$ neutrals again in order. Other neutrals have later due dates,
as do the longs. This works also for $u=0$ when $z\ge W$.

To evaluate $W$ one may choose a largest deficit as a central block
and partition all others between its two sides. On each side place
them in increasing order from the outside toward the center. Indeed,
terms beyond the largest block are negative in the respective
one-sided maxima. Swapping an inverted adjacent pair on the way to
the largest cannot increase that side's maximum, and leaves the
other side unaffected. The checker compares this procedure with
direct enumeration of all orders.

## Failure away from all multiples

For $r\ge1,\ n\ge2r+2$ consider
$$
 ((n-1)^r,\ n^{n-2r},\ (n+1)^r).
$$
Here $W=2$, so the first failed horizon is $3n-2r-1$.
The density is $1+2r/(n^3-n)$. The case $r=1$ is the
[fixed-count obstruction](fixed_count_threshold.md#2-a-sharpness-family-for-all-task-counts).
For fixed $r\ge2$ and $n\ge2r+4$, the failure is strictly between
$2(n+1)$ and $3(n-1)$. No deadline or second or third multiple occurs
there. In fact the mandatory count $\sum_i\min(3,\lfloor t/d_i\rfloor)$
is at most $t$ for every $t$. At the three first multiples its values
are $r,n-r,n$, at the second multiples $n+r,2n-r,2n$, and at the
third multiples $2n+r,3n-r,3n$.

Hence the first failing day cannot generally be located just by
looking for an increase of the mandatory count. This rules out that
shortcut without a density assumption. It does not invalidate using
monotonicity and a later horizon to **detect** infeasibility.

## Finite verification

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_critical_horizon.py --max-n 11
~~~

The [independent search](../../scripts/fixed_count/check_critical_horizon.py)
uses states consisting of the day and the multiset of next due date,
deadline and remaining quota. A task no longer due by the horizon can
be discarded. The recursion considers each distinct available choice
and idling, pruning only when some prefix has too many mandatory visits.
It tests all deficit multisets above for $2\le n\le11$, verifying
failure at $2n+\max(0,z-W)+1$ and, when $z\ge W$, survival one day
earlier. The proof is independent of these computations.
