# Three visits with shortest deadline five

Throughout, the deadlines are sorted positive integers, there are $n$ tasks, and their reciprocal sum is at most one.

**Theorem.** Every 3-Visits instance with shortest deadline 5 and density at most one has a schedule. The number of tasks and the number of distinct deadlines are unrestricted. Together with the [theorems for smaller minima](small_minima.md), this covers every minimum through 5.

A singleton is immediate. If the second deadline is 5, designate two tasks of deadline 5. The others have density at most $3/5$, so the [three-free-column theorem](../common_deadline/deficiency_three_finite.md) applies. The next proposition covers all second deadlines from 24 upwards. The finite verification below covers the intervening integers 6 through 23.

## Second deadline at least 24

**Proposition.** Every instance with $d_1=5$ and $d_2\ge24$ has a schedule.

Suppose otherwise and choose a counterexample of minimum task count **within this family**. Put $t=n-1$. The [second-deadline theorem](../fixed_count/second_minimum.md) handles $d_2\ge t$, so $t\ge25$. Deleting the longest task preserves the family. If its deadline $L=d_n$ were at least $3t+1$, we could append its three visits consecutively to the schedule for the other $t$ tasks. Thus $24\le L\le3t$.

For each of the $t$ remaining deadlines $d$ after removing the shortest, write $x=1/d$. Convexity of $x/(1-2x)$ on $[1/L,1/24]$ gives the chord bound
$$
\frac1{d-2}\le \frac{24L/d-2}{22(L-2)}.
$$
It holds also when $L=24$ by direct substitution. Since the remaining density is at most $4/5$,
$$
\sum_{j=2}^n\frac1{d_j-2}
\le \frac{(96/5)L-2t}{22(L-2)}
\le \frac{278t}{110(3t-2)}
\le \frac{13}{15}.
$$
The middle bound substitutes $L=3t$: the preceding expression is increasing in $L$ for $t\ge25$. The last inequality is equivalent to $120t\ge2860$.

Give the shortest task days 1, 2 and 3. All tightened deadlines $d_j-2$ are at least 22. [Arisan's perpetual scheduling theorem](../density_bounds/density_13_15.md) supplies a periodic schedule at density at most $13/15$. By the [early-start lemma](small_minima.md#starting-all-tasks-one-day-earlier-in-a-periodic-schedule), one cut makes every first visit occur by day $(d_j-2)-1$ of the suffix. After the three-day prefix this is day $d_j$ or earlier. Keeping three visits per task and compacting preserves all the bounds.

## Bounding a least counterexample with fixed second deadline

Fix $6\le D\le23$. If this class has a counterexample, take one with the fewest tasks among those with $d_1=5$ and $d_2=D$. Every proper prefix of length at least two still has these two deadlines and is feasible by minimality. The singleton prefix is feasible as well. The second-deadline theorem handles $n\le D+1$.

Put $C=13/15$. After scheduling a prefix of length $i<n$, let $k=3i-1$. If the remaining deadlines $d_j-k$ are at least 5 and their reciprocal sum is at most $C$, the periodic theorem and the early-start lemma schedule this suffix after the prefix. Indeed, each first visit in the suffix is by $d_j-k-1$, so its absolute date is at most $3i+d_j-k-1=d_j$. Thus a counterexample permits no such split.

For a bound on the task count, begin at $i=2$ with $r=4/5-1/D$, an upper bound on the remaining density. If the next deadline is $v\ge k+5$, the tightened density is at most $rv/(v-k)$. Consequently a counterexample must have
$$
d_{i+1}\le U=\max\left(k+4,\left\lceil\frac{kC}{C-r}\right\rceil-1\right).
$$
If $U<D$ or $rU<1$, no next task is possible. Otherwise spend at least $1/U$, advance to $i+1$, and compute a fresh cutoff with $r-1/U$. Initially $r<C$, and $r$ only decreases. The exact recurrence terminates for each $D$ in the stated range.

For fixed $n$, the initial upper bound on $d_j$ is $n+2j-3$ for $3\le j\le n$. If $d_j\ge n+2j-2$, schedule the prefix of length $j-1$, then visit the other $n-j+1$ tasks in three identical rounds. The last first visit is on day $n+2j-2$, and both return gaps are $n-j+1$. In particular the maximum deadline is at most $3n-3$.

## Certifying a whole box of sorted deadlines

Let $l_j\le d_j\le u_j$ be sorted lower and upper bounds. Discard a box if $\sum_j1/u_j>1$. Otherwise let $B=1-\sum_j1/u_j$. To test the split after $i$ assuming also $d_{i+1}\ge v$, put $a_j=\max(l_j,v)$, $b_j=u_j$ for each suffix task. An empty interval rules out that continuation. For $v\ge k+5$, write $x_j=1/d_j$. The tightened reciprocal is $f(x_j)=x_j/(1-kx_j)$. Its graph lies below its chord between $1/b_j$ and $1/a_j$ by convexity. The chord slope for a nondegenerate interval is
$$
\frac{a_j b_j}{(a_j-k)(b_j-k)}.
$$
Both endpoint deadlines are nondecreasing in $j$, so these slopes are nonincreasing. Start each task at reciprocal $1/b_j$. To bound the sum of the chord values above, distribute at most $B$ additional reciprocal mass, filling the intervals in index order up to $1/a_j$. This maximizes the linear sum because an earlier interval has at least as large a slope. If the resulting bound is at most $C$, every admissible completion with $d_{i+1}\ge v$ allows the split. Thus a successful test can also cap $d_{i+1}$ at $v-1$. The checker uses units of $1/\operatorname{lcm}(1,\ldots,3n-3)$ and rounds the cost of the one partially filled interval upwards.

For each coordinate $i$, any vector with $d_i\le v$ spends at least
$$
\sum_{j\le i}\frac1{\min(v,u_j)}+\sum_{j>i}\frac1{u_j}.
$$
This gives a lower bound on $d_i$ by binary search. If the resulting lower vector has a schedule, the same word works throughout the box. The [word checker](../../scripts/calendars/check_prefix_subtrees.py) checks the three visits and their gaps day by day. If neither a periodic split nor a word covers the box, bisect one nonconstant coordinate into $d_i\le v$ and $d_i\ge v+1$ and propagate the two bounds using sortedness. The children cover every sorted vector and the selected interval shrinks in each child. At a singleton the checker requires a valid word and uses backtracking if its initial search fails.

Run `python3 -B scripts/calendars/check_minimum_five.py` from `3-Visits/` to verify all 18 second deadlines, or pass a second deadline to replay one branch. The largest task-count cutoff is 291, for $D=23$. Each branch closes, excluding a least counterexample for every fixed $D$. [Exact verifier](../../scripts/calendars/check_minimum_five.py)
