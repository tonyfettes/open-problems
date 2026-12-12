# A common deadline and at most five arbitrary exceptional tasks

**Theorem.** Suppose $m$ tasks have common deadline $D$, and at most five additional tasks have arbitrary positive integer deadlines. If the total density is at most one, a 3-Visits schedule exists. The common multiplicity and all deadlines are unbounded. Exceptional deadlines may coincide and may lie below, equal to or above $D$.

Every task needs three distinct visit dates, with at most one visit per day. Taking day zero as each task's starting point, its first visit and both subsequent gaps must respect its deadline. The construction allows idle days. Deleting them gives a contiguous schedule of $3N$ days, where $N$ counts the tasks.

## Reduction to twelve cases

For at most four exceptions use the [four-exception theorem](four_exceptional_tasks.md) and the [three-exception theorem](three_exceptional_tasks.md). Now take exactly five, with deadlines $1\le t_1\le\cdots\le t_5$. These five alone are schedulable by designating one as a common task and applying the four-exception theorem. This also handles $m=0$.

Assume $m\ge1$, and write $r=D-m$ and $N=m+5$. Density is equivalent to $\sum_i1/t_i\le r/D$, so $r\ge1$. When $r\ge15$, schedule the five exceptions in the first 15 days, then visit the common tasks for three rounds in identical order. Their latest first visit is on day $15+m\le D$ and their return gaps equal $m$. When $r=1,2$, existing theorems allow any number of exceptions. [One vacant column](deficiency_reduction.md#one-unoccupied-column) · [Two vacant columns](deficiency_two.md)

It remains to consider $3\le r\le14$. The following cases can also be excluded.

1. If $t_5\ge3N-2$, delete that task, schedule the remaining $N-1$ tasks by the four-exception theorem, then put the deleted task on the last three days. Its first visit is exactly on day $3N-2$.
2. If $r\ge4$, then $D\ge N-1$. If also $t_2\ge N-1$, at most one deadline is below $N-1$, so the [second-smallest-deadline theorem](../fixed_count/second_minimum.md) applies.
3. If $r=5$, then $D=N$. If $t_4\le D$, at most one deadline exceeds $N$. When exactly one does, use the [single-long-deadline theorem](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline). Otherwise every deadline is at most $N$ and density forces all deadlines to equal $N$. Repeat one ordering for three rounds.

Thus for each $r=3,\ldots,14$ the remaining inputs satisfy

$$
D\ge r+1,\qquad 1\le t_1\le\cdots\le t_5\le3N-3,\qquad N=D-r+5 .
$$

In addition, $r\ge4$ implies $t_2\le N-2$, and $r=5$ also requires $t_4\ge D+1$.

## Constructing dates from a visit word

In the first three blocks of $D$ days each, choose vacant columns $1\le p_1<\cdots<p_h\le D$. Assign each other column $c$ to one common task, visiting on days $c,D+c,2D+c$. Certificate letters $A,\ldots,E$ stand for the five exceptions and each occurs three times. Normally $h=r$. Two words additionally contain three copies of $F$ representing a common task of deadline $D$. Then $h=r+1$ and $D-h=m-1$ tasks remain fixed in columns. Such a task exists by $m\ge1$.

List available slots in chronological order. In the first three blocks use $jD+p_1,\ldots,jD+p_h$ for $j=0,1,2$ and then use $3D+1,3D+2,\ldots$. Write the word into the first $|w|$ slots. Every task occurs exactly three times with distinct dates, leaving only the first visit and gaps to check.

For example, take 57 tasks of deadline 60 and five with deadlines $(84,105,105,105,105)$, of total density exactly one. Choose $p=(1,37,38,39)$ and split the word `FAFFBCDEAABBCCDDEE` as `FAFF | BCDE | AABB | CCDDEE`. The first three groups fill the four vacant columns of each block. The last six visits occupy days 181 through 186. Common task $F$ is visited on days $1,38,39$, and the task of deadline 84, $A$, on days $37,121,157$. The other four exceptions meet their deadlines and the remaining 56 common tasks occupy one column each. At least one common task must move in this example. [Lower bound with all common tasks fixed](../single_band/fixed_residue_limits.md)

## Verifying all integer deadlines

For each word put $p_0=0$. Write slot dates uniformly as $jD+p_i+c$, with tail day $c$ using $j=3,i=0$. For a letter of deadline $T$, denote consecutive visit triples by $(j,i,c),(j',i',c')$, using $(0,0,0)$ before the first visit. The resulting constraint is

$$
p_{i'}-p_i\le T-(j'-j)D+c-c' .
$$

Add $p_{i-1}-p_i\le-1$ and $p_h-p_0\le D$ to obtain a difference-constraints graph. Each inequality $p_v-p_u\le b$ yields an edge of weight $b$ directed $u\to v$. Summing around a negative cycle gives a contradiction. Conversely, if no negative cycle exists, add a source with a zero-weight edge to each vertex. Shortest-path distances then give feasible potentials. Subtract the potential of vertex zero to obtain the columns. Integer inputs give integer potentials, so a word fails exactly when a simple directed cycle has total weight at most $-1$, including a one-edge loop.

To verify coverage for unbounded deadlines, impose a necessary condition for each fixed nonnegative integer vector $u$ in the certificate. Cauchy's inequality and density give

$$
\left(\sum_i u_i\right)^2
\le \left(\sum_i u_i^2t_i\right)\left(\sum_i1/t_i\right)
\le \frac rD\sum_i u_i^2t_i .
$$

Write $L_u=r\sum_i u_i^2t_i-D(\sum_i u_i)^2$. Integrality gives either $L_u\ge1$ or $L_u=0$. In the latter case Cauchy's inequality is tight, requiring all five $u_it_i$ to coincide. Since $r,u$ are fixed in this row, both branches are linear arithmetic conditions on $D,t_1,\ldots,t_5$.

The checker conjoins the parameter bounds and these necessary conditions with the requirement that every candidate word have a negative cycle. Z3 returns `unsat` for each of the twelve rows. Thus every integer input satisfying the original density constraint admits at least one candidate word yielding integer columns and a schedule. The table gives the certificate size per row. [Complete weight vectors and visit words](../../scripts/calendars/five_exceptional_catalogue.py) · [Difference constraints and coverage checker](../../scripts/calendars/check_exceptional_words.py)

| $r$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Words | 14 | 7 | 7 | 17 | 12 | 11 | 10 | 10 | 11 | 11 | 9 | 9 |
| Weight vectors | 9 | 3 | 5 | 11 | 8 | 8 | 7 | 6 | 5 | 5 | 6 | 6 |

From `3-Visits/` run `python3 -B scripts/calendars/check_five_exceptional.py` with `z3` on the command path. The checker uses quantifier-free linear integer arithmetic for $r=3,7,9$. In the other nine rows even the real relaxation of the necessary conditions is unsatisfiable. The command also checks every remaining combination of the first four deadlines with $D\le15$, taking the smallest $t_5$ satisfying order and density, and constructs and replays the schedule day by day. At $D=60$ it checks both words that permit a common task to move. The twelve unsatisfiability checks establish coverage at every scale. [Reproduction script](../../scripts/calendars/check_five_exceptional.py)

An independent checker reads only the same word table and Cauchy weight vectors. It derives column inequalities directly from each letter's three dates and eliminates columns by pairing lower and upper bounds using Fourier–Motzkin elimination. Column variables always have coefficient $1$ or $-1$, so for integer parameters reverse substitution gives integer lower and upper bounds for every column. After eliminating all columns, Z3 searches each row for an integer input making all its words fail. Run `python3 -B scripts/calendars/audit_five_exceptional.py` for an independent check of all twelve rows. [Elimination checker](../../scripts/calendars/audit_five_exceptional.py)
