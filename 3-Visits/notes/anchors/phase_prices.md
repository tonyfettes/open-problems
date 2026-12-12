# When fractional block schedules use all the capacity

Partition the calendar into blocks of equal length. A task may visit the same block several times, with distinct actual days assigned later. The theorem characterizes exactly when this fractional model has slack at density 1.

For integer block deadlines $d$ with positive task quantities $m_d$, let $a$ be the shortest deadline. A pattern for deadline $d$ is
$$
1\le u\le d,\quad u\le v\le u+d,\quad v\le w\le v+d.
$$
Assign nonnegative weights to patterns, summing to $m_d$ for each class. Count each repeated visit to a block separately toward its load. Write $z$ for the minimum attainable peak load. Every pattern lies within the first $3\max d$ blocks.

**Theorem.** If $\sum_d m_d/d=1$ then $z\le1$. Equality holds if and only if every deadline present divides some positive integer $T\le3a$. Equivalently, all deadlines present belong to $\{a,2a\}$ or to $\{a,3a/2,3a\}$, taking only integer entries of the second set.

## Common day prices

Assign mass $m_d/d$ to each phase pattern $(s,s+d,s+2d)$ for $1\le s\le d$ to obtain an allocation of peak at most 1. Conversely finite linear programming duality gives
$$
z=\max_{p_t\ge0,\ \sum_t p_t=1}\ \sum_d m_d c_d,
\qquad c_d=\min_{(u,v,w)\text{ legal}}(p_u+p_v+p_w).
$$
Given block prices, choose the cheapest pattern in each class and maximize the resulting total over prices. The converse certificate is direct. If a common multiple $T\le3a$ exists, distribute total price uniformly over the first $T$ blocks. A task of deadline $d$ needs its $r$-th visit by block $rd$, hence at least $T/d\le3$ visits in the first $T$ blocks. Each task pays at least $1/d$, so $z=1$.

For necessity assume $z=1$ and take optimal prices. Averaging over phases gives $c_d\le \sum_{t\le3d}p_t/d\le1/d$. Since total density is 1 and every $m_d>0$, equality must hold for every class. In particular all price mass lies in the first $3a$ blocks, and
$$
p_s+p_{s+d}+p_{s+2d}=1/d\qquad(1\le s\le d). \tag{1}
$$
The weakly increasing pattern $(1,1,1)$ gives $p_1\ge1/(3a)$.

## Each deadline gives nonnegative interval weights

Extend $p$ by zero outside the calendar. Fix a deadline $d$ and set
$$
q_t=\sum_{k\ge0}(p_{t-kd}-p_{t-kd-1}).
$$
This gives $p_t=\sum_{j=0}^{d-1}q_{t-j}$. We prove that every $q_t\ge0$.

- $q_1=p_1$. In an optimal phase triple move the first visit from $s$ one block to the right ($s<d$). It remains legal, so $p_1,\ldots,p_d$ is nondecreasing. Thus for $2\le t\le d$ we have $q_t\ge0$.
- Likewise moving the last visit $2d+s$ one block left ($s>1$) shows that $p_{2d+1},\ldots,p_{3d}$ is nonincreasing. For $2\le s\le d$ equation (1) gives $q_{d+s}=p_{2d+s-1}-p_{2d+s}\ge0$.
- At the boundary move the last visit of the first phase $(1,d+1,2d+1)$ to $2d$ to get $p_{2d}\ge p_{2d+1}$. Hence $q_{d+1}=p_1+p_{d+1}-p_d=p_{2d}+p_{3d}-p_{2d+1}\ge0$. Equation (1) also gives $q_{2d+1}=p_{3d}$. All remaining values for $t>2d+1$ vanish.

Thus $q$ is nonnegative with total mass $1/d$ and at least $1/(3a)$ mass in its first block.

Take another deadline $b$. By (1), $p$ gives equal mass to every residue modulo $b$, so the projection of the difference $p_t-p_{t-1}$ modulo $b$ vanishes everywhere. The same difference is $q_t-q_{t-d}$, so the projected distribution of $q$ modulo $b$ is invariant under addition of $d$. The orbit of the first block contains $b/\gcd(b,d)$ residues, each of mass at least $1/(3a)$. Comparing with total mass $1/d$ gives
$$
\operatorname{lcm}(b,d)\le3a. \tag{2}
$$
Take $d=a$. Every deadline divided by $a$ must belong to $1,3/2,2,3$. By (2), $2a$ cannot occur together with either $3a/2$ or $3a$. Thus all deadlines divide $2a$ or they all divide $3a$, as required.

## Turning strict slack into an integer daily schedule

Suppose all $m_d$ are integers and $z<1$. Multiply a rational feasible solution by a sufficiently large common denominator $L$ so every pattern count is integral and the total visits per block are bounded by an integer $H<L$. Number the visits within each block using $1,\ldots,H$, ordering repeated visits to the same task chronologically.

For scale factor $k$ take $q=\lceil k/L\rceil$. Expand each block into $q$ segments of $H$ days. Copy $j$ uses segment $j$ in every block, with the numbering above. When a task crosses $r$ blocks its visits are at most $rqH+H-1$ days apart, and the first visit is at most $dqH$. Visits within the same block also get distinct days. This gives $qLm_d$ tasks for each deadline class $d$. Remove excess tasks as needed and compact the calendar. Since $H/L<1$, for all sufficiently large $k$ the method still works after decreasing each scaled deadline $kd$ by a sufficiently small fixed proportion or increasing scaled task quantities by such a proportion.

For example, base deadlines $(3,4,6)$ with multiplicities $(1,2,1)$ give density 1 and least common multiple 12, exceeding $3a=9$. A certificate using just 12 patterns has $L=28,H=27$. For every $k\ge981$ the construction schedules deadlines **$(3k-1,4k-1,6k-1)$** with multiplicities $(k,2k,k)$. Since $k-27\lceil k/28\rceil\ge9$, for $d\ge3$ we have $dqH+H-1\le kd-1$. These instances have density strictly above 1. The checker generates actual dates from the patterns and verifies visit counts and gaps. [Pattern table and checker](../../scripts/binary_bands/check_block_lifting.py)

The [fractional dual checker](../../scripts/anchors/check_phase_prices.py) encodes feasibility of common day prices as rational linear inequalities and checks all 511 nonempty subsets of deadlines from 1 through 9.

In large integer instances the deadlines can vary with the number of tasks. The [limit theorem for large instances](../large_minimum/large_period_limits.md) shows how the common-price divisibility restriction persists in that setting.
