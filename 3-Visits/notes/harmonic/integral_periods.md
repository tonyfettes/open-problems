# Reducing multiplicities with a common unit of time

Fix distinct positive integers $p_1,\ldots,p_j$. Class $i$ has deadline $p_i g$ and multiplicity $m_i$, where the common unit $g$ is any positive integer.

**Theorem.** For these ratios, the unit-density conjecture is equivalent to schedulability of at most $\prod_i p_i$ explicit instances. Enumerate $0\le r_i<p_i$ and set
$$
h=\left\lceil\sum_i r_i/p_i\right\rceil .
$$
For a nonempty instance, check only $r_i$ tasks of each deadline $p_i h$. The empty instance passes immediately. The equivalence holds for any fixed number of visits.

**Proof.** Write the calendar in rows of $g$ days. A group of $p_i$ tasks with common deadline $p_i g$ can share a dedicated column cyclically. Each first visit occurs by row $p_i$ and consecutive visits are exactly $p_i g$ days apart. Remove $\lfloor m_i/p_i\rfloor$ such full columns from each class, leaving multiplicity $r_i=m_i\bmod p_i$. The density condition gives $g\ge\sum_i m_i/p_i$, so at least $h$ columns remain.

Choose any $h$ of those columns and insert a schedule for the smaller instance in chronological order. The embedding $F$ satisfies $F(t+p_i h)=F(t)+p_i g$, and its first $p_i h$ slots fall within the first $p_i g$ days. Thus all first visits and return gaps respect the original deadlines. In each dedicated column keep the required visits to each task, then compact the calendar. The converse follows because each test instance is itself a legal input with $g=h$. Even with millions of tasks of one deadline, the computation can therefore depend only on the integer multipliers.

For example, with deadlines $2g,3g$ the remainders satisfy $0\le r_2\le1,0\le r_3\le2$. For remainders $(1,1)$, alternate the two tasks in one column. For $(1,2)$, the density bound leaves two columns available, one for the short task and one for the long tasks.

**Verified range for three visits.** For any $g\ge1$ and arbitrary multiplicities, three visits are schedulable if all deadlines lie in $\{g,2g,\ldots,9g\}$ and density is at most 1. Taking $p_i=1,\ldots,9$ gives $9!=362,880$ remainder vectors, including the zero vector. At fixed $h$, whenever a task can be added or a deadline shortened without exceeding density 1, move to that harder instance. This strictly increases the mixed-radix index of the multiplicities and preserves $h$. Recover the original schedule by deleting extra tasks and relaxing deadlines. With labels ordered by increasing deadline, one need only keep the first $\sum r_i$ labels. Only 5,529 nonempty maximal instances require separate visit words. The program checks every task in all 362,880 reconstructed schedules and checks 89 complete calendars after restoring full columns. [Finite checker for the proof](../../scripts/calendars/check_integral_periods.py)

**A minimal counterexample to the general conjecture.** Consider a counterexample of density at most 1 with the fewest tasks. Let $D$ be the greatest common divisor of its deadlines and $q$ the number of distinct deadlines. Every class satisfies $m_d<d/D$, and $D<q$. Indeed, if a full column exists, remove it as above and scale down the remainder while preserving the density bound. It has fewer tasks, so it has a schedule that embeds back into the original instance. If there are no full columns but $D\ge q$, give each deadline a separate column and cycle through its at most $d/D$ labels to complete all visits. These restrictions apply even if counterexamples occur only on the unit-density boundary.
