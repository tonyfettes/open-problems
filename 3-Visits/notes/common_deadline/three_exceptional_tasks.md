# One common deadline and three arbitrary exceptions

**Theorem.** Let $m$ tasks have a common positive integer deadline $D$. Give three other tasks arbitrary positive integer deadlines $a\le b\le c$. If
$$
                    m/D+1/a+1/b+1/c\le1 ,
$$
there is a three-visit schedule. All four deadlines and the common multiplicity are unbounded. With fewer exceptions use the [two-exception theorem](two_exceptional_tasks.md).

Put $r=D-m$ and $N=m+3$. When $m=0$ the three tasks alone are schedulable. Indeed, if $a\ge3$ use three rounds. Otherwise $a=2$ and $b\ge3$ by density. For $b\ge4$ use the harmonic periods $(2,4,4)$, and for $b=3$ density gives $c\ge6$, covered by the [three-task construction](../density_bounds/three_visits.md). In the rest $m\ge1$ and $r\ge1$.

## Reductions

* If $c\ge3(m+2)+1$, schedule everything except the last task by the two-exception theorem and append its three visits. Hence assume $c\le3D+6-3r$.
* When $r=1$, density and $c\le3D+3$ give $c\ge3D$ and $a\ge3D(D+1)/(D+3)>2D$ for $D>3$. Reserve column 1 modulo $D$ and assign the first three slots to the tasks of deadlines $c,b,a$, respectively. Give these same tasks two rounds starting on day $3D+1$. Their first return gaps are $3D,2D+1,D+2$. The other tasks keep their columns. When $D\le3$, use the [small-minimum theorem](../small_minima/small_minima.md).
* For $r\ge2$ we have $D\ge N-1$. If $b\ge N-1$, the [second-smallest-deadline theorem](../fixed_count/second_minimum.md) applies. This covers $r=2$, since two deadlines below $D$ would already exceed the remaining density $2/D$. For $r=3$ the common deadline equals $N$. In the remaining case $a,b<N-1$ the density inequality forces $c>N$. The [unique-long-deadline theorem](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline) applies.
* For $r\ge9$, first schedule the three exceptions alone in nine days. Then cycle the $m$ identical-deadline tasks three times. Their last first visit is on day $9+m\le D$.

## Four to eight free columns

In what remains $4\le r\le8$, $D\ge r+1$, $1\le a\le b\le c$, $b\le D+1-r$, and $c\le3D+6-3r$. Pin the $m$ common tasks to their own columns in the first three $D$-day rows. Choose the $r$ free columns $1\le p_1<\cdots<p_r\le D$ and use their earliest nine slots. In the following table the letters $A,B,C$ stand for the tasks of deadlines $a,b,c$. For every admissible input in a row at least one of the displayed words admits integer columns.

| $r$ | Words | Weights used in the coverage proof |
|---:|---|---|
| 4 | `AAABBCBCC`, `AAABCBBCC`, `AABCABCBC`, `ABACBABCC`, `ABCABCABC` | $(1,1,1),(2,1,1),(3,3,2),(3,3,1)$ |
| 5 | `ABABCABCC`, `AAABBCBCC`, `AAABCBCBC` | $(2,2,1),(3,3,1)$ |
| 6 | `ABCABCABC`, `AABABBCCC`, `AAABCBCBC` | $(1,1,1),(3,3,1)$ |
| 7 | `AAABCBCBC`, `AABABBCCC` | $(3,3,2),(2,1,0)$ |
| 8 | `AABABBCCC`, `AAABCBBCC` | $(3,3,2),(2,1,0)$ |

For a fixed word introduce a vertex for each column and vertex $0$ for day zero. An edge $i\to j$ of weight $w$ means $p_j-p_i\le w$. Use edges $i\to i-1$ of weight $-1$ and $0\to r$ of weight $D$. If a label of deadline $t$ goes from column $i$ in row $h$ to column $j$ in row $k$ (rows numbered from zero), add an edge $i\to j$ of weight $t-(k-h)D$. For its first visit use $i=h=0$. These inequalities are exactly the required dates and gaps. They have an integer solution iff all simple directed cycles have nonnegative weight. Indeed the edge inequalities telescope on any cycle, and shortest-path distances from an auxiliary source satisfy all edges if there is no negative cycle. Subtract the potential of vertex $0$ to set $p_0=0$. All weights are integers at an integer input.

For a weight vector $u$ from the table and $t=(a,b,c)$, density and Cauchy–Schwarz imply
$$
    L_u=r\sum_i u_i^2 t_i-D\Big(\sum_i u_i\Big)^2\ge0 .
$$
Equality requires $u_1a=u_2b=u_3c$. Since $L_u$ is integral, we can impose the disjunction $L_u\ge1$ or $L_u=0$ with these product equalities. Each failure of a candidate word requires some cycle weight at most $-1$, also by integrality. Cycle weights and $L_u$ are linear in $D,a,b,c$.

The [coverage checker](../../scripts/calendars/check_exceptional_words.py) enumerates the simple cycles and conjoins the failure condition for **every** word in a row with the stated bounds and Cauchy–Schwarz disjunctions. Z3 finds each of the five resulting formulas unsatisfiable even over the reals. This proves the table for every integer input at once. For construction, try the words in the appropriate row and compute shortest-path potentials to obtain the actual columns. Remove idle days after combining the common tasks and the three exceptions. Run `python3 -B scripts/calendars/check_exceptional_words.py` with `z3` on the path to repeat the five exact checks and replay 17,267 uncompressed calendars at their tightest admissible $c$ for $D\le40$.
