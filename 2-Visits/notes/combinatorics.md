# Counts for three deadlines and a density-one exchange lemma

Let deadlines be $a<b<c$, multiplicities $x,y,z>0$, and task count $n=x+y+z$. We use $d=(a,b,c)$ and $m=(x,y,z)$ below. The statistics refer to the 1,067,467 representative instances selected by the $0.99$ verification in the README. Each theoretical argument states its own density hypothesis.

## 1. Counting ordered schedules with integer inequalities

Let $M_0=0$ and $M_1=x,M_2=x+y,M_3=n$, and define

$$
H_3=\min(c,2n)-n,\quad H_2=\min(b-M_2,H_3),\quad H_1=\min(a-M_1,H_2).
$$

By the backward reservation rule, the reserved days of group $i$ are exactly the consecutive interval $[M_{i-1}+H_i+1,M_i+H_i]$. Exactly $H_i$ slots precede that interval. Density at most 1 ensures $M_i\le d_i$ and $H_i\ge0$. The date of the $k$-th slot has the explicit formula

$$
t_k=k+\sum_{j:H_j<k}m_j.
$$

Indeed, the $k$-th slot follows the entire reserved-day intervals of precisely these groups. The ordered rule assigns reserved day $k+H_i$ to task $k$ (global index) in group $i$. The difference $t_k-(k+H_i)$ between the two dates is nondecreasing within a group. Thus it suffices to check each group's last entry $k=M_i$. When the slot precedes the reserved day, both visits are within the deadline.

Write $E_{ij}$ for the conjunction of $H_j<M_i$ and $M_j>d_i+H_i$. **The ordered rule fails exactly when at least one of $E_{12},E_{13},E_{23}$ holds.** The groups passed form a prefix, and $j\le i$ implies $M_j\le M_i\le d_i$.

| Conditions that hold | Original representative instances |
|---|---:|
| None | 931,113 |
| Only $E_{12}$ | 7,794 |
| Only $E_{13}$ | 84,787 |
| Only $E_{23}$ | 41,686 |
| $E_{13}$ and $E_{23}$ | 2,087 |

These counts were recomputed from the parameter inequalities. Unlisted combinations have count zero in this representative set.

**A slice that can be counted by hand.** Fix $n=18$ and deadlines $(15,18,20)$, including all positive multiplicities with density at most 1. The density bound simplifies to $3x+y\le18$. Thus for $x=1,\ldots,5$ the respective counts of possible $y$ are $15,12,9,6,3$, totaling 45 instances. Each has $H_1=H_2=H_3=2$. The first two slots are days 1 and 2, and each remaining slot is $18-2=16$ days from its ordered reserved day. Exactly the tasks with deadline 15 need the first two slots. Thus ordered scheduling succeeds exactly when $x\le2$, giving $15+12=27$ instances.

More generally, when $c\le2n$ and all three groups' reserved days form one consecutive block, write $h=c-n$. The $k$-th reserved day is $h+k$. The $k$-th slot is $k$ if $k\le h$ and $n+k$ otherwise. The ordered rule succeeds exactly when at most $h$ tasks have deadline strictly less than $n-h$. For fixed $n,a,b,c$, let $k=x+y$. The density is $n/c+k(1/b-1/c)+x(1/a-1/b)$. Consecutiveness, positive multiplicities, the density cap, and ordered success all give linear inequalities in $k,x$. For each $k$ simply count $x$ in the resulting integer interval.

## 2. Independent coverage of rematching and clock schedules

The rematching rule still gives the $k$-th slot $t_k$ to the fixed group $i$ but may choose a reserved day in $[t_k-d_i,d_i]$. For each group prefix $1,\ldots,i$ and integer $s$ compare

$$
\#\{k\le M_i:t_k-d_{g(k)}\ge s\}
\ \le\ \#\{p\text{ a reserved day}:s\le p\le d_i\},
$$

where $g(k)$ is the group index of task $k$. These conditions are necessary and sufficient. The left side counts tasks forced to select dates in the interval. For a bipartite graph with interval neighborhoods, Hall's condition needs checking only on consecutive intervals. If any subset of tasks has a deficit, the union of its allowed date intervals splits into disjoint consecutive intervals, at least one of which also has a deficit. It suffices to use an actual right endpoint $d_i$. If a lower bound exceeds its own deadline, taking $s=d_i+1$ detects it. The greedy code implements the exact matching. Process tasks in increasing deadline order. If some solution uses a larger eligible day for the current task, swap with the later task occupying the smallest eligible day. Both remain eligible.

By the formula for $t_k$ in Section 1, the lower bounds $t_k-d_i$ within each group form consecutive integer intervals. Splitting at group boundaries and the three $H_j$ gives at most six pieces in all. Both sides above are piecewise linear in $s$, so it suffices to compare them at the start and one past the end of each piece. This counts by parameters without assigning any dates.

The clock rule also has a direct calculation. For event $k$ ($1\le k\le m_i$) of group $i$, the virtual time between the visits is $d_i$. Set $e_{ij}=1$ when $j>i$ and zero otherwise to reproduce the group-index tie order. At this event the number of group-$j$ events counted in the rank is

$$
F_{ij}(k)=\min\left(2m_j,\left\lfloor\frac{k d_i m_j-e_{ij}}{m_i d_j}\right\rfloor\right).
$$

The difference in actual dates is $m_i+\sum_{j\ne i}(F_{ij}(k+m_i)-F_{ij}(k))$. At density at most 1 all first visits meet their deadlines. A gap can be late only if both other groups' $d_i m_j/d_j$ are nonintegral, the total gap after rounding down equals $d_i-1$, and both contribute their rounded-up event counts at **the same** $k$. The finite-clock truncation is included in $F$. The counter checks the two remainder conditions and truncation directly.

| Ordered | Rematching | Original clock | Instances |
|---|---|---|---:|
| Success | Success | Success | 503,668 |
| Success | Success | Failure | 427,445 |
| Failure | Success | Success | 78,487 |
| Failure | Success | Failure | 37,362 |
| Failure | Failure | Success | 11,484 |
| Failure | Failure | Failure | 9,021 |

The clock independently covers 593,639 instances. The final 9,021 lie outside the union of the three necessary and sufficient conditions. The previously verified individual schedules establish that exchange repair finds legal schedules for these instances. We have no independent formula characterizing where the repair program succeeds for its fixed seed and step budget.

## 3. A density-one consequence of the counts

**Theorem.** For three deadlines, if density is at most 1 and the ordered rule pairs all $x$ shortest-deadline tasks successfully, the entire instance is schedulable, possibly using another pairing for the medium-deadline group. The proof works for any task count.

**Fractional matching.** Let $A$ be the reserved days and $T$ their complement. In this bipartite graph an edge $(p,t)\in A\times T$ can bear deadline $d$ exactly when $p\le d$ and $t\le p+d$. The reserved-day lemma guarantees that every schedulable instance admits a schedule with this partition. [ICALP 2026, Section 2.2.1, Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

At density at most 1 there is always a collection of perfect matchings, each matching every row and column once, such that every edge can be labeled $c$ and the respective average numbers of edges labeled $a,b,c$ are $x,y,z$. The construction follows.

1. Take a common multiple $L$ of the deadlines and multiply the three deadlines and multiplicities by $L$. Each group's clock spacing $d_i/m_i$ is unchanged. Between two events for the same task, another group's contribution is at most $Ld_i m_j/d_j$, an integer. Thus every gap is at most $L\rho d_i\le Ld_i$ and all first visits also satisfy their deadlines. The scaled instance has an integral schedule.
2. Apply the reserved-day lemma to the scaled schedule. The formula in Section 1 gives $M'_i=LM_i,H'_i=LH_i$, so each original reserved day and slot expands into $L$ consecutive days. Deadlines beyond the schedule length can be capped at that length before applying the lemma. Capping commutes with scaling.
3. Project the dates of each scaled edge to $p=\lceil p'/L\rceil,t=\lceil t'/L\rceil$. An edge labeled $Ld$ projects to one eligible for $d$. Each vertex has $L$ incident edges, allowing parallel edges. By Hall's theorem we may repeatedly extract perfect matchings from this regular bipartite multigraph to partition it into $L$ matchings. The edges retain their labels, with total label counts $Lx,Ly,Lz$, giving the stated averages.

**Exchange.** Fix the shortest group's ordered pairs in order. In the pair $(p,t)$ currently being fixed, $p$ is the smallest remaining reserved day and the edge can bear $a$. In a matching currently using $(p,t')$ and $(p',t)$, replace them with $(p,t)$ and $(p',t')$. Since $p'\ge p$, all new edges remain eligible for $c$. The number eligible for $b$ also cannot decrease. If both old edges can bear $b$, then $p'\le b$ and $t'\le p+b\le p'+b$, so both new ones can bear $b$. If at most one old edge can bear $b$, the new $(p,t)$ can already bear $a\le b$. Previously fixed edges stay in place.

Perform these $x$ steps on every matching. The average number of edges eligible for $b$ is still at least $x+y$, so some matching has at least $x+y$ such edges, including $x$ fixed edges eligible for $a$. Label another $y$ with $b$ and the rest with $c$ to complete an integral schedule. To construct it, fix the shortest group and find a perfect matching in the remaining graph eligible for $c$ that maximizes the number of edges eligible for $b$.

**Another case that can be eliminated.** If exactly $x$ reserved days are no later than $a$, the fractional matching fully assigns them to the shortest group. If exactly $z$ reserved days are later than $b$, the long group fills all $z$ positions. In either case the labels of an entire class of reserved days are determined. For a position $p$ fixed to label $d$, choose the largest remaining slot $t^*\le p+d$. In each matching give the old slot $t'\le t^*$ of $p$ to the position formerly using $t^*$. Its label remains eligible. This fixes the same edges in each matching and removes the same whole class. With two labels left, choose a matching with at least the average required number of edges eligible for the smaller deadline to meet both quotas.

**Necessary shape of a counterexample.** When $c\ge2n$, the long group can go at the end. Suppose $c\le2n$. If $b\le c-z$, position forces the entire long group. If $a\le\min(b-y,c-z-y)$, it forces the entire short group. The remaining case has $H_1=H_2=H_3=h=c-n$. In this consecutive block, either $x\le h$ or $a+h\ge n$ allows completion by this section's theorem. Thus a unit-density counterexample for three deadlines would have to satisfy

$$
0<h<x,\quad h+x<a<n-h,\quad h+x+y<b,\qquad h=c-n.
$$

Here $h>0$ follows from the deadlines being distinct and density at most 1. These conditions describe the region left by the present exchange argument. Subsequent rounding for arbitrary cycle lengths covers it as well. [Density-one proof](cycle_rounding.md)

## 4. An infinite schedulable family missed by all three rules

For a positive integer $s$ take deadlines $(15s,18s,20s)$ and multiplicities $(5s,3s,10s)$. The density is exactly 1 and $n=18s$. The reserved days are $[2s+1,20s]$. Ordered slot assignment gives $16s$ tasks slots on or after day $20s+1$. For all $16s$ tasks the smallest eligible reserved day is at least $5s+1$. The late slots have dates $18s+k$ and the smallest indices of these tasks in the three groups are $2s+1,5s+1,8s+1$ respectively. Only $15s$ reserved days are available, so both rematching and the ordered rule fail.

The three clocks have spacings 3, 6, and 2. Consider the short group's event at virtual time 6. Until the same task next runs, its actual gap is

$$
5s+\lceil15s/6\rceil+\lceil15s/2\rceil.
$$

Both other clocks have events at time 6. With the short group first in the tie order, the counting window is $[6,6+15s)$, and neither clock is truncated. For odd $s$ this gap is $15s+1$, so the original clock fails as well.

**An explicit schedule.** The three long-task blocks $L_1,L_2,L_3$ contain $3s$ tasks each. The three short-task blocks $S_1,S_2,S_3$ have sizes $2s,2s,s$ respectively. The other $s$ long tasks and $3s$ medium tasks form block $R$. Keep the same internal order in each block in both rounds.

```text
Round 1   L₁ S₁   L₂ S₂   L₃ S₃   R
Round 2   S₁ L₁   S₂ L₂   S₃ L₃   R
```

All short tasks receive their first visit by day $14s$ and have gap $18s-3s=15s$. Long-task gaps are at most $18s+2s=20s$, and medium-task gaps equal $18s$.

The same construction applies to a class of parameters with $a<n\le b<c$. Let $r=n-a$ and $u=\lceil x/(c-n)\rceil$. If $ur\le z$ and $ur+x\le a$, split the short tasks into $u$ blocks of at most $c-n$ each. Pair each block with $r$ long tasks and apply the two-round exchange above. The conditions ensure enough long tasks and timely first visits to short tasks, respectively.

## Verification

Run the following commands from `2-Visits/`.

```sh
python3 -B scripts/method_counts.py --denominator 100
python3 -B scripts/method_counts.py --cross-check
```

The first command evaluates the combinatorial criteria on each representative parameter tuple without generating schedules. The second compares the three outcomes with the original generators on 26,233 small instances and directly checks the first nine block schedules in the infinite family. This cross-check on small instances verifies the implementation of the formulas.
