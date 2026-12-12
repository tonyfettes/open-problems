# A common deadline with six arbitrary exceptions

**Theorem.** Let all but at most six tasks share a deadline $D$. If $\sum_i 1/d_i\le1$, every task can receive three visits, with its first visit and both return gaps within its deadline. The deadlines are positive integers. The common multiplicity and the six exceptional deadlines are unbounded.

## Reduction

The [five-exception theorem](five_exceptional_tasks.md) covers at most five exceptions. Six tasks on their own also have a schedule by designating one as common and the other five as exceptional. Assume there are $m\ge1$ common tasks and six further tasks, whose deadlines are $t_1\le\dots\le t_6$. Write $r=D-m$ and $N=m+6$. Density gives $\sum_i1/t_i\le r/D$, hence $r\ge1$.

* If $r\le3$, apply the established theorems for [one vacant column](deficiency_reduction.md#one-unoccupied-column), [two](deficiency_two.md), or [three](deficiency_three_finite.md). The three-column proof uses the five-exception theorem and separate certificates for six through nine tasks at that fixed deficiency.
* If $r\ge18$, schedule the six exceptional tasks in the first 18 days and follow them with three identical rounds of the common tasks. The common first visits are by $18+m\le D$.
* If $t_6\ge3N-2$, apply the five-exception theorem after deleting that task, compact the schedule, and append the three visits of the deleted task. Its first visit is on day $3N-2$.
* For $r\ge5$ we have $D\ge N-1$. If $t_2\ge N-1$, the [second-minimum theorem](../fixed_count/second_minimum.md) applies. For $r=6$ we have $D=N$. If $t_5\le D$, the [single-long-deadline theorem](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline) applies when one deadline is larger than $N$. If none is larger, density forces every deadline to equal $N$.

It remains to handle $4\le r\le17$, $D\ge r+1$, with sorted positive deadlines $t_i\le3N-3$. For $r\ge5$ we may assume $t_2\le N-2$, and for $r=6$ we may also assume $t_5\ge D+1$.

## Certificates on the remaining fourteen rows

In each of the first three rows of $D$ days choose the same $r$ vacant columns $1\le p_1<\cdots<p_r\le D$. Every other column carries one common task in all three rows. A candidate word assigns the eighteen exceptional visits to the first eighteen available dates, reading the vacant columns in order and continuing on days $3D+1,3D+2,\ldots$ if necessary. Each of the six letters occurs three times.

For a fixed word, bound the difference between every pair of successive dates of a letter by its deadline, starting from day zero. Each inequality bounds a difference $p_i-p_j$, with $p_0=0$. Include the order and endpoint bounds on the columns. For integer input the inequalities have an integer solution exactly when their directed graph has no negative cycle. In one direction sum the inequalities around a cycle. In the other direction integer shortest-path distances from an added source supply the columns after subtracting the distance to vertex zero.

The fourteen rows use 273 words and 455 weight vectors in total. Each row of the [catalogue](../../scripts/calendars/six_exceptional_catalogue.py) specifies candidate words and nonnegative integer weight vectors $u$. Every unit-density input must satisfy
$$
 L_u=r\sum_{i=1}^6u_i^2t_i-D\left(\sum_{i=1}^6u_i\right)^2\ge0
$$
by Cauchy–Schwarz. At $L_u=0$ the six products $u_it_i$ must agree. The [cycle checker](../../scripts/calendars/check_six_exceptional.py) imposes these necessary conditions and the reduction bounds, then asks whether every candidate has a negative cycle. An unsatisfiability result for each $r$ proves coverage at every integer $D$ in that row. Every fixed-column assignment obtained this way yields a legal schedule, and deleting unused days preserves its deadlines.

The [elimination checker](../../scripts/calendars/audit_five_exceptional.py) rebuilds each word's constraints from its dates and eliminates the columns by Fourier–Motzkin elimination. A column always has unit coefficient when it occurs. Thus at integral parameters reverse substitution has integral interval endpoints. This second check uses the same words, weights and Z3 solver. From `3-Visits/` run

```sh
python3 -B scripts/calendars/check_six_exceptional.py
python3 -B scripts/calendars/audit_five_exceptional.py 6
```

## A density-one schedule

Take 236 tasks of deadline 240 and six deadlines $(228,285,380,380,570,570)$, in order from $A$ through $F$. The six use exactly $4/240$ of the density budget. In each row leave columns 1 through 4 free. The following schedule uses those columns and six successive tail days.

| Row one | Row two | Row three | Days 721 through 726 |
|---|---|---|---|
| AAAB | CBDE | FBCD | ECFDEF |

For example $B$ visits on days $4,242,482$ and $E$ on days $244,721,725$. The common tasks use columns 5 through 240. This instance has six deadlines different from 240 counted with multiplicity, and exactly four vacant columns.
