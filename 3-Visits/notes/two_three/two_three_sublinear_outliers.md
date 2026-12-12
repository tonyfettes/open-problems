# Two populated bands near a 2-to-3 ratio with sublinear width and exceptions

**Theorem.** There are $a$ ordinary tasks with deadlines in $2g\pm w$, $b$ with deadlines in $3g\pm w$, and $q$ other tasks whose deadlines may be heterogeneous and arbitrarily large. Put $u=w+q+1$, and let $e_{\min}$ be the least exceptional deadline, taking $e_{\min}=+\infty$ if $q=0$. There is an absolute constant $A$ such that density at most one guarantees three visits per task whenever

$$
\min(g,a,b,e_{\min})\ge A u.
$$

In particular this applies eventually along any sequence on which $g/u$, $\min(a,b)/u$ and $e_{\min}/u$ all tend to infinity. Thus an ordinary group may contain $o(g)$ tasks.

The [earlier construction for heterogeneous exceptions](two_three_exceptional_set.md) required $g\ge100000(w+q+1)^2$. We use its nine rows and its four inner tables, allowing some ordinary tasks to take the exceptional position in an inner table. In the proof $g,w$ can be taken integral by rounding $g$ to the nearest integer and rounding $w+2$ up. Put $T=3a+2b$ and fix $C=200$. We prove the sequential statement. It yields the absolute constant as well, since choosing a counterexample for each positive integer $A$ would contradict the sequential statement.

## Frame length and allocations

If $T\le6g-6w-18q-12$, schedule the $q$ exceptions first, in three rounds. Eventually $3q$ is below their minimum deadline. Divide the remaining calendar into rows of $h=g-w-3q$ days. A column accommodates two short tasks or three long tasks in rotation. There are enough columns since $\lceil a/2\rceil+\lceil b/3\rceil\le T/6+2\le h$. Each first visit, including the preceding $3q$ days, meets its deadline, and return gaps are at most $2h$ or $3h$. In all remaining cases $T\ge6g-O(u)$. Also $T\le6g+3w$, since the ordinary density is at least $T/(6g+3w)$.

An original short or long task has *weight* $j=3$ or $2$, respectively. A task in the exceptional position of an inner table has a *cost* in $\{0,1,2,3\}$. The frame length $V$ is the sum of the ordinary weights and exceptional costs. It equals the total length of the first six rows, before deleting empty cells. We first assign costs to all $q$ exceptions, then change the roles of certain tasks while preserving $V$.

Divide the exceptions at deadline $4T/5$. For those with $e<4T/5$ and each integer $T\le t\le T+3q$, set

$$
j_e(t)=\min\{3,\lfloor(t+Cu)/e\rfloor\},\qquad N(t)=T+\sum_{e<4T/5} j_e(t).
$$

These costs are at least one. Sort the other exceptional deadlines as $e_1\le\dots\le e_m$ and, for each integer $N$, let

$$
c(N)=\max\bigl(\{0\}\cup\{i:1\le i\le m,\ e_i<N+i\}\bigr).
$$

The map $t\mapsto N(t)+c(N(t))$ is nondecreasing and takes the integer interval $[T,T+3q]$ into itself. Iteration starting at $T$ stabilizes at a fixed point $V$. Write $N=N(V)$ and $c=c(N)$. Use cost one for the first $c$ sorted tasks and cost zero for the rest. By construction

$$
e_i\le V-1\ (i\le c),\qquad e_{c+s}\ge V+s\ (1\le s\le m-c).
\tag{1}
$$

For the first inequality when $c>0$, use $e_i\le e_c<N+c$. For the second use the maximality of $c$. The chosen costs sum to $V-T$, and $V=6g+O(u)$.

For a task with $e<4T/5$, write $j=j_e(V)$. If $je\ge V$ then $j$ is two or three, because $e<T\le V$. Transfer it into the ordinary class of weight $j$. It satisfies

$$
V\le je\le V+Cu.
\tag{2}
$$

The upper bound holds even when the cost was capped at three. All exceptions still in an inner table, with costs denoted $j_i$, now satisfy $j_i\le(V-1)/e_i$. This follows from integrality for a nontransferred task with $e<4T/5$, and from (1) for a cost-one task in the sorted group. A zero-cost task satisfies it automatically.

## Selecting ordinary tasks for the two outer tables

For every task now ordinary let $Y_i=j_i d_i$, using its ordinary weight $j_i\in\{2,3\}$. Uniformly over this enlarged ordinary set, $Y_i=6g+O_C(u)$ by (2) and the two original bands. Call a task eligible if $Y_i\ge V$, and write $E$ for their number. Density and the bounds on the remaining exceptional costs imply

$$
1\le V-(V-1)\rho
\le \sum_{\rm ordinary} j_i\left(1-\frac{V-1}{Y_i}\right).
\tag{3}
$$

Only eligible tasks contribute positively, each by $O_C(u/g)$. Thus $E=\Omega_C(g/u)$, which tends to infinity. Choose the outer-table width

$$
K=8u,\qquad L=\min\{K,\lfloor E/15\rfloor\}.
$$

We may assume $L\ge2$. There are at least $6L$ eligible short tasks or $9L$ eligible long tasks, as required by the corresponding [five-column outer table](two_three_frame.md#two-five-column-schedules).

Move every ordinary task with $V-Y_i>L$ to the exceptional position of an inner table of cost $j_i$. There are $O_C(u)$ such moves, all from the original ordinary bands. Indeed, (2) protects every transferred task. If $L=K$, the maximum shortfall in the original bands is at most $(6g+3w+3q)-(6g-3w)\le6u$, so none moves. If $L<K$, then $E<15(L+1)$. By (3) the total absolute value of its negative terms is bounded by the sum of its positive terms, hence by $O_C(Lu/g)$. Each moved task has integer shortfall at least $L+1$, so contributes a negative term of magnitude at least $2L/Y_i=\Omega(L/g)$. This gives the asserted count. Every eligible task can still be used in the outer table. Since $\min(a,b)/u\to\infty$, both classes have enough further labels to fill the outer table and supply the at most four ordinary tasks of either type per inner table.

## Dates of all three visits

Use the [nine-row construction and its row bounds](two_three_nine_rows.md#outer-and-inner-tables-and-their-date-bounds). Order the inner tables in three groups. First put the zero-cost tasks in their order in (1), then the remaining original exceptions, then the ordinary tasks moved to an inner table. Within either of the latter groups, tables of a given cost may be placed together. Rearranging whole groups preserves each inner task's row indices and ordering of columns between visits. The enlarged ordinary lists follow all the inner tables at each cut. Changing an ordinary task of weight $j$ into an exceptional task of cost $j$, or making the reverse change, preserves the identity $V=6G+F$, where the row lengths are $G+\epsilon_r$ with $0\le\epsilon_r\le2$ and $0\le F\le7$. Thus $G=g+O(u)$.

* **Ordinary tasks.** For weight $j$ write $p=6/j$, the number of rows between regular visits. A full-row-span return in an ordinary list or inner table takes at most $\lceil V/j\rceil-L+1$ days. An outer task crossing $p$ cuts needs at most $\lceil V/j\rceil$ days in the eligible class, and saves $L$ days in the other class. These bounds hold for the applicable outer first visits as well. Every retained ordinary task satisfies $Y_i\ge V-L$, so $d_i\ge\lceil V/j\rceil-\lceil L/j\rceil\ge\lceil V/j\rceil-L+1$. An eligible task has $d_i\ge\lceil V/j\rceil$. List first visits take place at least $(5-c_p)L\ge2L$ days before the end of row $p$, with $c_2=3$ and $c_3=2$, and meet the same bound. For inner first visits and all remaining shorter spans, the nine-row estimates give $(p-1)G+O_C(u)$, including the $O_C(u)$ total width of the inner tables. This is below $d_i=pg+O_C(u)$ for large $g$.
* **Zero-cost tasks.** Each uses column $s$ of the inner tables in rows seven, eight and nine. The outer cut in all three rows is zero, so its first day is exactly $V+s$ before compression. This meets (1), and both returns take at most $G+2<4T/5$ days.
* **Original exceptions of positive cost.** These tasks, together with the zero-cost tasks, use at most $3q$ inner columns and precede every moved task. Their columns in each row are at most $3L+3q$. For cost $j=1,2$, the [inner table words](sparse_exact_two_three.md#four-column-blocks-with-different-slack-costs) give at most $6/(j+1)$ full rows before the first visit or between visits. Those two or three full rows have total length at most $\lceil V/(j+1)\rceil$, so every initial wait and return is at most $V/(j+1)+3L+3q+6$. If $e<4T/5$, the cost formula gives $(j+1)e>V+Cu$. Here $3L+3q+6\le33u<Cu/3$, so the deadline is respected. A cost-one task with $e\ge4T/5$ satisfies the same date bound since $V/2+O(u)<4T/5$. Cost-three tasks finish within the first $3L+3q$ days, below $e_{\min}$ eventually because $e_{\min}/u\to\infty$.
* **Ordinary tasks moved to an inner table.** A moved short task has cost three and finishes within $O_C(u)$ days. A moved long task has cost two, giving a bound $V/3+O_C(u)=2g+O_C(u)$ on its first visit and both gaps, below its deadline of at least $3g-w$. Here using the width of all inner tables in the bound is harmless.

These tables assign every task three distinct dates without conflicts. Deleting the empty cells completes the schedule.
