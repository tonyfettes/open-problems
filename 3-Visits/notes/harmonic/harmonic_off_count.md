# Unbalanced counts for two deadline bands near a 1:2 ratio

**Theorem.** Let $g\ge1$. Suppose $m$ tasks have deadlines in $\{g-1,g,g+1\}$ and another $\ell$ have deadlines in $\{2g-1,2g,2g+1\}$, with only positive integer deadlines occurring. Put $R=2m+\ell$. If $R\ne2g$ and the total density satisfies $\rho\le1$, a 3-Visits schedule exists.

If either group is empty, the deadline span is at most two. If the shortest deadline is at least the task count, repeat any order three times. Otherwise the [maximum-deadline theorem](../fixed_count/upper_deadline.md) applies. Assume both groups are nonempty. Multiply each density contribution by $2g$ and compare with weight two for each short task and one for each long task to obtain $R-2g\rho<2\rho$. Indeed the short-task difference is $2(d-g)/d\le2/d$ and the long-task difference $(d-2g)/d\le1/d<2/d$. Thus $R\le2g+1$. If $R\le2g-2$, tighten all short deadlines to $g-1$ and all long deadlines to $2(g-1)$. Give each short task its own residue modulo $g-1$ and each long task a remaining residue modulo $2(g-1)$. Here $g\ge2$ and enough residues exist. Keep the first three visits per task. The two remaining cases are the odd layers.

## A three-segment calendar for the odd layers

Write $R=2h+1$ and $r=h-m$, so $\ell=2r+1$ and $r\ge0$. Choose $r$ long tasks as $X$ and the remaining $r+1$ as $Y$. Give the first three segments lengths $h,h+1,h$ in order. The first and third each hold one visit per $X$ task, and the second one per $Y$ task. After assigning the short tasks, they all retire at the end of segment three. Append the three lists $Y,X,Y$, keeping $Y$ in segment-two order and $X$ in segment-three order. Every long task then receives exactly three visits.

The later gaps can be checked together. For a $Y$ task of rank $j$ starting at position $q_j$ in segment two, the first return gap is $R+j-q_j\le R$ and the second $2r+1=R-2m$. For an $X$ task of rank $j$ revisited at position $p_j$ in segment three, the last gap is $h+r+1+j-p_j\le R-m$. If segment two starts with two short tasks, then $q_j\ge j+2$ and the first return gap for $Y$ is reduced to at most $R-2$.

## $R=2g-1$

Here $h=g-1$. Short deadlines are $h,h+1,h+2$ and long deadlines are $R+v$ with $v\in\{0,1,2\}$. All $Y$ tasks can start as late as the last day of segment two, $R$.

If some short task $C$ has deadline at least $h+1$ and $m\ge2$, choose another short task $A$ and list the others as $O$. Use the first three segments below.

$$
A\ A\ O\ X\quad\big|\quad C\ A\ O\ Y\quad\big|\quad C\ O\ C\ X .
$$

Task $A$ has gaps $1,h$. Task $C$ starts on $h+1$ and has gaps $h+1,m-1$. Tasks in $O$ have both gaps $h$. The positions of $X$ in segments one and three agree, placing their two visits exactly $R$ apart. If $m=1$ and that short deadline is at least $h+1$, give it a residue modulo $h+1$. Each period of $2(h+1)$ days leaves $2h$ positions, of which each of the $\ell=2h-1$ long tasks gets one fixed position. At least one is unused each period. Compress idle dates to give every long task a first visit and return gaps at most $2h+1$.

Otherwise every short deadline is $h$. Temporarily setting every long deadline to $R$ gives density $1+m/(hR)$. Restoring the actual deadlines, unit density implies

$$
m\le \sum_{j=1}^{\ell}\frac{h v_j}{R+v_j}<\frac12\sum_{j=1}^{\ell}v_j .
$$

Take the largest offsets $v$, selecting $r$ tasks as $X$. Their offsets $v$ sum to at least $m$. If their sum were at most $m-1$, discarding the smallest of the remaining $r+1$ entries leaves $r$ whose sum cannot exceed that of the selected $r$ entries. The smallest entry is at most two, giving total at most $2(m-1)+2=2m$, a contradiction.

In segment one pair each $X_j$ with a list of short tasks $F_j$ and order the block as $X_j,F_j$ with $|F_j|\le v_j$. These capacities suffice for all $m$ short tasks. Visit the short tasks at the same positions in segment two and give every other cell to $Y$. In segment three use blocks $F_j,X_j$. Short tasks move one position left from segment two to three, so their gaps both equal $h$. Task $X_j$ moves right by $|F_j|$ cells in segment three, satisfying deadline $R+v_j$.

## $R=2g+1$

Here $h=g$. Let $f,z,p$ count short tasks of deadlines $h-1,h,h+1$ respectively. Write the long deadlines as $R-w_j$ with $w_j\in\{0,1,2\}$ and put $J=\sum_jw_j$. Comparing short deadlines with $h$ and long deadlines with $R$ gives the equivalent unit-density condition

$$
m\le\sum_{\text{short }i}\frac{R u_i}{h+u_i}
       -\sum_{\text{long }j}\frac{h w_j}{R-w_j},
\qquad u_i=d_i-h .
$$

Since $R/(h+1)<2$ and $R/(h-1)>2$ (used only when this deadline occurs), and each positive $w_j$ satisfies $h/(R-w_j)\ge1/2$, we have $p>0$ and $m<2(p-f)-J/2$. Substituting $m=f+z+p$ gives

$$
p>3f+z+J/2. \tag{1}
$$

First reduce boundary cases covered by earlier results. If $m=1$, the task count is $n=2h$ and the largest deadline is at most $n+1$. If $r=0$, the count is $n=h+1$ and at most one deadline exceeds $n$, so apply the [single-long-deadline construction](../single_band/one_fast_one_slow.md). If none exceeds it, density forces every deadline to equal $n$. If $r=1$ and every short deadline is $h+1$, then $n=h+2$ and the smallest deadline is at least $n-1$, so apply the [minimum-deadline theorem](../density_bounds/three_visits.md). Assume henceforth $m\ge2,r\ge1$.

### Filling the three segments

Call a short task of deadline $h+1$ relaxed. Choose one, $C$, whose first visit is at the start of segment two. If a task has deadline $h-1$, choose one such $A$ and another relaxed short task $U$. Begin the three segments with

$$
A\ U\ A\quad\big|\quad C\ A\ U\quad\big|\quad C\ U.
$$

Task $A$ has gaps $2,h-1$. Here $h\ge3$ because deadline one cannot coexist with other tasks at unit density. If no task has deadline $h-1$, prefer a task of deadline $h$ for $A$, or else choose another relaxed short task. Start with $A,A\mid C,A\mid C$. Both beginnings make segment three shorter by one cell than segments one and two at this point. Task $C$ gets its third visit at the end of segment three. It starts on day $h+1$ and is revisited on day $2h+2$, with its last visit at most $h-1$ days later.

Use the following arrangements in the middle of each segment. Each $X$ position in segment two stands for a vacancy for $Y$, without visiting $X$. All relaxed short tasks in the blocks are distinct.

| Tasks handled | Segment one | Segment two | Segment three |
| --- | --- | --- | --- |
| One remaining task of deadline $h-1$ called $F$, with two relaxed short tasks $P,Q$ | $P,Q,F$ | $P,F,Q$ | $F,P,Q$ |
| One early-starting long task with $w=2$ called $X$, with a relaxed short task $P$ | $P,X$ | $X,P$ | $X,P$ |
| One task with $w\le1$ in $X$ | $X$ | $X$ | $X$ |
| One remaining short task of deadline $h$ or $h+1$ | Same position | Same position | Same position |

Each block of segment three already starts one cell earlier. Thus $F$ has gap $h-1$ from segment one to two and $(h+1)-2=h-1$ from segment two to three. The two forms of $X$ move left by two and one cells respectively from segment one to three, meeting $R-w$. The relaxed short tasks in the table move right by at most one from segment one to two, and never move right from segment two to three. The other short tasks have both gaps $h$.

Reserve $q\in\{0,1,2\}$ relaxed short tasks in fixed order for the end of each segment. Append them directly after the middle blocks of segment one. In segment two add one extra $Y$ vacancy before the suffix for a total of $r+1$ vacancies. In segment three append the suffix directly, then the last visit to $C$. Suffix short tasks move one place right in segment two and two places left from segment two to three. Assign $Y$ to vacancies in increasing deadline order. For $q=2$, all $Y$ first visits are by $R-2$. For $q=1$, one $Y$ with $w\le1$ suffices. For $q=0$, one $Y$ must have $w=0$ and a different one must have $w\le1$. The segment beginnings already ensure first return gaps for all $Y$ are at most $R-2$. The other final gaps are at most $R-2$ since $m\ge2$.

### Availability of enough relaxed short tasks

Normally set $q=2$ and choose the smallest offsets $w$, taking $r$ tasks as $X$. Let $t$ count those with $w=2$. Always $t\le J/2$. If $t>0$, all other $r+1$ offsets $w$ equal two, so $J/2\ge t+r+1$.

1. If $f\ge1$, the beginning uses two relaxed short tasks. The other $f-1$ fast tasks each use two, early long tasks use $t$ and the suffix uses two, totaling $2f+2+t$. From (1) and $f\ge1$ enough are available.
2. If $f=0,z\ge1$, the beginning uses only $C$, giving total demand $3+t$. For $t>0$, (1) and $J/2\ge t+r+1$ suffice. For $t=0$ and $p<3$, (1) forces $p=2,z=1,J\le1$. Take $q=1$ instead. Every long task has $w\le1$.
3. If $f=z=0$, then $p=m>J/2$ and $r\ge2$. Total demand is $4+t$. For $t>0$, the bound $m>t+r+1$ yields $m\ge t+4$. The case $t=0,m\ge4$ also suffices. In the remaining case $m=3$ we have $J\le5$, so at most two long tasks have $w=2$. Put all of them in $Y$ and leave in $Y$ one with $w\le1$, possible because $r\ge2$ and $|Y|=r+1$. Now $q=1$ suffices, with two relaxed short tasks at the beginning and one at the end. For $m=2$, we have $J\le3$, at most one task with $w=2$ and at least one with $w=0$. Choose $Y$ to include all tasks with $w=2$, one with $w=0$ and a different one with $w\le1$. This specifies at most three tasks among at least five long tasks. Now $q=t=0$ and the two relaxed short tasks are used only at the beginning.

All choices can be made, so the upper odd layer is schedulable as well. The [construction and independent day-by-day checker](../../scripts/calendars/check_harmonic_off_count.py) provides `construct(g, short_ds, long_ds)` taking the two deadline groups by input ID. When $R=2g$ it calls the [balanced-count construction](../binary_bands/binary_harmonic_exact.md), so the same entry point handles all six deadlines and arbitrary multiplicities. The command `python3 -B scripts/calendars/check_harmonic_off_count.py` enumerates for $2\le g\le12$ all unit-density-feasible counts in the layers $R=2g-2,2g-1,2g+1$ and directly checks every task's three visits.
