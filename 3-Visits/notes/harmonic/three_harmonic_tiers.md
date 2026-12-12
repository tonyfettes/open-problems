# Perturbing the longest band when the other deadlines are $2g,3g$

**Theorem.** Suppose $a$ tasks have deadline exactly $2g$, $b$ have deadline exactly $3g$, and the other $c$ have deadlines chosen from $6g-1,6g,6g+1$. For any positive integer $g$ and arbitrary nonnegative multiplicities, density at most one guarantees a 3-Visits schedule.

Set $H=6g$ and $R=H-3a-2b$. The density condition gives $R\ge0$, and the long group has density at most $R/H$. For $c=0$ use the two-deadline schedule. If $a=0$ or $b=0$ use the [double-period construction](harmonic_off_count.md) or the [triple-period construction](ternary_harmonic_perturbations.md), respectively. Assume all groups are nonempty. Then $R<H$, so $c/(H+1)\le R/H$ gives $c\le R$.

First suppose the first two groups fit in disjoint subcalendars, that is, $\lceil a/2\rceil+\lceil b/3\rceil\le g$. Split the days modulo $g$ into $g$ subcalendars. Each subcalendar given to group one has two phases modulo 2, and each given to group two has three phases modulo 3. Assigning tasks to these phases gives periods $2g,3g$ respectively, leaving exactly $R$ days free in each $H$ days.

If $c<R$, any $H-1$ consecutive days contain at least $R-1\ge c$ free slots. Cycle through the long group in these slots, keeping the first three visits of every task. Now suppose $c=R$. Rotate the period if necessary so day 1 belongs to a task of deadline $2g$. Place the long tasks in increasing deadline order in the first period's free slots $x_1<\cdots<x_c$. Only when $x_c=H$ does the last task need deadline at least $H$, and if every long deadline were below $H$ their density would exceed $R/H$. Thus each task starts on time.

After day $H$ all $2g$ tasks have had their third visit and each $3g$ task needs only one more day. Keep the third visits of group two in their original phases and cycle through the long tasks on the remaining dates. Slot 1 of the next period has been released. The original $c$ free slots are still available, and since $x_1>1$ the $j$-th available position is strictly earlier than $x_j$. Thus each long task's first return gap is at most $H-1$. Thereafter every window of $H-1$ days contains at least $H-1-b\ge c$ available positions, so later gaps also meet the deadline.

If the two groups require more than $g$ subcalendars, write $a=2u+s$ and $b=3v+t$, with $0\le s\le1,0\le t\le2$. The inequality $3a+2b+c\le H$ leaves only $u+v=g-1$, $s=t=1$ and $c=1$, so this long task has deadline at least $H$. Give each of $u$ subcalendars two tasks of group one and each of $v$ subcalendars three tasks of group two. The three tasks in the last subcalendar have local deadlines at least $2,3,6$ and admit the explicit schedule `A A B A C B B C C`. This covers all counts for one-day offsets.

## Width growing with the scale

More generally, if $a\ge2w$ and $1\le w<g$, each long deadline $e_i$ may lie anywhere in $[H-w,H+w]$ and a schedule still exists. The counts $b,c$ are arbitrary. The theorem above covers $w=1$, so assume $w\ge2$. If the two groups do not fit in disjoint subcalendars we still have $R\le1$. Since $c\le R(1+w/H)<2$, if $c=1$ its deadline is at least $H$ and the previous schedule applies. With no long task apply the two-deadline theorem.

Suppose disjoint subcalendars are available and $c>0$. Then $R>0$. Write $f=\max(0,c-R)$, $u=w+f$ and $v=w-f$. From $c\le R(1+w/H)$ we get $f\le Rw/H\le w$. In each $H$-day period we make the first $u$ days belong to group one and assign each of the last $v$ days to either of the first two groups.

Order the subcalendars modulo $g$ by their first day $1,\ldots,g$. Give the last $r=\lceil b/3\rceil$ to group two and the rest to group one. First verify $g-r\ge u$. For $f=0$ the assumption that the groups fit gives $g-r\ge\lceil a/2\rceil\ge w$. For $f>0$, the bounds $R\ge Hf/w>6f$ and $6r\le2b+4$ give
$$
6(g-r)\ge 3a+R-4>6(w+f)-4.
$$
Since $g-r$ is an integer, we again have $g-r\ge u$. Thus the first $u$ days belong to group-one subcalendars.

In group-one subcalendars first assign a task to each of the first $u$ days and to each final day falling in this group. This takes at most $u+v=2w\le a$ tasks. Even if the beginning and end meet the same subcalendar they occupy rounds 0 and 5 of six and use different phases modulo 2. Assign the remaining group-one tasks to vacant phases. The total capacity of these subcalendars is $2(g-r)\ge a$. In group-two subcalendars the dates among the final $v$ days lie in distinct subcalendars, at most $r\le b$ in number. Occupy their phases modulo 3 first, then fill the remaining phases, with total capacity $3r\ge b$. This secures the required initial and final days and preserves each task's period.

Take the earliest $c_0=\min(c,R)$ free slots $x_1<\cdots<x_{c_0}$ of the first period and assign them to the long tasks in increasing deadline order. If $f=0$, the final $w$ days are occupied, so these first visits are by $H-w$. If $f>0$ then $c_0=R$. For $0\le s<R$ the final $v$ occupied days give $x_{R-s}\le H-w+f-s$. For $s\ge f$ this is at most $H-w$. For $s<f$, sorting and the long-class density bound give $i/e_i\le R/H$, hence
$$
e_{R-s}\ge H-sH/R\ge H-sw/f\ge H-w+f-s.
$$
where the last step uses $s\le f\le w$. Thus all long tasks starting in the first period start on time. Schedule the first visits of the remaining $f$ tasks on days $H+1,\ldots,H+f$, released by group one. Since $e_{R+j}\ge H(R+j)/R\ge H+j$, these starts are timely as well.

Continue in cyclic order on available dates. In period two, positions $1,\ldots,u$ and all $x_j$ chosen in period one are available. For $j\le c_0$ there are at least $j+f$ available positions through $x_j-w$ inclusive. If $x_j-w<u$, this follows because the preceding cells are free and $x_j\ge u+j$. If $x_j-w\ge u$, all first $u$ cells are available, together with at least $\max(0,j-w)$ available cells from the original $x$ list. Thus after the $f$ late first visits, task $j$ returns in the next period by $x_j-w$, for a first gap of at most $H-w$. After day $H$ any window of length $H-w$ contains at most $b$ visits from group two, and
$$
 H-w-b-c\ge3a+b-w-f\ge0.
$$
Thus each such window can hold a full round of the long group, including tasks that started in period two. [Day-by-day construction and check](../../scripts/calendars/check_three_harmonic_tiers.py)
