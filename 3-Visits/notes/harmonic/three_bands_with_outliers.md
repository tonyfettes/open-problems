# Three deadline bands with arbitrary outliers

Let each task require three visits. Its first visit and its two return gaps must meet its positive integer deadline. Suppose the tasks have total density at most one. There are $a,b,c$ ordinary tasks in the respective bands $2g\pm w$, $3g\pm w$, $6g\pm w$, and $q$ additional tasks with deadlines $e_i$. Here $g\ge1$ and $w\ge0$ are integers. The middle band may be empty.

**Theorem.** Put $u=w+q+1$. A schedule exists if
$$
g\ge2000u,\qquad a,c\ge2000u,\qquad e_i\ge100u\quad(1\le i\le q).
$$
The outliers may repeat deadlines or lie on either side of any band. In particular, for a sequence with $g\to\infty$ and $w+q=o(g)$, the theorem applies eventually if both outer counts are at least a fixed positive fraction of $g$ and all deadlines are at least a fixed positive fraction of $g$.

The construction extends the [three-band schedule](fully_perturbed_tiers.md). The extra step chooses how many visits each outlier needs by a common day $T$. An outlier whose last planned visit may use day $T$ can help reserve the last few days before the long tasks' first-visit deadlines.

## Choosing the horizon

Write $H=6g$ and $T_0=3a+2b+c$. Make a list containing $j$ copies of $jd$ for each ordinary task of deadline $d$, using $j=3,2,1$ for the three bands in order. It has $T_0$ entries, each at most $H+3w$, and its reciprocal sum is the ordinary tasks' density. Thus $T_0\le H+3w$.

If $T_0\le H-20u$, give the outliers three consecutive visits each in the first $3q$ days. Tighten each ordinary deadline by $3q$. Its scaled list entry is then at least $H-3w-9q>0$, so the tightened ordinary density is at most $T_0/(H-3w-9q)\le1$. Apply the three-band theorem with width $W=\max(1,w+3q)$. Its hypotheses $g>W$ and $a,c\ge200W$ follow from $W\le3u$. Appending its schedule delays the first ordinary visits by $3q$ days and respects the original deadlines.

Assume henceforth $T_0>H-20u$. Start at $T_0$ and iterate the integer map
$$
F(t)=T_0+\sum_{i=1}^q\min\left(3,\left\lfloor\frac{t+300u}{e_i}\right\rfloor\right).
$$
The iterates are nondecreasing and bounded by $T_0+3q$, so reach a fixed point $T$. Let $p_i$ be the summand at $T$. In particular,
$$
H-20u<T\le H+3w+3q.
$$
For each outlier with $p_i>0$ and $p_ie_i\ge T$, place it in group $A,B,C$ according as $p_i=3,2,1$. These groups already contain the ordinary shortest, middle and longest bands, respectively. Call the remaining outliers $X$ and put $P=\sum_{i\in X}p_i$. Counts below refer to the enlarged groups, so
$$
T=3|A|+2|B|+|C|+P.
$$
Every group task has $jd\ge T-6u$ for its group index $j=3,2,1$. This follows from $jd\ge H-3w$ for an original task and $jd\ge T$ for a newly added task.

## Reserving late visits to make room for first visits

Order the group $C$ deadlines as $f_1\le\cdots\le f_m$ with $m=|C|$. Set
$$
K=\max\bigl(0,\max_{1\le h\le m}(T-m+h-f_h)\bigr).
$$
This measures how many non-$C$ visits may need to move past a $C$ deadline. Each original $C$ deadline is at least $H-w$ and every newly added one is at least $T$. Consequently $0\le K\le4w+3q\le4u$.

Call an $A$ or $B$ task eligible if $jd\ge T$. We claim that there are at least $K$ eligible tasks. For $K>0$, choose an index $h$ attaining it and put $t=m-h$ and $\delta=T-f_h=K+t\le4u$. Form the list of all group entries as before, adding $p_i$ copies of $p_ie_i$ for $i\in X$. A task with $p_i=0$ contributes no entries. The list has length $T$ and reciprocal sum $r\le1$. Its maximum $M$ satisfies $T\le M\le T+300u$. Indeed, original entries are at most $H+3w<T+23u$, and every positive outlier entry satisfies $p_i e_i\le T+300u$ by definition.

Let $S$ count eligible tasks. Among the terms in $T-(T-1)r=\sum_D(1-(T-1)/D)$, at most $3S+t$ can be positive. All $X$ entries are integers below $T$. The first $h$ entries of group $C$ are at most $T-\delta$ and contribute at most $-(\delta-1)/(T-1)$ each. Therefore
$$
1\le(3S+t)\frac{M-T+1}{M}-h\frac{\delta-1}{T-1},
\qquad
3S+t\ge\frac{M+h(\delta-1)}{M-T+1}.
$$
Here $h\ge c-4u\ge1996u$ and $M-T+1\le301u$. If $\delta\ge2$, the right side is at least $6(\delta-1)\ge3\delta\ge3K+t$. If $\delta=1$, then $K=1,t=0$, and the same inequality gives $S>0$.

Assign $K$ distinct eligible tasks to $s=T-K+1,\ldots,T$. For a selected $A$ task let $D=\lceil T/3\rceil$ and give it days $s-2D,s-D,s$. For a selected $B$ task let $D=\lceil T/2\rceil$ and give it days $s-D,s,s+D$. The initial delays and return gaps are at most $D$, which eligibility permits. The five possible offsets of the length-$K$ interval are $-2\lceil T/3\rceil,-\lceil T/2\rceil,-\lceil T/3\rceil,0,\lceil T/2\rceil$. Consecutive offsets differ by at least $T/6-1>K$. The earliest date is at least $T/3-K-1>0$, since $T>6g-20u$.

## Giving each remaining outlier its three dates

Put $L=30u$. For $i\in X$ and $1\le j\le p_i$, choose an unoccupied day in
$$
[j(e_i-2L),\ j(e_i-2L)+L-1].
$$
These windows start on positive days, occur in order for a given task, and finish no later than $p_i e_i<T$. Indeed $e_i\ge100u>3L$. Their length $L$ exceeds the total number $3K+3q\le15u$ of selected group and outlier visits. The initial delay and both possible gaps between consecutive windows are at most $e_i$.

Assign the remaining $3-p_i$ visits of each such task consecutively, using distinct days in $[T+1,T+3q]$. The selected group tasks' earliest reservation after $T$ is at least $T-K+1+\lceil T/2\rceil>T+3q$. For $p_i<3$, the definition of $p_i$ gives $(p_i+1)e_i>T+300u$. If $p_i=0$ even the last tail day is before the deadline. If $1\le p_i<3$, the gap from the last window to a tail day is at most
$$
T+3q-p_i(e_i-2L)<e_i,
$$
since $3q+2p_iL<300u$. This proves all constraints on $X$.

## Filling the remaining dates

Remove these reserved dates, including the three dates of each selected $A$ or $B$ task, to obtain a virtual calendar. Write $a',b'$ for the remaining $A,B$ counts. The number of virtual dates up to and including real day $T$ is
$$
N=3a'+2b'+m.
$$
Indeed $P$ of the $X$ visits, three visits of each selected $A$, and two visits of each selected $B$ occur by $T$. Put
$$
G=\lfloor(T-120u)/6\rfloor,\qquad H_0=6G,\qquad \Delta=N-H_0.
$$
At most $15u$ real days in total have been removed, so $105u\le\Delta\le120u+5$. In particular
$$
\lceil a'/2\rceil\ge\Delta,\qquad
6\lceil a'/2\rceil+6\lceil b'/3\rceil
\le 3a'+2b'+7=H_0+\Delta-m+7\le H_0 .
$$
Here $a'\ge a-K\ge1996u$ and $m\ge c\ge2000u$.

Use $\lceil a'/2\rceil$ residue classes modulo $G$ for group $A$. Two tasks in one class alternate, each with virtual period $2G$. Use another $\lceil b'/3\rceil$ classes for group $B$, cycling three tasks with period $3G$. Fill a partly occupied class with empty positions and retain only three visits per task. Give the first $\Delta$ residues to $A$, each starting with a task on its first day. Every ordinary first delay or gap in group $A$ is at most $2G+15u$ real days and in group $B$ at most $3G+15u$. These are within the deadlines, since $6G\le T-120u$ and $jd\ge T-6u$ for the appropriate $j$. The first ordinary $B$ visit is after virtual day $\Delta$, so every third $B$ visit occurs after virtual day $6G+\Delta=N$, hence after real day $T$.

Use the unoccupied virtual dates for group $C$, cycling in order $f_1,\ldots,f_m$ and keeping three visits per task. By real day $T$ there are at most $T-m$ non-$C$ visits. If $f_h<T$, at least $\min(K,T-f_h)$ of the $T-m$ possible non-$C$ visits are reserved at dates after $f_h$. Thus the number of positions available for $C$ up through $f_h$ is at least
$$
f_h-(T-m)+\min(K,T-f_h)\ \ge\ h.
$$
The inequality follows from $K\ge T-m+h-f_h$ when $K\le T-f_h$, and from $m\ge h$ otherwise. This proves every first-visit bound.

Every $H_0$ consecutive virtual days have at least $H_0-3a'-2b'$ positions outside the extended periodic schedules of the ordinary $A,B$ tasks. Consider the $H_0$ days following a $C$ visit on day $x$. We have $x>\Delta$, since the first $\Delta$ positions are used by $A$. For each $s=1,\ldots,\Delta$ the interval $(x,x+H_0]$ includes a date congruent to $s$ modulo $H_0$ that is strictly later than $H_0$. The task starting on $s$ has already used its three visits at $s,s+2G,s+4G\le H_0$ and has vacated that date. The $\Delta$ extra positions bring the total available for $C$ to at least
$$
H_0-3a'-2b'+\Delta=m .
$$
Thus every $C$ task still awaiting a visit returns within $H_0$ virtual days. Its real gap is at most $H_0+15u\le T-105u\le f_1$. This completes the construction.

## Consequence for concentrated counterexamples

Fix $B\ge1$ and consider hypothetical counterexamples of density at most one with minimum deadline $d_*=\min_i d_i\to\infty$ and maximum deadline at most $Bd_*$. This includes the span restriction on a [counterexample with the fewest tasks](../counterexamples/minimal_counterexample.md). Put
$$
v=\sqrt{\frac{1+\log d_*}{d_*}}.
$$
The [logarithmic concentration theorem](../large_minimum/logarithmic_concentration.md) gives a scale $L_0$ and a template $S=\{1,2\}$ or $S=\{1,3/2,3\}$. The density-weighted sum of the log distances to the nearest center $L_0s$, truncated at one, is $O(v^2)$. For $v<1$, tasks at log distance greater than $v$ therefore have total density $O(v)$. Since every deadline is at most $Bd_*$, there are at most $O_B(d_*v)$ such tasks. The full density tends to one, so at least one task lies within log distance $v$ of a center. Its deadline gives
$$
\frac{d_*}{3e^v}\le L_0\le Bd_*e^v .
$$

In the three-center case choose $g$ to be the nearest integer to $L_0/2$ and $w=\lceil 3L_0(e^v-1)+3\rceil$. A task within log distance $v$ of $L_0s$ differs from that center by at most $L_0s(e^v-1)$ days. Rounding the centers to $2g,3g,6g$ adds at most three days, so the task lies in one of the three ordinary bands. Taking the tasks outside these bands as outliers gives
$$
q,w=O_B(d_*v),\qquad
u=w+q+1=O_B\!\left(\sqrt{d_*(1+\log d_*)}\right).
$$
Here $g$ is of order $d_*$ with constants depending only on $B$. At sufficiently large scales $g\ge2000u$, and even the shortest outlier has deadline at least $100u$. A counterexample must therefore have $\min(a,c)<2000u$. In particular one of the two outer bands has density $O_B(v)$, since each task contributes at most $1/d_*$.

Removing the outliers and the less populated outer band discards at most $O_B(\sqrt{d_*\log d_*})$ tasks, of total density $O_B(\sqrt{\log d_*/d_*})$. The remaining tasks occupy at most two adjacent bands of width $O_B(\sqrt{d_*\log d_*})$. Their centers have ratio $2:3$ or $3:6=1:2$. For the two-center template the same bounds on outlier count, density and width follow directly by retaining tasks within log distance $v$ of either center, whose ratio is already $1:2$. A single populated band is also possible. These cases, allowing a vanishing fraction of tasks with other deadlines, remain open in general.
