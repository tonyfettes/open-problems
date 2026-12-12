# The density-one theorem for 2-Visits

**Theorem.** Given any $n$ positive integer deadlines $d_1,\ldots,d_n$, if
$$
\rho=\sum_{i=1}^n\frac1{d_i}\le1,
$$
then the $2n$ days $1,\ldots,2n$ can be allocated to the tasks so that each receives exactly two days $a_i<b_i$ satisfying $a_i\le d_i$ and $b_i-a_i\le d_i$. The proof below gives a polynomial-time construction. The constant 1 is optimal. For every $n\ge2$, if $n$ tasks all have deadline $n-1$, all their first visits must fit in the first $n-1$ days, and their density is $n/(n-1)\to1$.

Kanellopoulos et al. established a guarantee of $\sqrt2-1/2$ for any number of distinct deadlines and asked in their conclusion whether 1 is attainable. We use their canonical reserved days, reassign deadlines within each consecutive block, and then place all tasks on a single calendar. [ICALP 2026, Sections 2.2.1, 5.2, and 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

General schedulability and optimality of the threshold have both been proved in Agda. The formalization represents density by integer weights with a common denominator and follows the block construction below. Start with `density-one` for the proof or `Schedule` for the conditions on the dates. [Agda theorem](agda/TwoVisits.agda) · [Schedule definition](agda/TwoVisits/Model.agda) · [Type-checking command](README.md#reproduction)

## 1. Leaving enough room for the second date

Sort the deadlines in increasing order. If $d_n\ge2n-1$, place that task on $2n-1,2n$ and recurse on the remaining tasks, whose density is still at most 1. Repeat until there are no tasks left or the largest remaining deadline is at most $2n-2$. In what follows, $n$ denotes the remaining number of tasks.

Choose the reserved days from right to left by $p_{n+1}=2n+1$ and $p_i=\min(d_i,p_{i+1}-1)$. The first $i$ deadlines contribute density at least $i/d_i$, so $d_i\ge i$, and backward induction gives $p_i\ge i$. This yields $n$ strictly increasing reserved days. Call the remaining $n$ days slots. Each reserved day $p$ must receive a task whose deadline satisfies $d(p)\ge p$. Its other visit may use any slot $t$ no later than $p+d(p)$. This also works when $t<p$, since both dates are then no later than $d(p)$.

Let $A(u)$ count the reserved days no later than $u$, and let $L(u)$ count the tasks satisfying $p+d(p)\le u$. If, for every integer date $0\le u\le2n$,
$$
A(u)+L(u)\le u, \tag{1}
$$
then we can sort the tasks by increasing $p+d(p)$ and assign them the slots in increasing order. If the $j$-th due date is $u\le2n$, the number of slots available by then is $u-A(u)\ge L(u)\ge j$, so the $j$-th slot is on time. Tasks due after $2n$ may use the remaining slots.

## 2. Bounding each block's share

Partition the reserved days into maximal consecutive blocks. For a block ending on $D$ with length $m$, set $H=D-m$. Its reserved days are $H+1,\ldots,D$. Renumber the tasks originally associated with this block as $1,\ldots,m$. Their deadlines satisfy
$$
H+i\le d_i\le D,\qquad d_m=D .
$$
Indeed, if a slot follows the block, its last reserved day must be determined by the corresponding task's own deadline. The last block also satisfies $p_n=d_n$. Hence the block density $\alpha=\sum_{i=1}^m1/d_i$ satisfies $m/D\le\alpha\le1$.

Write $A_B,L_B$ for this block's contribution to $A,L$. We shall show that for every integer $u\ge0$,
$$
A_B(u)+L_B(u)\le
\begin{cases}
\lfloor\alpha u\rfloor,&2m\le D,\\
\lceil\alpha u\rceil,&2m>D.
\end{cases} \tag{2}
$$
This lets us allocate calendar capacity in proportion to density. Every block with $2m>D$ consumes more than $1/2$ of the density, so there is at most one such block. We may round the bounds for all other blocks down. Adding an integer to a ceiling and using monotonicity gives
$$
\sum_B(A_B(u)+L_B(u))\le\left\lceil u\sum_B\alpha_B\right\rceil
=\lceil \rho u\rceil\le u .
$$
The last step uses the integrality of $u$. If trailing tasks were removed earlier, $\rho$ here denotes the remaining density. It remains to prove (2).

## 3. Blocks of length at most half their final day

Assign the tasks to the reserved days in order. The reserved days occupy the last $m$ of the first $D$ days, so for $0\le u\le D$,
$$
A_B(u)=\max(0,u-H)\le(m/D)u. \tag{3}
$$
Each due date is at least twice its reserved day, and the first reserved day satisfies $H+1>D/2$. Thus no task is due on or before day $D$. Let the $i$-th smallest due date be $c_i$. Sorting the componentwise lower bounds $p+d(p)\ge2p$ preserves $c_i\ge2(H+i)$. Hence
$$
\frac mD c_i-(m+i)\ \ge\ \frac{(m-i)(D-2m)}D\ \ge\ 0 .
$$
After day $D$, whenever $i$ tasks are already due, the current date is at least $c_i$. The total $m+i$ is therefore at most the current date times $m/D$. From $\alpha\ge m/D$ and integrality of the counts we obtain the first line of (2).

## 4. Blocks of length greater than half their final day

Write the deadlines in the block as $d_i=D-g_i$, with deficits $g_1\ge\cdots\ge g_m=0$. We have
$$
\beta=\alpha D-m=\sum_{j=1}^m\frac{g_j}{d_j}\ge0 .
$$
First imagine that all tasks have deadline $D$. Assigning deficit $g$ to row $p$ makes one additional task due by day $u=D+v$ exactly when the integer $v$ belongs to $[p-g,p)$. Originally $A_B(v)$ tasks were due, using the convention $A_B(v)=0$ for every $v<0$. We need to bound the number of these intervals covering the same day.

If $\beta=0$, all deadlines equal $D$ and $\alpha=m/D$. Use (3) for $u\le D$, $m+A_B(u-D)\le(m/D)u$ for $D\le u\le2D$, and $2m\le(m/D)u$ for $u\ge2D$. Henceforth assume $\beta>0$.

**Assign the large deficits first.** Assign the tasks with $g_i>\beta/\alpha$ in order. They form a prefix of the sorted list. Set
$$
S_i=\sum_{j=1}^i g_j,\qquad e_i=\left\lceil S_i/\beta\right\rceil,\qquad
p'_i=\max(H+i,e_i).
$$
A legal reserved day always exists. Since $d_j\le d_i$ holds for $j\le i$, we have $S_i/d_i\le\sum_{j\le i}g_j/d_j\le\beta$, which implies $e_i\le d_i$. Also, $g_i/\beta>1/\alpha\ge1$ for each large deficit, so the integers $e_i$ are strictly increasing and $e_i\ge i/\alpha$. Hence $p'_i$ are strictly increasing and lie in $[H+1,d_i]$. Assign the remaining reserved days to the remaining tasks in increasing order of deadline. If $h$ large deficits have already been assigned, then for every remaining $d_i$, at least $i$ rows were originally no later than its deadline. At least $i-h$ remain after removing the assigned rows, so the ordered assignment is legal.

**Count the overlaps.** Set $k=\lceil\beta\rceil$. First consider the intervals $[e_i-g_i,e_i)$ for the large deficits. Whenever the $i+k$-th large deficit exists, we have
$$
S_{i+k}-S_i\ge k g_{i+k}\ge\beta g_{i+k},
\qquad e_{i+k}-e_i\ge g_{i+k}.
$$
The last implication uses the integrality of $g_{i+k}$. Intervals with indices congruent modulo $k$ are disjoint, so these intervals cover any day at most $k$ times.

After a large deficit moves from $e_i$ to its actual row $p'_i$, its actual interval is contained in
$$
[e_i-g_i,e_i)\ \cup\ [e_i,p'_i).
$$
When the second interval is nonempty, $p'_i=H+i$. If it covers $v$, then its row index $r=i$ satisfies $r\le\alpha v$ and the date of the row satisfies $H+r>v$.

Now consider a small deficit $g\le\beta/\alpha$. Whatever its assigned row $p=H+r$, since $r\le m$ and $\alpha\le1$,
$$
p-r/\alpha \ \ge\ H+m-m/\alpha
=D-m/\alpha=\beta/\alpha\ \ge\ g .
$$
If its interval $[p-g,p)$ covers $v$, we again have $r\le\alpha v$ and $H+r>v$. The additional intervals from shifting the large deficits and the intervals for the small deficits all come from distinct rows.

For $0\le v\le D$, at most $\lfloor\alpha v\rfloor-A_B(v)$ rows satisfy these two restrictions. Indeed, rows with dates no later than $v$ occupy the first $A_B(v)$ row indices, and (3) guarantees $A_B(v)\le\lfloor\alpha v\rfloor$. Thus for $u=D+v$,
$$
\begin{aligned}
A_B(u)+L_B(u)
&\le m+A_B(v)+k+\lfloor\alpha v\rfloor-A_B(v)\\
&=m+\lceil\beta\rceil+\lfloor\alpha v\rfloor\\
&\le m+\lceil\beta+\alpha v\rceil
=\lceil\alpha u\rceil .
\end{aligned}
$$

We must also check $u<D$, where $v<0$. The row indices satisfy $r\ge1$, so neither kind of interval requiring $r\le\alpha v$ can cover $v$. Hence $L_B(u)\le k$. If $u\le H$, all rows and task due dates are after $u$. If $H<u<D$, then
$$
\alpha u-A_B(u)=H-(1-\alpha)u\ge H-(1-\alpha)D=\beta .
$$
Taking ceilings gives $A_B(u)+k\le\lceil\alpha u\rceil$. Finally, for $u\ge2D$ the total count is at most $2m\le\alpha u$. This proves (2), and combining it with (1) proves the theorem.

## 5. An example that requires moving a short deadline

Suppose $A,B$ have deadline 6 and $C,\ldots,H$ have deadline 9. The density is exactly $2/6+6/9=1$, and the reserved days are $2,\ldots,9$. Assigning the two deadline-6 tasks in order to days 2 and 3 gives due dates 8 and 9. By day 9 only one slot is available for the two tasks.

Here $D=9$, $m=8$, $\alpha=1$, and $\beta=1$. Both large deficits equal 3, with prefix sums 3 and 6. The construction assigns them to days 3 and 6, giving due dates 9 and 12. The slots can now be assigned in order as follows.

| Slot date | 1 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Task | A | C | B | D | E | F | G | H |
| Reserved day for this task | 3 | 2 | 6 | 4 | 5 | 7 | 8 | 9 |
| Due date for this task | 9 | 11 | 12 | 13 | 14 | 16 | 17 | 18 |

The resulting schedule is $A,C,A,D,E,B,F,G,H,C,B,D,E,F,G,H$.

The implementation uses integers and exact rationals. Sorting, partitioning into blocks, computing deficit prefix sums, and assigning slots in due-date order together take $O(n\log n)$ rational arithmetic operations and comparisons. The density denominator is at most the product of the input deadlines, so its bit length is at most the sum of their bit lengths. The construction uses only a fixed number of multiplications, divisions, and rounding operations on these densities, integer prefix sums, and dates per calculation. Its bit complexity is therefore polynomial as well. [Scheduler implementation](scripts/density_schedule.py) · [Independent construction and day-by-day verification](scripts/check_proportional_blocks.py)

## 6. An integral solution with the original reserved days fixed

Once the theorem has produced a schedule, we can turn it into a three-index integral solution for the original instance, even if the first step removed tasks with very long deadlines. The following normalization gives the connection to $x_{ptj}$. [Integer programming formulation](notes/constructions/proofs.md#8-the-three-index-model-and-fractional-feasibility-for-arbitrary-deadlines)

Initially mark the earlier visit to each task as its reserved day. Process the tasks from latest to earliest marked date. For the current task, move its reserved day $p$ to the latest unfixed date $q$ no later than its deadline $d$, then fix $q$. The old position $p$ is still available, so $q\ge p$. All reserved days still awaiting processing are earlier than $p$. Thus if $q>p$, the visit occupying $q$ is some task's other visit. Move that visit to $p$ to complete the exchange. The postponed reserved day still satisfies $q\le d$ and postpones the due date allowed for the other visit. Moving the exchanged visit earlier also respects its due date. If both visits belong to the same task, simply swap their labels.

The set of fixed dates is independent of processing order. Consider any two deadlines $a\le b$ processed consecutively. If the latest date available to $b$ is later than $a$, the two tasks take distinct latest available dates. Otherwise they have identical sets of available dates and together take the two latest. Swapping the processing order therefore preserves the set taken. Processing deadlines from largest to smallest gives precisely the backward recurrence in Section 1, where $n$ now denotes the original number of tasks.

Each task now has exactly one date $p$ among the canonical reserved days and its other date $t$ in their complement. For each such pair and its deadline class $j$, set $x_{ptj}=1$ and set all other entries to zero. This meets every row, column, and class quota simultaneously.
