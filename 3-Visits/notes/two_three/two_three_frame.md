# Two deadline bands varying simultaneously near $2g,3g$

**Theorem.** Assume $w\ge1$ and $g\ge2000(w+1)^2$. Set $L=5(w+1)$. There are $a\ge50L$ tasks of type $A$ with deadlines in $[2g-w,2g+w]$, and $b\ge10L$ tasks of type $B$ with deadlines in $[3g-w,3g+w]$. Density $\rho\le1$ suffices for a three-visit schedule. Individual multiplicities are arbitrary. The count $a$ can be odd, and $b$ need not be divisible by 3. If both group counts are proportional to $g$, this covers every $w=o(\sqrt g)$ and sufficiently small constant multiples of the square-root width. [Construction and day-by-day verification](../../scripts/calendars/check_two_three_frame.py)

## Two five-column schedules

The table gives two small schedules. Draw the first 30 days in six rows of five cells, with later days following row six. Each schedule has six insertion points for ordinary tasks. Cut the six rows after cells $3,3,2,2,1,1$, respectively. Let $c_r$ be the column of the cut in row $r$.

| Schedule | Three visits to each $A$ task | Three visits to each $B$ task |
|---|---|---|
| $A$ needs longer deadlines | $(10,20,30),(9,19,29),(5,15,22),(1,2,3),(6,16,23),(7,17,26)$ | $(4,18,31),(14,28,32),(13,27,33),(8,21,34),(11,24,35),(12,25,36)$ |
| $B$ needs longer deadlines | $(1,2,3),(7,16,22),(8,17,23),(9,18,27)$ | $(6,21,31),(5,20,32),(4,19,33),(15,30,34),(14,29,35),(13,28,36),(10,24,37),(11,25,38),(12,26,39)$ |

For an original day $x$ let $R(x)$ count the preceding cuts. In row $r$ its value on the first $c_r$ days is $r-1$, and on later days it is $r$. After row six it is 6. Set $R(0)=0$. Use $p=2$ for $A$ and $p=3$ for $B$. Direct inspection gives three properties for each first or return visit $x\to y$, counting from day zero.

1. $R(y)-R(x)\le p$.
2. If exactly $p$ cuts are crossed, then $y-x\le5p$. In the first schedule every $B$, and in the second every $A$, also satisfies $y-x\le5p-1$ in this case.
3. Each schedule fills every day from the first to the last. They use $(6,6)$ and $(4,9)$ tasks of types $A,B$, respectively. Thus each has 30 visits in its first six rows, followed only by third visits of $B$.

These checks involve only the integers in the table. For example, for the $A$ task $(9,18,27)$ in the second schedule both returns cross two cuts and take only nine days each. The script's `audit_seed` checks the slot capacities and counts needed for the three properties entry by entry.

## Density guarantees a choice of schedule

Write $T=3a+2b$. If $T\le6(g-w)-7$ then $\lceil a/2\rceil+\lceil b/3\rceil\le g-w$. Split the days into subcalendars modulo $g-w$. Put two $A$ tasks or three $B$ tasks in each and leave unused positions vacant. Their periods are $2(g-w),3(g-w)$. Retain each task's first three visits and compact. Assume $T>6(g-w)-7$ from now on.

Let each $A$ contribute three copies of $3d_i$ and each $B$ two copies of $2d_i$. The resulting list has length $T$ and reciprocal sum $\rho$. Its maximum $M$ satisfies $T\le M\le6g+3w$. Call a task eligible if $3d_i\ge T$ for type $A$ or $2d_i\ge T$ for type $B$. Let $E$ be their count. Only list entries $D$ satisfying $D\ge T$ contribute positively to the following expression, so
$$
1\le T-(T-1)\rho=\sum_D\left(1-\frac{T-1}{D}\right)
\le3E\frac{M-T+1}{M}.
$$
Since $M\ge T>6g-6w-7\ge5g$ and $M-T+1\le9(w+1)$ we have $E\ge5g/[27(w+1)]\ge15L$. If there are $6L$ eligible $A$ tasks use the first schedule. Otherwise there are at least $9L$ eligible $B$ tasks, so use the second. Replace each task of the chosen schedule with $L$ distinct tasks. Choose the entire class needing eligibility from eligible tasks. Choose the other class arbitrarily. The assumed counts suffice.

## Inserting tasks at the cuts

Suppose the chosen small schedule uses $a_0,b_0$ tasks of types $A,B$, with counts $(6,6)$ or $(4,9)$. Call the $L(a_0+b_0)$ replacements special tasks. Replace each original day $x$ by $L$ consecutive days $(x-1)L+1,\ldots,xL$. Keep the $L$ copies of each original task in the same order on every visit.

Divide the remaining ordinary tasks into two $A$ groups and three $B$ groups, each in fixed order. Sizes within a class differ by at most one. They are $u$ or $u+1$ and $v$ or $v+1$, respectively. Write the remainders as $\alpha=a\bmod2$ and $\beta=b\bmod3$. Set
$$
H=u+v,\qquad G=5L+H,\qquad f=3\alpha+2\beta .
$$
Both tables satisfy $3a_0+2b_0=30$ with $a_0$ even and $b_0$ divisible by 3. Thus $T=6G+f$, $0\le f\le7$, and in particular $G\le g+w/2$.

At the cut in row $r=1,\ldots,6$ insert ordinary $A$ group $r-1\bmod 2$, then ordinary $B$ group $r-1\bmod3$, numbering groups from zero. The six segments have lengths $H+\epsilon_r$. The sum of the extra lengths in any two consecutive segments is at most
$$
\alpha+\lceil2\beta/3\rceil=\lceil f/3\rceil\le3,
$$
because the two $A$ groups each occur once and $\beta$ of the three $B$ groups have one extra member. In any three consecutive segments the total extra length is at most
$$
\beta+\lceil3\alpha/2\rceil=\lceil f/2\rceil\le4.
$$
The latter bound follows by the same argument with the classes exchanged. The six extra lengths total $f$. Keep all special $B$ third visits after row six of the original table, then append the three ordinary $B$ groups once in their original order. Each task now has exactly three visits.

## Deadlines of special tasks

Suppose $x\to y$ crosses exactly $p$ cuts. Before inserting ordinary tasks the expanded gap is at most $L(y-x)$, also for a first visit. For $A$ two inserted segments add at most $2H+\lceil f/3\rceil$, so the gap is at most
$$
10L+2H+\lceil f/3\rceil=\lceil T/3\rceil .
$$
For $B$ the analogous gap bound is $15L+3H+\lceil f/2\rceil=\lceil T/2\rceil$. Each selected task in the class requiring eligibility has a deadline at least as large as its corresponding bound. In the other class the table saved at least one original day, hence now saves at least $L$ days. Since $T\le6g+3w$ and $L=5(w+1)$, subtracting $L$ from either bound gives at most the minimum actual deadline of its class.

If fewer than $p$ cuts are crossed, the actual gap is at most $39L+(p-1)(H+2)$. Since $H\le G\le g+w/2$, $p\le3$ and $g\ge50L+10$, this is also at most $pg-w$. Applying the estimate from day zero includes first visits.

## Deadlines of ordinary tasks

Write $E_j=\sum_{r\le j}\epsilon_r$ and $E_0=0$. Before ordinary segment $r$, exactly $(r-1)G+c_r L+E_{r-1}$ real days have elapsed. Its last day is $rG+(c_r-5)L+E_r$. Segment two ends by $2G-2L+3\le2g-w$ and segment three by $3G-3L+4\le3g-w$. Thus both classes start in time.

Two ordinary $A$ visits span two rows at the same within-group rank, giving a gap at most $2G-L+3\le2g-w$. Over two rows the cut column drops by at least one. The first two ordinary $B$ visits span three rows and the cut column again drops by at least one. The preceding ordinary $A$ group changes size by at most one, so the gap is at most $3G-L+4+1\le3g-w$.

Finally consider item $t$ of ordinary $B$ group $j$, with $j=0,1,2$ and $t$ starting at 1. Its second visit is no earlier than $(3+j)G+u+t$. Exactly $T+b_0L$ days precede the appended ordinary $B$ visits, including all special $B$ third visits. Thus its third visit is by $T+b_0L+j(v+1)+t$. The gap is at most
$$
3G+f+b_0L-u+j(v+1-G)\le3G+7+9L-u\le3g-w .
$$
The last step uses $u=\lfloor(a-a_0L)/2\rfloor\ge22L$. This verifies every deadline.

The verifier checked both tables for all six combinations of $(a\bmod2,b\bmod3)$, as well as an example with four actual deadlines and density exactly one. Both finite tables and the subsequent scaling construction are explicit.
