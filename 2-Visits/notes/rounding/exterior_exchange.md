# With five deadlines, rounding one cycle can require changing two external edges

Suppose two perfect matchings differ on just one alternating cycle and their midpoint meets every quota. Relative to the common external pairs at the endpoints, how many external edges must a qualifying integral matching change? Arbitrary rematching is allowed within the cycle and all tasks may be reassigned deadlines. The minimum in the example below is exactly two. We first give an 81-task instance, then realize the same construction at density exactly 1.

## 1. A matching short of just one cumulative quota

The five deadlines are $(68,69,71,72,85)$, their multiplicities $(10,2,2,2,65)$, and their density $996095/999396$. The backward recurrence on sorted deadlines gives reserved days $A=[5,85]$ and slots $T=[1,4]\cup[86,162]$, with integer intervals throughout. Reserved day $p$ paired with slot $t$ can serve deadline $d$ exactly when $p\le d$ and $t-p\le d$. [Position Matching definition and Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

Take the eight reserved days in the table as $P$ and its eight slots as $Y$. Rotating the slot row of $M_+$ one position right gives $M_-$, so the matchings differ by exactly one 16-cycle.

| Reserved day $p$ | 34 | 35 | 38 | 41 | 44 | 43 | 40 | 37 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Slots in $M_+$ | 103 | 107 | 110 | 113 | 115 | 111 | 108 | 105 |
| Slots in $M_-$ | 105 | 103 | 107 | 110 | 113 | 115 | 111 | 108 |

Both endpoints use the following external pairs. In each table row match the two date sets in increasing order.

| External reserved days | Matched slots | Shortest eligible deadline |
|---|---|---:|
| $Y-85=\{18,20,22,23,25,26,28,30\}$ | $1,2,3,4,86,87,88,89$ | 68 |
| $78,\ldots,85$ | $P+85=\{119,120,122,123,125,126,128,129\}$ | 85 |
| Other 57 external reserved days $q$ | Their respective $q+85$ | 85 |

Counting edges by shortest eligible deadline gives $(8,0,0,0,65)$ outside the cycle, and $(3,1,1,3,0)$ and $(1,3,3,1,0)$ inside for $M_+$ and $M_-$ respectively. Their midpoint gives exactly two edges for each of the four short deadlines. For $M_+$ alone the first four cumulative counts on the whole graph are $(11,12,13,16)$ against required counts $(10,12,14,16)$, missing just one edge usable for deadline 71.

## 2. Why no single external edge suffices

Once some external pairs are fixed, subtract from the demand in each class the number of fixed edges counted by shortest eligible deadline. In this example all residual class demands are nonnegative. For each threshold the fixed edges can contribute at most the cumulative count just subtracted, so the remaining edges must meet the residual cumulative quotas. Conversely, assign the remaining edges to the remaining tasks in increasing order of required deadline. This also covers free reassignment of tasks to fixed pairs.

If all external edges are fixed, the eight internal edges must support two tasks of each of the four short deadlines. However they are rematched, the sum of their gaps is

$$
\sum_{t\in Y}t-\sum_{p\in P}p=560=2(68+69+71+72).
$$

Each gap is at most its assigned deadline, so equality of sums forces equality on every edge. Searching $Y$ in each row for $p+68,p+69,p+71,p+72$ gives precisely the two slots shown in the table. The equality edges form a 16-cycle with only two perfect matchings, $M_+$ and $M_-$. Each misses one cumulative quota.

Now release any one external edge. The nine remaining deadlines are the original eight plus that edge's shortest eligible deadline.

- For the first group, all nine deadlines are at most 72. Its external reserved day is at most 30 and reaches at most $30+72=102$, while the earliest internal slot is 103. It must take its own slot.
- For the second group, the external reserved day is at least 78 and must use the only 85. Its original slot is at least 119, while an internal reserved day with a short deadline reaches at most $44+72=116$. Thus only the external row can take its original slot.
- For the third group, the added gap and deadline both equal 85. Equality of sums still holds, so among the nine edges some gap must equal 85. The largest internal gap is only $115-34=81$. When the new row $q$ or the new column $q+85$ is used, equality is possible only by pairing that row with that column.

Each case forces the newly released edge back into its old pair, leaving the same infeasible eight-row, eight-column problem.

## 3. Changing two external edges suffices

Starting at $M_+$, one repair simply swaps the slots on the two external edges $(50,135),(78,119)$. The result is $(50,119),(78,135)$, changing the shortest eligible deadlines from $(85,85)$ to $(69,85)$. The first four cumulative counts on the whole graph reach $(11,13,14,17)$. This proves the upper bound of two using a single swap.

A repair is also possible along an alternating cycle passing through the internal rows. The table lists the slots paired with three reserved days.

| Reserved day | Initial $M_+$ | Swap slots of 36 and 79 | Then swap slots of 35 and 36 |
|---|---:|---:|---:|
| 35 (internal) | 107 | 107 | 120 |
| 36 (external) | 121 | 120 | 107 |
| 79 (external) | 120 | 121 | 121 |

The first step preserves all quota counts. The second gives slot 107 to reserved day 36, reducing its gap from 72 to 71. Reserved day 35 takes slot 120 with exactly $120-35=85$, whereas the old slot 121 would exceed the deadline by one day. Thus the shortest eligible deadlines on the three edges change from $(72,85,85)$ to $(85,71,85)$ and the cumulative counts on the whole graph become $(11,12,14,16)$.

## 4. The same construction at density exactly one

Take positive integers $g,D$ satisfying $85g\le D<87g$. Use deadlines $(68g,69g,71g,72g,D)$ and multiplicities $(10,2,2,2,D-20)$. There are $D-4$ tasks with reserved days $[5,D]$ and slots $[1,4]\cup[D+1,2D-8]$. Multiply all dates in both rows of the internal matching table by $g$. Use the following external pairs.

| Reserved days | Slots |
|---|---|
| $gY-D$, in increasing order | $1,2,3,4,D+1,D+2,D+3,D+4$ |
| $D-7,\ldots,D$ | $gP+D$, in increasing order |
| Other external reserved days $q$ | $q+D$ |

These pairs use every date once. Start from the translation $q\mapsto q+D$ ($5\le q\le D-8$). Removing the two sets of rows $gY-D$ and $gP$ frees precisely the internal columns $gY$ and the columns $gP+D$ for the second group. The first group's rows lie in $(16g,30g]$, disjoint from $gP$. Its last four rows are at least $110g-D$ and their gaps to their slots are at most $2D+4-110g\le68g$, so the whole first group can use the shortest deadline. All rows of the second group are greater than $72g$ and their gaps at most $44g+7\le D$. The remaining edges have gap exactly $D$.

The internal gap sum, sum of the four short deadlines with multiplicities, and equality edges in the table all scale by $g$. The first group cannot reach the earliest internal slot $103g$. The second group's slots are at least $119g$. For equality in the third group the required $D$ exceeds the largest internal gap $81g$. Thus all three forced-pair arguments of Section 2 apply. For the upper bound use the three-row exchange of Section 3, now on reserved days $35g,36g,D-6$ with initial slots $107g,36g+D,35g+D$ and final slots $35g+D,107g,36g+D$. Here $107g-36g=71g$ supplies the missing quota exactly.

Write $C=10/68+2/69+2/71+2/72=231851/999396$. The density equals $C/g+(D-20)/D$, giving 1 at $D=20g/C$. Since $20/C=19987920/231851$ lies between 85 and 87, taking $g=231851$ or any of its positive integer multiples yields an integer instance.

## 5. The choice of fractional starting point changes the problem

Let $R_j$ count edges eligible for the $j$-th shortest deadline, summing $x_e$ on these edges in a fractional matching $x$. If the common external part can be rematched without decreasing any $R_j$ and with at least one strict increase, applying this rematching to both cycle endpoints preserves all quotas of the original fractional solution. The external-only swap in Section 3 does exactly this and supplies the one edge missing from $M_+$.

Thus if we first maximize $\sum_{j<q}R_j$ among all qualifying fractional solutions ($q$ is the number of distinct deadlines), rematching only its edges with $x_e=1$ cannot make such an improvement, since that would increase the objective. How many integral pairs must rounding change from this starting point? The lower bound above concerns a given fractional segment. Whether the minimum number of changes can exceed two, or reach two at such an optimal starting point, requires separate arguments.
