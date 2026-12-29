# One short task must change columns

Fix an integer $g\ge1$. Take $12g-3$ short tasks of deadline $12g$, four long tasks of deadline $21g$, and one task $X$ of positive integer deadline $e$. The density is at most one exactly when $e\ge\lceil84g/5\rceil$.

**Theorem.** If every short task visits on days $c,c+12g,c+24g$ for its own column $1\le c\le12g$, a schedule exists exactly when $e\ge18g$. If one short task can choose its three days freely, there is a schedule for every $e\ge16g$. In particular, for $g=5h$ and $e=84h$ the density is exactly one and at least one short task must change columns. In the notation of the [balanced-calendar criterion](../binary_bands/balanced_short_obstruction.md), $r=3$, $C=6$ and $n=C-2=4$.

## Two schedules

The strings in the table give the occupants of the free columns in increasing order. Use one short label in each remaining column in all three rows. The tail consists of the six days immediately after day $36g$. The four long labels are $B,C,D,F$, and $A$ is the freely scheduled short label when needed.

| Deadline of $X$ | Free columns | First row | Second row | Third row | Tail |
| --- | --- | --- | --- | --- | --- |
| $18g$ | $6g,9g,12g$ | XBC | DFX | BCX | CDFBFD |
| $16g$ | $3g,6g,7g,9g$ | ABAC | XDAF | BCXC | FFDXDB |

In the first row of the table, $X$ visits on days $6g,24g,36g$. For the long tasks the largest first or return interval is $\max(21g,18g+2,15g+3)\le21g$. In the second schedule $A$ visits on $3g,7g,19g$ and $X$ on $15g,31g,36g+4$. The maximum interval for the long tasks is $\max(21g,18g+3,15g+1,9g+6)\le21g$. Increasing any deadline retains its schedule.

## Ruling out all fixed columns below $18g$

Suppose $e<18g$ and three arbitrary columns are free. There are nine slots in those columns before or on day $36g$. We may assume that the five non-short tasks collectively occupy all nine. Indeed, if an early slot is skipped, replace the latest non-short visit by that skipped slot and sort the three dates of its label. The new slot either precedes the original first visit, splits a valid interval, or shortens the last interval. It therefore preserves the deadline. As there are fifteen non-short visits, the replacement can be repeated until all nine early slots are occupied.

Divide dates by $g$ and write the three free columns as $0<u\le v\le w\le12$. The early slots are these coordinates and their translates by $12,24$. All five tasks have begun by time $21$. For each long label record its indices among the nine slots. Its first date and its gaps are at most $21$. If it uses fewer than three indices, its last early date $t$ satisfies $t+21>36$, since its next visit is after $36$. For $X$, the first date and gaps must be strictly below $18$, and an unfinished $X$ must have $t+18>36$.

These tests involve only comparisons of dates or date differences with integers. Keep the integer parts of $u,v,w$. Replace the distinct positive fractional parts in increasing order by $1/4,2/4,3/4$, using only as many as necessary. Exact integers keep fractional part zero. The integer parts and the relative order of the fractional parts determine every one of the strict and weak comparisons above, including those after translating a date by $12$ or $24$. Hence all comparisons are preserved. The search may even allow equal coordinates, treating coincident indices as separate slots.

After multiplying by four, enumerate the nondecreasing triples of integers from $1$ through $48$ whose positive residues modulo four form an initial segment of $1,2,3$. These are 7,928 triples. At each triple enumerate all subsets of one to three indices of the nine early slots. Keep those satisfying the long-label tests in one list and the $X$ tests in another. Starting with the empty set, take a disjoint union with a long-label subset four times in succession. No resulting subset has its complement in the $X$ list for any triple. This finite calculation rules out fixed columns for all $g$ simultaneously. The replay checks both constructions above for $1\le g\le100$. [Exhaustive check and schedule replay](../../scripts/calendars/check_fixed_residue_limits.py)

## The other critical multiplicity

For every $g\ge1$, take two short tasks of deadline $16g$, $18g-3$ long tasks of deadline $L=18g$, and one task $X$ of deadline $e$. At $e=24g$ the density is exactly one. Here $r=16g-2$ and $C=\lceil Lr/(16g)\rceil=18g-2$, so $n=C-1$.

**Theorem.** With both short tasks fixed to columns of period $16g$, the least possible integer deadline for $X$ is $24g+1$. With just one short task fixed, $e=24g$ is feasible.

For the latter construction, give each long task its own column modulo $18g$ except for the three columns $g,3g,5g$. Use the following triples in those columns:
$$
 A=(g,3g,19g),\qquad B=(5g,21g,37g),\qquad X=(23g,39g,41g).
$$
Here $B$ visits its fixed column modulo $16g$.

For the sharp fixed-column result, the whole calendar has length $3L$. The short tasks have all retired by day $48g<3L$. As in the earlier exchange, every unused date before $3L$ can be filled by moving a later non-short visit, with the fixed columns preserved. Let $S(j)$ count the nine special visits of the two short tasks and $X$ in $(j,j+L]$. The complementary long dates have window counts $L-S(j)$. By the [single-class window characterization](../few_classes/class_dates.md), these dates support all $L-3$ long labels exactly when
$$
 S(0)+2S(j)\le9,\qquad S(0)+S(j)+S(L+i)\le9
 \qquad(0\le i\le j\le L).
$$
For $e=24g+1$, use short columns $4g+1,6g+1$, and give $X$ dates $24g+1,42g+2,42g+3$. Relative to the start of each $L$-day row, the special columns are
$$
 (4g+1,6g+1),\quad (2g+1,4g+1,6g+1),\quad (1,2g+1,6g+2,6g+3).
$$
Thus $S(0)=2$ and $S(j)=2+\mathbf1_{j\ge2g+1}\le3$ for $0\le j\le L$. Moving a window from the second row to the third exchanges the three columns of the second list for the four of the last. At any cut the last list has at most one more column in its prefix than the second list. Hence $S(L+i)\le4$. Both displayed inequalities follow.

For the lower bound, normalize all dates by $g$ at $e=24g$. The special dates must be distinct and have the form
$$
 T=\{p,p+16,p+32,q,q+16,q+32,x,y,z\}
$$
with $0<p<q\le16$, $0<x<y<z\le54$ and $x,y-x,z-y\le24$. Now write $S(j)=|T\cap(j,j+18]|$. The window inequalities hold for all real $0\le i\le j\le18$ in every normalized integer schedule: replacing $gi,gj$ by their floors preserves the original window counts and their order.

There is a finite quantifier-free linear-real-arithmetic check for these five real coordinates. Form the set of candidate cuts
$$
 K=\{0,18\}\cup\{t,t-18,t-36:t\in T\}.
$$
Both $S(j)$ and $S(18+j)$ are constant between consecutive cuts and take their right-hand value at a cut. Rounding $i,j$ down to the nearest cuts in $[0,18]$ preserves their order and both window counts. For each candidate $j\in K$ in this range impose the first window inequality, and for every ordered pair of candidates impose the second. Expand each window count as a sum of nine indicators of linear inequalities. The resulting formula at $e/g=24$ is unsatisfiable over the reals. The same encoding at bound 25 is satisfiable. The checker generates both formulas for Z3 and verifies the two explicit repairs above. [Normalized window test and replay](../../scripts/calendars/check_fixed_residue_windows.py)
