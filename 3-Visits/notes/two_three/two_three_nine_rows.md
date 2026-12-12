# Two deadlines near a 2-to-3 ratio can absorb an arbitrary third deadline

There are $a$ tasks of deadline $d$, $b$ of deadline $f$, and a further $k$ with common deadline $e$. All parameters are positive integers. Set $M=\max(3d,2f)$ and $\Delta=|3d-2f|$.

**Theorem.** If $\min(a,b)\ge200(k+\Delta+6)$ and the density is at most 1, a 3-Visits schedule exists. In particular, if $d,f$ are a bounded number of days away from an exact 2-to-3 ratio, a third group of any deadline can be accommodated when its multiplicity is small enough relative to the first two. This holds for either parity of $d$ and every residue of $f$ modulo 3. [Day-by-day construction and verification](../../scripts/calendars/check_two_three_heterogeneous.py)

## Outer and inner tables and their date bounds

Take the [two five-column, six-row tables](two_three_frame.md). Keep their width at five and draw all listed days in **nine rows**, leaving unused final cells empty. Insert the ordinary calendar after columns $c=(3,3,2,2,1,1,0,0,0)$ in successive rows. Let $R(x)$ count the cuts preceding original day $x$, with $R(0)=0$. Checking every first and return visit $x\to y$ in both tables gives $R(y)-R(x)\le p$, with $p=2,3$ for short and long tasks respectively. In the equality case $y-x\le5p$. All long tasks in table one and all short tasks in table two also satisfy $y-x\le5p-1$ there. This includes visits in rows seven through nine. For $p=2,3$ and $1\le r\le 2p$ the cuts also satisfy $c_{r+p}\le c_r-1$.

Expand every outer cell to $L$ cells, replacing each task by $L$ tasks of its class in the same order. Give each exceptional task an inner table chosen from the [four small schedules](sparse_exact_two_three.md). An inner table of allocation $j\in\{0,1,2,3\}$ and width $h_j$ using $a_j,b_j$ ordinary tasks satisfies $3a_j+2b_j+j=6h_j$. Its exceptional task's three visit rows are
$$
(7,8,9),\quad(4,7,7),\quad(3,5,7),\quad(1,1,1).
$$
In the first three cases the exception starts in the table's first column. Place corresponding columns of copies of each allocation side by side, then place the groups in increasing allocation order. The inner tables have total width $H_0\le3k$. In every row they begin just after the outer cut.

Divide the other ordinary short tasks evenly into two fixed lists and the long tasks into three. To the right of the inner tables insert the short and then the long list due in the row. Short lists are visited only in the first six rows. For date bounds reserve matching empty positions in rows seven through nine. Also leave empty the original vacant positions of both classes and the tails of the tables. Delete all unused positions at the end. Let $u,v$ be the smaller short and long list sizes respectively, with remainders $\alpha\in\{0,1\},\beta\in\{0,1,2\}$. Write
$$
G=5L+H_0+u+v,\quad F=3\alpha+2\beta,\quad
V=3a+2b+\sum_i j_i=6G+F.
$$
The last equality uses $3a_0+2b_0=30$ in both outer tables. Row $r$ has length $G+\epsilon_r$, with one extra position for each class whose longer list is due. Any $p=2,3$ consecutive rows have length at most $\lceil pV/6\rceil$. Indeed, two consecutive rows have at most $\alpha+\lceil2\beta/3\rceil=\lceil F/3\rceil$ extra cells, and three have at most $\lceil3\alpha/2\rceil+\beta=\lceil F/2\rceil$.

These identities give three bounds used in both proofs below.

* An outer visit crossing exactly $p$ cuts has gap at most $\lceil pV/6\rceil$. Subtract $L$ for the class with strict slack. With fewer cuts the bound is $45L+(p-1)(G+2)$.
* An ordinary task in an inner table spanning $p$ rows does not move right in the original columns, and its cut moves left by at least $L$ cells. Thus the gap is at most $\lceil pV/6\rceil-L$. With fewer rows, or for a first visit, the bound is $(p-1)G+4+3L+3k$ because these tasks occupy the first $3L+3k$ cells of their row. For the remaining ordinary lists, over $p$ rows the within-list rank stays fixed, and the short list preceding a long list changes length by at most one. Thus the gap is at most $\lceil pV/6\rceil-L+1$. First visits finish at least $(5-c_p)L$ cells before the end of row $p$.
* For an exception of allocation $j<3$ every gap including the first is at most $V/(j+1)+3L+3k+6$. The row indices show that at most $6/(j+1)$ full rows precede its first visit, and successive row indices differ by at most this number. Six full rows have total length $V$. For two or three rows use the rounded bounds above. Allocation-3 tasks finish within the first $3L+3k$ days. If the leading group consists of $s$ tables of the same allocation $j<3$, then each of these $s$ tasks has gaps at most $V/(j+1)+3L+s+1$. They start in the first $s$ inner positions, returns across rows stay in the same column, and the only same-row return goes from column one to column two, a distance of $s$ for a given copy.

## Allocating exceptions with a common deadline by available capacity

Take $L=\Delta+6$ and choose outer table one if $3d=M$, otherwise table two. Thus the outer class requiring longer deadlines has deadline $pM/6$. Write $D=M-3a-2b$. If $D\ge3k$ give all exceptions allocation 3. Otherwise take $j=\lfloor D/k\rfloor$ and $s=(j+1)k-D$. Start with $s$ copies of allocation $j$ followed by $k-s$ copies of allocation $j+1$. The density condition gives $D>0$, so these allocations are valid and $V\le M$. The outer table uses at most $9L$ tasks per class and the inner tables at most $4k$ per class, within the available multiplicities.

For the ordinary class with the smaller scaled deadline, the actual deadline falls short of its corresponding bound $pM/6$ by at most $\Delta/2$ days. The strict slack $L$ covers the difference and rounding. The coarser bounds for fewer rows or cuts also meet the deadlines because $G\le M/6$ and $M\ge3a+2b\ge1000(k+L)$. This verifies all ordinary tasks.

For a very short $e\le\min(d,f)/3$, cycle the $k$ exceptional tasks three times first, then schedule the ordinary tasks with both deadlines tightened by $3k$. Density gives $k<e$, and the tightened density is at most $(1-k/e)d_0/(d_0-3k)\le1$, where $d_0=\min(d,f)$. [Two-deadline clocks](../fixed_count/upper_deadline.md). Henceforth $e>d_0/3\ge(M-\Delta)/9>3L+3k$, so allocation 3 is always feasible.

It remains to consider $D<3k$. Let $P=M/(j+1)$ and set
$$
\eta=M(a/d+b/f)-(3a+2b)\ge 2\Delta\min(a,b)/M .
$$
This lower bound follows by evaluating the other group separately for $M=3d$ and $M=2f$. Density gives $D-\eta\ge Mk/e>0$, whence
$$
e-P\ge \frac{P(s+\eta)}{D-\eta}
\ge \frac{M s}{9k}+\frac{2\Delta\min(a,b)}{9k}
\ge s+3L+1 .
$$
The last step uses $s\ge1$ and the assumed multiplicities. By the bound for the leading $s$ copies all lower-allocation tasks are timely. For higher allocation 1 or 2 the original baseline is at least $M/6$ below $P$, enough to pay $3L+3k+6$. Allocation 3 was already checked. This completes the proof.

For three deadlines, suppose two classes each contribute at least a fixed $\sigma>0$ and $|3d-2f|$ is bounded. For sufficiently large $d$ the third class $e^k$ can always be scheduled. If the multiplicity condition fails, $k$ is at least a fixed positive fraction of $d$. If $e\ge3(a+b)+k$, schedule the ordinary tasks first. Otherwise $k/e$ too has a fixed positive lower bound. Since $e\ge k$, the minimum deadline grows with $d$ and the [positive-density class theorem](../counterexamples/rare_deadline_class.md) applies. Thus the entire bounded neighborhood of the 2-to-3 ratio is excluded from the [remaining ratios for three deadlines](../binary_bands/two_populated_periods.md).
