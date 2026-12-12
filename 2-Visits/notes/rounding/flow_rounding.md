# Assigning reserved days by maximum flow and matching slots with Hall cuts

There are $n$ tasks with $q$ deadlines $d_1<\cdots<d_q$, with $m_j$ tasks in class $j$. Let $A$ denote the canonical reserved days and $T$ the other $n$ slots. Assigning $p\in A$ to deadline $d_j$ requires $p\le d_j$. It can then use any $t\in T$ satisfying $t\le p+d_j$. A simple reserved-day → deadline-class → slot network loses $p$ when flows merge at a deadline node. For example, consider two tasks of deadline 4 with reserved days 2 and 4 and slots 7 and 8. Both slots are reachable from reserved day 4, while reserved day 2 cannot reach even 7. A shared deadline node of capacity 2 would incorrectly admit a full flow. [Definition of Position Matching](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## 1. When is the calendar one slot short?

Let $y_{pj}$ be the fractional amount of reserved day $p$ assigned to class $j$, with row sums 1, class sums $m_j$, and $y_{pj}=0$ when $p>d_j$. Define

$$
 X_j(u)=\sum_{p\le u}y_{pj},\qquad C(s)=|\{t\in T:t\le s\}|.
$$

The mass of tasks requiring a slot by day $s$ is $L(s)=\sum_j X_j(s-d_j)$. Thus $y$ admits a fractional slot matching exactly when $L(s)\le C(s)$ for all $s$. The slots available to each unit of $(p,j)$ mass form a prefix, so assigning slots by increasing latest eligible date $p+d_j$ proves sufficiency. The same holds for integral assignments. Only $s=t-1$ ($t\in T$) need checking, since between slots $C$ is constant and $L$ is nondecreasing. At density at most 1 the known fractional matching gives such an assignment $y$. The linear constraints above can also be solved for it directly. [Fractional feasibility](../special_cases/cycle_rounding.md#5-return-to-2-visits) · [Prefix Hall condition](../special_cases/matching.md#3-eliminating-all-pairing-variables-with-halls-condition)

## 2. Rounding all class prefixes with one unit-capacity flow

For each deadline separately, arrange its row masses $y_{pj}$ in increasing order of $p$ on a line segment of length $m_j$. Cut it at integer coordinates into $m_j$ segments, each representing a task. The left vertices are reserved days and the right vertices are these unit segments. Add a unit-capacity edge wherever the mass of $p$ overlaps a segment in positive length. Also add unit-capacity edges from the source to each row and from each segment to the sink.

Use overlap lengths as flows. Each row and segment then carries exactly 1. By integrality of maximum flow, the graph has an integral full flow. Reading off the matching assigns exactly one deadline to each row and preserves all class counts. Each $(p,j)$ has mass at most 1 and meets at most two unit segments, so there are at most $2nq$ internal edges. This technique of ordering mass, cutting unit segments, and taking a matching comes from Shmoys–Tardos assignment rounding. [Original paper, Section 2](https://www.cs.cornell.edu/~eva/Approx.Algorithm.Generalized.Assignment.Prob.pdf)

Let $\widehat X_j(u)$ denote class prefix counts in the integral assignment. The first $X_j(u)$ units of mass completely fill $\lfloor X_j(u)\rfloor$ segments and intersect at most $\lceil X_j(u)\rceil$, so **every** integral full flow satisfies

$$
\lfloor X_j(u)\rfloor\le\widehat X_j(u)\le\lceil X_j(u)\rceil.
$$

**Consequence.** Let

$$
B(y)=\max\left(0,\max_{t\in T}\left[\sum_j\lceil X_j(t-1-d_j)\rceil-C(t-1)\right]\right).
$$

From any such full flow we can schedule both visits of at least $n-B(y)$ tasks. In particular, $B(y)=0$ gives a schedule for every task.

One more prefix bipartite matching proves the claim. Connect each row $p$ to slots no later than its assigned due date $p+d_j$. By Hall's deficiency formula the maximum matching misses exactly $\max_s(\sum_j\widehat X_j(s-d_j)-C(s))_+$ rows, at most $B(y)$. Equivalently, sort rows by due date and try the earliest unused slot in turn, skipping a row if even that slot is too late. Finally remove unused dates. The retained tasks still meet their first-visit and gap deadlines.

Fix a day $s$. If $r_s$ terms $X_j(s-d_j)$ are nonintegral and $r_s>0$, their total increase on rounding up individually is strictly less than $r_s$. The fractional values sum to at most the integer $C(s)$, so this cut has deficit at most $r_s-1$. Only deadlines satisfying $d_j<s<2d_j$ can have a nonintegral term on this date, since $p$ lies between 1 and $d_j$. Thus at density at most 1, **removing at most $q-1$ tasks always suffices for schedulability**, and the bound can be tightened to $\max_{s=t-1}(|\{j:d_j<s<2d_j\}|-1)_+$. This bounds the number of complete tasks lost.

**A single potentially overloaded cut.** If just one $s_0=t-1$ has a sum of ceilings exceeding $C(s_0)$, assign cost 1 to edges in the first graph satisfying $p+d_j\le s_0$ and cost 0 to the rest. Find a minimum-cost full flow. The original fractional flow costs $L(s_0)\le C(s_0)$, so an optimal integral flow costs at most $C(s_0)$. The ceiling bound handles all other dates and all tasks are schedulable. This criterion applies to any number of deadlines.

For example, in the ten-task check with deadlines $(8,10,11)$ and multiplicities $(2,1,7)$ only day 15 can overload. The three fractional class prefixes are $(1.5,1,2.5)$, and five slots are available. The sum of ceilings is six, but a minimum-cost full flow makes at most five rows due by that day and all ten tasks can be matched. [Fractional data and executable check](../../scripts/check_flow_rounding.py)

## 3. Different outcomes for the two original 16-cycles

Start with an even mixture of the two endpoint matchings and label each edge with its shortest eligible deadline. In both instances below, the midpoint mass of each label equals its required count, directly giving $y$.

| Instance | $B(y)$ | Potentially overloaded check dates $s=t-1$ | Tasks actually scheduled by the two matchings in succession |
|---|---:|---|---:|
| 37 tasks, four deadlines | 0 | None | 37 |
| 81 tasks, five deadlines | 1 | $103,104,\ldots,114$ | 80 |

In the 37-task instance, fixing the external pairs previously prevented rounding. Fixing only the deadlines of external reserved days and permitting all slots to be reassigned allows every first-stage full flow to give a complete schedule. [Original 16-cycle](four_deadlines.md#1-a-16-cycle-that-cannot-be-rounded-in-isolation)

In the 81-task instance, at $s=103$ the fractional task masses forced to take a slot by that date are $(8.5,0.5,0,0,13)$ by class. Their total is 22, exactly the number of slots available. Rounding each up gives 23. In this example, **fixing the original deadlines on all external rows prevents scheduling all 81 tasks even when every slot of the graph can be rematched**.

Indeed, a row with fixed deadline may always take the latest remaining slot it can reach. If a solution gives it an earlier slot, swap with the row holding the latest slot. The other row gets an earlier date. In the original construction, first process the 57 external rows originally paired as $(p,p+85)$, each taking $p+85$. Next process the last eight rows $78,\ldots,85$, which can reach every remaining slot. They can take the eight largest, originally $P+85$. The eight other external rows have deadline 68 and reserved days at most 30, so cannot reach even the first internal slot 103. They must use their eight originally designated slots. This leaves precisely the original eight internal slots $Y$. Two edges are required for each of the four short deadlines. The deadline sum equals the gap sum, 560, so equality on every edge forces one of the two original cycle matchings. Both miss their quotas. With the upper bound, the optimum when all slots can be rematched but the external deadlines are fixed is exactly 80. Allowing the external row deadlines to change gives a complete schedule for the original instance. [Construction, equality edges, and complete schedule](exterior_exchange.md)

The same holds in the unit-density five-deadline scaled family. The fixed rows may successively take their respective $p+D$, the eight largest slots, and the eight designated early slots. Equality again forces the last eight internal edges. The internal fractions are all one half. Their contribution to $X_j(s-d_j)$ changes only at the original eight internal slots scaled by $g$. Substituting both labels on each of the eight rows gives precisely two half-integral terms during $103g\le s<115g$. All terms at other times are integral. External contributions are integral throughout, so $B(y)\le1$. Infeasibility above gives the reverse bound, leaving exactly one missing task. [Unit-density scaled family](exterior_exchange.md#4-the-same-construction-at-density-exactly-one)

## 4. A 2-SAT criterion from a half-integral starting point

If $y_{pj}\in\{0,1/2,1\}$, the positive flows in the first graph are also only $1/2$ and 1. Remove isolated pairs of flow 1. Every remaining vertex has degree 2, and every component is an even cycle. Represent the two alternating matchings of each cycle by a Boolean variable. These cycles are between reserved days and the unit segments of deadline classes.

For each check date $s$, count the rows with $p+d_j\le s$ under each choice for each cycle. Cycles with equal counts for their two choices contribute a constant. If a potentially overloaded cut depends on at most two cycles, enumerate the at most four assignments to these variables. Each combination exceeding $C(s)$ gives a forbidden-assignment clause of at most two literals. Thus if all potentially overloaded cuts satisfy this condition, **choosing a complete schedule in this unit-segment graph is exactly a 2-SAT problem**. A satisfying assignment gives a full flow in the first graph, after which slots can be matched in due-date order. Strongly connected components of the implication graph decide feasibility. [Aspvall, Plass, and Tarjan](https://doi.org/10.1016/0020-0190(79)90002-4)

An easily checked sufficient condition is that at most two terms $X_j(s-d_j)$ are nonintegral at each potentially overloaded date. Each such prefix cuts only one unit segment, and which side receives it depends only on its cycle.

In the 81-task example two dates suffice for a contradiction. Let $a,b,c,e$ respectively indicate row 34 receiving deadline 69, row 35 receiving 68, row 37 receiving 68, and row 38 receiving 69. Their alternative deadlines are 71, 72, 71, and 72 respectively. The fractional prefixes of class 68 through row 37, class 69 through row 38, and class 71 through row 37 are exactly 1 after subtracting fixed external rows. The integral full flow therefore preserves

$$
b+c=1,\qquad a+e=1,\qquad(1-a)+(1-c)=1 .
$$

Thus $b=a$ and $c=e=1-a$. By day 103 there are 22 slots. Of the external rows, 21 are due, while $a+b$ internal rows are due, forcing $a=0$. By day 107 there are 26 slots and 23 external rows are due. Internal rows 34 and 35 are necessarily due, together with $c+e$, forcing $a=1$. These two dates give conflicting clauses in this unit-segment flow graph. If the internal rows can change deadlines freely, both dates can be satisfied together. Section 6 lists eight dates sufficient to force a contradiction under that restriction.

## 5. Connections to matroid intersection and Exact Matching

There is another exact formulation. Use legal choices $(p,j)$ as elements and select $n$ elements independent in three matroids simultaneously. The first partition matroid permits at most one choice per row, and the second permits at most $m_j$ choices for class $j$. The third is a transversal matroid requiring the selected elements to match to distinct slots. Because their neighbors are prefixes, the nested calendar cuts of Section 1 characterize independence exactly. Selecting $n$ elements automatically fills each class. Ordinary two-matroid intersection covers two sets of constraints. The third has a special calendar structure here. [Edmonds and Fulkerson on transversal matroids](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)

For a single input, ICALP 2026 gives a reduction to Exact Matching and a randomized polynomial-time decision algorithm when the number of distinct deadlines per reserved-day block is bounded by a constant. Deducing existence for all such inputs from density also requires the date structure. For the flow approach, the remaining issue is how to adjust row deadlines or choose new fractional support when several calendar cuts are tight simultaneously. [ICALP 2026, Theorem 36 and Corollary 37](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## 6. Any two dates can be preserved simultaneously on the full graph

**Two-date lemma.** Choose any two dates $u<v$ and allow each reserved day $p$ any deadline satisfying $d_j\ge p$. If a fractional assignment satisfies the row sums, class multiplicities, and capacities at those two dates, then an integral assignment meets the same conditions. The number of deadline classes is unrestricted. The result also holds with some row deadlines fixed in advance, provided the fractional witness respects them.

Expand each deadline $d_j$ into $m_j$ columns and sort all columns by decreasing deadline. Spread fractional assignment $y_{pj}$ equally among the columns of the same deadline. Each row and column sums to 1. The constraint at date $s$ is equivalent to requiring at least $n-C(s)$ selected edges to fall due after that date. The contributing edges are

$$
G_s=\{(p,d):d\ge\max(p,s+1-p)\}.
$$

Within every row, each of $G_v\subseteq G_u\subseteq E=\{(p,d):d\ge p\}$ is a column prefix. Use them as three levels, with the two integer quotas $n-C(v)$ and $n-C(u)$ respectively. Three-level rounding gives the required integral perfect matching. If some rows have fixed deadlines, first remove these rows and their corresponding deadline copies, and subtract the number of fixed rows due by each date from its capacity. The remaining graph still has the same column order. Any negative remaining quota can be set to zero. [Three-level rounding theorem](../special_cases/cycle_rounding.md#1-what-is-being-rounded)

Consequently, if at most two dates can overload on the full graph and a fractional witness exists, all tasks can be scheduled. Potential overload can be checked separately for each date by assigning weight 1 to eligible edges satisfying $p+d\le s$ and 0 to the rest, then finding a maximum-weight perfect matching. If its value is at most $C(s)$, every legal deadline assignment respects that date. The ceiling bound in Section 2 controls only the corresponding unit-segment graph. Dates must be rechecked once the unit-segment restriction is removed.

### How many dates are needed for a conflict in the 81-task instance?

Again fix the deadlines of all 73 external rows from Section 3 and allow every slot to be rematched. The eight internal rows may freely take two copies each of $68,69,71,72$. Of the $8!/(2!)^4=2520$ assignments, **1728** satisfy days 103 and 107 together. The unique minimum set of dates whose capacities prove infeasibility of this restricted instance is

$$
S=\{102,104,106,107,109,110,112,114\}.
$$

The count 1728 follows directly. Call 68 and 69 short labels. Day 103 has one remaining slot. It overloads exactly when row 34 has a short label and row 35 has 68. There are $6!/(2!)^3=90$ assignments when row 34 takes 68 and $6!/(2!)^2=180$ when it takes 69. Day 107 has three remaining slots. Rows 34 and 35 are necessarily due, so overload occurs exactly when rows 37 and 38 both take short labels. This is a fraction $(4/8)(3/7)$ of all assignments, or 540. For simultaneous overload all four short labels occur on these four rows. Row 35 takes 68, the other 68 has three possible positions, and two of the remaining four rows take 71, giving $3\binom42=18$ assignments. Inclusion–exclusion gives $2520-270-540+18=1728$ assignments satisfying both dates.

Let $Y=(103,105,107,108,110,111,113,115)$ denote the eight original internal slots in increasing order. After subtracting the external rows already due from the full capacity $C(s)$, the capacities at the eight $s=Y_i-1$ are $0,1,\ldots,7$ respectively. Let $u_1\le\cdots\le u_8$ be the sorted values of the internal $p+d(p)$. Satisfying $S$ requires $u_i\ge Y_i$. On the other hand $\sum_i u_i=\sum_iY_i$, so every $u_i=Y_i$. Each row must therefore match a $Y_i$ via an equality edge of the original 16-cycle. Neither of its two perfect matchings uses each of the four deadlines twice. [Equality edges and the two matchings](exterior_exchange.md#2-why-no-single-external-edge-suffices)

Every date is necessary. In reserved-day order $(34,35,38,41,44,43,40,37)$, each row of the table gives an assignment exceeding the full graph capacity only on the specified date. For example, the eight sorted due dates in the first row are $(102,106,107,108,110,111,113,115)$, and every other date has enough slots. To verify, use the remaining capacities $(0,0,1,1,2,2,3,4,4,5,6,6,7,7,8)$ in order from days 101 through 115. Before that none of the eight rows is due. Afterward all eight $Y_i$ have arrived, and outside $Y$ the fixed rows already had a complete matching.

| Only overloaded date | Deadlines assigned to the eight rows, in order |
|---:|---|
| 102 | 68, 72, 68, 69, 69, 72, 71, 71 |
| 104 | 69, 69, 72, 72, 71, 68, 68, 71 |
| 106 | 69, 71, 72, 68, 69, 72, 71, 68 |
| 107 | 69, 72, 69, 72, 71, 68, 71, 68 |
| 109 | 69, 71, 69, 72, 71, 68, 68, 72 |
| 110 | 69, 72, 72, 69, 71, 71, 68, 68 |
| 112 | 69, 72, 68, 69, 68, 72, 71, 71 |
| 114 | 69, 72, 72, 68, 69, 71, 71, 68 |

Thus any set of dates sufficient for a contradiction must contain all of $S$. This obstruction arises from fixing external row deadlines. Releasing them gives a complete schedule for the original instance. [Day-by-day enumeration and two-date rounding check](../../scripts/check_flow_rounding.py) · [Schedule on the whole graph](exterior_exchange.md#3-changing-two-external-edges-suffices)
