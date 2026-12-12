# Choosing a fractional matching to start rounding

Let $d_1<\cdots<d_q$ be the deadlines and $Q_j$ the total number of tasks in the first $j$ classes. Let $P$ be the perfect matching polytope using only edges eligible for the largest deadline. The count $R_j(x)$ sums $x_e$ over all edges eligible for $d_j$. Fractional feasibility for the quotas requires $x\in P$ and $R_j(x)\ge Q_j$. Below we count only thresholds with $j<q$. Density at most 1 ensures that such a point $x$ exists. [Position Matching model](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html) · [Fractional construction](../special_cases/cycle_rounding.md#5-return-to-2-visits)

## 1. Maximizing the sum of cumulative counts can give a half-integral optimum

Take four deadlines $(45,48,50,52)$ with multiplicities $(3,16,5,26)$. There are 50 tasks, density $1/15+1/3+1/10+1/2=1$, and quotas $(3,19,24)$. The reserved days are $3,\ldots,52$ and the slots are $1,2,53,\ldots,100$.

Let $F=R_1+R_2+R_3$. Matching $A$ pairs reserved days and slots in increasing order. Matching $B$ changes only the slots for reserved days $5,6,7,8,9$, from $(53,54,55,56,57)$ to $(55,56,57,53,54)$. The five original gaps were all 48. Now three equal 50 and two equal 45. The matchings differ on just one 10-cycle.

| Starting point | $R_1$ | $R_2$ | $R_3$ | $F$ |
|---|---:|---:|---:|---:|
| $A$ | 2 | 46 | 48 | 96 |
| $B$ | 4 | 43 | 48 | 95 |
| Half of each | 3 | $89/2$ | 48 | $191/2$ |

**Theorem.** Multiply all four deadlines and multiplicities by any positive integer $g$. Density remains 1, and among solutions meeting all quotas,

$$
\max_{\rm frac} F=191g/2,\qquad
\max_{\rm int} F=\lfloor 191g/2\rfloor .
$$

Thus every odd $g$ yields an instance where all qualifying solutions maximizing $F$ have fractional edges. The original problem still admits an integral schedule. When $g=1$, take $B$ directly.

**Upper bound.** For each allowed edge $e=(p,t)$ let $s(e)$ be its shortest eligible deadline. The three successive deadline differences are $3g,2g,2g$, so for every perfect matching $M$,

$$
gW(M)=\sum_{e\in M}(52g-s(e)),\qquad W=3R_1+2R_2+2R_3=2F+R_1.
$$

We show $W\le194g$ for every perfect matching. The reserved days are $2g+1,\ldots,52g$ and the slots are $1,\ldots,2g$ and $52g+1,\ldots,100g$. Successively pair the earliest $2g$ reserved days with the earliest $2g$ slots in increasing order without decreasing any $R_j$. Indeed, the current earliest row $p$ can take the earliest slot $t$ at the shortest deadline. Replace the old $(p,t'),(p',t)$ by $(p,t),(p',t')$. If both old edges are eligible for $d_j$, then $p'\le d_j$ and $t'\le p+d_j\le p'+d_j$, and both new edges are eligible. If at most one old edge is eligible, the first new edge suffices. The same argument preserves eligibility for the largest deadline.

After these $2g$ pairs are fixed, each has $s(e)=45g$. The sum of gaps on the remaining $48g$ rows equals the sum for the ordered matching $p\mapsto p+48g$, namely $(48g)^2$. Of the last $4g$ rows, the first $2g$ require at least $50g$ and the final $2g$ require at least $52g$. Even giving them the largest $4g$ slots yields a gap sum at most $4g\cdot48g$. Thus on the last $4g$ rows alone, the sum of $s(e)-(t-p)$ is at least $12g^2$. This difference is nonnegative on all other edges, so

$$
\sum_e s(e)\ge 2g\cdot45g+(48g)^2+12g^2=2406g^2 .
$$

Subtracting from $50g\cdot52g$ gives $W\le194g$, with equality for ordered matching. By convexity this bound also holds for fractional solutions. Substituting $R_1\ge3g$ yields $F\le191g/2$.

**Attaining the bound.** For each $r=1,\ldots,g$ replace each base-instance date $u$ with $g(u-1)+r$. The different $r$ use disjoint rows and columns. Within one residue class the shortest eligible deadline of each edge scales exactly by $g$. Use half $A$ and half $B$ in each class. The cumulative counts and fractional objective are $g$ times the third row of the table. For an integral schedule use $B$ in $k=\lceil g/2\rceil$ residue classes and $A$ in the others. The three counts are $(2g+2k,46g-3k,48g)$, satisfying $(3g,19g,24g)$, and the objective is $96g-k=\lfloor191g/2\rfloor$.

## 2. Targeting one potentially deficient quota among the same candidate matchings

Give each threshold a positive weight $w_j$ and solve the ordinary weighted assignment problem, with optimum $H(w)=\max_{x\in P}w\cdot R(x)$. Let $P_w$ comprise all matchings attaining this value and their convex combinations, an optimal face. For each quota compute

$$
L_j=\min_{M\in P_w}R_j(M),\qquad U_j=\max_{M\in P_w}R_j(M).
$$

Integral matchings attain all these extrema. With integer weights, maximizing $(n+1)w\cdot R-R_j$ or $(n+1)w\cdot R+R_j$ gives the exact values because $R_j$ varies by at most $n$.

**Selection rule.** If all $L_j\ge Q_j$, choose any integral weighted optimum. If only one $h$ can fall short and $U_h\ge Q_h$, choose an integral matching maximizing $R_h$ within $P_w$. The entire face guarantees all other quotas. If a fractional point on the face meets the quotas, $U_h\ge Q_h$ holds automatically. This applies to any number of deadlines.

The quota LP can provide the weights. When maximizing $F$ subject also to $R_j\ge Q_j$, take optimal dual multipliers $\lambda_j\ge0$. By LP duality the optimal fractional point also maximizes $\sum_j(1+\lambda_j)R_j$ in ordinary assignment. We can therefore choose a new point on that optimal face. Its integral endpoints may exceed the tight quotas and the original auxiliary objective $F$ may decrease.

If only the price of one $h$ needs raising, ordinary assignment finds the relevant face. In the $(R_h,F)$ plane, first find the endpoint maximizing $F$ (breaking ties by maximizing $R_h$) and that maximizing $R_h$ (breaking ties by maximizing $F$). If they bracket the desired $Q_h$, use the slope $-\lambda$ of the line joining them to maximize $F+\lambda R_h$. A matching strictly above the line lies horizontally strictly between the endpoints, since the endpoints are optimal at lower and higher prices respectively. Keep the side still bracketing $Q_h$. Horizontal coordinates are integers, so after at most $n$ shortenings we obtain a supporting line. If other quotas can also fall short, check $L_j$ above or use the next section's criterion.

In the 50-task example $2F+R_1\le194$ is tight at the fractional optimum, corresponding to $\lambda_1=1/2$. Take integer weights $w=(3,2,2)$. On $P_w$ we have $R_3\le48$, hence $194\le5R_2+96$. We also have $194\le7R_3$. Thus every integral endpoint has $R_2\ge20$ and $R_3\ge28$, exceeding the required 19 and 24. Only the first count needs selection. There is another integrality restriction. The condition $3R_1+2R_2+2R_3=194$ forces $R_1$ even, so an integral matching on the face meeting $R_1\ge3$ must actually take at least 4. The table's $B$ takes exactly 4.

The selection rule also applies to the whole scaled family. On the face for $W=194g$ we have $R_2\ge98g/5>19g$ and $R_3\ge194g/7>24g$, and choosing $B$ in every residue class gives $R_1=4g$. Thus maximizing $R_1$ on this face always gives a schedule.

This gives two rounding arguments of different scope. The parity constraint applies only within $P_w$. For **every** integral matching meeting the quotas, $2F+R_1\le194g$ and $R_1\ge3g$ imply the valid inequality $F\le\lfloor191g/2\rfloor$. Adding it back to the LP cuts off points with excessive $F$ on the original optimal face for odd scales, while retaining every integral schedule. This is an instance of Chvátal–Gomory rounding. [Chvátal's original paper](https://doi.org/10.1016/0012-365X(73)90167-2)

| Instance | $w$ | Minimum of each $R_j$ on the optimal face | Required quotas |
|---|---|---|---|
| Earlier 37-task instance | $(1,1,1)$ | $(29,31,35)$ | $(17,20,30)$ |
| Earlier 81-task instance | $(1,1,1,1)$ | $(28,28,34,35)$ | $(10,12,14,16)$ |
| 50-task instance in this note | $(3,2,2)$ | $(2,22,32)$ | $(3,19,24)$ |

In the first two examples every integral matching on the ordinary optimal face meets the quotas. In the third, the first count on that face can be as large as 24. Integer assignment reproduces the table. [Verification script](../../scripts/check_fractional_start.py)

## 3. Preserving the other quotas when two can fall short

Given a fractional point $x$ meeting the quotas, fix all pairs with $x_e=1$ and remove their rows and columns. For each remaining row $p$ find its latest slot $b_p$ used in $x$ and allow every remaining column $t\le b_p$. These row neighborhoods are prefixes and include the rest of the fractional matching. For each threshold minimize $R_j$ over all perfect matchings in this graph, including the contributions of fixed pairs.

**Criterion.** If at most two of these minima fall below quota, an integral schedule preserves all fixed pairs of $x$. For two potentially deficient thresholds, use their eligible edge sets as the first two levels and the entire remaining graph as the third. These are nested row prefixes. Subtracting contributions from fixed pairs, $x$ itself is a fractional witness, so the three-level rounding theorem gives an integral matching meeting both quotas. The computed minima guarantee the rest. Recomputing the minima matters because adding earlier slots can introduce matchings outside the original weighted optimal face. [Three-level rounding theorem](../special_cases/cycle_rounding.md#1-what-is-being-rounded)

For the 37- and 81-task examples, start at the midpoint of the original 16-cycle, fix the common pairs, and add earlier slots within each row. The individual minima are $(15,17,28)$ and $(8,9,12,16)$ respectively. Both examples have three potentially deficient quotas. The same check at the 10-cycle midpoint of the 50-task instance gives $(2,43,48)$, with only the first quota potentially deficient. Each minimum uses one ordinary assignment computation, and different matchings may attain different minima.

## 4. Choosing a starting point by deadline blocks

Sort the reserved days and the slots separately. Cut after every deadline satisfying $|\{p:p\le d_j\}|=Q_j$, splitting both the row and column orders after entry $Q_j$. There is a fractional point meeting all quotas in which each block uses only rows, columns, and tasks from that block.

To see this, assign the edge masses of an existing fractional matching to deadlines in increasing order, meeting each class demand exactly, then decompose into a convex combination of labeled perfect matchings. At any cut only the first $Q_j$ rows can accept the first $Q_j$ tasks, exactly filling them. Thus each matching in the decomposition assigns every row a deadline from its own block. If row $p$ of an early block takes a later column $t$ and row $p'$ of a late block takes an earlier column $t'$, swap the columns. The early row moves earlier, while the late row's original label $d'$ exceeds the early label $d$, so $t\le p+d\le p'+d'$. Eliminate inversions in block order. All matchings now use the same column partition and keep their labels and individual counts. This is compatible with the integral cluster reduction for Position Matching. A cut may also occur inside a consecutive block of reserved days. [ICALP 2026, Section 2.2.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

**Corollary.** For arbitrarily many deadlines, if density is at most 1 and each resulting block contains at most three distinct deadlines, there is an integral schedule. Take the fractional starting point with no crossing between blocks and round each block separately by the three-level theorem. Its rows and columns are already allocated. Each block only needs fractional feasibility and its dates require no new density hypothesis.

For example, deadlines $(6,7,8,10,11,12)$ and multiplicities $(1,1,2,1,1,2)$ give one consecutive reserved-day block $5,\ldots,12$, but at deadline 8 only four rows can receive the first four tasks. This splits the instance into two blocks of three deadlines each. Scaling deadlines and multiplicities together preserves cuts at the same class boundaries.

## 5. The shortest class with four deadlines

If the shortest class has $m$ tasks and pairing the earliest $m$ reserved days with the earliest $m$ slots in order gives pairs eligible for the shortest deadline, all $m$ pairs can be fixed simultaneously at the fractional starting point. Apply the earliest-row exchange of Section 1 to each perfect matching in sequence. No cumulative count decreases. Removing these $m$ pairs leaves the other three deadlines fractionally feasible and ready for rounding. [Earliest-row exchange](../special_cases/combinatorics.md#3-a-density-one-consequence-of-the-counts)

In particular, **every four-deadline instance of density at most 1 in which the shortest deadline occurs once is schedulable**. Write $s_1\le\cdots\le s_n$ for the sorted task deadlines. For $i<n$, if $s_i\le i$ then the first $i$ terms already have density at least 1. For $i=n$, if $s_n\le n$ then the existence of several distinct deadlines gives density strictly above 1. Thus each $s_i\ge i+1$. The backward recurrence gives $p_i\ge i+1$, so day 1 must be a slot and the earliest row satisfies $p_1\le s_1$. Hence $(p_1,1)$ can be fixed for the unique shortest task.

For general four-deadline inputs, cases remain for this approach where the shortest class cannot be fixed in this way, there is no cut, and three quotas may fall short at the chosen starting point. The 50-task family shows that the auxiliary objective sometimes must decrease. In that family it can decrease while retaining all $x_e=1$ pairs from the constructed fractional point.

## 6. One surplus reserved day at the middle boundary for four deadlines

**Theorem.** Let the four deadlines be $a<b<c<d$ with multiplicities $x,y,z,w$ and total task count $n=x+y+z+w$. Write $Q=x+y$ and let $A$ be the canonical reserved-day set. If $\rho\le1$ and $|\{p\in A:p\le b\}|=Q+1$, there is an integral schedule.

**First apply the existing reductions.** If $d\ge2n$, schedule the first three classes and use the last $2w$ days for two rounds of the longest class. If any nonfinal deadline satisfies the exact-boundary condition of Section 4, splitting gives blocks of at most three deadlines. Assume henceforth $d<2n$ and no such boundary. We must have $d>n$, since four distinct deadlines with maximum at most $n$ would give density strictly above 1.

Write $h=d-n$. The reserved days are the consecutive interval $h+1,\ldots,d$. Indeed, in sorted task order, a gap between adjacent reserved days forces the day before the gap to equal its task's deadline by the backward recurrence. All later reserved days and deadlines are strictly larger, giving an exact cut. Thus the slots are $1,\ldots,h$ and $d+1,\ldots,2n$. If $x\le h$ or $a\ge n-h$, pair the earliest $x$ rows and $x$ slots in order. Each pair is eligible for $a$. The first $h$ slots precede their respective rows and all subsequent ordered pairs have gap $n-h$. Section 5 supplies a complete schedule.

**Density forces $b>n$.** The remaining case satisfies $x\ge h+1$ and $a<n-h$. The middle-boundary condition gives $b-h=Q+1$. Relax both final classes to the largest deadline $d$ to lower-bound density, obtaining

$$
bd(\rho-1)\ \ge\ bd\left(\frac{x}{a}+\frac{Q-x}{b}+\frac{n-Q}{d}-1\right)
=\frac{xd}{a}(b-a)+Q(n-b)-h(h+1).
$$

If $b\le n$, the first two terms are bounded below by $(h+1)(b-a)$ and $(h+1)(n-b)$ respectively, since $x,Q\ge h+1$ and $d\ge a$. The right-hand side is therefore at least $(h+1)(n-h-a)>0$, contradicting $\rho\le1$.

**Construct the schedule.** Each late row $p>b$, once assigned an eligible deadline $c$ or $d$, can take any slot because $p+c>2n$. There is no exact boundary at $c$ and the first $Q+z$ tasks must fit there, so at least $Q+z+1$ rows are no later than $c$. Subtracting the $Q+1$ rows no later than $b$ leaves at least $z$ rows eligible for $c$. Assign $z$ copies of $c$ and $w-1$ copies of $d$ to the late rows.

Take a known fractional point meeting the quotas and allocate exact task mass to each deadline. The early rows $p\le b$ use all $x$ copies of $a$, all $y$ copies of $b$, and exactly one unit of long-deadline mass. Relax this unit to $d$. The early rows can take the earliest $Q+1$ slots. After deleting the fractional late rows, whenever an early row occupies a later slot and one of the first $Q+1$ slots has spare capacity, move the corresponding mass earlier. Its label stays eligible. This gives a fractional witness for the three labels $a,b,d$ within the early block with quotas $(x,Q)$. Three-level rounding gives an integral matching of this block. The late rows take the remaining slots arbitrarily, giving both visits for every original task. [Fractional construction and three-level theorem](../special_cases/cycle_rounding.md#5-return-to-2-visits)

For example, deadlines $(42,54,56,60)$ and multiplicities $(9,36,2,5)$ have density exactly $3/14+2/3+1/28+1/12=1$. The reserved days are $9,\ldots,60$. There are 46 rows by day 54 although the first two classes need only 45. The shortest class has nine tasks and there are only eight early slots. The ninth pair has gap 44, exceeding the shortest deadline 42. By this construction, reserve rows 55 and 56 for deadline 56 and rows 57 through 60 for deadline 60. The first 46 rows need only schedule nine tasks with deadline 42, 36 with deadline 54, and one with deadline 60. [Schedule verification](../../scripts/check_fractional_start.py)

Grouping and rotating the ordered pairs of rows and columns extends this density result to two or three surplus reserved days at the middle boundary. [Rotation construction and proof](../special_cases/middle_boundary.md)
