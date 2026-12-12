# The density-one theorem for three deadlines

**Theorem.** In finite 2-Visits, if there are at most three positive integer deadlines and $\sum_i1/d_i\le1$, an integral schedule exists. The sum runs over tasks. Deadlines may repeat, and the number of tasks is arbitrary.

We prove a rounding theorem more general than scheduling requires. Its only graph-theoretic assumptions are three nested levels and a common column order in which the eligible columns for each row and level form a prefix. The proof gives a deterministic construction.

## 1. What is being rounded?

Between the ordered set of columns $T$ and an equally large set of rows, let $E_a\subseteq E_b\subseteq E_c$ be three sets of allowed edges. Each row's neighbors at each level form a prefix, possibly empty. A perfect matching uses edges in $E_c$. Explicitly choose an eligible label for every edge. The three labels contribute the following to the counts $(R,S)$, respectively.

$$
v_a=(1,1),\qquad v_b=(0,1),\qquad v_c=(0,0).
$$

Here $R$ counts short labels and $S$ counts short or medium labels. An edge may keep a less restrictive label than its best eligible level. This lets it retain its count contribution unchanged when it moves to an earlier column.

**Rounding theorem.** For an integer short quota $x$, require a perfect matching to have at least $x$ edges eligible for $a$ and maximize the number eligible for $b$. If the fractional relaxation is feasible, then

$$
V_{\rm int}(x)=\lfloor V_{\rm LP}(x)\rfloor .
$$

It suffices to show that for any integer $k$, if the fractional optimum is at least $k$, some matching satisfies $(R,S)\ge(x,k)$ coordinatewise. Initially give every edge its best label. The ordinary bipartite perfect matching polytope has integral vertices. On intersection with the half-space $R\ge x$, each new vertex lies in the interior of an original edge. The endpoints of that edge differ on a single alternating cycle, since multiple cycles could be flipped independently. An optimal vertex is therefore integral or a convex combination of two such matchings. Only this segment needs rounding. [Single-quota linear program and adjacency proof](matching.md#2-a-three-deadline-counterexample-requires-an-alternating-cycle-of-at-least-ten-vertices)

## 2. The matching obtained from a chord

Index the $m$ rows along the alternating cycle. Matching $M_0$ sends row $i$ to $t_i$, and $M_1$ sends it to $t_{i+1}$, with indices modulo $m$. Indices follow cycle order, while the values of $t_i$ give column order. Outside the cycle the matchings have identical edges and labels. Write $A,B$ for their total counts and $\delta_i$ for the change in label contribution when row $i$ switches from $M_0$ to $M_1$.

Take a consecutive segment of cycle rows $I=[i,j)$. Using $M_1$ inside and $M_0$ outside uses $t_j$ twice and leaves $t_i$ unused. If $t_i<t_j$, move row $j$ from $t_j$ to $t_i$ and keep its label from $M_0$. If $t_j<t_i$, use $M_1$ on the complementary segment $[j,i)$ instead. The same procedure again moves one row to an earlier column. Let $U=\sum_{\ell\in I}\delta_\ell$. In the two possible column orders the resulting matching $H$ has respective counts

$$
A+U \quad\text{or}\quad B-U.
$$

If each segment has at least two rows, $H$ differs from either endpoint on one strictly shorter cycle. For example, when $t_i<t_j$, the difference from $M_0,H$ lies on $[i,j]$ and the difference from $H,M_1$ on $[j,i)$. The former shifts by one column along its segment and closes with the chord, while the latter closes on the remaining segment. Shared edges also share their labels.

If a row has $\delta_i=0$, assign it the later of its two columns in both matchings first. In the matching that originally gave it the earlier column, exchange those two columns. The other row moves earlier and retains a legal label. The counts at both endpoints stay fixed while the cycle loses one row. Henceforth assume every step is nonzero.

## 3. A cut-point lemma on the triangular lattice

Suppose neither endpoint meets the integer target $Q=(x,k)$ but some point on their segment does. After exchanging endpoint names if necessary, we have

$$
A_R<x<B_R,\qquad A_S>k>B_S,\qquad B-A=D=(r,-s),\quad r,s\ge2 .
$$

Set $P_0=(0,0)$ and $P_{i+1}=P_i+\delta_i$, so $P_m=D$. By the three label definitions, the possible steps belong to

$$
\{\pm(1,0),\ \pm(0,1),\ \pm(1,1)\}
$$

This is the planar triangular lattice with only the lower-left to upper-right diagonal drawn in each unit square. Edge interiors do not cross transversely. Define the integer height

$$
F(u,v)=\det(D,(u,v))=s u+r v,\qquad g=\gcd(r,s).
$$

**Cut-point lemma.** Two positions in $P_0,\ldots,P_{m-1}$ can be chosen whose heights are equal when $g>1$ and differ in absolute value by at most 1 when $g=1$. These positions are nonadjacent on the cycle.

**Proof.** Identify points of the plane periodically along the primitive vector $w=D/g$ to obtain a cylinder. Two lattice points coincide on it exactly when they have the same height. If a vertex recurs before the path closes, choose its two occurrences. Otherwise the projection is a simple closed curve. Here $m\ge4$ since each step changes $R-S$ by at most 1 and the total change is $r+s\ge4$. Together with noncrossing of lattice edges, absence of repeated vertices guarantees simplicity.

Lifting the path to the plane gives an endpoint displaced by $g w$ from its start, so the path winds $g$ times around the cylinder. Viewing the cylinder as a punctured plane, a simple closed curve has winding number only $0$ or $\pm1$ about the puncture. Therefore, with no repeated vertex, $g=1$.

By Bézout's identity choose a lattice vector $v$ with $F(v)=1$. Translation $v$ on the cylinder raises lattice heights by one. If curves $C$ and $C+v$ intersect, the lattice embedding guarantees a common vertex, giving two positions with height difference 1. Suppose the curves are disjoint. A simple closed curve winding once separates the ends of the cylinder, so one curve lies strictly above the other. Translation preserves both ends and this order. Thus all $C+jv$ are strictly ordered and pairwise disjoint. But the cylinder has just one lattice vertex at each integer height, and integer powers of translation $v$ can send any lattice vertex of $C$ to another lattice vertex. Since $C$ contains at least two distinct vertices, $C$ must intersect some nonzero translate of itself, a contradiction.

Finally, the absolute height change of one step is one of $r,s,r+s$, each at least 2. This holds for the last step as well, and $F(P_m)=F(P_0)=0$. The chosen positions are therefore nonadjacent. This proves the lemma.

## 4. Why cutting off a segment preserves both integer quotas

Apply the exchange of Section 2 at the lemma's cut points $i,j$. Since $F(D)=0$, whichever segment the resulting matching uses, we have

$$
 F(H-A)=F(U)\quad\text{or}\quad -F(U).
$$

Here $H$ also denotes the matching's counts. At horizontal coordinate $x$ the segment joining $A,B$ is at least as high as $Q$, so $F(Q-A)\le0$. If $g=1$ then in fact $F(Q-A)\le-1$. Indeed, $A,B$ are lattice points and $D$ is primitive, so their open segment contains no lattice point, and $x$ lies strictly between the endpoints horizontally. If $g>1$ the cut-point lemma gives $F(H-A)=0$. If $g=1$ it gives $F(H-A)\ge-1$. In both cases

$$
 F(H-A)\ \ge\ F(Q-A).
$$

Every point of the polygonal path $A,H,B$ satisfies the same inequality, since the two original endpoints both have relative height zero. The path runs from $A_R<x$ to $B_R>x$ and must cross horizontal coordinate $x$. There the height inequality states that the vertical coordinate is at least $k$. Hence at least one of the segments $[A,H]$ and $[H,B]$ still reaches the target fractionally. This reasoning also covers $H$ with horizontal coordinate outside the two old endpoints.

Choose a qualifying subsegment. If a new endpoint meets the target, we have an integral matching. Otherwise the endpoints differ on a strictly shorter alternating cycle, and induction on cycle length applies. Removing a neutral row also strictly shortens the cycle. This ultimately gives an integral matching and proves the rounding theorem.

## 5. Return to 2-Visits

Sort the original deadlines, compute $p_i=\min(d_i,p_{i+1}-1)$ backward from $p_{n+1}=2n+1$, and take reserved days $p_i$ and all other days as slots. Density at most 1 ensures $d_i\ge i$ and hence $p_i\ge i$. The reserved-day lemma gives an equivalent matching model. Row $p$ can accept slot $t$ with deadline $d$ exactly when $p\le d$ and $t\le p+d$, so all three levels satisfy the required prefix property. [ICALP 2026, Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

Let $x,y,z$ be the short, medium, and long task counts. Construct a fractional solution directly. Take a common multiple $L$ of the original deadlines and multiply each deadline and multiplicity by $L$. The step $d_j/m_j$ of each class clock stays fixed. Two virtual visits to a task are $Ld_i$ apart. Each other class contributes at most the integer $Ld_i m_j/d_j$ events in that half-open interval, and the task's own class contributes $Lm_i$. The actual gap is at most $L d_i\rho\le Ld_i$. First visits are also on time, since at most $\rho t$ events occur by virtual time $t$. Thus the scaled instance has an integral schedule. [Clock construction](../constructions/proofs.md#1-a-clock-for-tasks-with-a-common-deadline)

Apply the reserved-day lemma to the scaled schedule. The $L$ copies of original task $i$ have precisely the reserved days $L(p_i-1)+1,\ldots,Lp_i$. This follows backward from the last task, with the final day in each group equal to $\min(Ld_i,L(p_{i+1}-1))=Lp_i$. Projecting every edge by $t'\mapsto\lceil t'/L\rceil$ therefore uses each row and column exactly $L$ times and preserves label eligibility. Give each projected edge weight $1/L$, counting multiplicity. This gives a fractional perfect matching with total short and short-or-medium weights $x,x+y$ respectively. [Original fractional matching argument](combinatorics.md#3-a-density-one-consequence-of-the-counts)

Take the integer target $Q=(x,x+y)$ and apply the rounding theorem to obtain a perfect matching. Choose $x$ edges eligible for the short deadline, then $y$ of the remaining edges eligible for the medium deadline, and assign the final $z$ edges to the long tasks. The earlier visit and the gap both meet the original deadlines. Add empty classes to obtain three levels when only one or two deadlines occur.

The threshold 1 is sharp. For $n\ge4$ take one task with deadline $n-3$, one with deadline $n-2$, and $n-2$ with deadline $n-1$. All $n$ first visits must fit within the first $n-1$ days, so the instance is unschedulable, and its density tends to 1 from above.

Four deadlines give three independent counts, and label differences are steps in a three-dimensional lattice. The planar cylinder argument handles two counts.

## 6. A 10-cycle in an instance of density exactly one

Return to deadlines $(15,18,20)$ and multiplicities $(5,3,10)$. The reserved days are $3,\ldots,20$. First consider reserved days $3,4,5,6,7$ and slots $21,22,23,24,25$. The two endpoints below differ on a 10-cycle. The final table row uses chord $(5,24)$.

| Matching | $p=3$ | $p=4$ | $p=5$ | $p=6$ | $p=7$ | Internal $(R,S)$ |
|---|---:|---:|---:|---:|---:|---|
| $M_0$ | 21 | 22 | 23 | 24 | 25 | $(0,5)$ |
| $M_1$ | 23 | 24 | 25 | 21 | 22 | $(2,2)$ |
| With chord | 23 | 22 | 24 | 21 | 25 | $(1,3)$ |

Outside the cycle, match rows $8,\ldots,20$ to columns $(1,2,29,30,31,32,26,27,35,36,28,33,34)$ in order. Four edges are eligible for the short deadline and five for the medium deadline. Thus the global target $(5,8)$ requires $(1,3)$ inside the cycle. Here $D=(2,-3)$ is primitive, both endpoints have $3R+2S$ equal to 10, and the target value is 9. The third table row uses exactly this unit of slack. Positions $(6,21)$ can use deadline 15, $(4,22),(7,25)$ can use deadline 18, and the other two can use deadline 20. These pairs directly schedule the original instance.

## 7. A 12-cycle for which one chord is insufficient

This example uses a general prefix graph. Number the six columns 1 through 6 from earliest to latest date. The table gives the short, medium, and long prefix lengths in each row. Both matchings use the best eligible labels.

| Row | Short | Medium | Long | Column in $M_0$ | Column in $M_1$ |
|---|---:|---:|---:|---:|---:|
| 1 | 0 | 1 | 2 | 1 | 2 |
| 2 | 0 | 2 | 5 | 2 | 5 |
| 3 | 0 | 5 | 6 | 5 | 6 |
| 4 | 4 | 6 | 6 | 6 | 4 |
| 5 | 3 | 4 | 4 | 4 | 3 |
| 6 | 1 | 3 | 3 | 3 | 1 |

The endpoint counts are $(0,6),(3,3)$ and the target is $(1,5)$. Among matchings allowed at most one chord outside the original cycle, those containing at least one short edge have at most four edges eligible for the medium deadline. The first cut produces $(2,4)$, and the target remains on its segment with $(0,6)$. Rounding once more and assigning columns $(1,4,5,6,3,2)$ to the six rows gives $(1,5)$ using two chords. In table row 2 the medium prefix is shorter than in row 6 but the long prefix is longer. In an actual reserved-day model both rows admit the medium deadline, so both medium and long prefixes increase monotonically with the reserved day. Thus this table cannot itself arise from actual deadlines. It illustrates why the general theorem must allow successive exchanges.

## 8. Construction and verification

[cycle_rounding.py](../../scripts/cycle_rounding.py) uses ordinary weighted assignment to find the upper convex boundary crossing the target short quota. The left endpoint maximizes $S$ first and the right maximizes $R$ first, breaking ties by maximizing the other count. For candidate endpoints whose counts differ by $(r,-s)$, maximize $sR+rS$. A strictly higher point lies horizontally strictly between the endpoints, so keep the side bracketing $x$. This follows from weighted optimality. Each endpoint is supported by a nonnegative short-edge weight, and the chord slope corresponds to an intermediate weight. A strictly better point must lie between the two supporting points. If there is no higher point, both endpoints lie on a common supporting line. Flip the cycles of their symmetric difference one at a time. Each flip remains on that line because no single flip can improve the optimum and their total change is zero. Take the first cycle crossing $x$ and apply the rounding above.

The construction calls weighted assignment at most $O(n)$ times at $O(n^3)$ time each. Each rounding step only scans the current cycle for two positions of equal or adjacent integer height. There are at most $n$ steps. The implementation uses only the Python standard library and does not expand $L$ copies. The input lists each task individually.

Run the following commands from `2-Visits/`.

```sh
python3 -B scripts/cycle_rounding.py 5 7 7 8 8 8 8
python3 -B scripts/check_cycle_rounding.py
```

For all 3,780 sorted multisets with $n\le6$, deadlines in $1,\ldots,2n$, and at most three distinct deadlines, the independent checker directly enumerates perfect pairings of the original dates and compares each result with the solver. Of these, 2,244 are schedulable. It also checks the complete schedule for the Section 6 10-cycle, all 720 permutations of the Section 7 table, and every output edge and both quotas on 5,987 sampled long and short cycles with strict quota conflicts. These checks verify the implementation. Sections 2 through 5 establish the result at arbitrary sizes.
