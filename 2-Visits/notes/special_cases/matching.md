# Perfect matchings with quotas for three deadlines

Let the deadlines be $a<b<c$, their multiplicities $x,y,z$, and the task count $n=x+y+z$. We consider instances whose reserved days are all positive, including every instance with $x/a+y/b+z/c\le1$.

This note gives the linear program and a direct proof for eight-cycles. A general rounding proof handles alternating cycles of arbitrary length. [Three-deadline density-one theorem](cycle_rounding.md)

## 1. An assignment problem with one extra constraint

Sort the task deadlines as $d_1\le\cdots\le d_n$ and compute $p_i=\min(d_i,p_{i+1}-1)$ backward from $p_{n+1}=2n+1$. Take the reserved days $A=\{p_1,\ldots,p_n\}$ and slots $T=\{1,\ldots,2n\}\setminus A$. The reserved-day lemma guarantees that every schedulable instance has a schedule using one $p\in A$ and one $t\in T$ per task. Such a pair can serve deadline $d$ exactly when $p\le d$ and $t\le p+d$. This permits $t<p$. [ICALP 2026, Lemma 10](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

Denote the edges satisfying these conditions by $E_d$. The allowed edges form a bipartite graph $G=(A,T,E_c)$. As $p$ increases, its neighbors in $G$ form successively longer slot prefixes, so $G$ is a chain graph (also called a Ferrers bipartite graph). We have $E_a\subseteq E_b\subseteq E_c$, and for any fixed $p$ all three sets are slot prefixes in that row.

For a perfect matching $M$, let $R(M)=|M\cap E_a|$ and $S(M)=|M\cap E_b|$. The instance is schedulable exactly when some perfect matching satisfies $R(M)\ge x$ and $S(M)\ge x+y$. First mark $x$ edges eligible for the short deadline. At least $y$ remaining edges are then eligible for the medium deadline. This nesting allows one quota to be a constraint and the other to be the objective. Let $u(F)=\sum_{e\in F}u_e$, and let $\delta(v)$ denote the edges of $G$ incident to $v$.

$$
\begin{aligned}
V_{\mathrm{int}}(x)=\max\ & u(E_b)\\
\text{subject to}\quad & u(\delta(v))=1 \quad(v\in A\cup T),\\
& u(E_a)\ge x,\qquad u_e\in\{0,1\}\quad(e\in E_c).
\end{aligned}
$$

The required criterion is $V_{\mathrm{int}}(x)\ge x+y$. After relaxation to $u_e\ge0$, density at most 1 guarantees $V_{\mathrm{LP}}(x)\ge x+y$. This follows from scaling deadlines and multiplicities and projecting the matching back to the original dates. [Construction of a fractional matching](combinatorics.md#3-a-density-one-consequence-of-the-counts)

## 2. A three-deadline counterexample requires an alternating cycle of at least ten vertices

**Proposition.** If the fractional optimum reaches $x+y$ but no perfect matching meets both quotas, the linear program has an optimal solution that is a strict convex combination of two perfect matchings. These matchings differ on just one alternating cycle, with at least ten vertices.

**Extract a cycle.** Removing $u(E_a)\ge x$ leaves the bipartite perfect matching polytope $P$, whose vertices are integral. Cut $P$ by this one half-space and take an optimal vertex of the result. Any new vertex lies in the interior of an edge of $P$, since a hyperplane through the relative interior of a face of dimension at least two has an intersection of dimension at least one. The endpoints of the edge are adjacent perfect matchings $M_-,M_+$. Their symmetric difference consists of alternating cycles. If there were two or more, each could be flipped independently, contradicting adjacency. Thus they differ on one cycle. This is the classical adjacency property of the assignment polytope. [Balinski and Russakoff, On the Assignment Polytope](https://doi.org/10.1137/1016083)

Name the endpoints according to $R(M_-)<x<R(M_+)$. If $M_+$ still misses its target, then $S(M_+)<x+y$. The fractional solution is a strict convex combination and $S\ge x+y$, so $S(M_-)>x+y$. Going from $M_-$ to $M_+$ increases $R$ by at least 2 and decreases $S$ by at least 2. Thus the number $S-R$ of edges in $E_b\setminus E_a$ decreases by at least 4. All changes occur on the cycle, so each matching has at least four edges there.

**Eliminate the eight-cycle.** Suppose each matching has exactly four edges on the cycle. The counts above force the following shapes. All four edges of $M_-$ belong to $E_b\setminus E_a$. Of the edges of $M_+$, two belong to $E_a$ and two to $E_c\setminus E_b$. Removing the common edges outside the cycle leaves quotas of at least one edge eligible for $a$ and at least three eligible for $b$.

Number the cycle so that $M_-$ matches $p_i$ with $t_i$ and $M_+$ matches $p_i$ with $t_{i+1}$, with indices modulo 4. Along $M_+$ there is always an edge usable for $a$ followed immediately by one usable only for $c$. Suppose their respective rows are $p_i,p_{i+1}$.

- If $p_{i+1}$ can match $t_i$, exchange the slots of these two rows in $M_-$. Then $p_i$ gets $t_{i+1}$, usable for $a$, and the other two rows retain their original pairs usable for $b$. Both quotas are met.
- Otherwise $t_i>p_{i+1}+c\ge t_{i+2}$ because $p_{i+1}$ can match $t_{i+2}$ in $M_+$. Exchange the slots of these two rows in $M_+$. Then $p_i$ gets $t_{i+2}<t_i$, usable for $b$ since in $M_-$ it can match $t_i$ at deadline $b$. Row $p_{i+1}$ gets $t_{i+1}$, usable for $b$ in $M_-$. The other two rows still include an edge usable for $a$. Again both quotas are met.

Both exchanges preserve all pairs outside the cycle. This rules out cycles of length 4, 6, or 8 as the stated rounding obstruction. The argument gives a necessary condition for a counterexample. For longer cycles, failure of one exchange within a cycle still leaves other matchings that may yield a schedule.

More generally, with $q\ge2$ deadlines, remove the automatically satisfied quota for the largest deadline and take one quota as the objective. This leaves $q-2$ half-spaces. For every resulting vertex, the smallest face of $P$ containing it has dimension at most $q-2$. Two deadlines immediately give an integral optimum. With four deadlines an optimal fractional solution lies on a face of dimension at most two.

## 3. Eliminating all pairing variables with Hall's condition

It suffices to decide which deadline $d(p)$ each $p$ receives. Once assigned, the slot for $p$ need only be on or before $p+d(p)$. Write $F_X(s)=|\{v\in X:v\le s\}|$. A bijective pairing exists if and only if

$$
\#\{p\in A:p+d(p)\le s\}\ \le\ F_T(s)
\qquad(1\le s\le2n).
$$

Necessity follows by counting slots that must be used on or before $s$. Sufficiency is constructive. Sort by increasing $p+d(p)$ and match the $j$-th row to the $j$-th slot. If that slot were later than the row's due date, taking $s$ at that due date would violate the inequality.

Let $U_p$ indicate that $p$ receives the short deadline, and $W_p$ that $p$ receives the short or medium deadline. Use binary variables $U_p\le W_p$, impose $\sum_p U_p=x$ and $\sum_p W_p=x+y$, and set $U_p=0$ when $p>a$ and $W_p=0$ when $p>b$. First compute the left-side due count $F_A(s-c)$ with every row assigned $c$. Changing a row from $c$ to $b$ adds 1 on $p+b\le s<p+c$. Changing from $b$ to $a$ adds 1 on $p+a\le s<p+b$. Thus all pairing constraints become

$$
\sum_{s-b<p\le s-a} U_p + \sum_{s-c<p\le s-b} W_p
\ \le\ F_T(s)-F_A(s-c)\qquad(1\le s\le2n).
$$

This integer program has only $2n$ binary variables. Each affects one consecutive range of $s$ in the date inequalities. The two count equalities change the structure of the matrix. For example, deadlines $(15,18,20)$ and multiplicities $(5,3,10)$ give density 1 and $A=\{3,\ldots,20\}$. Taking the total short-task row and the rows for days 22 and 23, the submatrix in columns $U_5,U_8,W_4$ is

$$
\begin{pmatrix}1&1&0\\1&0&1\\0&1&1\end{pmatrix}.
$$

Its determinant is $-2$, so the full constraint matrix is not totally unimodular. The instance has an explicit integral schedule. This minor shows that a proof using total unimodularity requires another formulation or additional structure. [Schedule for this instance](combinatorics.md#4-an-infinite-schedulable-family-missed-by-all-three-rules)

## 4. Connections to existing graph-theoretic results

- Unrestricted-density 2-Visits and Position Matching are polynomially reducible to each other. In the forward direction, sort and preprocess as usual, construct the canonical reserved days from the deadlines, and use the remaining days as the target set. The reverse reduction encodes a general target set in the deadlines of additional tasks. It can add a deadline of 1 while retaining other tasks, producing density above 1. Thus these decision reductions do not establish universal schedulability at density at most 1. [ICALP 2026, Corollary 11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html) · [SODA 2026, Theorem 8](https://arxiv.org/pdf/2507.11681#page=18)
- Exact Matching on chain graphs has a deterministic polynomial-time algorithm for finding a perfect matching with exactly $k$ red edges. Its alternating cycles and chords are related to Section 2. We need to control both counts $E_a$ and $E_b$, so a theorem for one red-edge count does not directly give the required rounding. [El Maalouly, Haslebacher, and Wulf, STACS 2024](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2024.33)
- Budgeted matching can splice endpoint matchings into a near-optimal solution. Here the short-deadline quota can be expressed as the budget $u(E_c\setminus E_a)\le n-x$. The exchange in Section 2 must preserve a perfect matching and meet the integer threshold $x+y$ exactly. Even losing one edge usable for $b$ in an approximation can affect schedulability at the threshold. [Berger et al., Budgeted Matching and Budgeted Matroid Intersection via the Gasoline Puzzle](https://doi.org/10.1007/s10107-009-0307-4)
- For 2-Visits itself, ICALP 2026 reduced each input with a fixed number of deadlines to Exact Matching, giving a randomized polynomial-time decision algorithm. The density problem also requires a statement about the whole family of inputs, namely that every input of density at most 1 is schedulable. [ICALP 2026, Theorem 36 and Corollary 37](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## 5. Interval matrices and dual certificates for two-deadline blocks

Take equally sized sets of reserved days $P$ and slots $T$ with only deadlines $a<b$ in the block. Let $m$ be the required short-task count and assign $b$ to the remaining tasks. Initially give $b$ to every reserved day. If $p>b$ or some $H_s<0$ in the formula below, even the all-long assignment is infeasible. Assume both checks pass. Write $E=\{p\in P:p\le a\}$, take check dates $S=\{t-1:t\in T\}$, and set

$$
H_s=|\{t\in T:t\le s\}|-|\{p\in P:p+b\le s\}|,\qquad
I_s=E\cap(s-b,s-a].
$$

Changing $p$ to deadline $a$ increases the due count by one exactly on dates $p+a\le s<p+b$. Thus the required number of short tasks fits if and only if $m\le K$, where

$$
K=\max\left\{\sum_{p\in E}u_p\ \middle|\ 0\le u_p\le 1,\quad
          \sum_{p\in I_s}u_p\le H_s\quad(s\in S)\right\}.
$$

This linear program has an integral optimum. Sort the variables by increasing $p$. The ones in each row are consecutive, even after adding singleton upper bounds. An interval matrix is totally unimodular, and the right-hand side is integral. If an integral optimum uses more than $m$ short tasks, retain any $m$. Then match slots by the Hall condition in Section 3. [Fulkerson and Gross, Section 8](https://msp.org/pjm/1965/15-3/pjm-v15-n3-p11-p.pdf) · [Hoffman and Kruskal's integrality theorem](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/kruskalhoffman.pdf)

This maximum also has a purely combinatorial formula.

$$
K=\min_{J\subseteq S}\left(\sum_{s\in J} H_s+
       \left|E\setminus\bigcup_{s\in J}I_s\right|\right).
$$

Choosing date $s$ covers $I_s$ at cost $H_s$. Each remaining position can be covered individually at cost 1. Any cover gives an upper bound. Conversely, the dual LP requires each position to be covered at least once by date intervals and singletons combined. The transpose is also totally unimodular, so an integral dual optimum exists. Costs are nonnegative, and taking each interval or singleton at most once suffices, proving equality. Thus when $m$ short tasks cannot fit in a block, a cover of cost less than $m$ certifies why.

For example, take $P=(1,2,5,6)$, $T=(7,9,11,13)$, and $(a,b)=(6,8)$. Day 8 gives $I_8=\{1,2\}$ and $H_8=1$, and day 12 gives $I_{12}=\{5,6\}$ and $H_{12}=1$. Together they certify that at most two short tasks fit. Assign the short deadline to reserved days 1 and 5 and match the four rows to the four slots in order to attain 2.

The same criterion applies to four deadlines $d_1<d_2<d_3<d_4$ when the middle boundary has exactly one surplus reserved day. Suppose the first two classes have $Q$ tasks and exactly $Q+1$ rows are no later than $d_2$. In an integral solution exactly one such row $p$ must receive a long deadline $e\in\{d_3,d_4\}$. Branching on $(p,e)$ gives an exact decision procedure for a single instance with at most $2(Q+1)$ cases. Once chosen, fix that row to the latest slot no later than $p+e$, discarding the branch if none exists. If the original solution gave it an earlier slot, swap with the row holding the latest slot. The other row remains eligible under its original label. Remove the pair. The first $Q$ rows must receive the first two classes, and all later rows the last two. Swap inversions in the slots assigned to early and late rows. The early row gets an earlier date, and the late row has both a later reserved day and a longer deadline, so it can accept the early row's old slot. The remaining slots split in order into the corresponding two blocks. Check the formula once in each. This disjunctive criterion applies even above density 1. At density at most 1 a uniform proof guarantees a schedule. [Balas on disjunctive programming](https://epubs.siam.org/doi/10.1137/0606047) · [Density-one proof](../rounding/fractional_start.md#6-one-surplus-reserved-day-at-the-middle-boundary-for-four-deadlines)
