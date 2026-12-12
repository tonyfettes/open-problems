# Exact multiplicities with one day of deviation in each of two deadline bands

**Theorem.** Fix integers $g\ge1$ and $0\le m\le g$, and put $r=g-m$. Let $m$ short tasks have deadlines in $\{g-1,g,g+1\}$ and exactly $2r$ long tasks have deadlines in $\{2g-1,2g,2g+1\}$. Use only positive deadlines. If density is at most $1$, all tasks admit a legal 3-Visits schedule. Each of the six deadline classes may be empty, including the short class with deadline exactly $g$.

We give a construction below. Coverage of the choices of end blocks uses a quantifier-free linear integer arithmetic check with unbounded integer parameter $g$ and unbounded multiplicities. Small cases are checked directly. Run `python3 -B scripts/calendars/check_binary_harmonic_exact.py` with the Z3 command-line executable installed to reproduce the checks. [Full construction and checker](../../scripts/calendars/check_binary_harmonic_exact.py)

## Positions in the first three blocks

Put the $r$ long tasks with largest deadlines in $A$ and the remaining $r$ in $B$. Use $g$ symbols. The first $m$ denote real short tasks. The other $r$ each denote one $A$ task and are called virtual symbols. Construct three rows, each a permutation of these $g$ symbols. Virtual symbols in rows one and three visit their respective $A$ tasks. Virtual positions in row two visit $B$. Write the short-task offset as $s=d-g$ and the long-task offset as $s=d-2g$, both taking values $-1,0,1$. For real symbols each of the two successive increases in column number must be at most $s$. For virtual symbols the total increase from row one to row three must be at most $s$.

Write the $B$ tasks of row two in order as list $B'$, and the $A$ tasks of row three in order as $A'$. After the three rows append $B',A',B'$. Every task now receives exactly three visits. Each $A$ task has final gap at most $g+r=2g-m$, and each $B$ task has final gap $2r$. It suffices to consider $m\ge2,r\ge1$. If $r=0$ or $m\le1$, all but at most one deadline are at least the total number of tasks minus one, so the existing theorem applies. [Second-smallest-deadline construction](../fixed_count/second_minimum.md)

This schedule has two further boundary conditions.

1. The last entry of row one must be virtual or a real symbol with nonnegative offset. This ensures timely first visits for the short tasks.
2. Each leading virtual position in row two and the last cell of that row, if virtual, needs a task with deadline at least $2g$ from $B$. Indeed, if virtual position $j$ in row two lies in column $x$, its first return gap is $2g+j-x$, so only $x=j$ requires a deadline of at least $2g$. The first visit occurs on day $g+x$ and only the case $x=g$ needs deadline $2g$. Assignment is possible if the number of such positions is at most the number of qualifying tasks in $B$.

## Permuting the middle segment

Count real symbols with negative, zero and positive offsets as $(q,z,p)$ and virtual symbols as $(c,v,t)$. For any count vector of this form, define
$$
N=2(p-q)+t-c.
$$
In a middle segment bounded by other blocks on both sides, only the column increases matter. If $N>0$, three rows can always be constructed. This also holds when $N=0$ and any of $p>q$, $p=0$ or $q=0$ holds.

Let $S,P$ denote real symbols of negative and positive offset and $Y,X$ virtual symbols of negative and positive offset, respectively. First cancel each available pair $X,Y$ with local row orders $XY,XY,YX$. Zero-offset symbols can stay fixed. For one extra $S$, use two $X$ symbols in the orders $X_1X_2S, X_1SX_2, SX_1X_2$. One extra $P$ can pay for two $Y$ symbols using $P Y_1Y_2, Y_1P Y_2, Y_1Y_2 P$, or for just one or zero.

When $p,q>0$, form $k=\min(p,q)$ pairs $(P_i,S_i)$ and choose a positive-offset symbol $G$. If $p>q$, use an extra real $P$ as $G$. Otherwise use one $X$. Write $P_0=G$. The basic alternating arrangement is

```text
G     (P₁ S₁) ... (Pₖ Sₖ)
G     (S₁ P₁) ... (Sₖ Pₖ)
(S₁ P₀) (S₂ P₁) ... (Sₖ Pₖ₋₁)  Pₖ
```

Each $S_i$ moves one place left twice, and $G$ moves right only on the second step. If $G$ is a real $P$, it can also pay for one $Y$ by inserting that symbol after $G$ in row one and before the entire arrangement in rows two and three. For either choice of $G$ the arrangement can pay for one more $Y$ by appending it in rows one and two and inserting it before the last $P_k$ in row three.

These arrangements provide exactly the capacities claimed above. After pairing opposite virtual symbols, if $p>q>0$ then at most $2(p-q)$ negative virtual symbols remain. The alternating arrangement can pay for two, and the other $p-q-1$ positive real symbols can pay for two each. If $q\ge p>0$, the hypothesis $N>0$ supplies enough $X$ to select $G$ and to give each of the remaining $q-p$ copies of $S$ two copies of $X$. If either real sign class is empty, only the individual $S$ or $P$ arrangements are needed and $N\ge0$ suffices.

## Finite coverage by end blocks

Let $b$ count the tasks in $B$ with nonnegative offset. Ordinary left and right blocks each contain at most three symbols. The program enumerates the ordered types and the permutations in rows two and three and checks column increases symbol by symbol. A left block contains at least one real symbol and records the number of leading virtual symbols in row two. A right block checks the first visit at the end of row one and records whether row two ends in a virtual symbol. The sum is the number of qualifying $B$ tasks needed at the boundary. For fixed type counts it suffices to retain a block minimizing this number.

As an alternative to two ordinary end blocks, one end may use the alternating arrangement above. As a left block its second row starts with $0$ or $1$ virtual symbols, computed directly from $G$ and the optional leading $Y$. As a right block it must include a trailing $Y$, which makes the final cell of row one feasible and uses one qualifying $B$ at the end of row two. These arrangements can be extended arbitrarily starting from one pair $(P,S)$. First deduct the multiplicities for both end blocks, provisionally counting one pair in an alternating block. Provided the remaining counts satisfy $N\ge0$, put every remaining pair $P,S$ into that block. This preserves $N$ and leaves the actual middle segment with at least one real sign class empty, allowing the preceding construction.

Thus each coverage rule compares the six available multiplicities, $b$ and the value of $N$ after subtracting the end blocks. For two ordinary blocks also check the additional conditions when $N=0$. Among rules with identical required counts and the same slack condition retain one minimizing the requirement on $b$. This gives 570 rules. The program stores the permutations for each rule and can generate the schedule directly.

Let the counts of long tasks with offsets $-1,0,1$ be $l_-,l_0,l_+$. Selecting the largest half for $A$ gives
$$
c=\max(0,l_- -r),\quad t=\min(r,l_+),\quad v=r-c-t,\quad b=\max(0,r-l_-).
$$
To prove coverage of unit-density inputs, put $E=4(p-q)+l_+-l_-$. Apply to the density inequality the identity
$1/(h+s)=1/h-s/h^2+s^2/[h^2(h+s)]$ and use $m/g+2r/(2g)=1$ to obtain
$$
E\ \ge\ 4\left(\frac q{g-1}+\frac p{g+1}\right)
             +\frac{l_-}{2g-1}+\frac{l_+}{2g+1}.
$$
Whenever any offset is nonzero, the integer satisfies $E\ge1$. In particular, for each constant $e=1,2,3,4$, the case $E=e$ satisfies the necessary linear condition
$$
 2e(g+1)\ge 8(p+q)+l_-+l_+.
$$
For integer multiplicities with $g\ge10$ the checker imposes these constraints together with $m=q+z+p$, $r=g-m$ and $l_-+l_0+l_+=2r$, and requires every rule to fail. After excluding the three explicit cases below, Z3 reports unsatisfiability. Every sufficiently large instance satisfying density therefore has a construction. For $1\le g\le10$, all 10,406 multiplicity vectors satisfying density are enumerated directly and the generated schedules verified day by day.

The linear check handles the following cases separately. For just two deadlines, use the two-class virtual clock. When all real and long-task offsets are nonnegative, use the same construction at baseline deadlines $g$ and $2g$. [Two-deadline virtual clock](../fixed_count/upper_deadline.md)

The final family has $r=1,z=0,p=q+1$ and the two long-task offsets $-1,+1$. Here $q\ge1$. Let $V$ be the virtual symbol with offset $+1$ and let the positive real symbols be $P_0,\ldots,P_q$. Take three rows

```text
P₀ (P₁ S₁) ... (Pq₋₁ Sq₋₁)  V Sq Pq
P₀ (S₁ P₁) ... (Sq₋₁ Pq₋₁)  Sq V Pq
(S₁ P₀) (S₂ P₁) ... (Sq Pq₋₁)  V Pq
```

with final column fixed at $P_q$. Each $S_i$ moves left one place twice, and each positive real symbol moves right at most one per step. Symbol $V$ moves right one place overall from row one to row three. Its row-two position is between two real symbols. Both boundary conditions hold, completing the proof.
