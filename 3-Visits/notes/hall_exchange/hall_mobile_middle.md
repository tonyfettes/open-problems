# Moving middle visits at a positive missing-row count

Original base [d32ff86](https://github.com/tonyfettes/pinwheel-scheduling/commit/d32ff86d06a3994cf523b48382ce01055c8d4875).

## Result

This note treats the two remaining cases of [the positive lower bound, Section 1](hall_positive_floor.md) for actual direct tightening starts with the least long deadline attained at $2a$. The general endpoint remains open. The proof below is independent of the earlier reduction.

Let $X$ be the unique shortest task, with deadline $a\ge5$. The other integer deadlines have minimum $D=2a$. Assume
$$
 n>D,\qquad k=n+1-D\ge2,\qquad 1/a+\sum_{i\ne X}1/d_i\le1 .
$$
Start with a compact schedule using each day once on $[1,3n]$ in which $X$ needs exactly $a+1$ and every other triple is legal. Legality means that each successive wait from day zero is at most the row deadline. Use the [direct initialization and moves](hall_vacancy_transport.md) for the [minimum tightening](hall_minimum_step.md). Delete the last visit $h_0$ of $X$. For the exceptional first pair $(a+1,D+2)$ also exchange day $a+1$ of $X$ with day $a$ of a long row. This delays a visit through its deadline. The resulting pair is $(a,D+2)$. This specifies which initialization is covered when the chronological anchor rule makes a different choice.

Write $x<y$ for the retained pair, $\delta=\mathbf1_{y>D}$, and $q_0=h_0-D$. A missing long row has no visit through $D$. Assume a tail hole $q_0>0$ and the **floor** $t=k-\delta$ missing rows. Every other long row has exactly one prefix visit, since there are $D-2+\delta$ such rows and as many available dates in $[1,D]$. Put
$$
 B=\#\{i\text{ initially missing}: d_i<h_0\}.
$$

**Theorem.** There is a completion by full-row swaps and moves to the hole, with one strict transfer from $X$ and no equal transfers before insertion, in either of the following ranges.

* $B+\delta\le1$,
* $B+\delta\le2$ and either $q_0\le7$ or $a=5$.

In particular this covers **all such starts at $a=5,n=11$**, with $t=2$ or $t=1$. For $k=2$ the bound $B+\delta\le2$ is automatic. At larger parameters Sections 3–5 give additional sufficient conditions and a residual matching test. The proof uses the actual early hole. It makes no assertion about later states of an arbitrary induction with the same missing count.

## 1. Taking a prefix visit

Write $e_i=d_i-D$. Since there are $D+k-2$ long rows, density is equivalent to $\sum_{i\ne X}e_i/d_i\ge k$. For the initial represented and missing sets $R_0,M_0$ this says
$$
 \sum_{i\in R_0}e_i/d_i\ \ge\ \delta+\sum_{i\in M_0}D/d_i.       \tag{1}
$$
If $\delta=1$, at least two represented rows have $e_i\ge1$, and at least one has $e_i\ge2$. Indeed one positive term contributes less than one, and $D-1$ terms of at most $1/(D+1)$ also fall short.

Call a represented row a donor if its prefix first completes $X$. We select a donor $J$ and, when $\delta=1$, a different represented row $F$ that can replace its first by $y$. Call a tail date early if it is strictly before the current hole.

* **Both retained dates in the prefix.** We have $q_0\le y-a+1\le a+1$. There are at least $a$ donors. For a legal first pair $y\ge a$ and any prefix date outside the pair works. For a gap $y=x+a+1$ use $[x+1,x+a]$, and for $x=a+1$ use $[1,a]$. Prefer a donor with no early middle. If impossible, all $a$ early slots are donor middles. Choose the donor with latest middle.
* **$x=a+1,y=D+1$.** Use the $a$ donors in $[1,a]$ with the same preference. Here $q_0\le a+2$. If all donor middles are early, they fill offsets $2,\ldots,a+1$, since $y$ occupies offset 1. Choose any $F\ne J$ with $e_F\ge1$.
* **$x=a,y=D+j$, $j=1,2$.** Choose $F$ with earliest middle among rows with $e_F\ge j$. Every first in $[a+j,D]$ is a donor. Since $q_0\le a+j+1$, at least $a-j-1\ge2$ of these firsts are at least $q_0$ even after excluding $F$. Take two such rows, and let $J$ have the later middle. If it is early, move the other middle to $h_0$ first. Its prefix first reaches $h_0$, and the last gap shrinks or the old last lies between the new endpoints. Now $J$ has no early visit.

Take the prefix first of $J$ into $X$, the sole transfer. When $\delta=1$, exchange $y$ with the first of $F$. This moves a short last earlier and delays a long visit through its deadline. Add $F$ to the missing set. Write $M$ for the resulting $k$ missing rows and $R$ for the other $D-2$ long rows **including** $J$, which retains its tail pair. Compress $X$ to $(1,2,3)$ by repeatedly exchanging its last with the earliest prefix date outside $X$ while earlier. This only delays long firsts. The full rows of $R$ now have firsts $4,\ldots,D$.

## 2. Cleaning the interval before the hole

Whenever a full row repeats in the early tail, move its rightmost early visit to the hole. Its predecessor is in the tail and $q_0\le a+3\le D$. Whenever an early first of a missing row can be delayed to the hole through its deadline, do that as well. Repeat until neither applies. Each move strictly decreases the hole. A represented row only moves its last in this cleanup.

Write the new hole as $D+q$. The offsets $1,\ldots,q-1$ hold distinct rows. Let $p$ of them be in $M$. These are firsts with $e_i<q$, hence $p\le B+\delta\le2$. If $J$ occurs, it occurs once and
$$
 p\le1,\qquad u_J\ge p+2                                     \tag{2}
$$
for its middle offset $u_J$. Indeed the only possibilities are the two all-donor cases of Section 1. No original missing row was early in either case, and only $F$ can have joined them.

Keep as a reference the prefix firsts of $R$ immediately before the transfer, including the donated first. They still reach the respective middles at this point, since those middles did not change after the transfer.

## 3. Moving the hole left through middle visits

For $0\le b<q$ let $N(b)=\#\{i\in M:e_i\le b\}$. Each counted row starts in the first $b$ offsets. Thus $N(b)\le b$. Set
$$
 c=1+\max\{b<q:N(b)=b\}.
$$
Then $1\le c\le\min(q,p+1)$. The first $c-1$ offsets are all occupied by the counted missing rows. Call a row of $R$ eligible if $e_i\ge c$. There is at least one, since now
$$
 \sum_{i\in R} e_i/d_i\ge\sum_{i\in M}D/d_i.                  \tag{3}
$$
If $c>1$, the right side is at least $(c-1)D/(D+c-1)$, strictly above the maximum for $D-2$ rows of excess at most $c-1$. For $c=1$ use positivity.

**Optional direct release.** If an eligible $H$ has middle through $d_H$, give it the present hole in place of its prefix first, or insert there if $H=J$. Its old middle can start the row. Earlier insertion splits a wait and a new last gap is at most $q$. Go directly to Section 4 without the shift. The checker uses this shortcut only when $p=2$ and no eligible row lies outside the early tail.

If skipping direct release, from a hole at offset $w>c$ move any qualifying earlier tail visit into it. A missing first qualifies when $e_i\ge w$. A represented middle on a full row with current first $f_i$ qualifies when $f_i+e_i\ge w$. These are actual legal moves since the next visit is beyond the old hole. Never move $J$.

For $w\ge4$ at most $w-4$ full represented middles fail the test, by distinct firsts at least 4. The missing rows and $J$ together account for at most two more failures by (2). This leaves a move among $w-1$ slots. For $w=2,3$ no full represented middle fails. If $J$ occurs before $w$, (2) gives $p+1\le w-2$. Otherwise $N(w-1)\le w-2$ by the definition of $c$. No move uses the first $c-1$ slots. Hence we reach $D+c$.

## 4. The final prefix assignment

Before releasing a prefix first, write $s_i$ for the current middle of each $i\in R$ (the earlier retained visit on $J$), and $L_i=s_i-d_i$. In the shifted case choose an eligible $H$ maximizing $L_H$. Give it $D+c$ in place of its prefix first. This delays a first through its deadline. If $H=J$, simply insert and finish.

For either release, match the rows in $R\setminus\{H\}$ to $4,\ldots,D$ with firsts at least $L_i$. The exact test is
$$
                L_{(j)}\le j+3\quad(1\le j\le D-3),            \tag{4}
$$
in increasing order of the remaining bounds. Removing the largest eligible bound is optimal for this test. Given the sorted target assignment, move to the prefix hole the first of the row targeted there, until that row is $J$, then insert. This follows the alternating path from the free slot. Other cycles can be left alone. No deficient visit moves.

For direct release the reference firsts after deleting $H$ already pay for the bounds and their sorted dates are at most $j+3$. In the shifted case this still proves the test at cutoffs $l=j+3\ge q$, since each changed bound is at most $q$. At $4\le l<q$, count the first $l$ tail offsets just after shifting, before installing $H$. There is one hole, at most $p$ missing firsts and distinct represented middles elsewhere. Each such middle gives $L_i\le l$. We need $l-3$ of them after omitting $H$. This follows if **$p\le1$** or **an eligible row was outside the early tail**. In the latter case test deletion of that row first, then use optimality.

For $p=2$ there are $D+1-q$ represented rows outside the early tail. Without an eligible one, their reference firsts must be at least $q+2-c$. This is impossible if $c=1$, and also if $c=2,\delta=0$ because $y\ge q$ is excluded. When $c=3,\delta=0$ one needs $x\le q-2$ to fit, forcing a gap pair and $q=q_0=x+2$ by Section 1.

## 5. A density bound for two early missing rows

Suppose $p=2$ with neither direct release nor an eligible outside row. Every outside row has $e_i\le c-1$. Each early represented row at offset $u$ has $e_i\le u-1$, since $u\ge c$ and otherwise direct release works.

If $q\le7$, at most four represented middles are early, with largest possible offsets $3,4,5,6$ for four. Thus the excesses are bounded in sorted order by $2,3,4,5$ and $D-6$ copies of $c-1$. At least one actual excess is zero, since $D$ is attained and every missing row starts after $D$. We can drop one copy of the smallest bound $c-1$. The $c-1$ forced missing rows and the other $3-c$ early missing rows in (3) would give
$$
 (c-1)\frac D{D+c-1}+(3-c)\frac D{D+6}
 \ \le\ \sum_{j=2}^5\frac j{D+j}+(D-7)\frac{c-1}{D+c-1}.
$$
The sum is strictly below $14/(D+2)$. For $c=3$ this is already a contradiction. For $c=1,2$ use $14/(D+2)\le2D/(D+6)$ and $14/(D+2)-7/(D+1)\le D/(D+6)$ respectively, both valid for $D\ge10$.

For $a=5$ only $q=q_0=8$ remains. This requires $y=D+2$. No decrease of the hole has occurred. If any initial represented row of excess at least 2 had an early middle, $F$ would have one, and after receiving $y$ would force a decrease by repetition. Hence every early represented row has excess at most 1. For $c\le2$ all of $R$ then contributes less than one, whereas the two early missing rows contribute at least $2D/(D+7)>1$ on the right of (3). For $c=3$ every excess in $R$ is at most 2 and two missing rows have excess at most 2, again contradicting (3). This proves the theorem.

For longer windows with two early missing rows, (4) is still a sufficient check after the shift. If it fails, it only obstructs that assignment procedure. The remaining question is whether another choice of middle moves always permits (4).

**The two shortcuts can both fail at $q=8$.** Take $a=7,n=15$ and the following relaxed triples with their tightened deadlines.

| Rows | Deadline |
|---|---:|
| $X=(6,14,22)$ | 7 |
| $(3,17,30)$ | 14 |
| $(1,18,35),(2,19,36),(4,20,37),(5,21,38)$ | $17,18,19,20$ respectively |
| $(f,f+16,f+32)$ for $7\le f\le13$ | 16 |
| $(15,31,33),(16,32,34)$ | 16 |

Density is $1617821/1627920$. Donate day 7 and compress. Here $p=2,c=3$ and the eligible rows all have early middles exactly one day beyond their deadlines. Move 18 to 22 and 17 to 18. The largest eligible bound is now 5 on the row with middle 22. After its deletion the sorted bounds are $1,1,1,4,7,8,\ldots,13$, satisfying (4). Thus the two shortcuts alone have a real boundary at 7. This example still admits the repair.

## 6. A middle date really must move

Take $a=5,n=11$, relaxed $X=(6,10,16)$, and rows $(i,10+i,20+i)$ for $i=1,2,3,4,5,7,8,9$. Give the first deadline 10 and the other seven deadline 11. Add $(20,26,30)$ and $(31,32,33)$ with deadlines 30 and 33. The density after tightening is exactly one and $t=k=2$.

If each original represented middle date stays on its row, days 11 through 15 are occupied. Each represented deadline is at most 11, and day 11 already belongs to the deadline-10 row. Hence all eight represented firsts must be through 10. All three short visits must also be through 10 since the last is at most 15. Eleven visits cannot fit. This argument allows arbitrary changes to the remaining dates.

Instead let $X$ take day 2. Swap 10 with 1, then 6 with 3. Now $X=(1,2,3)$ and the row formerly starting at 1 holds $(10,11,21)$. Move 11 to 16 and insert 11 on the donor, giving $(11,12,22)$. Only one represented middle changed, and all represented lasts stayed fixed.

## 7. Reproduction

Run the [checker](../../scripts/hall_exchange/check_hall_mobile_middle.py) from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_mobile_middle.py
~~~

| $(a,k)$ | Relaxed short triples | Retained runs | Skipped constructions | $\delta=0$ | $\delta=1$ | $c=1,2,3$ |
|---|---:|---:|---:|---:|---:|---:|
| $(5,2)$ | 73 | 380 | 138 | 339 | 41 | 238, 107, 35 |
| $(6,3)$ | 97 | 705 | 371 | 637 | 68 | 464, 189, 52 |

The two families enumerate the three short waits with maximum $a+1$ and a tail hole. They use up to $2-\delta$ specified missing phases $(D+u,2D+u,3D+u)$ whose firsts precede the hole, additional missing triples at the end, two orders of prefix firsts and one rule for setting deadlines. Skips lack a compatible represented deadline $D$ or a density-feasible assignment under that rule. The projections cover only these specified families. They include 860 represented middle moves in the shift.

Four further replays check Section 6, a direct release with $c=3$, the exceptional $a=5,q=8$ case and the $a=7,q=8$ example. This gives 1,089 constructive replays. A separate rational check compares the two sides of (3) for 880 choices of even $10\le D\le40$, $3\le q\le7$, two missing offsets and compatible forced initial offsets, using the individual excess bounds in Section 5. The checker verifies all 125 legal short triples for the obstruction, checks the relaxed inputs with the minimum-step checker, tests rational density and every elementary move, and independently replays the chronological words. These finite checks are separate from the argument above.
