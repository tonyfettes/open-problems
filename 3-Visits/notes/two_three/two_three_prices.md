# All tight day prices and their row patterns for deadlines 2g and 3g

The [six-row retirement bound](two_three_decision.md) answers the early-retirement question at the end of this note, giving a schedule with $E=O((w+1)^2)$ in the tight count range.

Suppose both deadlines $2g,3g$ occur. In the fractional three-visit problem several visits to one task may fall on the same day. **Theorem.** The normalized nonnegative day prices for which the minimum three-visit costs of both classes simultaneously attain $1/(2g),1/(3g)$ are exactly the convex combinations of two price vectors. Divide the calendar into rows of $g$ days. On the first six rows the two daily prices are respectively
$$
 \frac1{6g}(1,1,1,1,1,1),\qquad
 \frac1{6g}(1,2,2,1,0,0).
$$
All later prices are zero. In particular, the importance of rows two and three follows from the deadline ratio itself.

**Necessity.** Use the [nonnegative interval decomposition of tight day prices](../anchors/phase_prices.md). Prices are supported on the first $6g$ days, and $p$ is the convolution of a length-$2g$ interval with a nonnegative sequence $q$. The total mass of $q$ is $1/(2g)$ and its first term is $p_1\ge1/(6g)$. The projection of $q$ modulo $3g$ is invariant under addition of $2g$. Thus residues $1,1+g,1+2g$ each have mass at least $1/(6g)$. This exhausts the mass of $q$. Thus $q$ can be nonzero only in positions congruent to 1 modulo $g$. Its convolution $p$ is constant on each row.

Let $P_j$ denote the per-day price in row $j$ multiplied by $g$. Tight phase identities across the residue classes give
$$
 P_1+P_3+P_5=P_2+P_4+P_6=1/2,\qquad
 P_1+P_4=P_2+P_5=P_3+P_6=1/3.
$$
The first-day lower bound and initial monotonicity for deadline $3g$ give $1/6\le P_1\le P_2\le P_3$. Since $P_1+P_3-P_2=1/6$, we get $P_1=1/6,P_2=P_3$. Thus the full solution set is $(1/6,y,y,1/6,1/3-y,1/3-y)$ with $1/6\le y\le1/3$.

**Sufficiency.** The uniform price works because all three short visits and at least two long visits must occur by the end of row six. For the other endpoint use integer row weights $1,2,2,1,0,0$. A short task starting in row two earns 2, then visits again by row four for at least 1 more. If it starts in row one, a second visit in row two or three brings its total to 3. If it stays in row one, the third visit is by row three, again bringing the total to 3. A long task starting in row two or three earns 2 immediately. Starting in row one it visits again by row four, also earning at least 2. The standard equally spaced phases attain the respective minima. Thus the entire convex segment works.

For $g=1,\ldots,7$, nonnegative prices were also assigned to the first $9g$ actual days. All admissible weak triples were enumerated for both deadlines, requiring the prices to meet both tight lower bounds while lying outside the segment. Z3 returned unsatisfiable for all seven rational linear arithmetic problems.

## Visits attaining equality at both prices

Number the rows from one. At both endpoint prices a task pays exactly the minimum if and only if its row indices have one of the following patterns, with the actual dates still meeting its deadline.

| Deadline | Visit rows |
|---|---|
| $2g$ | $111,135,245,246$ |
| $3g$ | $147,257,258,357,358,367,368,369$ |

Enumerate the table directly by requiring the first row and successive row increments to be at most 2 or 3 as appropriate. In a schedule of density exactly 1 the $a$ short and $b$ long tasks satisfy $3a+2b=6g$. At each endpoint price the total cost required equals all available price. Thus every task must follow a listed pattern and the first six rows must be full.

There is also a counting identity. Let $E$ count short tasks with all three visits in row one, $V$ count short tasks of pattern $245$, and $Z$ count long tasks starting in row three and visiting again in row five. Then
$$
 V+Z=3E.
$$
Give the first six rows coefficients $(-1,-2,-1,1,2,1)$ and later rows zero. Since the six rows are full the total is zero. Counting by pattern, $111$ contributes $-3$, each of $245,357,358$ contributes $+1$, and every other pattern contributes zero.

## Bounded exceptions under deadline offsets

Now allow deadlines in $2g\pm w,3g\pm w$ with $1\le w<g$. Suppose $T=3a+2b\ge6g-uw$ and $u\ge0$. **In every feasible schedule at most $(2u+84)w$ tasks fall outside the table, and $|V+Z-3E|=O((u+1)w)$.** Here $E,V,Z$ count only tasks in the table. This is a necessary condition on a schedule.

Mark tasks whose first visit row or a successive row increment exceeds its standard bound. For deadline $pg+s$, $p\in\{2,3\}$, $s\le w$, such a visit must be in the first $w$ days of its row. For a gap spanning $p+1$ rows with target column $x$, the gap is at least $pg+x$. The same argument applies to the first visit. All visits occur by $3(3g+w)\le12g$, so the marked count satisfies $M\le12w$.

For unmarked tasks both integer row weights give a lower bound of $p'=3$ for a short task and $p'=2$ for a long task. At either price total capacity is $6g$, and a marked task can lose at most 3 units from its lower bound. Thus unmarked tasks exceed their minimum price by at most $6g-T+3M\le uw+3M$ in total. An unmarked task outside the table exceeds the bound by at least one at one of the two prices. This gives at most $M+2(uw+3M)\le(2u+84)w$ tasks outside the table. The first six rows likewise have at most $6g-T+3M$ empty cells. Apply coefficients $(-1,-2,-1,1,2,1)$ again. Each task outside the table contributes absolute value at most 6 and each empty cell at most 2, giving the claimed identity with error.

At density at most one, if $T\le 6(g-w)-7$ there is already a slack periodic schedule. In subcalendars modulo $g-w$ assign two short tasks or three long tasks to each, requiring at most $(T+7)/6$ subcalendars. The respective periods $2(g-w),3(g-w)$ meet the deadlines. Thus in the remaining cases with both bands variable we may take $u=13$. The difficulty is to choose actual dates for tasks in the table so that both classes meet their column displacement bounds.

## Only one potentially unbounded count in a column scan of the first six rows

In the tight count range assume $E\le K$. Mark all tasks outside the table and those of patterns $111,245,357,358$. The total marked count is $O(K+w)$, since $V+Z=3E+O(w)$. The remaining short tasks use $135$ or $246$ in the first six rows and long tasks use a pair from $14,25,36$ with the third visit later. Subdivide by actual deadline and row pattern into $O(w+1)$ types.

For a type and a pair of rows to be matched, let $D(x)$ be the target count in the first $x$ columns minus the source count in the first $x$ columns. A legal match moves right by at most $w$ columns, so $D(x)\ge-w$. Give successive links of $135$ weights $1,2$, those of $246$ weights $2,1$ and long-task links $14,25,36$ weights $1,2,1$ respectively. The weighted sum of $D(x)$ over all links is exactly the dot product of the six ordinary row-prefix counts with $(-1,-2,-1,1,2,1)$. For example $135$ contributes $-A_1-A_3+2A_5$. Each row prefix contains $x$ cells and the six coefficients sum to zero. Marked visits and empty days total $O(K+w)$, so the absolute dot product is also $O(K+w)$. The individual lower bounds now give
$$
 -w\le D(x)\le O(K+w^2+1)
$$
for every link and every column. Thus for fixed $w,K$ it takes only finitely many count states to check all ordinary order-preserving matches column by column in the first six rows. Can one always choose a schedule in which at most $O_w(1)$ short tasks retire in row one? The identity alone allows $E$ to grow with $g$.
