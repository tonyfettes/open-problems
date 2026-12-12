# Explicit absorption at the sparse centers $3/2$ and $3$

Let $m,A,C$ count the ordinary, middle and late tasks, respectively. Write $q=A+C$, $T_0=3m+2A+C$, and $g=T_0/3$, which need not be integral. Suppose their deadlines differ from $g,3g/2,3g$, respectively, by at most $W_0$. There are $s$ further tasks with deadlines at least $cg$, where $0<c\le1$. All true deadlines are positive integers.

**Theorem.** Put
$$
 \lambda=10^{-12}c,\qquad \eta=10^{-10}\lambda^2.
$$
The following finite conditions guarantee a three-visit schedule at total reciprocal density at most one:
$$
 q\ge100,\qquad W_0+q+s+2\le\eta g,\qquad s\le\eta\max(A,C).
 \tag{1}
$$
The further tasks may have different deadlines, with no upper bound. The scale, widths and counts in (1) are inputs. In particular no bound on $sW_0/g$ is required.

We use the three ordinary rows and endpoint packets of the [sparse slow-pair construction](../sparse_bands/sparse_slow_pair.md#rows-and-exceptional-columns). The estimates below specify their sizes. When $A\ge C$, tables sharing the same local column move together. The width they need depends on the deficits of the helpers actually used. The [calendar checker](../../scripts/calendars/check_sparse_slow_pair.py) replays the grouped columns in (4), the displaced guards and the tail dates at both parities of the row length.

## Fixed charge and the available ordinary displacements

Choose $L=\lceil\lambda g\rceil$ before classifying any further deadline. From $T_0$ iterate the integer map
$$
 t\longmapsto T_0+\sum_e\min(3,\lfloor(t+L)/e\rfloor).
$$
It is nondecreasing and maps $[T_0,T_0+3s]$ into itself. It reaches a fixed point $T$. Define $j_e=\min(3,\lfloor(T+L)/e\rfloor)$, $h=\lceil T/3\rceil$, and $\delta=h-T/3\in\{0,1/3,2/3\}$. In particular $g\le h\le g+s+1$.

If $j_e>0$ and $j_e e\ge T$, transfer this task to the group of weight $j_e$, where the ordinary, middle and late weights are $3,2,1$. Then $T\le j_e e\le T+L$. For every remaining further task $1/e\ge j_e/(3h)$, and if $j_e<3$ then $(j_e+1)e>T+L$. The sum of all enlarged group weights and all remaining charges is exactly $T$.

Let $x,y,z$ be the enlarged groups' offsets from $h,3h/2,3h$. Every original offset has absolute value at most $V=\lceil W_0+3s+5\rceil$. A transferred offset lies between $-2$ and $L$. Thus **all negative offsets** have magnitude at most $V$, all absolute offsets are at most $W=\max(V,L)\le2\lambda g$, and $V\le6\eta g$. Tangency of $1/d$ at the three nominal deadlines and the preceding charge inequality give
$$
             \sum x+\tfrac49\sum y+\tfrac19\sum z\ge-\delta h.       \tag{2}
$$
Indeed the nominal enlarged density, including the residual charges, is $T/(3h)$.

Choose the largest positive integer $k$ for which one group has $20k$ offsets at least $20k$. Use that group as the endpoint source. If there is none set $k=1$ and use the fallback endpoint. Since at most $s$ offsets exceed $V$, $k\le V+s+1\le8\eta g$. Cap each offset at $40k$, denoting capped offsets by hats. In each group fewer than $20(k+1)\le40k$ entries exceed the cap. The loss in (2) is at most $120kW$. Write $M$ for the enlarged ordinary count. We have $M\ge m\ge(1-\eta)h-\eta h$, the total number of labels is at most $(1+\eta)g$, and there are at most $q+s$ enlarged nonordinary labels. Hence
$$
 \sum\hat x\ge-\tfrac23h-120kW-40k(q+s),\qquad
 \sum_{\rm ordinary}(\hat x+k)\ge kh/4.                             \tag{3}
$$
The total weighted positive part after clipping is at most $80kh$. By (2) the total weighted negative part is at most $82kh$. In particular the ordinary negative magnitudes sum to at most $82kh$, the middle ones to at most $185kh$.

Put $u=\max(1,\lfloor k/4\rfloor)$. At least $h/200$ enlarged ordinary labels have $x\ge u-k$. In fact, if $b$ qualify and $v=k-u+1$, integrality gives $\sum\hat x\le40kb-v(M-b)$. For $k=1$, substitute $v=1$ in (3). For $k\ge2$, use $v\ge3k/4$, $M\ge0.99h$, $2/3\le k/3$, and $120W+40(q+s)<10^{-8}h$. Both yield the claimed count. Such a guard can move right by $u$ ranks per step, since the base stride is $h-k$.

## Fixed cells, endpoint packets and the tail

In a source reserve the final $3k$ active columns, using $3k$ qualifying ordinary labels, $3k$ triples of qualifying middles, or $3k$ triples of qualifying lates. In fallback reserve two full middle triples if $A\ge C$, or two full late triples otherwise. These are available even for $s=0$, since the chosen original group has at least 50 labels. Select these endpoint labels before selecting any further helpers.

Let $t$ be the number of remaining middle triples set aside after assigning all helpers. Retire $t+k$ ordinary labels on the first $3(t+k)$ dates. The $3t$ middles follow each active row, in the same order. They start by $h+2k+3t$ and return after $h-k$. Use the usual two columns for each designated middle triple, one for each full late triple, and $\lceil(2r+v)/3\rceil$ for the leftover $0\le r,v\le2$ middles and lates. Pair residual middles with lates while possible. Each such pair occupies one column, each remaining middle one column, and up to two leftover lates share a column. The additional cells allocated below all have total weight three per active column, including their further label's charge. Thus each active row has length $h-3t-k$, and its last date is $h+2k,2h+k,3h$ in order. The common stride between equal ranks is $h-k$. Every outstanding visit after the last set-aside middle is for a nonordinary or further task. Give them consecutive tail dates in the order of visits to each label. The tail ends by $3h+6(q+s)$, since $3t\le q+s$ and each of these labels needs at most three more days.

The following concrete placements specify the ordinary first-visit protection used below. Identify a rank in any active row by what its date would be in row one (subtract zero, $h-k$ or $2(h-k)$ from its actual date).

* Place the full late triples and residue packets outside the endpoint in consecutive stationary columns starting at $\lfloor3h/4\rfloor$. A late triple puts its three first dates in three different rows. A mixed column supplies rows one and two plus a tail date to its middle, and row three plus two tail dates to its late. A single middle can take all three rows. All the deadlines hold: the largest mixed middle wait is at most $5h/4+10(q+s+k+1)$, and the largest late wait at most $11h/4+10(q+s+k+1)$. These are below $3h/2-V$ and $3h-V$.
* In a middle source the $i$-th endpoint triple, $1\le i\le3k$, has columns with first dates $l_1=\lfloor h/2\rfloor+i$, $b_1=h-k+i$. Use $(l_1,b_2,\mathrm{tail}), (b_1,l_3,\mathrm{tail}), (l_2,b_3,\mathrm{tail})$, where the columns remain stationary. Its tight waits are at most $3h/2+3k+1$. In a late source every first visit is by $3h$. All the source tail waits in these two cases are at most $2h+10(q+s+k+1)$ for lates and $h+10(q+s+k+1)$ for middles. The source thresholds cover the tight waits. An ordinary source starts by $h+2k$ and returns after $h-k$. Immediately before the $3k$ endpoint columns put $V+3k+3$ stationary guards with $x\ge u-k$. Their latest first date is $h-k$.
* In fallback $k=1$. Put $R=10(V+q+s+2)$. Use the terminal orders $GUV,UGV,UVG$ with $12R$ nonnegative ordinary guards $G$ and two endpoint packets $U,V$. The guards start by $h$ and move at most one rank per return. Both columns receive their third-row date by $3h-12R$. For two late triples this protects every late first date; their waits to the tail are at most $2h+20R+6(q+s)$. For two middle triples fix the lower column for $U$ at $\lfloor h/2\rfloor-5R$. Start the lower column for $V$ at $\lfloor h/2\rfloor+5R$, move it $9R$ earlier in row two and keep it there in row three. Ordinary guards stay in stable order. The three cross-row gaps in the preceding triple prescription are bounded by $3h/2-4R+3$, and its only first date near $3h/2$ is at most $3h/2-4R+1$. Each subsequent tail gap is at most $h+20R+6(q+s)$. These bounds follow by adding the stride $h-1$ and the indicated movements to the first-row dates.

## The middle-dominant case

Suppose $A\ge C$. For $s=0$ no additional tables are needed. Otherwise put
$$
 D=\min\{V,\lceil1000kh/A\rceil\},\qquad B=16(D+k+u+2).
$$
At least $0.8A$ original middles have $y\ge-D$. This is immediate when $D=V$; otherwise use the bound $185kh$ on their total deficits. A middle source takes only $9k$ of them, where $20k\le A+s$, or fallback takes six. Hence at least $4s$ candidates remain. The same argument using $82kh$ excludes at most $0.082A$ ordinary labels when $D<V$, and no original ordinary label when $D=V$. There are more than $4s$ original ordinary helpers left even after reserving the endpoint source.

For each remaining further task with $j>0$ use the table below. Each lowercase symbol is one of these ordinary helpers, each uppercase symbol other than $X$ is a middle helper, and $X$ is the further label. Rows of the word are successive half-rows of width three. In the first six half-rows this requires six full active columns per table. A $j=0$ label simply uses three tail dates.

| $j$ | Ordinary and middle counts | Word | Half-rows of $X$ |
|---:|---:|---|---|
| 1 | 3, 4 | $\mathtt{aaaAbcBCDXbcABCbDcXXABCD}$ | 4, 7, 7 |
| 2 | 4, 2 | $\mathtt{aaabcdXABbcdXbAcBdXAB}$ | 3, 5, 7 |
| 3 | 3, 3 | $\mathtt{XXXabcABCabcAaBbCcABC}$ | 1, 1, 1 |

Indeed $3\,(\text{ordinary count})+2\,(\text{middle count})+j=18$. Across the first six half-rows a helper of type $p=2,3$, respectively, first appears by half-row $p$. Its returns span at most $p$ half-rows, and at equal span its local column does not increase. These statements can also be checked directly in the [original table words](../two_three/sparse_exact_two_three.md#four-column-blocks-with-different-slack-costs).

Partition the tables into consecutive groups of at most $u$. Number the groups $v$ from zero, the three local columns $i=0,1,2$, and the tables within a group $z=0,\ldots,u_v-1$. For each of the first six half-rows $r=1,\ldots,6$ put that cell at the physical date
$$
 X_{v,i,z}+\lfloor(r-1)h/2\rfloor-(r-1)B,\qquad
 X_{v,i,z}=\lfloor\lambda g/200\rfloor+10B(3v+i)+z.                 \tag{4}
$$
The total spread past the first $X$, including $6B$ of room for motion, is at most $40B(s/u+1)$. Because $u\ge k/7$, $D\le6\eta g$, $k\le8\eta g$, and
$$
               sD/k\le1000(s/A)h+s/k,
$$
this is less than $10^7\eta h$. For example $40B(s/u+1)\le640(7sD/k+28s+D+4k)$. By (1), $10^7\eta h<\lambda g/1000$, and the initial phase $\lfloor\lambda g/200\rfloor$ exceeds $3(t+k)+20R+6B+5$, taking $R=10(V+q+s+2)$ also in a source. Thus the first cells are inside their active rows and the even-half-row cells lie beyond the entire half-row endpoint block.

The two movements of each bundle, expressed in active ranks, are to the left by $2B-k$. This is exact even for odd $h$, since advancing two half-rows advances the floor term by $h$. For a fixed parity of $r$ enclose the $u_v$ cells of a bundle and their two movements in one rank interval. It has length at most $u_v+4B$, and the $10B$ spacing makes intervals for distinct bundles disjoint. Assign guards in stable order to the complement inside each interval. As a bundle moves left, each guard moves right by at most $u_v$ on that step. Its gap is at most $h-k+u_v$. The other half-row parity uses a separate region half a row away. In particular guards moved by two different table groups cannot accumulate displacements.

For a helper, a return spanning $p$ half-rows is at most $ph/2-pB+1$, since the two local columns are nonincreasing and the table's $z$ is fixed. A shorter return or any first visit is at most $(p-1)h/2+L/20$, by (4). Both meet its deadline $ph/2-D$. Every ordinary helper finishes by half-row six, and a middle helper still due in the tail was visited in half-row five or six, leaving a tail gap below $h+L/20$. For $j=1,2$ the displayed half-rows of $X$ give first and return waits at most
$$
 3h/(j+1)+X_{\max}+6B+6(q+s)+2
 <3h/(j+1)+L/20 < e ,
$$
since $(j+1)e>T+L$ and $3h-T\le2$. For $j=3$ the three dates are in the first half-row before $L/20<cg$. For $j=0$ the tail ends before $T+L<e$.

## The late-dominant case

Suppose $C>A$, and put $U=10(V+q+s+2)$. Select six original late helpers per residual task if needed. A late source uses at most $9(C+s)/20$ lates; fallback uses six. Hence $6s$ original helpers are available after fixing the endpoint, by (1). No individual deficit estimate for these helpers is needed: every one has deadline at least $3h-V$.

A charge-zero task takes three tail dates. For charge one give the task row two of a column close to $\lfloor h/2\rfloor-1000U$, then two tail dates. For charge two use rows one and two close to $h-1000U$, then one tail date. For charge three use three successive columns in row one starting near $\lfloor\lambda g/200\rfloor$. Keep these columns stationary. Within each type start precisely at the indicated first-row date and put successive columns consecutively. Each block has width at most $3s$. All unused cells of that task's columns receive first visits to distinct original late helpers, each with two visits in the tail. One column of charge one or two takes $3-j$ helpers, and three columns of charge three take six. Thus total weight is three per column. These blocks avoid all endpoint columns and their motions: $1000U$ exceeds $12R+3k+V+3s+5$, and every new first-row date is after the retirement prefix.

For charge one or two the largest tight wait is at most $3h/(j+1)+1100U+6(q+s)+2$, less than $3h/(j+1)+L/20<e$. Charge three finishes before $L/20<cg$. Charge zero fits in the tail as before. Every helper's first date is at least $\lfloor\lambda g/200\rfloor$ and at most $3h-V$ (in the near-terminal block the third-row date is at most $3h-1000U+3s$). Its first tail wait is at most $3h+6(q+s)-\lfloor\lambda g/200\rfloor<3h-V$, and the other tail wait is shorter.

## Assigning the remaining ordinary labels

Here are fixed intervals and a budget valid for both constructions. Put $E=\lfloor L/10\rfloor$. In the common rank coordinates, fix the initial block through day $E$, the blocks within $E$ of $\lfloor h/2\rfloor$ and $\lfloor3h/4\rfloor$, and the terminal block from $h-E$ onwards. These include the full prescribed motion intervals above; use the inequalities following (4), or $1000U+3s+12R+3k+5<E$ in the late construction. Fill the gaps in each block with eligible guards. Within a moving sub-block keep their order as prescribed; outside it they are stationary. Before the last $3k$ high-source columns every terminal guard starts by $h-k$; in fallback the last two cells are the endpoint packets and every guard starts by $h$. All other new guards start before $h-V$. Their first visits and both returns therefore respect their original deadlines.

The four fixed blocks together use at most $6E+2k+10$ ranks. Counting also at most $4s$ ordinary table helpers and $t+k$ early retirements, the number of ordinary entries removed from (3) is at most
$$
                 6E+3k+10+4s+t < 2L.
$$
The table helpers are counted separately even if their physical date already lies in a fixed block. Both their requirements and all guard requirements can be met: after reserving endpoint labels and taking the helpers and retirements, fewer than $2L<h/200$ eligible ordinary labels in total are needed or can have been consumed by these choices. The prefix retirement visits end by $3(t+k)<h-V$.

Each removed allowance is at most $41k$; thus the free ordinary labels retain net at least $kh/4-82kL>kh/5$. The complement has three intervals, all of length at least $h/8$, and their total length is at most $h$. Distribute the remaining labels in the exact prescribed sizes by systematic sampling of their sorted allowances: selecting ranks at the jumps of $\lfloor it/v\rfloor$ selects $t$ of $v$ labels and misses its proportional sum by at most the allowance range $41k+V$, by summation by parts. Repeating for the second interval changes any interval's share by at most $2(41k+V)$. Each interval therefore gets at least $kh/40-2(41k+V)>kh/50$. This exceeds $6(41k)V$ by (1). The [three-permutation displacement lemma](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) yields three orders in each interval with both rank increases bounded by each label's $\hat x+k$. Its gaps are at most $h-k+\hat x+k\le h+x$. All first dates in the free intervals are by $h-E<h-V$. This completes the schedule. Deleting idle dates can only shorten waits.

## Passing from a supplied center to the count scale

Suppose instead the three original bands have radius $\varepsilon G$ around $G,3G/2,3G$, before $T_0/3$ is known. Let $0<c_0\le1$, and assume every further deadline is at least $c_0G$. Use the theorem's $\lambda,\eta$ at $c=c_0/2$. It suffices that
$$
 0<\varepsilon\le\eta/100,\qquad
 q+s+2\le\varepsilon G,\qquad q\ge100,\qquad
 s\le\eta\max(A,C).
$$
If $m+3(q+s)\le G-\varepsilon G$, schedule the $q+s$ other tasks in consecutive triples, then the ordinary tasks in three rounds. The first block finishes by $3\varepsilon G<\min(c_0G,3G/2-\varepsilon G)$. Otherwise $g\ge m>(1-4\varepsilon)G$. Each original deadline is at most $1+\varepsilon$ times its nominal center, whence their total reciprocal density is at least $g/[(1+\varepsilon)G]$ and $g\le(1+\varepsilon)G$. Consequently each original offset from its center based on $g$ has magnitude at most $13\varepsilon G$. Also every further deadline is at least $(c_0/2)g$. The left side of the width condition in (1) is at most $14\varepsilon G<\eta g$. This applies the theorem with tolerances chosen before seeing any subgroup proportions.
