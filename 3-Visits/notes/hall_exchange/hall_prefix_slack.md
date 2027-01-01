# One spare prefix date suffices to retain the short pair

Reviewed 1 January 2027. Base [c2ec327](https://github.com/tonyfettes/pinwheel-scheduling/commit/c2ec3274b2032339eaa7f75f1fdb3f6cac098de5).

## Result

Let $m\ge1$ short rows have deadline $a=m+r$, where $r\ge1$. There are $b$ long rows of arbitrary integer deadlines $d_i\ge2a$. Write
$$
 D=2a,\quad n=m+b,\quad T=3n,\qquad
 s=D-2m-b=2r-b.
$$
Assume
$$
                  1\le s\le r,\qquad\text{equivalently}\qquad
                  a\le n\le 2a-m-1.                            \tag{1}
$$
Here $D$ is a common lower bound on long deadlines. When it is their minimum, $\Delta=n+2m-D=m-s$. In particular **$D=2a,\ \Delta=m-1$ corresponds to $s=1$**. Density is at most $1-s/(2a)$.

On $[1,T]$ take a hole and a deficient short row $X$ with dates $x<y$. All other rows have triples $f<g<v$ with $\max(f,g-f,v-g)$ at most the row deadline. Full rows may exchange two dates or move a visit to the hole, with each affected row legal after the move. Write $A_i=i$, $B_i=a+i$, $C_i=D+i$ for $1\le i\le a$. The prefix is $[1,D]$. All of column $C$ exists by (1).

Use the same starting pairs as in [induction on missing long rows](hall_missing_induction.md), abbreviated M.

* If $y\le D$, allow $x\le a,\ y-x\le a+1$, or $x=a+1$.
* If $y>D$, allow any extendible pair, namely $(A_k,C_l)$ or $(B_k,C_l)$ with $l\le k$.

**Theorem.** Full-row moves alone can put the hole at a date completing the original pair on $X$. Insert there. The number of strict and equal transfers before insertion is **zero**, for every pair above.

Thus one spare prefix date beyond the baseline $2m+b$ eliminates even the equal transfer in M. The threshold is sharp for this uniform conclusion. At $s=0$ with all long deadlines $2a$, [saturation](hall_saturated.md), Sections 1 and 6, forces periodic short triples in every completion and admits starts with incongruent dates. For example take $m=2,a=3,b=2$, the pair $\{1,2\}$, triples $\{3,6,9\},\{4,7,10\},\{5,8,11\}$ and hole 12.

## 1. The two counts

Let $\delta=\mathbf 1_{y>D}$. A full short row is either an ordinary row $(A_f,B_j,C_l)$ with $l\le j\le f$, or a short prefix triple. Write $Q$ for the number of short prefix triples and $e=m-1-Q$ for the number of ordinary short rows.

Let $t$ count long rows with no prefix visit, called missing rows. Let $u,w$ count long rows with exactly two or three prefix visits, called duplicates. If the hole is $h$, the prefix count is
$$
           Q+u+2w=t+\delta+s-\mathbf 1_{h\le D}.                 \tag{2}
$$
The baseline is $2(m-1)+(2-\delta)+(b-t)$. In particular, when the hole is in the tail and there are no duplicates, $Q=t+\delta+s\ge1$ and
$$
                        e+\delta+t=m-1-s.                       \tag{3}
$$
The right side counts the omitted visits in a tail with two selected dates per long row, excluding the hole. Whenever this case occurs the count is nonnegative.

We first prove that a tail hole can always be brought to the prefix, preserving the set of missing long rows and keeping $X$ fixed. This includes $t=0$.

## 2. Pulling a tail hole with a duplicate

The pull from M, Section 2, still works. We give the counts to check the change in parameters. Write $p=h-D$ and choose a duplicate $(f,g,v)$ maximizing $v$.

If it occurs in $[p,h)$, move $f$ to $h$. The retained $g$ is through $D$ and either $v$ pays for the gap to $h$ or $h$ splits the gap from $g$ to $v$. If a long row repeats in the window, its rightmost visit there can move to $h$, since its predecessor is within $D$. This decreases the hole without removing any first.

Suppose neither applies. Then $p\le a$, since otherwise the window contains at most $2m$ short visits and at least $b+s>b$ long visits. A duplicate with $v>D$ can now release $f$, as $v<h$ gives $h-v<a$ and $v>h$ permits a split. Thus $u=0$ and $v<p\le a$.

Exchange $v$ with a later last of a short prefix triple if possible. This strictly increases the maximum endpoint of a long prefix triple. Otherwise all $3Q+3w$ dates of prefix triples lie through $v$. In $C_1,\ldots,C_v$ look for either an ordinary short last or the second of a represented long row starting above $v$.

* Exchange an ordinary short last with $f$. The new long last is reached from $v$, and this double can release a prefix visit to $h$.
* Exchange the prefix first of such a long row with $v$. Its inspected second is reached from $v$, and the maximum endpoint strictly increases.

All inspected slots lie in the window with no long repetitions. A represented long row contributing a tail date there contributes its second. If both choices failed, at most
$$
          \delta+t+v-3Q-3w=v-2Q-w-s<v
$$
inspected positions could be occupied, by (2). This is impossible. A smaller hole or, for a fixed hole, a larger endpoint ensures termination. The pull never decreases $Q$.

## 3. Pulling a tail hole without duplicates

We use the two rounds of M, Sections 3–5. The smaller number of omissions will remove both exceptional exits of that proof.

### Ordering and delaying

Move the last on the greatest date outside $X$ into the tail hole if necessary. This date is $T$ or $T-1$ and is in the tail because $3a-1>D$ for $a\ge2$. Its occupant, if present, has no later visit. If it is a short row, it stays ordinary. Freeze the current first of each missing row. Select the other two visits of each missing row and both tail visits of each represented long row.

Order the selected pairs by [the two-round procedure](hall_one_short.md), Section 2, and pass the missing pairs to the right by adjacent interchanges, earlier visits first. Keep the hole as the final slot after the $2b$ selected visits. In this list a gap of at most $b+1$ ranks costs at most
$$
                    b+1+(m-1-s)=b+m-s\le D.                   \tag{4}
$$
Thus the gap checks of M apply. During ordering the earlier selected dates only advance. In each interchange a represented earlier visit advances. A missing row retains its frozen date $c_i\le d_i$. If its earlier selected visit moves later during an interchange or shift it still lies through $D+b+m-s\le 2D$, within $D$ of $c_i>D$ when above it. Visits before $c_i$ are covered through $c_i$, and any selected gap straddling it is split.

Keep the ordinary seconds $B_j$ fixed and call their index set $E$. In increasing $j$ move each $A_f$ to $A_j$ if the latter is held by a long first or a short prefix triple. The displaced date moves later through its deadline. This covers $E$ in $A$ by ordinary rows or $X$, since no later row starts that early.

Sort ordinary lasts to agree with seconds. In reverse order delay each last to the largest index at most its second index, below the previously settled index and outside the frozen dates and $X$. Exchange successively with the next selected slot or hole, skipping the fixed dates. The moving short last trades places with one entry of the list **including the hole**. That entry keeps its rank since it passes only fixed dates and the short last. The old date is a candidate because the next larger last has only moved later. As in M, the resulting set $L$ of omitted visits in $C$ contains $E$. If some target were absent, the last row in increasing target order whose settled last is below that target could have used it.

When $n=a$, a delay may use the hole itself. The hole then moves earlier but remains after all selected visits, since the moving last crossed no selected visit in that individual exchange. It is never counted as an omitted visit. This handles a terminal visit on $X$ as well.

### A smaller protected set

Write $D+u_1,\ldots,D+u_{2b+1}$ for the updated list including the final hole. Then $u_i\le i+m-1-s$. Let $I=[1,a]\setminus E$ in increasing order, and use ranks starting at one in $I$. Put $q=u_1$. By (3), $|L\setminus E|\le Q-s$, so
$$
  \operatorname{rank}(q)\le Q+1-s,\qquad
  W=E\cup\{\text{first }Q+1-s\text{ elements of }I\},\quad |W|=m-s.
$$
In particular $C_q$ exists. At every cutoff $W$ has at least as many elements through it as $L\cup\{q\}$.

Compress the $Q$ short prefix triples by exchanging their latest date with the earliest represented first while the latter is earlier. The triples occupy the earliest $3Q$ available dates, where available means outside the ordinary short rows and $X$. Thus all $A$ indices in $W$ are short.

As long as this protection holds, the sorted represented firsts $g_i$ can be assigned in pair order and every selected visit can shift one slot right into the hole, starting at the end. For $g_i\le a$ the cutoff comparison gives $u_{i+1}\le g_i$. For $g_i>a$ we have $u_{i+1}\le i+m-s\le g_i$. Equation (4) pays for each intermediate last gap. Reach the assignment by fixing positions in decreasing order of their actual lower bounds $D+u_i-d_i$. A displaced first fits the weaker position. For a planned short exchange with a long first, test the smaller of the old and new dates, then restore the old date at that position before rematching, as in M.

### Releasing a prefix date

Write $\alpha=|X\cap A|,\ \beta=|X\cap B|$. Then $|I|=r+1+Q$ and $\alpha+\beta=2-\delta$. Exactly $\alpha$ indices of $I$ are unavailable in $A$ and $\beta$ in $B$. If $f$ is the largest available $A$ index,
$$
 \operatorname{rank}(f)-\operatorname{rank}(q)-\beta
       \ \ge\ r+s-\alpha-\beta\ \ge\ 0.                       \tag{5}
$$
Thus an available $B_j$ exists with $q\le j\le f$. There is no narrow case.

Use M, Section 5, to put $B_j$ together with an $A_g$ with $g\ge j$ on a short prefix triple. For clarity, the choices are as follows.

* If $A_f$ is a long first, compression puts all triple dates in $A$. Exchange their latest for $A_f$, keeping $W$ protected. Let $R$ hold $A_f$.
* If $B_j$ is on a triple, use it directly if it has a suitable $A_g$. Otherwise $B_j$ is its last and can be exchanged for the latest date of $R$ other than $A_f$. The other triple retains a legal $A,B$ pair.
* If $B_j$ is a long first, all triple dates precede it. Replace a last in $B$ on $R$ by $B_j$. If only another triple has a $B$ date, first exchange its last for an $A$ date on $R$ other than $A_f$. If all triples are in $A$, freely permute their dates to give $R$ a spare outside $W\cup\{f\}$, then exchange that spare for $B_j$.

A spare always exists in the last case, since
$$
                         3Q>Q+2-s                             \tag{6}
$$
even for $Q=s=1$. This removes the other exceptional exit of M. Shift to $C_q$, then move the remaining date of the prepared triple there. The retained pair reaches it because $q\le j\le g$. This gives the prefix hole, with no transfer.

## 4. Getting a prefix hole with all long rows represented

Whenever the hole is in the prefix and $t>0$, move the last visit of a missing row there. Replacing a last by an earlier date is legal after sorting. This reduces $t$ by one. Apply Sections 2–3 to the new tail hole and repeat. Thus we reach a prefix hole with $t=0$.

If the hole completes $X$, insert immediately. Otherwise, while there is both a duplicate and an ordinary short row, move that short last into the prefix hole. This creates a short prefix triple. Pull the resulting tail hole back by Section 2, which does not decrease $Q$. The loop ends since $Q$ strictly increases. By (2),
$$
                 Q=\min(m-1,s-1+\delta).                      \tag{7}
$$
In particular, if duplicates remain then $e=0$. We keep these duplicates.

## 5. Choosing a date for the original pair

### Ordering the remaining long visits

The hole stays in the prefix. There are $p=b-u-w$ long rows with two tail visits, $u$ with one and $w$ with none. Order just the $p$ pairs into two rounds, ignoring singletons. Each enlarged gap costs at most $p+u+e+\delta\le b+m\le D$ days. The earlier visits never move later.

In the list of long tail dates, exchange any adjacent pair last followed by a singleton. Repeat until there is no such inversion. The singleton moves earlier, and each pair gap spans at most $p$ pair ranks with at most $u+e+\delta$ additional dates. The order of the pair visits is unchanged, so every pair first precedes every pair last. With no remaining inversion, the first $p+u$ long tail dates are exactly the first tail visits of the rows reaching the tail.

### Aligning ordinary short rows

Choose one of the two operations below. When there are ordinary rows there are no duplicates, by (7).

* **Keep $A$ if $X$ has no $B$ date.** In decreasing order of $f$ move each ordinary second $B_j$ to $B_f$. A smaller first cannot have a second there and larger targets have been settled. A displaced $B$ visit on a short prefix triple may move to the earlier $B_j$, since the least $B$ index on that triple does not increase. A target at the hole is immediate. For a target on a long row, use the smaller-date rematching test of Section 3. The long $A$ dates are unchanged and can still meet the smallest actual bounds. The $i$th sorted long first, if above $a$, is at least $i+m-1$ because every full short row has an $A$ date. The first tail offset of rank $i$ is at most $i+e+\delta=i+m-s$ by (7), enough for the test.
* **Otherwise keep $B$.** As in Section 3 cover the ordinary $B$ index set in $A$ using ordinary rows and $X$. Here $A_j$ may also be the hole, in which case move the ordinary first directly. When $X$ has no $A$ date this aligns the two columns exactly.

Let $E$ be the resulting ordinary second indices. Sort and delay their lasts as in Section 3, skipping the possible fixed date $C_l$ of $X$. Each crossed long tail visit retains its rank, so the same pair gap bound applies. The short indices $L$ in $C$ now contain $E$, and $|L|=e+\delta$. If duplicates remain, there were no ordinary rows and these assertions hold with $E=\varnothing$.

### An available extension

Use $I=[1,a]\setminus E$ again. Available prefix dates are those outside $X$ and the ordinary short rows, including the hole. They all have indices in $I$. Write $\alpha,\beta$ for the numbers of $A,B$ visits of $X$ as before. Exactly $\alpha,\beta$ indices in $I$ are unavailable in the respective columns. We choose an available extension $z$ as follows.

| Original pair | Choice of $z$ |
|---|---|
| $A_k,C_l$ | $B_k$, since we kept $A$ and $k\notin E$ |
| $B_k,C_l$ | $A_k$, since we kept $B$ and $k\notin E$ |
| $A_x,A_y$ | $B_y$, since we kept $A$ |
| $B_1,B_j$ | Any available $A$ date |
| $A_x,B_j$ with $j\le x$ | Every prefix hole already works |
| $A_x,B_{x+1}$ | An available $B_i$ with $i\le x$, or an available $A_f$ with $f>x$ |

In the last line, if there is no such $B_i$, then all of $I$ lies above $x$, since $X$ only blocks $B_{x+1}$ in that column. At most one $A$ index in $I$ is unavailable, and $|I|=r+1+Q\ge2$. Each listed choice completes the original pair.

## 6. Exposing the chosen date

### Moving the hole among long dates

Compress the $Q$ short prefix triples together as in Section 3, now including the hole as an available destination alongside all prefix visits of long rows. Even a visit on a duplicate can be delayed through $D$. Let $P$ be the resulting set of $3Q$ triple dates, exactly the earliest $3Q$ available dates.

**Claim.** The hole can be moved to any available date outside $P$ by full long-row moves alone.

Each long row with a tail visit at $D+v_i$ as its first tail date needs one prefix visit at least $D+v_i-d_i$. Use its latest prefix date initially for this requirement. All further prefix positions on that row are unrestricted, as are all positions on a long prefix triple. A set of dates satisfying these bounds gives legal triples after sorting, since all prefix waits are at most $D$ and the latest prefix date can only help. Add one unrestricted position for the hole. Any feasible assignment is reachable by fixing positions from strongest bound to weakest, placing the hole last. A swap of positions on the same row is just a change of designation. The designated date need not stay last among the prefix visits. The actual last prefix visit is at least as late.

To test a desired hole, remove that date and sort the remaining available dates outside $P$. We show they can pay for the bounds.

* **No duplicates.** With $\delta=0$, the short $A$ dates cover $E=L$. With $\delta=1$, $Q=s\ge1$ by (7). The short $A$ dates cover $E$ and the first index outside $E$, by compression. In either case the short $A$ count dominates the short $C$ count at every cutoff. Thus a sorted long first $g_i\le a$ reaches the $i$th long tail offset by the cutoff test. For $g_i>a$, there are at least $e+\delta$ short dates in $A$, so $g_i\ge i+e+\delta$. The $i$th offset is at most $i+e+\delta$. This works for every choice of the hole.
* **Duplicates remain.** Here $e=0$. The first $p+u$ long tail offsets are at most $i+\delta$ at rank $i$. There are $u+3w\ge1$ unrestricted long positions in addition to the $p+u$ positions with a tail requirement. Give the smallest dates to the unrestricted positions. Each remaining date of rank $i$ among the required positions is at least $i+1$, sufficient even for $\delta=1$.

This proves the claim, including the case $m=1$.

### Releasing a date from a short prefix triple

If $z\notin P$, expose it and insert. Otherwise $Q>0$. Let $v$ be the next available date after $P$. Expose $v$ by the claim. If $v\in A$, moving $z$ there leaves an all-$A$ triple and finishes by insertion at $z$.

Suppose $v\in B$. We can distribute $Q$ suitable $A$ dates, one per triple, before moving $z$. Call these dates anchors. To see that they exist, exclude $z$ as well as the unavailable dates and let $\alpha',\beta'$ be the numbers of excluded indices in $I$ in the two columns. Put $N=|I|=r+1+Q$. The choices in Section 5 and (7) give
$$
 \alpha'+\beta'=3-\delta,\qquad \alpha'\le2-\delta,\qquad
 N\ge2Q+2-\delta.                                             \tag{8}
$$
In particular at least $2Q$ available $A$ dates remain after excluding $z$. Use the largest $Q$ of them as anchors. All are on the triples since $v\in B$. The smallest anchor index has rank at least $N-\alpha'-Q+1$ in $I$.

Write $v=B_j$. Replacing $z$ by $v$ gives exactly the earliest $3Q$ available dates excluding $z$. These contain $3Q-(N-\alpha')$ dates of $B$, so
$$
 \operatorname{rank}(j)\le 3Q-N+\alpha'+\beta'
               \ \le\ N-\alpha'-Q+1.                            \tag{9}
$$
The second inequality is $2N\ge4Q+2\alpha'+\beta'-1$, which follows from (8). Thus every anchor reaches **every** $B$ date in $P\cup\{v\}$.

For each triple lacking an anchor, exchange its last with an anchor from a triple holding at least two. Both rows now contain an anchor, so all their prefix gaps fit. This strictly decreases the number of triples lacking an anchor. Finally move $z$ to the hole at $v$. The row still has its anchor, since $z$ was excluded when choosing them. Insert $z$ into $X$. No step before this insertion touched the deficient pair. $\square$

## 7. Verification and scope

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_prefix_slack.py
~~~

The checker uses the duplicate pull, ordered pairs and short triple preparation of M, with the smaller protected set from Section 3. It constructs full moves and checks the calendar after each one. It asserts that the initial pair survives, that every step before insertion is a full swap or a hole move, and that an independent chronological replay succeeds.

| Family | $s=1$ | $s>1$ | Total |
|---|---:|---:|---:|
| Small date patterns | 85,704 | 93,100 | 178,804 |
| Targeted families | 11 | 30 | 41 |
| Generated partial calendars | 1,930 | 1,371 | 3,301 |
| Generated failing tightenings | 1,922 | 1,432 | 3,354 |
| **Total** | **89,567** | **95,933** | **185,500** |

Here $s$ is computed with the common lower bound $2a$. Among the 89,567 runs at $s=1$, exactly 84,804 have $\min_i d_i=2a$ over the long rows, including 2,420 with $m\ge2$ and $n>a$. The other 4,763 also satisfy the theorem with a larger actual minimum.

The small enumeration uses $(m,r,s)=(1,1,1),(2,1,1),(3,1,1),(1,2,2),(2,2,2),(1,2,1)$. It takes one representative per date pattern up to permutations within the full short and long classes. For each long triple it uses the least compatible deadline at least $D$. Deadline assignments are not enumerated. The generated families are filtered samples with fixed seeds.

Three targeted families start with every long row missing, require redistribution of anchors, or move all singleton tail visits across both pair lasts. The largest missing count tested is 23. In the small $(3,1,1)$ family, 688 shifts move the terminal hole during the short delays. These checks exercise the construction, including the endpoint $T=3a$.

The theorem uses the lower bound $2a$ on **every** long deadline and the specified initial pairs. It does not handle general mixed deadlines below $2a$ or establish the full density-one conjecture.
