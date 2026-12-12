# A sparse pair of slow bands at three halves and three times the ordinary deadline

**Theorem.** Let there be $n$ tasks with reciprocal density at most one. There are $m$ ordinary deadlines $n+o(n)$, $a$ deadlines $3n/2+o(n)$, and $b$ deadlines $3n+o(n)$, uniformly within each group. If $n\to\infty$ and $q=a+b=o(n)$, every sufficiently large instance has a three-visit schedule. Either exceptional count may be zero or bounded. The widths may exceed both exceptional counts.

More generally take $q=a+b\to\infty$ with $q=o(n)$ and allow another $s=o(q)$ tasks with arbitrary positive integer deadlines, so $n=m+a+b+s$. Every sufficiently large instance still has a schedule, with no condition on the split between $a$ and $b$. This eliminates the entire $\{3/2,3\}$ alternative from the single-band reduction.

The [calendar checker](../../scripts/calendars/check_sparse_slow_pair.py) replays physical dates and compacted words for the endpoints and checks the two constructions for additional tasks. The asymptotic conclusion follows from the inequalities below.

## Capacity for the ordinary tasks

First take $s=0$. Put $h=m+\lceil(2a+b)/3\rceil$ and $\delta=h-m-(2a+b)/3\in\{0,1/3,2/3\}$. Write $x,y,z$ for the three groups' offsets from $h,3h/2,3h$. Choose an integer $W=o(h)$ bounding their absolute values and at least two. Tangency of $1/d$ at these three centers gives
$$
 \sum x+\frac49\sum y+\frac19\sum z\ \ge\ -\delta h. \tag{1}
$$
Indeed the nominal density is $1-\delta/h$, and the actual density is at least the nominal density minus the left side divided by $h^2$.

Take the largest positive integer $k$ for which some one group has at least $20k$ offsets at least $20k$. Call that group the source. If none qualifies, take $k=1$ and use the fallback below. Clip all offsets above at $40k$. Each group has fewer than $20(k+1)$ offsets above the cap, by maximality, also in fallback. Clipping loses $O(kW)$ in (1), and the capped positive sparse contributions are $O(kq)$. Writing $\hat x=\min(x,40k)$, we get
$$
 \sum_{\rm ordinary}\hat x\ \ge\ -\delta h-O(k(W+q)).
 \tag{2}
$$
Consequently a positive fraction of the ordinary labels have $x\ge-k$. In fallback a positive fraction have $x\ge0$. For the first count use $\hat x\le40k$ and bound the other summands by $-k$. For the second use integrality to bound the negative summands by $-1$ and use $\delta\le2/3$. In both cases $k=O(W)$.

## Rows and exceptional columns

Designate any middle triples required by the source or fallback below. Of the other middle labels put as many triples as possible aside, say $t$ triples. Each such triple is paid for by retiring one additional ordinary label at the start. Designated middle triples instead use two columns each. Each full late triple uses one column. Among the at most two leftover labels of each type, pair a middle and a late while possible, using one column per pair. Each remaining single middle uses one column and one or two remaining late labels share one column. This costs exactly $\lceil(2r+u)/3\rceil$ columns for the two residues $0\le r,u\le2$. Thus there are $\lceil(2a+b)/3\rceil-2t$ actual exceptional columns in each active row.

Give $t+k$ ordinary labels their three visits consecutively in the first $3(t+k)$ days. Follow with three active rows, each followed by the same list of the $3t$ set-aside middles. The active rows contain the other $m-t-k$ ordinary labels and the exceptional columns. Their length is $h-3t-k$. **The ends of the active rows are exactly**
$$
 h+2k,\quad 2h+k,\quad 3h.
$$
The distance between equal ranks in consecutive rows is $h-k$. All set-aside middles start by $h+2k+3t$ with both returns exactly $h-k$, well within their deadlines. Finish all outstanding visits in a tail just after $3h+3t$, of length at most $2q$. A label needing two tail dates takes them in chronological order. Unused cells may stay idle until final compaction.

Use a block of stationary columns with first-row dates $3h/4+O(q+1)$ for the late triples and residue packets not used at an endpoint. A late triple gets one first date per label, then two visits per label at the tail. In a mixed column the middle takes rows one and two and one tail date, and the late takes row three and two tail dates. A solitary middle may take all three rows. A partial late column uses distinct rows for its first dates. These choices meet each sparse deadline with a margin proportional to $h$. For example a middle going from row two to the tail waits $(5/4+o(1))h$, and a late starting in row three starts by $(11/4+o(1))h$.

### Endpoint with a source

Reserve the last $3k$ active columns for the indicated source. In an ordinary source put qualifying ordinary labels there. They first appear by $h+2k$ and return at distance $h-k$. With a late source use $3k$ triples of qualifying late labels in those columns. All first dates are at most $3h$ and all waits from a first date to the tail are at most $2h+o(h)$.

With a middle source, take $3k$ triples of qualifying middle labels. For $1\le j\le3k$ give triple $j$ a lower column and a terminal column with physical first-row dates
$$
 l_1=\lfloor h/2\rfloor+j,\qquad u_1=h-k+j.
$$
Keep their ranks fixed and write $l_r,u_r$ for their row-$r$ dates. The three labels take respectively
$$
 (l_1,u_2,\mathrm{tail}),\quad (u_1,l_3,\mathrm{tail}),\quad
 (l_2,u_3,\mathrm{tail}).
 \tag{3}
$$
Adding $h-k$ per row shows that the first waits and the gaps before the tail are at most $3h/2+3k+1$. The tail gaps are at most $h+o(h)$. The available $20k$ qualifying labels suffice for the $9k$ used. Specifying physical first dates here accounts for the entire initial retirement prefix even when $t\gg k$.

Immediately before the terminal block fix $W+3k+3$ ordinary guards with $x\ge-k$, in the same order in all rows. Their latest first day is $h-k$ and their return gaps are $h-k$. Every remaining ordinary first date is at most $h-W$.

### Endpoint without a source

Use two terminal columns $U,V$. Each may serve a full middle triple, a late triple, or one of the residue packets. A middle triple also has a lower column as in (3). These two packets always exist for $q\to\infty$. For bounded counts, take the ordinary grouping into middle triples, late triples and residues described above, and activate up to two packets before setting other middle triples aside. With $a=3A+r$, $b=3B+u$, that grouping has $A+B+r+\mathbf1_{u>r}$ packets. The cases with fewer than two are treated below.

Let $R=10(W+q+2)$. At the right end of each active row use $12R$ ordinary guards $G$ of offset at least zero and the following orders:
$$
 G\,U\,V,\qquad U\,G\,V,\qquad U\,V\,G .
$$
Each guard moves one position right on each return, hence has actual gaps $h$. The latest first visit to a guard is $h$. In row three both terminal columns occur by $3h-12R$. A late label using such a column therefore meets even a deadline $3h-W$. Middles using a residue column have the same strict margins as before, including a middle taking rows one and two and then the tail at the terminal end. All ordinary first visits before this block are by $h-W$.

For a middle triple at $U$, put its lower column at first date $\lfloor h/2\rfloor-5R$ and keep it fixed. For a triple at $V$, put its lower column at first date $\lfloor h/2\rfloor+5R$ and move it $9R$ ranks earlier in row two, keeping that new rank in row three. Fill the intervening positions with nonnegative ordinary guards in stable order. They move right by at most one on either step. The moving lower column stays to the right of the fixed lower column. Fill the entire half-row block between these positions with guards, omitting both lower columns if neither is needed.

Use (3) separately for each of these triples. For $U$ its three cross-row gaps in the order of (3) are $3h/2-7R$, $3h/2-5R$, $3h/2-7R$, up to an absolute error of three days. For $V$ the corresponding gaps are $3h/2-5R$, $3h/2-4R$, $3h/2-8R$ with the same error. The only first wait near $3h/2$ is the lower column's second-row date, at most $3h/2-4R+1$. The return from any second date to the tail is at most $h+o(h)$. All six middle labels can therefore use their actual deadlines independently of their offsets.

## Filling the free ordinary columns

For an ordinary task the allowed rank increase on each of its two returns is $\hat x+k$. Its physical gap is the rank increase plus $h-k$. By (2) the total of these allowances before removing fixed labels is at least $(k-\delta)h-o(kh)$. Retirements, source labels and guards remove only $O(W+q+k)$ labels, costing at most $41k$ each. The free ordinary columns thus retain net allowance $\Omega(kh)$.

The fixed columns form a bounded number of blocks, at the half-row, three-quarter-row and terminal positions as needed. Each block has width $o(h)$. Fill any short gaps internal to a block with eligible stationary guards. Each remaining interval has length $\Omega(h)$. Split the free ordinary labels in its prescribed sizes, with a proportional share of net allowance up to $O(W+k)$ per interval. For a sorted list of length $v$, selecting the indices where $\lfloor ij/v\rfloor$ increases gives exactly $j$ items. The prefix count differs from its proportional value by less than one, so summation by parts bounds the sum error by the range of the allowances. Repeat on the remaining list for the bounded number of intervals.

Every interval has $\Omega(kh)$ net allowance, individual positive bounds at most $41k$ and demands at most $W$. The [three-permutation rank construction for ordinary labels](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) requires at most six times the product of these last two bounds, which is $O(kW)=o(kh)$. Use its three permutations in each interval. This verifies both returns and completes every case with two endpoint packets or a source.

## The small counts

No sparse labels, a single arbitrary label, and only late labels are covered by the [single-band theorem](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks), the [single-outlier theorem](../single_band/single_outlier.md) and the [slow-task theorem](../single_band/single_band_slow_chains.md#all-exceptional-deadlines-strictly-above-twice-the-ordinary-scale). The remaining one-packet cases are $(a,b)=(1,1),(3,0)$. Here $\delta=0$. It suffices to consider absence of a source.

If an ordinary label $P$ has deadline at least $h+1$, use $k=1$ and the terminal orders $G\,P\,U$, $U\,G\,P$, $U\,G\,P$ with $12R$ nonnegative guards. Label $P$ starts on $h+1$ and its rank increases by at most one. For the mixed pair use $U$ as its mixed column. For the three middles use $U$ and the stationary lower column at $\lfloor h/2\rfloor-5R$ in (3). The two later $U$ dates are earlier than their original ranks by at least $12R$, so the preceding fallback estimates hold up to one day. The free ordinary columns are filled as above.

Otherwise all ordinary deadlines are at most $h$. Their total deficit $D=\sum(h-d_i)$ is $O(W)=o(h)$ by (1). All but $o(h)$ ordinary labels are exact. In the two constructions below, a label of deficit $v\ge1$ gets two private lists $E,F$ of $v-1$ exact labels each. In an early undisturbed interval with base gap $h-1$, use the orders $E F i$, $E i F$, $i E F$. This gives the label gaps at most $h-v$ on both steps and the exact donors gaps at most $h$. All such blocks together use $\ell=\sum_{v>0}(2v-1)=O(D)$ positions.

Use insertion cuts in the ordered list of ordinary positions, with a cut at phase $\alpha$ immediately after position $\lfloor\alpha h\rfloor$. Keep every ordinary label in the same cut interval in all three rows.

* For $(1,1)$, $h=m+1$. Put an exact ordinary label on $1,2,h+1$. The other $h-2$ ordinary labels occupy days $3,\ldots,h$ in row one. In row two insert the middle label at the $1/4$ cut. In row three insert its second visit at $1/2$ and the first visit of the late label at $3/4$. Give the three remaining visits in the tail. The middle dates are $(5/4+o(1))h,(5/2+o(1))h,(3+o(1))h$ and the late starts at $(11/4+o(1))h$. For same-rank ordinary positions the gaps are $h-1+I_{1/4}$ and $h-1+I_{1/2}+I_{3/4}-I_{1/4}$, where $I_v$ indicates a position after cut $v$. Both are at most $h$ everywhere and at most $h-1$ before the first cut.
* For $(3,0)$, $h=m+2$. Retire one exact ordinary on $1,2,3$. The other $h-3$ ordinary labels occupy $4,\ldots,h$ in row one. Insert the three middle first visits at cuts $1/10,2/10,3/10$ in row two and their second visits in the same order at $4/10,5/10,6/10$ in row three. Give their final visits in the tail. Each middle has first wait and first return at most $(13/10+o(1))h$ and last return at most $(6/10+o(1))h$. If $P,Q$ count the row-two and row-three cuts passed, the two ordinary base gaps are $h-3+P$ and $h+Q-P$. Both are at most $h$ everywhere and at most $h-1$ strictly between the first two row-two cuts.

In each case place all the deficit blocks in the indicated interval with both base gaps at most $h-1$. They use $O(D)=o(h)$ positions, so they fit without touching a cut. With a smaller base gap the same displacements are still legal. All other exact labels stay at the same rank. Negative-offset tasks first appear well before $h-W$, and every ordinary task starts by $h$.

## A density-one family beyond the ordinary harmonic-mean bound

Let $u=\lfloor\sqrt t\rfloor$, $t\ge4$, and $D=(2t-2u)(2t+u)(2t-1)(2t+1)$. Set $a=6t$, $b=0$, $m=D-4t+u$. Give $m-2$ ordinary labels deadline $D$ and the other two deadlines $2tD/(2t-1)$ and $2tD/(2t+1)$. Give $3t$ middle labels each of the deadlines $3tD/(2t+u)$ and $3tD/(2t-2u)$. These are all integers. The ordinary reciprocal sum is $m/D$. The middle sum is $(4t-u)/D$, so the total is exactly one. All relative widths tend to zero, while the ordinary harmonic mean $D$ falls short of $m+2a/3=D+u$ by a quantity tending to infinity. Also $a$ is divisible by three. The [previous pure-middle sufficient conditions](sparse_three_halves.md) do not cover this family.

## Absorbing further tasks with late labels

First suppose $b\to\infty$, $s=o(b)$, and the additional deadlines are between $cn$ and $4n$ for fixed $c>0$. Start with $T_0=3m+2a+b$. Let $U$ be the ceiling of $10(1+q+s+W_0)$, where $W_0$ bounds the absolute offsets of the original three groups from $T_0/3,T_0/2,T_0$. Put $L=10^7U=o(n)$. For each additional deadline $e$ define $j_e(t)=\min(3,\lfloor(t+L)/e\rfloor)$. Iterating $t\mapsto T_0+\sum j_e(t)$ from $T_0$ stabilizes at an integer $T\le T_0+3s$. Write $j=j_e(T)$ and $h=\lceil T/3\rceil$.

Transfer each task with $j>0$ and $je\ge T$ to the ordinary, middle or late group according as $j=3,2,1$. It has $T\le je\le T+L$. For each remaining additional task, $1/e\ge j/(3h)$. Tangency for the three enlarged groups therefore gives (1) with $\delta=h-T/3$. All absolute offsets are $O(L)$, all original offsets about the new centers are at most $U$, and the transferred tasks have negative offsets of magnitude at most two. In particular all ordinary first-visit deficits are at most $U$. Since only $s$ transfers could have offset greater than $U$, the source size satisfies $k\le U$. The preceding cap and net estimates still apply, with $W=O(L)$.

Reserve additional stationary columns as follows. Their positions are specified by physical first-row date, and consecutive columns of a type occupy at most $3s$ days. Set $\gamma=\min(c/10,1/10)$.

| $j$ | Dates used by the additional label | Other dates in its columns |
|---|---|---|
| 0 | Three in the tail | No column |
| 1 | Row two of a column near $h/2-1000U$, then two in the tail | Two late first visits |
| 2 | Rows one and two of a column near $h-1000U$, then one in the tail | One late first visit |
| 3 | Row one of three consecutive columns near $\gamma h$ | Six late first visits |

Each unused cell in these columns supplies a different original late label with its first date, and that label has two tail visits. This takes at most $6s$ helpers. Set aside the source labels before selecting helpers. A late source needs $9k$ of at least $20k$ qualifiers, letting us select the required helpers from the remaining original late labels. Indeed, if $9k>b/2$, then $20k>b+s$ eventually, incompatible with a late source. In fallback keep two full original late triples at the terminal end. There are enough helpers since $s=o(b)$. A group of $Q$ additional columns accounts for $j$ units of additional weight and $3Q-j$ unit-weight late helpers, exactly $3Q$ in $T$. The count identity and the active row ends therefore hold with this $h$ and the extra columns included.

The tail ends by $3h+O(q+s)$, with the explicit upper bound $3h+3(q+s)+3(q+s)$. For $j=0,1,2$ we have $(j+1)e>T+L$. The largest first or return wait for the extra task is respectively at most $3h+6(q+s)$, $3h/2+1100U$ or $h+1100U$. Taking each indicated block to start at the floor of its stated first date gives these bounds from the stride $h-k$, $k\le U$ and the $3s$ block width. For $j=3$ the three early dates finish by $\gamma h+3s+1<cn$. Every helper starts at least $\gamma h-o(h)$ and no later than $3h-U$, with its tail dates at $3h+o(h)$. This verifies its first wait and both gaps.

Use the original source endpoint rules or the two-late-triple fallback, now using $12U$ moving guards in fallback. Original late labels have deficit at most $U$. Its terminal motion occupies only the last $12U+2$ columns, clear of the new near-terminal block. The high-source half and terminal columns are within $4U+2$ of their specified centers. Combine all neighboring blocks around a center into one fixed interval, filling any intervening $O(L)$ positions with eligible stationary guards. In a high source, before the last $3k$ endpoint columns all near-terminal guards start by $h-k$. In fallback, before the last two virtual slots all such guards start by $h$. The moving guards are confined to their specified terminal block. These fixed intervals leave only a bounded number of free intervals, each of linear length. The same net estimate and ordinary permutations finish the schedule.

## Using middle labels when the late group is small

Suppose all additional deadlines are comparable to $n$, $a\to\infty$, $s=o(a)$, and
$$
 s(W_0+q+s+1)=o(n), \tag{4}
$$
where $W_0$ bounds the three original widths about $T_0/3,T_0/2,T_0$. We show feasibility without a supply of late helpers. The case $s=0$ is the pure theorem.

Put $B=100\lceil W_0+q+s+2\rceil$ and $L=10^4(s+1)B=o(n)$. Use the fixed point, transfers and $h$ from the preceding section with this $L$. The enlarged groups satisfy (1) with $W=O(L)$, and their negative offsets are bounded by $W_0+3s+2$. In particular $k<B/10$, since an original label has offset at most $W_0+3s+2$, and only $s$ labels were transferred. Use a high endpoint when a source qualifies. In fallback reserve two original middle triples at the terminal and half-row blocks with radius $R=10\lceil W_0+q+3s+4\rceil$. This suffices for both their deadline deficits and ordinary first deadlines, and $5R+O(1)<10B$. In addition there are $\Omega(h)$ ordinary guards with $x\ge1-k$. Indeed all other integral offsets are at most $-k$, contradicting (2) if all but $o(h)$ belonged to that group. This count holds also for $k=1$.

A residual task of cost zero takes three tail dates. For a task of positive cost $j$ use its [finite table for two-to-three deadlines](../two_three/sparse_exact_two_three.md#four-column-blocks-with-different-slack-costs). Here lower-case labels denote ordinary helpers, upper-case labels other than $X$ denote middle helpers, and $X$ denotes this task. The table has three cells per half-row. Read its word from left to right.

| $j$ | Ordinary and middle helpers | Word | Half-rows of $X$ |
|---|---|---|---|
| 1 | 3 and 4 | `aaaAbcBCDXbcABCbDcXXABCD` | 4, 7, 7 |
| 2 | 4 and 2 | `aaabcdXABbcdXbAcBdXAB` | 3, 5, 7 |
| 3 | 3 and 3 | `XXXabcABCabcAaBbCcABC` | 1, 1, 1 |

Take helpers from the original bands after choosing the source. A middle source uses $9k$ labels out of at least $20k$ qualifiers in the enlarged group. It leaves a positive fraction of the original $a$ middle labels available because $s=o(a)$. The ordinary supply likewise suffices since $k+s=o(h)$. The cost identity is $3A_j+2M_j+j=18$ for the two helper counts $A_j,M_j$. Six full ordinary columns can therefore be assigned to this table, preserving $T$ and the active row ends. Each of the six has one cell in each active row. They represent the original three columns in the odd and even half-rows, respectively.

Number all original table columns consecutively, with column numbers increasing within each table, and put $X_c=(30+10c)B$. For half-row $r=1,\ldots,6$ give its cell in column $c$ the physical date
$$
 \left\lfloor (r-1)h/2\right\rfloor+X_c-(r-1)B. \tag{5}
$$
The $r$th half-row is inside active row $\lceil r/2\rceil$. In particular $X_1=40B$ is after the retirement prefix and $X_{\max}\le(30+30s)B=o(h)$. All even-half-row slots are to the right of the other half-row endpoint block. Assign the visits of half-rows seven and later in the tail, in their original order within each task.

For a helper let $p=2$ for an ordinary label and $p=3$ for a middle label. Within the first six half-rows the table's first visit is in half-row at most $p$. Every return spans at most $p$ half-rows. At equal span $p$ the ending column is no larger than the starting column, as one can check from the three words. The physical return is then at most $ph/2-pB+1$ by (5). Shorter spans and first waits are at most $(p-1)h/2+O((s+1)B)$, so all meet the actual helper deadline. Every ordinary helper finishes by half-row six. Any middle helper still due at the tail has its previous visit in half-row five or six. Its next wait is at most $h+o(h)$. For the residual task, $j=1,2$ gives $(j+1)e>T+L$. Its dates from (5) and the tail have first and return waits bounded by $3h/(j+1)+X_{\max}+6B+6(q+s)+2$, which is less than $e$. At $j=3$ its three first-half-row dates finish by $X_{\max}=o(h)$, within its comparable deadline.

Between consecutive active rows each of the six columns moves $2B-k$ ranks to the left. Its entire movement lies within $4B$ ranks. Place this symbol and ordinary guards in its own block, with guards in stable order. Each guard moves to the right by at most one rank per step and hence meets its deadline since $x\ge1-k$. The $10B$ spacing makes these blocks disjoint. Extend the initial group of blocks to the beginning of each active row. In that group and the group near the half-row, fill all intervening gaps of sublinear length with stationary guards. Together with the high or fallback endpoint blocks this fixes only $O((s+1)B+q)=o(h)$ positions and leaves a bounded number of ordinary intervals of linear length. All new guard first visits are well before $h-W$. The $O(s)$ helpers and the new guards cost $o(kh)$ in capped ordinary allowance. Thus (2) and the same interval permutations finish the calendar.

## Concentration and the cutoff for arbitrary secondary lists

Now suppose $q\to\infty$ and $s=o(q)$, with either sparse count allowed to be zero. The [range reduction](../single_band/single_band_sparse_reduction.md#reducing-the-range-of-exceptional-deadlines) puts the additional deadlines between fixed positive multiples of the scale, removing only secondary labels and shifting the original bands by $o(n)$. It applies because the ordinary density tends to one, so the total exceptional density tends to zero and the minimum deadline diverges. More directly, if $m=n-v$ deadlines are at most $n+w$, each exceptional deadline is at least $(n+w)/(v+w)$ when $v+w>0$.

We first show that in a failing sequence only boundedly many tasks can stay a fixed distance from all three centers. This will allow a new choice of the residual list. Keep the original scale $g$ after trimming, so the reduced total count is $g+o(g)$. Write $S=\{1,3/2,3\}$. On a failing sequence, for every fixed $\varepsilon>0$ only boundedly many labels have $\operatorname{dist}(d/g,S)\ge\varepsilon$. Indeed, the pure theorem proved above has a uniform consequence. With $q\to\infty$, it applies for sufficiently large $g$, sufficiently small $q/g$ and sufficiently small fixed relative widths about the three centers, provided the task count differs from $g$ by a sufficiently small fixed fraction of $g$. Otherwise a diagonal sequence would contradict the theorem.

Suppose the count outside one fixed neighborhood is unbounded. Choose a smaller fixed $\theta>0$ within the uniform width above. Pass to a subsequence on which the count $v$ at distance at least $\theta$ tends to infinity. It is at most $s=o(q)$. Reserve these $v$ tasks with $v$ genuine ordinary labels and $v$ labels from the larger original sparse group. On a further subsequence that group's center is a fixed $\lambda\in\{3/2,3\}$. The [two-anchor reservation argument](secondary_outer_profile.md#reserving-tasks-separated-from-all-three-centers) gives a vacant initial segment of $9v$ days, at most $I$ reservations in the first window of $P=g+o(g)$ days and at most $J$ in any window of that length. Here $P$ bounds all genuine ordinary deadlines, $I\le J\le9v$, and for some $\xi>0$
$$
 (I+2J)/3\ \le\ gp-\xi v,\qquad p=\sum_{\rm reserved}1/d .
$$
To check its separation hypothesis, neither $1,\lambda$ pair lies in a scaled binary template $\{1,2\}$. In a scaled ternary template $\{1,3/2,3\}$ their ratio fixes the scale uniquely at one. The third reserved group stays a fixed distance from that template.

Retire $\lfloor(J-I)/3\rfloor$ genuine ordinary labels in the vacant prefix. Tighten the remaining original ordinary deadlines by $J$ and all others by $4J$. The first-window loss including retirements is at most $J$, and a return window of length $P$ after the prefix loses at most $J$ days. The other retained deadlines are at most $(3+\theta)g+o(g)<4P$, so four windows suffice for the lift. Genuine ordinary density increases by at most $(1+o(1))J/g$, and the $O(q+s)$ other labels by $O((q+s)J/g^2)=o(v/g)$. The retirements free at least $\lfloor(J-I)/3\rfloor/P$. The tightened density is thus at most $1-p+((I+2J)/3+1+o(v))/g\le1$. Its task count is $g+o(g)$, its sparse count is $q+O(s)$, and all retained deadlines are within $\theta g+o(g)$ of their assigned centers. The uniform pure theorem and the lift contradict failure.

If $b$ stays comparable to $q$ along a subsequence, the late-helper construction already applies directly. More generally, for $b\to\infty$ one can choose the three neighborhoods to shrink slowly enough that the outside count is $o(b)$. Their widths still cover the original bands. Reclassifying inside them gives the same conclusion even for $s\gg b$.

It remains to handle a subsequence with $a\to\infty$ and $a\ge q/2$, without any lower bound on $b$. Assign every task the weight $w_i=3,2,1$ of its nearest center in $\{g,3g/2,3g\}$. Let $H=\sum w_i=3g+o(g)$ and $E_i=H/w_i$. First we claim that only boundedly many positive offsets $d_i-E_i$ can exceed a fixed constant along a failing sequence. Let $K$ be the largest integer for which some weight group contains $80K$ labels with $d_i-E_i\ge80K$, or zero if none qualifies.

If $K\to\infty$, the fixed-neighborhood count just proved lets us choose shrinking neighborhoods of all three centers with only $\ell=o(K)$ outside. Retire those $\ell$ tasks in the first $3\ell=o(g)$ days and shorten all remaining deadlines by $3\ell$. Write $H'=\sum_{\rm retained}w_i$ and $h'=\lceil H'/3\rceil$. The retained tasks are in three bands of width $W'=o(g)$ about $3h'/w_i$. At least $80K-\ell$ witnesses still have actual offset at least $80K-3\ell-2$, since $H'\le H$. The pure construction has a qualifying source of size $k\ge K$ eventually. The ideal, unshortened instance has density at most one. Shortening changes the weighted sum on the left of (1) by $O(\ell g)=o(kh')$. Thus (2) still gives $\Omega(kh')$ free ordinary allowance and a positive fraction of eligible guards. The high-source construction uses the actual deadlines for all endpoint and return tests and costs $O(kW')=o(kh')$ in the permutation intervals. It schedules the shortened tasks, and prepending the retirements gives a contradiction. This proves that $K$ is bounded on a failing sequence. Maximality then gives constants bounding both the count and the threshold in the claim.

Since $\sum_i(H/d_i-w_i)=H(\rho-1)\le0$, its positive part sums to at most the absolute sum of its negative part. The latter is $O(1)$ because bounded positive offsets contribute $O(1/g)$ each, and each of the boundedly many remaining positive offsets contributes at most three. For $d_i<E_i$ use $E_i-d_i=(d_i/w_i)(H/d_i-w_i)$. All deadlines are comparable to $g$ after trimming, so both sides of the deviation satisfy
$$
 \sum_i |d_i-E_i|=O(g). \tag{6}
$$

Sort the absolute deviations in (6) in decreasing order $A_1,A_2,\ldots$. Choose an integer $M\to\infty$ sufficiently slowly that $M=o(a)$ and $M(q+s+M)=o(g)$. Among powers of two $t$ in $[\sqrt M,M]$ there is one with
$$
 t A_{t+1}=O(g/\log M).
$$
Indeed the disjoint rank intervals $(t/2,t]$ each contribute at least $(t/2)A_{t+1}$ to (6). Designate the $t$ largest deviations as the new residual list. The others have width $W_0'\le A_{t+1}+3t$ about their recomputed centers, because dropping their $t$ weights changes $H$ by at most $3t$. The retained middle group has at least $a-t$ labels and its count tends to infinity. Its count together with the retained late count is at most $q+s$. Hence $t=o(a-t)$ and $t(W_0'+q+s+t)=o(g)$. The middle-helper construction (4) applies, contradicting failure. This proves the theorem for every split of the two sparse populations and every additional list of size $o(q)$.

In the [single-band structural reduction](../single_band/single_band_sparse_reduction.md), the alternative $\{3/2,3\}$ can therefore be excluded in full. The [half-period absorption theorem](sparse_half_secondary.md) also excludes the last growing alternative. General locally finite profiles remain open.
