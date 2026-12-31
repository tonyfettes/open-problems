# An induction on the tail hole for unbounded deficit

Reviewed 31 December 2026. Base [a7e8565](https://github.com/tonyfettes/pinwheel-scheduling/commit/a7e8565f6f5728826e899abb668657e1198bad3a).

## Statement

There are $m$ short tasks of integer deadline $a$ and $b=n-m$ long tasks of integer deadlines $d_i>a$. Put
$$
 D=\min_i d_i,\qquad k=\Delta=n+2m-D,\qquad T=3n=D+2b+k.
$$
Assume $a<n$ and $m/a+\sum_i1/d_i\le1$. A legal triple $f<s<t$ of deadline $d$ satisfies $\max(f,s-f,t-s)\le d$. On $[1,T]$ there is one arbitrary hole, a deficient short row $X$ with pair $x<y$, and legal full rows otherwise. Allow all four initial types of the [equal-donor theorem](hall_equal_donors.md).

| Type | Conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Late | $x=a+1,\ y\le2a+1$ |
| Exceptional | $a-m+1\le x\le a,\ y=2a+2$ |

Full rows may exchange visits or move a visit to the hole, remaining legal after every move. A deficient row may take a date completing it, either finishing at the hole or passing the defect to a donor of weakly larger deadline. Its removed date witnesses extendability.

**Theorem.** For every integer $k\ge2$, suppose
$$
 \boxed{\quad 3(m-k)\ge k+1,\qquad a-m\ge 2k+3.\quad} \tag{1}
$$
Then every such calendar admits monotone completion with **one strict transfer and no equal transfers** before insertion. Long deadlines may vary arbitrarily subject to the given conditions.

For example $k=3$ needs only $m\ge5$ and $a-m\ge9$ in this theorem. The bound is sufficient. For $k=1,2$ the earlier [boundary](hall_equal_donors.md), [one-short](hall_one_short.md) and [two-short](hall_two_short.md) results cover wider ranges. Section 7 shows a specific obstruction to using the same preparation without restrictions.

The induction keeps the original calendar and deadlines. After normalization we account for exactly $k-1$ tail dates outside the two long rounds. We then move the hole to $D+q$ with $1\le q\le k$. The inductive assertion concerns all such residual states. A recursive move reduces $q$ and can be used directly on the given calendar. This avoids needing a density-preserving deletion of a task.

Write $P=k+1$. We will use
$$
 b\ge a-m+1\ge2k+4,\qquad D-a\ge2m-k+1,\qquad D-b=3m-k\ge3k+1.
$$
In particular $m>k$. A prefix date is a day through $D$. The remaining dates form the tail. We use two elementary moves after sorting the affected row. A last visit can move earlier, and a visit can be delayed through its own deadline.

## 1. Prefix normalization

Let $L$ count **short visits** in the tail, $c$ the number of **full short rows** with at least one such visit, and $h$ the hole. Call a long row a duplicate when it has at least two prefix dates. For $h>D$ there are
$$
 b-k+1+L
$$
long prefix visits. There is one fewer if $h\le D$.

For $h>D$ put $p=h-D$. Use either of the two pulls from the [penultimate layer](hall_penultimate.md), abbreviated P2 below.

1. If a long label repeats in $[p,h)$, move its rightmost visit there to $h$. The predecessor covers the gap.
2. Otherwise, if a duplicate $(f,s,v)$ occurs in this window, then $f<p$. Move $f$ to $h$. If $s<p$ the result is $(s,v,h)$ with $v\ge p$. Otherwise it is $(s,h,v)$ with $v>h$. In both cases $s\le D$.

These moves decrease $h$ and preserve each represented long row's presence in the prefix.

### Obtaining enough complete prefix rows

While $c\ge k$, move the latest of the $c$ tail lasts to the hole if the hole is earlier. Otherwise all these lasts precede $h$, so $h>D$ and a duplicate exists. Try the pulls. Suppose neither works. Let $S$ count short dates outside $[p,h)$ and $M$ count long labels absent from it. By the window length and absence of repetitions,
$$
 S+M=k-1.
$$
In particular $p\le a$, since the $m-1$ full short firsts cannot all be outside. All duplicates are absent and have $s<p$.

Let $t$ be the earliest of the $c$ tail lasts. For an absent duplicate $(f,s,v)$ with $v>h$, move $f$ to $h$, splitting the gap from $s$ to $v$. If $v<p$ and $v\ge t-D$, exchange $s$ and $t$. The new long triple $(f,v,t)$ fits since $v<p\le a$ and $t-v\le D$.

Otherwise every duplicate lies strictly before $t-D$. Consider the $h-t$ dates $u=t-D,\ldots,p-1$. At most $S$ are short. Each represented-in-the-window long label appearing here has an immediate successor after that occurrence and before $h$. Each absent nonduplicate loses at most one candidate because $u<p\le D$. Thus at least $h-t-(k-1)$ distinct immediate successors precede $h$. There are at most $h-t-c$ long dates in $(t,h)$, since $c-1$ other short lasts occur there. Some successor precedes $t$. Exchange it with $t$. The new long gap is covered by $t-u\le D$, even with an intervening visit after sorting. Any gap to a following visit beyond $t$ shrinks.

Every short change in this loop strictly decreases the sum of $(v-D)_+$ over full short visits $v$. All other moves decrease $h$. Hence eventually $c\le k-1$. There are at least $m-k$ full prefix short rows. Make days $1,\ldots,P$ short in order. For each nonshort day use the latest visit of these rows, moving it into a hole or exchanging with a long visit. That latest visit is later than the day being filled by $3(m-k)\ge P$. The displaced long visit is only delayed through $D$.

### Counting the omissions

Preserve the first $P$ days as short. Now whenever $h>D$ and a duplicate exists, a pull works. In the absence of both pulls a duplicate would have $f<p$ and be absent from the window. If $p\le P+1$ its first is on a reserved day, impossible. Otherwise $S\ge P$ contradicts $S+M=k-1$.

While $L\ge k$, pull the hole back to the prefix and move a full short tail last there. A duplicate exists while pulling by the prefix count, and $X$ contributes at most one tail visit since $x\le a+1\le D$. This is where $k\ge2$ is used. Once $L\le k-1$, if $h\le D$ put the last of an unrepresented long row into $h$. Such a row exists by counting. Whenever a duplicate remains with $h>D$, pull back again. Each insertion increases representation, which is preserved during pulls. Finally $h>D$ and there are no duplicates. Move the last at $T$ into $h$ if needed. This is a long last because all short dates are at most $3a<T$.

Call long rows with a prefix first ordinary and the others missing. Their numbers are $K=b-r$ and $r$, where
$$
                 r+L=k-1. \tag{2}
$$
In particular $K\ge2$. Extend the reservation to days $1,\ldots,P+r$ by the same latest-visit exchanges. There are at least $m-1-L=m-k+r$ full prefix short rows. The extra $r$ reserved dates will only be needed during long-row ordering.

## 2. Putting all missing firsts before the two long rounds

Omit the $L$ short tail dates, the current $r$ missing firsts and the hole $T$. On the remaining $2b$ tail dates order the two selected visits per row using the [two-round procedure](hall_one_short.md) of P2, Section 3. Here is why it works with more omissions.

* If a rank gap exceeds $b$, the $b$ positions immediately before its later visit contain both visits of a different row. Exchange the two later visits. The excessive gap strictly shortens and the other gap is at most $b$. The sum of positive rank excesses over $b$ therefore decreases.
* In order of earlier visits, swap adjacent inverted later visits to remove inversions. The old outer rank gap bounds both new gaps.
* Swap adjacent later-before-earlier inversions in time to separate the rounds. The $i$th earlier visit has rank at least $i$ and the $i$th later visit rank at most $b+i$ throughout this step.

A newly enlarged selected gap costs at most $b+k-1\le D$ days. Earlier selected visits never move later. A missing row's fixed first $c_0$ may be crossed. If its earlier selected visit is now before $c_0$, the initial part through $c_0$ fits since $c_0\le d_i$, and any part after $c_0$ is covered by the selected gap. Thus the argument applies even if the actual first changes.

With fixed pairs, ordinary firsts have only lower bounds, each second minus its row's actual deadline. Any feasible assignment of these firsts is reachable by swaps. Fix positions in decreasing order of lower bound, exchanging the desired first into each position. The displaced date fits the weaker position. In particular the $j$th sorted first is at least $j+P+r$, and its ordinary position in pair order has index at most $j+r$, so sorted assignment works.

Let $U$ be the first $r$ nonshort tail dates. Induct on the length of the initial segment of $U$ occupied by the frozen missing firsts. No selected visit can cross that segment, since its dates precede all selected slots. If it is incomplete, let $v$ be the first date of $U$ outside it, hence the first selected visit. If $v$ has become an actual missing first, refresh the frozen firsts and repeat. Otherwise take the largest actual missing first $g$. Then
$$
 v<g\le D+b+k-1,
$$
since every actual missing first is at most its earlier selected visit. Exchange $v$ and $g$ with the following preparation.

* If the row holding $v$ is ordinary, give it the largest ordinary first, at least $K+P+r=b+P$, sorting the rest in order. Losing one rank of slack still suffices for every other row. If that row is missing, its actual first precedes $v$ and is greater than $D$.
* That first reaches $g$. The old later selected visit is at least $D+b+1$. If $g$ crosses it, the new final gap is at most $k-2$, and otherwise the final gap decreases.
* On the row giving up $g$, the new first $v$ fits. If $g$ was its fixed date, the next visit is at most $D+b+k-1$, less than $v+D$. Otherwise its fixed date remains and the next visit is at most that date, which is at most its deadline.

Re-freeze actual missing firsts and repeat. The initial segment grows by at least one. Once all of $U$ are firsts, order the two rounds one last time. No frozen first can now be crossed. There are at most $r$ improvements.

Write the final two rounds and terminal hole as
$$
 v_1<\cdots<v_{2b+1}=T,\qquad D+i\le v_i\le D+i+k-1.
$$
The $r$ missing firsts precede $v_1$. Each pair position $i$ holds $v_i,v_{b+i}$. Sort ordinary firsts. Pass missing rows to the right end by swapping adjacent pairs, seconds then thirds, keeping firsts on their rows. Move a minimum-deadline ordinary row to position 2 by adjacent pair swaps, sorting ordinary firsts again after each such swap. An ordinary row of rank $j$ can reach even index $j+r+1$ by the reservation. Missing firsts reach all seconds. Intermediate final gaps span at most $b+1$ ranks. Now release the extra $r$ reserved days, keeping the first $P$ short.

## 3. One promotion and a shift past the defect

### Simulating a vacancy

As long as days $1,\ldots,P$ stay short, the $j$th sorted ordinary first is at least $j+P$. We will assign full ordinary firsts to their full positions in order. The following bounds justify this throughout.

| Stage | Largest possible second for the $j$th full ordinary position |
|---|---|
| Before the transfer | $D+j+k-1$ |
| Skipping position 2 before the shift | $D+j+k$ |
| Skipping position 2 during and after the shift | $D+j+k+1$ |

Thus we may simulate moving a short date $u>P$ to a vacancy $v$ occupied by a full ordinary first. In the list of firsts replace $v$ by $\min(u,v)$ and sort. Restore $v$ in that same position without re-sorting, an increase still through $D$. Reach this assignment by the lower-bound swaps of Section 2. Now exchange $u,v$. The new first $u$ fits. The simulation never changes the actual hole.

Here is the prefix clearing procedure, with the details of the width estimate. Freeze all short rows having tail visits, and optionally one more short row such as $X$ or a chosen prefix row. Keep the first $P$ days fixed. For $l$ short rows with tail visits, at most $2l$ of their dates are in the prefix. If $e$ additional rows are held, $e=0$ or $1$, the number of active short rows is at most $m-l-e$, and at most $P+2l+3e$ prefix places are excluded. Before transfer count $X$ among the $l$ if applicable. Always $l\le L\le k-1$. Therefore, with $Q$ active rows and $F$ excluded places,
$$
 Q+1+F\le m+P+l+3\le m+2k+3\le a. \tag{3}
$$
A date outside the excluded set can be freed as a full ordinary first. Repeatedly move the latest movable short visit into the earliest simulated vacancy if earlier, decreasing the sum of movable dates. If the target is still occupied, use the ordered-slot lemma with frozen initial visits ([P2, Section 2](hall_penultimate.md)) on the compressed short visits and the next vacancy. There are no gaps except the excluded places through that vacancy, so (3) covers both the initial waits and all positive spans of $Q+1$ ranks. A frozen visit of an active row lies before this board. Rows with no movable visits can be dropped from the count. There is always a vacancy since $K-1\ge1$.

### Choosing the date

Hold $X$ and all short rows meeting the tail. Choose an extension $u\in[P+1,D]$ of $X$ outside the other held rows.

* A legal pair accepts every date through $\min(D,y+a)$ except its two dates, giving at least $a$ choices before excluding the reservation. A late pair accepts $[1,a]$. In either case $a-P>2(k-1)$.
* A gap pair accepts $[x+1,\min(D,x+a)]$. Above $P$ this gives at least $\min(a+1-P,D-a)$ choices.
* An exceptional pair accepts $[a+2,\min(D,x+a)]$, of size at least $\min(a-m,D-a-1)$.

Each other short row meeting the tail has at most two prefix visits and at most one above $a$. For the exceptional pair, $\min(a-m,D-a-1)>k-1$ suffices because the entire interval is above $a$. For a gap with $x+a>D$ use just $[a+1,D]$, also of size greater than $k-1$. An untruncated gap interval above $P$ has at least $a+1-P>2(k-1)$ dates. Thus a choice always exists.

Clear $u$ by the vacancy procedure. Assign $u$ to position 2, and the other firsts in increasing order around it. Its second is $v_2\le D+k+1$ and $u>P$. Let $X$ take $u$. This is the only transfer before insertion. Position 2 stays deficient with its pair untouched. All short rows are now full. Rematch the remaining ordinary firsts in order.

### The shift

Use the skip from the [two-short proof](hall_two_short.md), now with position 2 fixed. In decreasing order $j=2b,\ldots,1$, skip $j=2,b+2$ and move each other $v_j$ into the current hole. The rank step is at most two. A final gap throughout spans at most $b+2$ ranks, costing at most $b+k+1\le D$. The second at position 1 moves to $v_3$ and at each full position $i\ge3$ to $v_{i+1}$. This proves the last line of the table. Missing firsts reach all shifted seconds, which are at most $D+b+k$. The hole is now
$$
 w=v_1,\qquad D<w\le D+k.
$$
Every missing first precedes $w$. The second and third of position 2 have not moved, so their final gap remains legal. Every full long second exceeds $w$. Position 2 can finish on **any** released prefix date above $P$, since $v_2-D\le P$. Its deadline is minimal among ordinary rows.

## 4. Preparing the short rows

Let $A$ be the set of short rows meeting the tail after promotion, $l=|A|$. The other $m-l\ge m-k+1$ rows are full prefix rows.

**Removing reserved dates from a chosen row.** Suppose the chosen row holds a date through $P$. Some other full prefix row $Y$ has last date above $P$, since there are at least $m-k$ other prefix rows with at least $P$ visits in total, and the chosen row occupies a reserved date. If its last exceeds $a$, hold $A$ and $Y$ and clear a date in $(P,a]$ outside those rows by (3). There is room since $a-P>2l+3$. Move the last of $Y$ there by simulation. Repeat until $Y$ lies through $a$. It still has a visit above $P$. Exchange its last with a reserved visit of the chosen row. On the chosen row this delays a visit through $a$, and on $Y$ the last moves earlier. Repeat until the chosen row has no reserved dates. The clearing steps preserve the reserved dates even when the chosen prefix row participates in them.

**Designating a prefix triple.** Given a legal target $(f,s,t)$ in $(P,D]$ outside $A$, take a full prefix row $R$ and remove its reserved dates as just described. Hold $A$ and $R$ during each clearing. Compress $R$ to the earliest three dates in $(P,D]$ outside $A$ by replacing lasts by earlier available dates. Reverse a compression of the target to these same three dates. Clear each required destination by (3) before simulating its use. This reaches the target without changing the hole or the deficient row.

**Aligning the rows in $A$ when $D\ge2a$.** Each has just a late last and two prefix visits $f\le a<s\le2a$. Remove their reserved dates as above. Sort firsts to agree with seconds, then lasts to agree with seconds. For inverted firsts, the earlier second can take the smaller first because it reached the later second, and the later second gets a larger first. For inverted lasts, the earlier second gets an earlier last still above $D$, and the later second can reach the larger last.

Index in decreasing order of last date by $j=0,\ldots,l-1$. In that order delay each first to $a-j$ and each second to $2a-j$, using prefix clearing with $A$ held, followed by the simulated exchange on the selected row. The current first and second are no larger than their targets by distinctness and order. No other row of $A$ occupies a needed destination. The first moves through $a$, and the new second makes a gap exactly $a$ and only shortens the wait to the last. All these targets exceed $P$. This gives
$$
               (a-j,\ 2a-j,\ t_j),\qquad t_0>\cdots>t_{l-1}>D. \tag{4}
$$
The removal of reserved dates before these delays is important. Otherwise the simulated move could give a reserved date to a long row.

## 5. Induction for all remaining offsets

Write the hole as $z=D+q$. Keep the original classes of ordinary and missing rows. At the start $q=w-D\le k$. Maintain these conditions.

1. The hole satisfies $D<z\le w$. The two rounds after shifting and the deficient pair at position 2 are unchanged. All full long seconds are greater than $w$.
2. Full ordinary firsts are in $(P,D]$. Missing firsts are in $(D,w]$. Every missing first greater than $z$ stays there during later descents.
3. The short tail visits are all fixed when $D<2a$. For $D\ge2a$ maintain (4), including the descending order of lasts. The first $P$ days stay short.

In particular every date in $(D,w]$ except $z$ is a short tail visit or a missing first. We prove completion by strong induction on $q$.

**A long first can move.** If a full ordinary row has deadline at least $z$, move its first to $z$ and insert the released date at position 2. This is legal because the first is delayed through its deadline and releases a date above $P$. Otherwise all ordinary deadlines, including that of position 2 by minimality, are less than $z$. If a missing row with first $g<z$ has deadline at least $z$, move $g$ to $z$. This again delays a first through its deadline. Recurse with $g-D<q$.

Suppose neither rule applies.

**If $D<2a$.** We can finish immediately. Exclude the prefix dates of $A$. Take the largest available $f\le a$, the largest available $t\le D$, and the largest available $s<t$ with $s\le f+a$. To check the choices, let $B$ excluded dates be at most $a$ and $C$ be above $a$. Then $B+C\le2l$, $C\le l$ since each row has a first through $a$. Thus $f\ge a-B>P$. There are at least two available dates above $a$ since $D-a\ge2m-k+1$. If $t-1$ limits $s$, count the top two available dates through $D$. Otherwise count through $f+a$. This gives
$$
 s\ge\min(D-1-C,2a-B-C)\ge\min(D-1-l,2a-2l).
$$
Both lower bounds on the right exceed $a$ and are at least $z-a$, using $z\le D+k$, $D<2a$ and $a\ge 3k+4$. Consequently $f<s<t\le D<z$ and $z-s\le a$. Designate this prefix triple by Section 4, move $t$ to $z$, then insert $t$ at position 2.

**If $D\ge2a$.** Let $J$ count the short lasts above $z$. Every long deadline at least $z$ belongs to a missing row starting strictly above $z$. There are $k-1$ missing firsts and short tail visits in total by (2). Exactly $q-1$ lie below $z$ in the tail, since these fill $D+1,\ldots,z-1$. So at most $k-q-J$ long deadlines can reach $z$. This counts even short lasts beyond $D+k$ correctly.

At least $b-(k-q-J)=z-3m+J$ long deadlines are at most $z-1$. Density now gives
$$
 \frac ma+\frac{z-3m+J}{z-1}\le1,\qquad
 z-1\le (3m-J-1)\frac am,\qquad
 \boxed{z\le 3a-J-1}. \tag{5}
$$
The last bound uses $a>m$ and integrality. This is the only use of density.

* If $J<l$, the largest short last below $z$ is $t_J$. Its second in (4) is $2a-J$, so it can move to $z$ by (5). The descending order is preserved. Recurse at $t_J-D<q$.
* Otherwise all $l=J$ lasts exceed $z$. Designate the prefix triple $(a-J,2a-J-1,2a-J)$. It avoids all the firsts and seconds in (4), lies above $P$ and ends through $D$. Move its last to $z$, legal by (5), and insert the released date at position 2.

For $q=1$ no earlier tail visit exists and both recursive branches are impossible. This proves the induction and the theorem. There are at most $k-1$ recursive hole moves. None changes the deficient row. $\square$

**What the induction needs.** The count in (5) does not use the two inequalities in (1). It works for every $k$ in a state with (2), the indicated arrangement of firsts and seconds, and the deadline comparison at the deficient position. We use (1) to prepare such a state, simulate prefix vacancies and guarantee room for the designated short triple. The result does not assert that an arbitrary input at deficit $k$ reduces to a smaller input at deficit $k-1$.

## 6. Reproduction

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_delta_induction.py
~~~

The checker constructs every move, checks each resulting calendar, then independently replays the chronological word using the verifier from P2. It asserts exactly one strict transfer and no equal transfers. The generated samples are filtered for legality and density.

| Family | Successful replays |
|---|---:|
| Arbitrary holes, $2\le k\le9$ | 792 |
| Failing tightenings, $2\le k\le9$ | 787 |
| Initial duplicate and predecessor cases | 3 |
| Full-depth examples | 39 |
| **Total** | **1,621** |

In the last family take $m=k+\lceil(k+1)/3\rceil$, $a=m+2k+3$ and $D=2a$. Place omissions at $D+1,\ldots,D+k-1$. Use only short lasts, only missing firsts, or alternating types. A missing first at $D+i$ has deadline $D+i+1$, all ordinary rows have deadline $D$, and the short rows with late lasts already have (4). The first hole after shifting is $D+k$. The code asserts that the particular descent visits every offset from $k$ to 1 for $k=2,\ldots,12,16,24$. These are tests of the construction. They give no lower bound on the length of other repairs.

## 7. Where this preparation stops

Consider $m\ge2$, $a-m\ge5$, $b=2(a-m)$ and every long deadline $D=2a$. Then density is one and $k=m$. Give $X$ the legal pair $(m,a+m)$. While this pair stays fixed, every full short row needs at least two prefix dates and every long row needs at least one. The prefix has exactly $2m+b=2a$ dates. Thus **no full short row can lie entirely in the prefix**, even after arbitrary legal full-row swaps and hole moves. Section 1 cannot obtain its required complete prefix rows.

This obstruction occurs in actual calendars. For $j=1,\ldots,m-1$ give the other short rows $(j,a+j,2a+j)$. List the remaining prefix days as $f_1<\cdots<f_b$. Give long row $i$ the triple
$$
             (f_i,\ D+m-1+i,\ D+m-1+b+i).
$$
The hole is $T$, and $f_i\ge m+i$. Shifting all long seconds and thirds one day right from the end works since $b+1\le D$ and each shifted second is at most $D+f_i$. Insert $D+m$ at $X$. This example blocks the prefix preparation but itself admits a repair with zero transfers.

A useful next question is whether one can use a short row with only two prefix dates in the vacancy procedure, or sometimes leave the defect on $X$ and shift directly. The single-short mixed-helper case at $k=2$ is also outside (1). No unrestricted monotone completion theorem follows here.
