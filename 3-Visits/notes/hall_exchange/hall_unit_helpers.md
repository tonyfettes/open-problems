# One short task at D = n with long deadlines D and D+1

Reviewed 31 December 2026. Use the calendar, moves and four types of deficient pair in [the single-helper note](hall_single_helper.md). Here $6\le a<D=n$, $T=3D$, $b=D-1$ and $k=D-a$. The $b$ long deadlines are $D$ or $D+1$, with minimum $D$. Call the $p$ rows of deadline $D+1$ helpers.

**Theorem.** If $p\ge k+1$ and $D<2a$, every such calendar admits monotone completion with at most ten transfers before insertion, of which at most two are strict. This covers the entire profile under density at most one. Indeed
$$
 \frac1a+\frac{D-1}{D}-\frac{p}{D(D+1)}\le1
 \quad\Longrightarrow\quad
 p\ge\frac{(D-a)(D+1)}{a}>k.
$$
Since $p\le D-2$, this also gives $k<a$.

Our target just before shifting the tail will have $X=(1,2,k+2)$. The first $k$ long positions and the last one will be helpers. The two extreme helpers can pass day $D+1$ back and forth while the other rows shift. At the end $X$ moves its **middle** visit to $D+2$.

## 1. The two possible omissions

The prefix is $[1,D]$. At most one long label misses the prefix, since it would have to start at $D+1$. If $y\le D$, exactly one helper does so, the hole lies outside and all other long rows have one prefix first. If $y>D$, normalize as in Section 1 of the single-helper note. To check that argument with multiple helpers, suppose a row is missing and $h>D$. There is exactly one duplicate $Q=(f,s,t)$ with $s\le D<t$. Use the repeated-label pull in $[h-D,h)$ if possible. Otherwise $Q$ must occur there. If absent, both short dates would be there by counting, so $s<h-D\le x\le D$ and $t\le s+D+1\le h$. This contradicts absence since $h$ is free. Drop $f$ to the hole as in that note. The pulls decrease $h$ and preserve prefix representation. Once $h\le D$, put the missing row's last there.

Move the hole to $T$ and apply the same two-round ordering. Omit $D+1$ when $y\le D$, and omit $y$ otherwise. The ordered visits in position $i$ are $v_i,v_{b+i}$ for the ordered slots of $[D+1,T-1]$ with that omission. The possible separate first $D+1$ simply precedes both selected dates. Throughout, refer to indices by position and keep deadlines attached to labels. Rematch real firsts only among full rows with a prefix first, in decreasing order of second minus deadline, as in the single-helper note.

## 2. Reduction to a full short row in the prefix

**When $y\le D$**, take any prefix extension into $X$. This is a first of a long row. The desired state below is already reached.

**When $D<y<2D$**, write $j=y-D$. The seconds are $D+i+\mathbf1_{i\ge j}$ and the thirds $2D+i$. For a legal or late pair take day 1. For a gap take $x+1$ and exchange $x$ with 1 if $x>1$. For an exceptional pair take $a+2$ and exchange $a$ with 2. Each taken date is a prefix first. We now have $X=(z,s,y)$ with $z=1$, or with $z=2,s=a+2$ in the exceptional case. In particular $j\le s-k\le s-1$.

If the deficient row is ordinary, move the defect to $q=b$. If it is a helper, move it to the rightmost helper position $q$. One transfer suffices. Unless already there, take the first on that later position. A later second on a helper requires a first at least as late as the earlier ordinary second requires, since the deadline advantage is just one. The same-deadline cases follow immediately.

**The frozen position satisfies $q\ge s-1$.** This is automatic for $q=b$. Otherwise all positions after $q$ are ordinary. If $q<s-1$, then indices $i\ge s-1$ have seconds at least $D+s$, requiring firsts at least $s$. But the $s-2$ available firsts through $s-1$ would have only $s-3$ positions before $s-1$ once $q$ is skipped.

Sort the real firsts, skipping $q$. For $z=1$, each position $i<q$ gets at least $i+1$, and so does each $i>q$ because $i\ge s$ and both short prefix dates are then skipped. If $z=2$, only the first position may get less. In this case $j=2a+2-D\ge3$ and its second is still $D+1$.

Pull $y$ left to $D+1$ by adjacent swaps, advancing each crossed second from $D+i$ to $D+i+1$. All crossed indices are below $q$ and their final gaps decrease. For $z=2$, first do just the exchange at $j-1\ge2$, then change $(2,a+2,2a+1)$ to $(1,a+1,2a+1)$ by exchanging $a+2$ with $a+1$ and 2 with 1. Sort the firsts again and continue. Finally swap $D+1$ on $X$ with the prefix first of any full helper. Such a helper exists since $p\ge2$. This delays its visit through its deadline and replaces a short last by an earlier day.

**Common state.** Except for the endpoint in Section 5, $X$ is now full in the prefix. The hole is $T$, and every long row has the pair
$$
     D+i+1,\qquad 2D+i
$$
at its index $i$. One full helper $M$ also holds $D+1$, one row has only its pair, and all other rows have a prefix first. When entering from $y>D$, an ordinary defect is necessarily at $b$.

## 3. Put helpers at the required positions

Compress $X$ to $(1,2,3)$ by exchanging its last with the earliest missing day. Displaced firsts only move later through $D$. Sorted real firsts are now $e_j=j+3$. With two skipped positions (the holder of $D+1$ and the defect) the $j$th full prefix position is at most $j+2$, so even an ordinary row can reach its second.

**Get a helper defect.** If the defect is ordinary, move it first to the last position other than $M$, unless already there. Taking that later first works even if the later deadline is $D+1$, by the one-day argument above. If the defect is still ordinary, give $D$ to any full helper other than $M$, assigning other real firsts in order. This works since the defect is at the last position available outside $M$. Each other assigned index skips at most two earlier positions, those of $M$ and the chosen helper. Now let the ordinary defect take $D$. This reaches a helper defect.

**Place the holder of $D+1$ at $b$.** First let the rightmost helper hold $D+1$. If that helper is deficient it takes $D+1$ from $M$. If full and different from $M$, exchange its first with $D+1$. The earlier helper accepts the later helper's first. Sort the real firsts. Move the holder right by swapping thirds and then seconds with each neighbor, leaving $D+1$ fixed. The neighbors are all ordinary and move to earlier positions. The holder's intermediate last gap is at most $D$ and its earlier selected visit is at most $2D$.

**Place the defect at 1.** If it is elsewhere, let it take $D+1$ from the helper at $b$. Move the new holder left to 1 by swapping seconds then thirds with each neighbor, keeping $D+1$ fixed. Every displaced row keeps its rank among rows with a real prefix first, so $e_j=j+3$ still suffices. The holder's last gap is at most $D$. Let $b$ take $D+1$ back. Thus a helper is deficient at 1, and another starts at $D+1$ at position $b$.

**Fill positions $2,\ldots,k$ with helpers.** Sort the real firsts at $2,\ldots,b-1$, giving position $i$ first $i+2$. Bring the remaining required helpers left by adjacent full exchanges of firsts, seconds, then thirds. The earlier first even reaches the later second and the temporary last gap is at most $D$. There are enough helpers since $p\ge k+1$.

## 4. Rotate day $D+1$ and finish

Put $s=k+2\le a+1$. Replace 3 on $X$ by $s$ if different. In the desired sorted assignment to positions $2,\ldots,b-1$ the first at $i$ is
$$
 f_i=\begin{cases}i+1&2\le i\le k,\\ i+2&k<i<b.\end{cases}
$$
It reaches even the shifted second $D+i+2$ since the first group consists of helpers. To perform the replacement, rematch first with $s$ in place of 3 in this assignment, then exchange 3 with $s$.

In descending date order move the visits in $[D+2,T-1]$ one day later into the hole. Immediately before each of the two moves at index 1, let it take $D+1$ from $b$. Immediately afterwards return that date to $b$. Both transfers are between helpers of the same actual deadline $D+1$. In particular, $b$ moves its third before 1 borrows the date for its third, and recovers the date before moving its second. At either move the visit at $b$ in the same round has already shifted. Each time it receives $D+1$, its second is at most $2D+1$. At 1 the first $D+1$ reaches even the shifted second $D+3$. All last gaps are at most $D$ throughout, and each deficient row keeps the released date as an extension witness.

The hole reaches $D+2$. Move 2 from $X$ to the hole. The short triple $(1,k+2,D+2)$ has gaps $k+1$ and $a$. Position 1 accepts 2 since its shifted second is $D+3$ and its deadline $D+1$.

The transfer count before the four transfers in the shift is at most six. There is an initial promotion, at most two steps to get a helper defect after or including the move to the right in Section 2, at most one to change the holder of $D+1$ and at most two to place the defect at 1. In this count the move to the last position outside $M$ is unnecessary if an ordinary defect entered Section 3 from $y>D$. Only the two deadline increases $a$ to $D$ and $D$ to $D+1$, or a direct jump, are possible.

## 5. Endpoint $y=2D$

Here $D=a+1$ and $x=D-1$. The seconds are $D+i$, the thirds $2D+i$. Assign the prefix firsts $1,\ldots,D-2,D$ in order and bring two helpers to positions 1 and 2 by adjacent left exchanges of firsts, seconds, thirds. The earlier first at $i$ reaches the later second $D+i+1$ on the helper. The temporary last gap is at most $D+1$ on that helper, while the ordinary row's gap first shrinks.

Move day 1 on the first helper to $T$, then take its $D+1$ into $X$. Put $2D$ from $X$ into day 1. Exchange $D-1$ on $X$ with 2 at position 2, then exchange the firsts at 2 and $b$. This gives $X=(1,2,D+1)$ and the second helper $(D,D+2,2D+2)$. Let the deficient first helper take $D$ from the second one. It now holds $(D,2D+1,T)$. Move 1 from $X$ to the hole $2D$. The short triple $(2,D+1,2D)$ fits and the second helper accepts day 1. This completes the proof. $\square$

## A mixed-deadline shortcut and a limit of capping

For arbitrary long deadlines suppose $y\le D$, the hole is $T$, and two distinct helpers $A,B$ of deadlines at least $D+1$ satisfy

* $A$ starts on $D+1$,
* $B=(f,D+2,t)$ with $f\le D$ and $T-t\le d_B$ and, if $d_B=D+1$, also $t\le 2D+2$,
* $\max(d_A,d_B)\ge D+2$.

Then at most one strict transfer suffices. If $d_B=D+1$, swap $D+1$ with $D+2$. This delays the first on $A$ through its deadline. On $B$ the new last gap is at most $(2D+2)-(D+1)=D+1$. In particular the ordered position $t=2D+1$ works. In either case move $f$ to $T$ on $B$, since its second is now a legal first and its third reaches $T$.

With a prefix hole, open the earliest prefix day outside $x,y$ by delaying its occupant to the hole if needed. A legal or late pair accepts that day. A gap with $x=1$ takes day 2. In the remaining gap and exceptional cases the hole is 1. Take $y-a$ into $X$, move its last $y$ to 1 and give $y$ to the donor. This only delays the donated visit through $D$.

**Example.** Let $a=6,D=7$, $X=(1,2)$, hole 21, $A=(8,14,20)$ at deadline 9, $B=(3,9,15)$ at deadline 8, and four rows $(i+2,i+8,i+14)$ at deadline 7 for $2\le i\le5$. The density is $491/504$. If $A$ is capped to 8, the construction of Section 4 starts its shift after $X$ takes 3. Passing 8 to $B$ and then back to $A$ would change the actual deficient deadline from 8 to 9 and then back to 8. The return is forbidden. Yet swapping 8 with 9, letting $X$ take 3 and inserting 21 at $B$ works. This rules out simply restoring different deadlines on the same trace.

## Checks and remaining cases

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_unit_helpers.py
~~~

The checker validates intermediate rows and independently replays the word. It covers 2,730 generated partial calendars and 2,505 generated failing tightenings filtered by density. It also replays 20,675 ordered inputs at $a=6$ under the numerical hypotheses of the theorem. For each short pair and possible separate helper at $D+1$, this last family uses sorted prefix firsts and tries all minimum-size sets of helpers covering the forced rows and meeting $p\ge k+1$. These are finite tests. No tightness claim is made for ten transfers.

**A capping corollary.** If all helpers have the same actual deadline $B>D+1$, the same proof applies whenever $p\ge k+1$, $D<2a$ and all starting helper triples already meet $D+1$. Run the construction at the smaller deadline. Restoring the common $B$ preserves all inequalities and the direction of every transfer. A cap that merges different helper deadlines would need a separate check on each transfer.

Together with the single-helper theorem this leaves profiles with at least two helpers and at least one deadline $\ge D+2$ open in general. Two different long labels can then miss the prefix, and a transfer returning $D+1$ between helpers of different deadlines can decrease the deficient deadline. Both points require attention in extending the proof.
