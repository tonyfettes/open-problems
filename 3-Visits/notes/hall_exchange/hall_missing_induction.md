# Induction on missing long rows at D = 2a and Δ = m

Reviewed 1 January 2027. Original base [2122243](https://github.com/tonyfettes/pinwheel-scheduling/commit/21222436e5bae3a7d52ed9d5a8cd2a26849f063e).

## Statement

Use the calendar and moves of [saturation](hall_saturated.md), abbreviated S. Let
$$
 m\ge2,\quad r\ge1,\quad a=m+r,\quad b=2r,\quad n=m+b,\quad
 D=2a=2m+b,\quad T=3n=D+2b+m.
$$
Thus $\Delta=n+2m-D=m$. The $m$ short deadlines are $a$. The $b$ long deadlines $d_i$ are **arbitrary integers at least $D$**. This includes the case where all exceed $D$. Density is automatically at most one.

There is one hole in $[1,T]$ and one deficient short row $X$ with visits $x<y$. Every other row has three visits $f<s<t$ with $\max(f,s-f,t-s)$ at most its deadline. Full rows may swap dates or move a visit to the hole, remaining legal. A deficient row can take a date that completes it. Taking the hole finishes. Otherwise the donor becomes deficient at a weakly larger deadline, with the removed date witnessing extendibility.

Write $A_i=i,\ B_i=a+i,\ C_i=D+i$ for $1\le i\le a$. The prefix is $[1,D]$ and the tail is $(D,T]$. Use the same starting pairs as S.

* For $y\le D$ allow $x\le a$ with $y-x\le a+1$, or $x=a+1$.
* For $y>D$ allow any extendible pair, equivalently $(A_k,C_l)$ or $(B_k,C_l)$ with $1\le l\le k\le a$.

**Theorem.** Every such calendar admits a completion with **zero strict transfers** and at most
$$
                       \mathbf 1_{x\not\equiv y\pmod a}
$$
equal transfers before insertion. A transfer, when used, is between two short rows. The uniform bound is sharp even with a single longer deadline by [the one-helper note](hall_saturated_helper.md), abbreviated H, Section 7. The bound need not give the minimum on each input.

A long row is *missing* if all its visits are in the tail. Our induction parameter $t$ is the number of missing rows, which can be as large as $b$. We prove a stronger step for $t>0$. Either we finish within the bound, or we reduce $t$ by one using only full-row moves, leaving the pair on $X$ untouched. In particular the transfer budget does not accumulate.

## 1. Starting the induction

When $t=0$, apply H, Section 1. We recall why the argument works for every $r\ge1$. After the prefix normalization in S, order the long tail pairs. There are $m-1$ omitted short dates and the hole is at $T$. For ordered seconds $D+u_i$, the actual lower bound on the first at position $i$ is $D+u_i-d_i\le u_i$. Reach any feasible assignment by fixing positions in decreasing order of these lower bounds. The first displaced from a stronger position fits the weaker one.

While only $B$ dates are exchanged, the unchanged long dates in $A$ fit the smallest bounds by sorting the current assignment. A sorted first above $a$ with rank $i$ among **all** firsts is at least $i+m-1\ge u_i$, since every full short row has an $A$ visit. Subsequent exchanges in S either delay a first through $D$ or ensure the stronger bounds $u_i$ by the protected indices of S, Section 4. This includes its two-$A$-visit construction when $r=1$. The final shift uses firsts assigned in pair order and works at deadline $D$. The size restriction in H for compressing two short triples is unused here.

Suppose $t>0$. Whenever the hole is in the prefix, move the last of any missing row into it. Replacing a last by an earlier date is legal after sorting. This proves the reduction in that case, so assume a tail hole $h$.

Put $\delta=\mathbf 1_{y>D}$. A full short row is either an ordinary row $(A_f,B_j,C_l)$ with $l\le j\le f$, or a short prefix triple. Let $Q$ count the latter. Call long rows with at least two prefix visits duplicates. Let $u,w$ count long rows with exactly two and three prefix visits respectively. Counting the $D$ occupied prefix dates gives
$$
                         Q+u+2w=t+\delta.                  \tag{1}
$$
Indeed the baseline demands are $2(m-1)$ on full short rows, $2-\delta$ on $X$, and $b-t$ on represented long rows.

## 2. A duplicate suffices to pull the hole into the prefix

Assume $u+w>0$. At each step put $p=h-D$ and inspect the window $[p,h)$. Choose a duplicate $M=(f,s,v)$ maximizing $v$.

* If $M$ occurs in the window, move $f$ to $h$. The retained $s$ is through $D$. For $v<h$ the window gives $h-v\le D$. For $v>h$ we have $s<h<v$, so the new visit splits a legal gap.
* If any long row repeats in the window, move its rightmost visit there to $h$. Its predecessor lies within distance $D$, and any following gap shrinks. This never removes a first. If the hole stays in the tail the prefix multiplicities are unchanged. Restart at the strictly smaller hole.

If neither applies, then $p\le a$. Otherwise the window avoids $A$, hence contains at most $2m$ short visits. Its length is $b+2m$, forcing all $b$ long labels to occur once, including $M$. For $p\le a$ a duplicate with $v>D$ can always release $f$ to $h$. If $v>h$ this splits a gap, and if $v<h$ then $h-v<a$. Thus we may assume every duplicate is a prefix triple and $v<p\le a$.

If some short prefix triple ends above $v$, exchange its last with $v$. The short last moves earlier and all three visits of $M$ remain through $D$. Restart with a strictly larger maximum $v$.

Otherwise all $3Q+3w$ visits of these prefix triples lie through $v$. Inspect $C_1,\ldots,C_v$, all strictly before $h$.

* If an ordinary short last occurs there, exchange it with $f$. The short row gets an earlier last. The long row retains $s,v$ and can reach the new last from $v$. It is now a duplicate with two prefix dates and can release a prefix visit to $h$.
* If a represented long row starting above $v$ occurs there, exchange its first with $v$. Its visit in the inspected set is its second. Otherwise its second would also lie in the window, since it has only one prefix date. That second is reached from $v$. The maximum endpoint of a long prefix triple strictly increases.

One of the two choices must exist. Otherwise the inspected dates contain at most $\delta$ visits of $X$, at most $t$ visits from missing rows, and at most $v-3Q-3w$ visits from represented long rows starting through $v$. No long label repeats there. By (1) with $u=0$ the total is at most
$$
             \delta+t+v-3Q-3w=v-2Q-w<v.
$$
This is impossible. The procedure terminates by decreasing $h$, or for fixed $h$ increasing the largest triple endpoint until a release is possible. No represented long row loses its last prefix occurrence. Fill the prefix hole as in Section 1.

## 3. No duplicate — arranging the tail

Now $Q=t+\delta\ge1$ and $e=m-1-Q$ short rows are ordinary. Move the last at $T$ to the tail hole if necessary. It belongs to a long row because $T>3a$. Freeze the current first $c_i>D$ on each missing row. Select the two tail visits of every represented long row and the two unfrozen visits of every missing row. The number of omitted tail dates apart from $T$ is exactly
$$
                        e+\delta+t=m-1.                    \tag{2}
$$
This cancellation allows a shift independent of $t$. Write the selected slots in order $D+u_1,\ldots,D+u_{2b}$ and append $D+u_{2b+1}=T$. Then $i\le u_i\le i+m-1$.

Apply the [two-round ordering](hall_one_short.md), Section 2, to the selected pairs. In selected ranks it shortens gaps above $b$, sorts the later visits to agree with the earlier ones and separates the two rounds. Move the missing rows to the right by adjacent interchanges of a missing row with a represented row, swapping earlier visits first and then later visits. Thus the represented rows have the first $b-t$ positions of each round. These are actual swaps, including when deadlines differ.

Here are the gap checks, including the case where a frozen visit changes its position in its row.

* During ordering, the earlier selected date never moves later and each enlarged final gap spans at most $b$ selected ranks. During adjacent interchanges the represented earlier visit moves earlier, and pair gaps span at most $b+1$ ranks. This costs at most $b+m\le D$ days, also during the final shift.
* For a missing row, $c_i\le d_i$. If both selected dates are later, the first selected one initially reaches back to $c_i$ and moves only earlier during ordering. During interchanges and the shift it is at most $D+b+m\le2D$. If either selected date precedes $c_i$, all waits through $c_i$ are at most $c_i$. Any gap crossing $c_i$ is split by that visit. During the initial ordering, an unchanged or shortened selected gap is covered by its original bound, and any enlarged gap is covered by the rank bound. These facts also handle the delays below, which only move selected dates earlier without changing rank.

Let $E$ be the $e$ indices of the ordinary short seconds in $B$. Keep these seconds fixed. For each such row in increasing order of $j$, move $A_f$ to $A_j$ if the latter belongs to a long first or a short prefix triple. In either case the displaced date moves later through its deadline. Otherwise $A_j$ already belongs to $X$ or an ordinary short row. A later ordinary row has first index at least its own larger second index, so it cannot undo this coverage. Now every $A_j$ for $j\in E$ belongs to $X$ or an ordinary short row. We do not need equality of both index sets.

Sort the ordinary short lasts in order of their seconds by exchanging inversions. In reverse order delay each to the greatest index at most its second index, below the previously settled index, skipping the frozen dates and $X$. Its old place remains a candidate. Each delay is implemented by successive exchanges with the next selected slot, skipping fixed dates. Thus a selected visit retains its rank, even if it belongs to a missing row or is a later visit of a pair. A later visit moving earlier only shortens the pair gap. A represented earlier visit stays in the tail, closer to its prefix first. When an earlier visit moves, the rank bound above still applies.

Let $L$ be the omitted indices in $C$. Then $E\subseteq L$. Indeed if a target were unoccupied by the omitted dates, its row must have stopped below it. The last row in increasing target order whose settled index is below this target could have used it, a contradiction.

## 4. Protecting the shift

Put $I=[1,a]\setminus E$ in increasing order. Let $q$ be the first selected index in $C$. It exists by (2). Since $|L\setminus E|\le Q$, the index $q$ is among the first $Q+1$ elements of $I$. Set
$$
  W=E\cup\{\text{first }Q+1\text{ elements of }I\},\qquad |W|=m.
$$
For each cutoff $i\le a$ we have
$$
                 |W\cap[1,i]|\ge |(L\cup\{q\})\cap[1,i]|.    \tag{3}
$$
Both sides include $E$ through the cutoff, and the left takes the earliest possible $Q+1$ extra indices.

Compress the $Q$ short prefix triples together. Exchange their latest date with the earliest represented long first while the latter is earlier. This moves a last earlier and delays a first through $D$. It terminates by decreasing the sum of the triple dates. The triples now hold the first $3Q$ prefix dates outside $X$ and the ordinary short rows. In particular all $A$ dates indexed by $W$ are short. At most $Q+1\le3Q$ available dates occur up to the last protected index outside $E$.

As long as these $A$ dates stay short, we can rematch the represented firsts and shift **all** selected visits one selected slot to the right in decreasing date order into the hole. The new hole is $C_q$. To check this, assign the sorted represented firsts $g_i$ in pair order. If $g_i\le a$, (3) gives at least $i$ selected offsets through $g_i$ even after deleting $q$. If $g_i>a$, then $g_i\ge i+m\ge u_{i+1}$. Both tests pay for the shifted second and hence also the unshifted second. Reach the assignment by the actual lower-bound swaps of Section 1. The checks in Section 3 pay for every intermediate last gap.

This also allows a planned exchange of a short prefix date $s$ with a represented first $v$ when the short replacement is legal and protection holds before and after. Assign the firsts with $\min(s,v)$ substituted for $v$, restore $v$ at the same position before rematching, then exchange. The smaller-date test is feasible because it uses either the old or the new protected set of firsts.

## 5. Preparing a short triple to release a date

Call a prefix date available if it is outside $X$ and the ordinary short rows. It belongs to a short prefix triple or a represented long first. Put $\alpha=|X\cap A|$, $\beta=|X\cap B|$. We have
$$
             |I|=r+1+Q,\qquad \alpha+\beta=2-\delta.
$$
Among $A$ indices in $I$, exactly $\alpha$ are unavailable. Indeed $X$ and the ordinary short rows use $e+\alpha$ dates in $A$ and cover $E$. In $B$ exactly $\beta$ indices of $I$ are blocked by $X$.

Let $f$ be the largest available $A$ index. Let $j$ be the least index of $I$ at least $q$ with $B_j$ available, if one exists. Ranks below start at one in $I$. Then
$$
  \operatorname{rank}(f)\ge r+1+Q-\alpha,\qquad
  \operatorname{rank}(q)\le Q+1 .
$$
If $f$ has rank at least $\operatorname{rank}(q)+\beta$, then $j$ exists and $f\ge j$. This suffices for all $r\ge2$ and also for $\delta=1$. Section 6 treats the only possible failure.

Suppose $f\ge j$. We seek a triple containing $A_g,B_j$ with $g\ge j$. Its remaining date can then go into the hole at $C_q$, since $q\le j\le g$. Maintain protection through the shift.

If $A_f$ is a long first, compression puts all $3Q$ triple dates in $A$. Their latest lies outside $W$ since $3Q>Q+1$. Exchange it for $A_f$ by Section 4. Write $R$ for the triple holding $A_f$.

**If $B_j$ is on a short prefix triple**, use that triple directly if it has an $A$ index at least $j$. Otherwise $B_j$ must be its last, preceded by another $B$ date reachable from its first. Exchange $B_j$ for the latest date on $R$ other than $A_f$. The other triple retains a legal $A,B$ pair, so any added prefix date fits. Row $R$ now contains $A_f,B_j$. All protected dates remain short.

**If $B_j$ is a long first**, all triple dates are earlier than $B_j$ by compression and the possible exchange for $A_f$.

* If $R$ has a $B$ date, exchange its last for $B_j$. The result contains $A_f,B_j$. If only another triple has a $B$ date, first exchange that triple's last for an $A$ date on $R$ other than $A_f$. The other last moves earlier and $A_f$ reaches the incoming $B$ date. Now use the same last replacement on $R$.
* If all triples lie in $A$, they can freely exchange dates. Choose a date on them outside $W\cup\{f\}$, put it on $R$ keeping $A_f$, and exchange it for $B_j$. Such a spare exists for $Q\ge2$ since $3Q>Q+2$.

In every successful preparation shift as in Section 4, move the remaining date of the prepared triple to $C_q$ and fill the released prefix date from a missing row. This proves the induction step without any transfer.

**The case with no spare.** Here $Q=1$, hence $t=1,\delta=0$. The single triple has dates $A_i,A_s,A_f$ with $i<s<f$ and $i,s$ the first two indices of $I$. If $j\le s$, exchange $A_f$ for $B_j$ and use $A_s,B_j$ as the retained pair. This preserves $W$.

Otherwise $q\le s<j$, so $X$ holds $B_s$. Its other date $z$ is in $A$ or is $B_1$ by the starting pair condition and $s\ge2$. It cannot be $A_s$, so the pair is incongruent. Let $X$ take $A_f$. The resulting triple is legal since $A_f$ reaches $B_s$ and $z$ can only subdivide the waits up to $B_s$. Shift, move $z$ from the completed row to $C_q$, and insert $z$ into the deficient pair $A_i,A_s$. This works even for $z=B_1$. We finish with one equal transfer.

## 6. The narrow case

It remains to treat the absence of an available $B$ index in $[q,f]$. We must have $r=1$, $\delta=0$ and equality in the extreme rank bounds
$$
 |I|=Q+2,\qquad \operatorname{rank}(q)=Q+1,\qquad
 \operatorname{rank}(f)=Q+2-\alpha .                         \tag{4}
$$
Indeed, the interval would contain an available index if $\operatorname{rank}(f)\ge \operatorname{rank}(q)+\beta$. Substitution gives (4), with all $\alpha$ unavailable $A$ indices at the top of $I$. We cannot have $\alpha=0$, since then $X$ would hold $B_1$ and one other $B$ date, which cannot block both indices from $q$ onwards as $q\ge2$. Here $Q=t\in\{1,2\}$. Shift first, to put the hole at $C_q$.

We will use the following increasing paths. Start at any $A$ index $p_0$ on $X$. While $p_i\in E$, follow the ordinary short row with second $B_{p_i}$ to its first $A_{p_{i+1}}$. The indices strictly increase since $p_{i+1}\ge p_i$ and $A_{p_i}$ is already used by $X$ or the preceding row. That preceding row has a different second, by the strict increase up to this step. Thus the path ends at an unavailable $A$ index in $I$, necessarily at least $q$ by (4). If the path has positive length $k$, we can let $X$ take $A_{p_k}$ from the last row when this completes $X$. After $A_{p_0}$ moves to $C_q$, move $A_{p_1},\ldots,A_{p_{k-1}}$ successively to the hole. These firsts align with their own seconds. Insert the final hole $A_{p_{k-1}}$ into the last row. Its second and last did not change.

**One $A$ date on $X$.** Then $f=q$ and $X$ holds $B_q$. If its $A$ index is at least $q$, insert $C_q$ directly. Otherwise follow the positive-length path from this index. The terminal first reaches $B_q$, so the transfer completes $X$. Move the starting date to $C_q$ and finish along the path. The original pair was incongruent.

**Two $A$ dates on $X$.** Every short prefix triple has exactly one $A$ date, since there are just $Q$ available in total. Compression puts $B_q$ on a triple since $Q+1\le2Q$ and all $B$ indices in $I$ are available. Here $f<q$, so $B_q$ is its last. Removing it leaves a legal $A,B$ pair that accepts **any** $A$ date.

* If $X$ has an $A$ index at least $q$, let it take $B_q$. Move the other $A$ date to $C_q$ and insert the released date into the donor.
* Otherwise follow the positive-length path from one $A$ date of $X$. Taking the terminal first completes $X$ entirely in $A$. Exchange its other original $A$ date for $B_q$, legal by the preceding paragraph and the terminal index bound. Move the starting date to $C_q$ and finish along the path.

Both original dates lie in $A$, so this single transfer is permitted. This exhausts the rank obstruction. Every reduction preserves the starting pair, and every other exit finishes within the original budget. Induction on $t$ proves the theorem. $\square$

## 7. Reproduction and scope

Run with assertions enabled from the repository root.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_missing_induction.py
~~~

The checker constructs elementary moves, asserts a decrease by one on every recursive reduction, checks legality and the transfer budget, and independently replays the chronological word using the [penultimate checker](../../scripts/hall_exchange/check_hall_penultimate.py). The represented base uses S with the actual lower-bound rematching from H.

| Family | Replays | Zero transfers | One equal transfer |
|---|---:|---:|---:|
| All small date patterns, $m=2,r=1$ | 16,870 | 7,668 | 9,202 |
| Targeted regressions | 4 | 0 | 4 |
| Narrow paths | 9 | 0 | 9 |
| Full depth | 9 | 9 | 0 |
| Generated partial calendars | 2,991 | 975 | 2,016 |
| Generated failing tightenings | 2,979 | 843 | 2,136 |
| **Total** | **22,862** | **9,495** | **13,367** |

The small enumeration uses one representative up to exchange of long labels and the least admissible deadline at least $D$ on each long triple. It enumerates date patterns, without enumerating arbitrary deadline assignments. The two generated families are filtered samples with fixed seeds. They include 2,287 starts with exactly two missing rows. The regressions force the two endpoint increases and the split in Section 2, and the two-$A$ path in Section 6.

The narrow paths take $r=1$, $m=a-1$, $X=(2,3)$, one triple $(1,B_1,B_{a-1})$ and ordinary rows $(A_{j+2},B_j,C_j)$ for $2\le j\le a-2$. Use long triples $(D,3a-1,3a)$ and $(D+1,3a+1,3a+2)$ with deadlines $D,D+1$. The hole is $T$. The path from 2 advances by two indices per edge. The checker asserts $\lfloor a/2\rfloor-1$ edges for $a=6,7,8,9,10,11,16,32,64$.

For full depth take $b=2r,\ m=b+1,\ a=3r+1$ and $X=(A_a,B_a)$. For $i=1,4,\ldots,a-3$ put two short rows on $\{A_i,B_i,B_{i+1}\}$ and $\{A_{i+1},A_{i+2},B_{i+2}\}$. Long row $j$ has deadline $D+j$ and dates $D+j,D+b+j,D+2b+j$ for $1\le j\le b$. The hole is $T$. All long rows are missing. The script checks exactly $b$ reductions for $r=1,2,3,4,5,6,8,10,12$. These are lengths of this construction.

The theorem closes the mixed-deadline case on the slice $D=2a,\ \Delta=m$ for $m\ge2$. For another prefix length the surplus identity (1) and the omission count (2) change. In particular the proof does not establish general induction on $\Delta$ or the density-one conjecture.
