# A second strict promotion in 3-Visits

Reviewed 30 December 2026. Based on the [first promotion lemma](https://github.com/tonyfettes/pinwheel-scheduling/blob/450d548d746f0ac3e76e1f684d37e53d7f87a746/3-Visits/notes/hall_exchange/hall_first_promotion.md). The general two-rise question remains open.

## Question and results

Write $a<n$ for the minimum deadline, $m$ for its multiplicity, $r=a-m\ge5$, $D=d_{m+1}$ for the next distinct deadline in sorted order, and $\rho=\sum_i1/d_i\le1$. Start with any compact calendar for the relaxation of one shortest task $X$ from $a$ to $a+1$ that fails upon tightening. Use the [standard initialization and moves](https://github.com/tonyfettes/pinwheel-scheduling/blob/450d548d746f0ac3e76e1f684d37e53d7f87a746/3-Visits/notes/hall_exchange/hall_vacancy_transport.md). One task has an extendable pair, one date is vacant and all other tasks have legal triples. A transfer fills the pair with a visit of a full task, making that task deficient. Transfers cannot lower the deficient deadline. A full row may move one visit to the hole, or two full rows may exchange one visit each, preserving legality. Dates that can be inserted into the deficient pair to make a legal triple are called extension dates.

**Can we finish or attain two strict increases of the deficient deadline?** Transfers within a deadline class count only as preparation. Finishing is allowed with zero or one increase. The two increases need not give eventual escape.

* Section 1 gives a criterion for two actual strict increases using the hole. In particular every ordinary legal-first-pair tightening succeeds unless a longer deadline has multiplicity at least $r+1$.
* Section 2 gives a hole transport theorem on arbitrary ordered slots. It proves completion for $D\ge n+2m$.
* Section 3 reaches $D=n+2m-1$, the upper bound for this coordinate in a globally fewest-task counterexample. A failure there requires at least $r-1$ copies of a single longer deadline, rising to $r+1$ with ordinary initialization. In a failure, the counted visits after the preparations in Section 3 must belong to different tasks.
* Section 4 settles all relaxed three-round repetitions of a single permutation. It also gives an infinite obstruction if full swaps are suppressed, even when $r$ grows.

Only the exclusion of the all-tight round robin in Section 4 uses density. No step assumes connectivity of arbitrary legal calendars.

## 1. Using a hole near two donor dates

Let $X$ be deficient at a minimum pair. Suppose $u<v$ both extend it, held by full tasks $A,B$ respectively with **distinct** deadlines above $a$. If replacing $u$ by $v$ in $A$, or $v$ by $u$ in $B$, is legal, there is a path with two strict increases. Indeed, first take the lower-deadline donor's date. If its row accepts the other date, take that date next. In the opposite case swap the visit just received by $X$ with the higher donor's date, then let the deficient task take back its own old date from the higher donor. Both increases are strict. This last construction can end at the same state as a single direct jump to the higher level.

Let $h$ be the actual hole. Either of the following conditions suffices for completion or two strict increases, even if the two replacements initially fail:
$$
  v<h,\quad h-u\le d_B
  \qquad\text{or}\qquad
  h<u,\quad v-h\le d_A .
$$

**Right hole.** If $B$ cannot replace $v$ by $u$, there is a successor $q$ of $v$ with $q>u+d_B\ge h$. Indeed, only the gap to this successor can block the earlier insertion. Even when the date is inserted before its old predecessor, a failure still requires $q-u>d_B$, as the predecessor would then be a first visit through $d_B$. Move the last visit of $B$ to $h$. This is legal since that visit was at least $q>h$. If $v$ was first, the resulting row is $(v,h,q)$ and $(u,h,q)$ is legal. If $v$ was second with first $f$, the row is $(f,v,h)$ and sorting $f,u,h$ gives a legal triple. The replacement now works.

**Left hole.** Move the last visit of $A$ to $h$. If this releases $u$, finish. Otherwise replace $u$ in the new row by $v$. When $u$ was second, the first two remaining dates $f,h$ were both below $u$ and the new last gap is at most $v-h$. When $u$ was first, the remaining dates are $h$ and its old second $s$. Both $s$ and $v$ lie after $h$. The earlier one is at most $h+d_A$ and their distance is at most $d_A$ because $s\le u+d_A$ and $v\le h+d_A$. These preparations keep the prospective donor dates until the first transfer.

Two dates through day $a$ need no hole test. Moving the earlier visit to the later date in its row is legal, since the later date is within the first deadline and later waits cannot increase beyond the deadline after sorting.

**Ordinary legal start.** Write the retained pair as $(x,y)$. Failure of the original tightening means the hole is $h=y+a+1$. The $a$ dates $(y,h)$ all extend $X$. If a row occurs twice there, move its last occurrence in this interval to $h$ and finish. Its preceding visit was in the interval and the next gap can only decrease. Thus at least $a-(m-1)=r+1$ different longer tasks occur there. The right-hole test works for any two of distinct deadlines. Failure therefore requires all these longer tasks to have the same deadline.

## 2. Moving the hole to any slot

Take $b\ge1$ full tasks and the hole. Freeze everything else. Let their $3b+1$ slots, including the hole, be $s_1<\dots<s_{3b+1}$ and set $s_0=0$. Put
$$
  L=\max_{0\le j\le2b}(s_{j+b+1}-s_j).
$$

**Hole transport theorem.** If every selected deadline is at least $L$, every selected slot can become the hole using hole transports alone. Deadlines may differ. Every wait over at most $b+1$ ranks, including from rank zero, fits. The uniform rank margin is sharp on consecutive slots. Indeed $b$ tasks of deadline $b$ in three identical rounds and a hole at $3b+1$ cannot move the hole at all.

**Move left.** With the hole at rank $j>b+1$, among the preceding $b+1$ slots a task occurs at least twice. Move its rightmost such occurrence to the hole. The new preceding gap fits and any following gap decreases. At $1<j\le b+1$ just move the preceding slot to $j$. Thus the hole can reach rank 1.

**Advance one rank.** Given the hole at $i-1$, try moving the occupant of $i$ to $i-1$. If blocked, that task $A$ must have a next visit at rank $q>i+b$, since only that next gap can increase. Move the last visit of $A$ to $i-1$ instead. Inserting an earlier date in place of the last is always legal. Now $A$ holds $i-1,i$ and one other slot, either before $i-1$ or at $q$. The new hole is strictly beyond $i+b$.

Bring it left while keeping those two adjacent visits. If $j>i+b+1$, use the preceding $b+1$ slots, all after $i$. At most one belongs to $A$, so some other task occurs twice. If $j=i+b+1$, the $b$ slots from $i+1$ through $i+b$ contain no $A$, so again another task occurs twice. For $b=1$ this case cannot arise. In either case the left move stays strictly after $i$ and decreases $j$. Eventually $i<j\le i+b$. Move $A$'s visit at $i$ to $j$. The preceding gap spans at most $b+1$ ranks, and any following gap shrinks. The hole is now at $i$, proving the theorem by iteration.

**Application.** After the first lemma's minimum-only preparations there is a longer donor, unless already done. Choose all $b=n-m$ longer tasks and the hole. There are $3m-1$ frozen dates, so $L\le b+1+3m-1=n+2m$. If $D\ge L$, transport the hole to a donor date and finish directly. The test also works for any smaller set that includes a donor, with its own value of $L$.

## 3. A multiplicity obstruction at the sorted deadline boundary

Suppose $D\ge n+2m-1$. This includes equality in the [sorted upper bound](https://github.com/tonyfettes/pinwheel-scheduling/blob/450d548d746f0ac3e76e1f684d37e53d7f87a746/3-Visits/notes/small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) at rank $m+1$. We claim that failure requires a single longer deadline of multiplicity at least $r-1$, or $r+1$ for ordinary initialization.

Set $b=n-m$. Apply the first promotion proof, stopping before the strict transfer. Ordinary initialization means deletion of the relaxed last visit without the exceptional relocation. Its preparations preserve the hole. In a legal case, maximize the second date as there. Use the following windows of extension dates, with $(x,y)$ the current deficient pair. Bounds count longer visits, without assuming distinct owners.

| Case | Window $W$ | Cut $c$ | Longer visits |
|---|---|---|---|
| Legal | $[y+1,y+a]$ | $y$ | $\ge r+1$ |
| Gap, $y=x+a+1$ | $[x+1,x+a]$ | $x$ | $\ge r+1$ |
| Exceptional, $y=2a+2$ | $[a+2,x+a]$ | $x$ | $\ge r-1$ |
| Late, $x=a+1$ | $[1,a]$ | $1$ | $\ge r+1$ |

A reduction to the legal case uses the legal row of the table. In each case the hole starts to the right of $W$ unless it already completes the pair. In the legal case this follows because every unoccupied day through $y+a$ would complete it.

**First three rows.** While $h>c+D$, consider the preceding $D$ days. They exclude at least one frozen minimum visit, since $h-D>c$. At most $3m-2$ days belong to minimum tasks, leaving at least
$$
   D-(3m-2)\ge n-m+1=b+1
$$
longer visits. Move the rightmost of a repeated longer task's visits in this interval to the hole. The move is legal and the new hole is strictly between $c$ and the old hole. If the hole enters $W$, finish. Otherwise the longer visit count in $W$ is unchanged. Termination gives $c<h\le c+D$. Since $W\subset(c,c+a]$ and $D>a$, the hole and the whole window have span at most $D$.

If a longer task occurs twice in $W$, move its rightmost visit there to a right hole, or its leftmost visit there to a left hole. The neighboring visit in $W$ pays for the increased gap, so the new hole permits completion. Otherwise all longer donors in $W$ are distinct. Any two with distinct deadlines pass Section 1.

**Late row.** While $h>1+D$, move any longer visit in $[h-D,h)$ to $h$ if legal. Again stop if the hole enters $W$. If $h\le1+D$, the window argument above applies. If a move is impossible, at least $D-(3m-1)\ge b$ longer visits occur in the interval. Each of the $b$ longer tasks has at most one, or its last occurrence there could move. Thus every longer task occurs there. If one has two visits in $[1,a]$, let $X$ take its first. Its remaining pair is legal since the second visit is through day $a$. Its third visit was at least $h-D$, so this pair accepts the hole. Otherwise the longer donors are distinct, and any two of distinct deadlines through day $a$ suffice without a hole test. This proves the obstruction.

In particular it suffices that no longer deadline occurs more than $r-2$ times in the four cases together, or more than $r$ times with ordinary initialization. This does not eliminate all boundary profiles. In the original problem the sorted upper bound follows by first scheduling the $m$ shortest tasks and then using three rounds on the suffix if $D\ge n+2m$. The present conclusions additionally concern reachability from a given relaxed calendar.

## 4. Every relaxed round robin

Suppose the relaxed calendar repeats one permutation three times. Then $a=n-1$, $m=1$, $n\ge7$ and every other deadline is at least $n$. Index tasks by phase $i$ with dates $i,n+i,2n+i$ before initialization. Write $p$ for the tightened phase. The last visit $2n+p$ becomes the hole. If $p=n$, move task $n-1$'s first date from $n-1$ to $n$ and give $X$ the pair $(n-1,2n)$.

**All other deadlines at least $n+1$.** The following full repairs use one strict rise. A move to the hole always leaves the old date free.

* For $p\le n-2$, move $2n+p-1$ to the hole. This delays a last visit by one, or the middle visit of phase $n$ if $p=1$. Take $p+1$ into $X$. Move $X$'s date $p$ to the new hole. The resulting triple $(p+1,n+p,2n+p-1)$ meets $n-1$. The donor inserts $p$ before $n+p+1,2n+p+1$.
* For $p=n-1$ or $n$, let $Y$ be phase $n-2$. Only for $p=n$, swap $Y$'s first date $n-2$ with phase $n-1$'s current $n$, then move $3n-1$ to the hole. The other row now reads $(n-2,2n-1,3n)$, with both gaps $n+1$. In both cases the hole is now $3n-1$. Move $3n-2$ and then $3n-3$ to the successive holes. Each delays a last visit by one. Take $Y$'s $2n-2$ into $X$ and move $X$'s $n+p$ to $3n-3$. Now $X=(n-1,2n-2,3n-3)$. Complete $Y$ at $n+p$, giving $(n-2,2n-1,3n-1)$ for $p=n-1$ or $(n,2n,3n-1)$ for $p=n$.

**Both $n$ and larger deadlines present.** They must both occur if some other deadline equals $n$, since $1/(n-1)+(n-1)/n>1$.

For $p<n$, the extension window $[p+1,n+p-1]$ contains exactly one visit of each other task. At a boundary between deadline $n$ and a larger deadline these two visits are adjacent. The larger task can shift its visit by one in either direction, since each relaxed wait is at most $n$. Take the deadline-$n$ visit, exchange it with the adjacent visit using the two full rows, and take it back into the deficient deadline-$n$ row. This realizes both strict increases.

For $p=n$, the window $[n+1,2n-2]$ contains the middle visits of phases 1 through $n-2$. Use the same argument if there is such a boundary. Otherwise set $Y=n-2$, $Z=n-1$ (phase indices). Their current rows are $(n-2,2n-2,3n-2)$ and $(n,2n-1,3n-1)$.

* If $d_Y=n<d_Z$, swap their first visits. Now $Z$ has first gap $n+1$. Take $2n-2$ from $Y$ and let $Y$ take $2n-1$ from $Z$, giving $(n,2n-1,3n-2)$.
* If $d_Z=n<d_Y$, swap their last visits and then their middle visits. After the first swap $Y$ has final gap $n+1$ and $Z$ has final gap $n-1$. After both, the rows are $(n-2,2n-1,3n-1)$ and $(n,2n-2,3n-2)$. Take $2n-2$ from $Z$, then let $Z$ take $2n-1$ from $Y$.

**Full swaps are necessary in an infinite family.** Use $p=n$, one task $Z$ of deadline $n+2$ at phase $n-1$, and $n-2$ tasks of deadline $n$ at the other phases. The density is $1-(n-4)/(n(n-1)(n+2))\le1$. The first swap above yields two strict increases in three moves. Suppress full swaps and there are exactly $2(n-1)$ reachable states:

1. $Z$ has its last visit at either $3n-1$ or $3n$ with the other date free.
2. Independently, either $X$ is still deficient, or it took $n+i$ from some $1\le i\le n-2$. The new pair $(i,2n+i)$ accepts only $n+i$, now on a shorter task.

Indeed the deadline-$n$ triples cannot take a hole beyond $3n-2$, and completed $X$ has upper bound $3n-3$ for its last visit with its first pair fixed. Removing either of its earlier visits cannot help, since the second date exceeds $n-1$ and the span from $n-1$ to $2n$ exceeds $n-1$. The first two visits of $Z$ cannot move to the hole either. The listed states are reachable and closed. This obstruction disappears once full swaps are allowed.

## Checks and next question

Run both scripts from the repository root without optimization.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_hole_sweep.py
python3 -B 3-Visits/scripts/hall_exchange/check_hall_second_promotion.py
~~~

* The sweep checker replays the path to rank 1 and then through every rank. It uses 203,074 partitions including the initial hole for unit slots and $1\le b\le4$, assigning the least deadline compatible with both the starting row and the spacing condition. Another 5,000 seeded cases have nonuniform slots and $2\le b\le18$. The runs check 4,019,573 individual transports.
* The second checker enumerates 732,606 local replacements for the hole test through donor deadline 11. It tests the sliding and duplicate arguments on 19,952 seeded boundary windows, allowing arbitrary frozen obstructions. These tests do not certify every initial state. It replays the round-robin paths for all 44,679 choices of phase and binary deadline pattern ($n$ or $n+1$, excluding all $n$) at $7\le n\le12$, even above density one. The no-swap search exhausts the indicated components for $7\le n\le60$, totaling 3,510 states.
* The remaining cases include $D<n+2m-1$ and the repeated longer class at equality. A useful next target is the case where the occupied extension window has just one longer deadline and receives a single visit from each of its donors. To disprove the two-rise claim one must rule out every choice of preparation and first promotion from a genuine start.
