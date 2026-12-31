# One longer deadline at D = 2a and Δ = m

Reviewed 31 December 2026. Base [7cffa96](https://github.com/tonyfettes/pinwheel-scheduling/commit/7cffa96f8b6aa59d87a5ab080c30b204c2fd3eea).

## Result

Use the moves and initial pairs of [the saturation theorem](hall_saturated.md), cited as S. There are $m\ge2$ short rows of integer deadline $a=m+r$, $r\ge4$, and $b=2r$ long rows. Of the long rows, $b-1$ have deadline $D=2a$ and one helper $H$ has arbitrary integer deadline $d>D$. Write
$$
 n=m+b,\qquad \Delta=n+2m-D=m,\qquad T=3n=D+2b+m.
$$
Density is $1-1/D+1/d$. A legal row of deadline $e$ has visits $f<s<t$ with $\max(f,s-f,t-s)\le e$.

There is one hole anywhere in $[1,T]$ and one deficient short row $X$ with visits $x<y$. Full rows may swap visits or move one visit into the hole, staying legal. A deficient row may take a date completing it. Taking the hole finishes. Otherwise the donor becomes deficient with its old date as extension witness. Its deadline must be at least that of the receiver.

Allow the four initial types from S, and as there allow any extendable pair with $y>D$. Equivalently, the allowed pairs are

* $x\le a$, $y\le D$, $y-x\le a+1$,
* $x=a+1$, $y\le D$,
* $(A_k,C_l)$ or $(B_k,C_l)$, $1\le l\le k\le a$,

where $A_i=i,\ B_i=a+i,\ C_i=D+i$ for $1\le i\le a$.

**Theorem.** A completion exists using no strict transfers and at most
$$
                       \mathbf{1}_{x\not\equiv y\pmod a}
$$
equal transfers before insertion. Only a short task can become deficient in this construction. One transfer can be necessary even for a genuine failing tightening and $d=D+1$. The displayed bound need not be the minimum on a given input. Section 7 gives both examples.

Call $[1,D]$ the prefix and the remaining days the tail. An ordinary short row has two prefix visits, so it is $(A_f,B_j,C_l)$ with $l\le j\le f$. A prefix triple lies entirely in the prefix. The usual earlier-last and delay-through-deadline moves are used throughout.

## 1. When every long row has a prefix visit

The construction of S still works. Its lower bound from rigidity is not used. We give details because a helper can accept a first date that would be too early at deadline $D$.

In Section 3 of S the prefix count is unchanged. If a duplicate long row $(f,s,v)$, $s\le D<v$, gives $f$ in exchange for a short last $t>D$, its new triple sorts $s,t,v$. If $t<v$ the new date splits a legal gap. If $v<t$ the extra gap is less than $a$. This works also for the helper.

After this normalization and after putting the hole at $T$, there are $b$ long pairs in the tail with $m-1$ omitted short dates. Their ordering works as in S, since each enlarged last gap is at most $b+m-1\le D$ and earlier selected visits never move later. Denote the ordered seconds by $D+u_i$. A row in position $i$ with deadline $d_i$ accepts precisely the prefix firsts at least
$$
                              u_i-(d_i-D).
$$
Fix desired assignments in **decreasing order of these actual lower bounds**. Swapping the desired first into each position is legal because the displaced first fits the weaker position. The sorted lower bounds are componentwise at most $u_1,\ldots,u_b$.

There are two uses of this rematching in S.

* For exchanges within column $B$ the available long dates in $A$ do not change. They still fit the smallest lower bounds, by sorting any current feasible assignment. The bounds themselves are unchanged during such a swap. At least $m-1$ dates of $A$ are short throughout, since only the deficient short row can lack an $A$ date. Thus each sorted long first $e_i>a$ satisfies $e_i\ge i+m-1\ge u_i$. This proves feasibility even when the initial counts in S (3) fail at a small cutoff.
* All other exchanges either delay a long first through $D$ or explicitly ensure S (3) for the new set of firsts by S (4). In the latter case the stronger bounds $u_i$ can be met. In either rematching use the smaller of the two dates in the test and restore the original date at the same position before the swap, as in S.

For the final shift the firsts can be assigned in **pair order**, since the construction has made the short index sets in $A,B$ identical and the set in $C$ smaller by exactly the intended index. Reach this assignment by actual lower-bound swaps. The shift in S, Section 5, works even at deadline $D$ on every long row. This proves the asserted upper bound in this case. In fact this section alone works for any number of longer deadlines if each long row is represented in the prefix initially.

## 2. When the helper has no prefix visit

If the hole is in the prefix, move the helper's last there and apply Section 1. Suppose the hole is in the tail. Each full short row needs two prefix dates, each ordinary long row needs one, and $X$ occupies either one or two. The surplus over these requirements is
$$
                        1+\mathbf{1}_{y>D}. \tag{1}
$$
A full short prefix triple uses one unit. An ordinary long row with two or three prefix visits uses one or two units, respectively. Call such a long row a duplicate.

Whenever possible, exchange the first of a duplicate with an ordinary short last $t>D$ to obtain a short prefix triple. For a duplicate with two prefix dates this always works by Section 1. For a long prefix triple $(f,s,v)$ this works if $t-D\le v$, since the result is $(s,v,t)$. Take the earliest available $t$. Each exchange reduces long surplus by one.

The following cases exhaust the possibilities.

1. A long prefix triple remains with every ordinary short last after $D+v$. It uses both units. See Section 4.
2. A duplicate remains because no ordinary short row is left. Then $m=2$, $y>D$, there is one short prefix triple and one duplicate with two prefix dates. See Section 4.
3. No duplicates remain. With $y\le D$ there is one short prefix triple. With $y>D$ there are two. See Sections 5 and 6.

So far no transfer has been made. In all cases the next goal is to move a prefix date into a hole in $C$. The released date either completes a deficient short task directly or receives the helper's last visit, reducing the problem to Section 1.

## 3. Shifting with one frozen helper visit

### Tail pairs

Move the last at $T$ into the tail hole if necessary. The last belongs to a long row since $T>3a$, and the prefix counts do not change. Freeze the helper's current first $c>D$ for this shift. Omit any remaining duplicate $M$ from the tail operations. Select the other long rows, including the helper with its two remaining visits. Let $p$ be the number of selected rows, and $F$ the number of omitted tail dates other than the terminal hole. The selected slots before shifting are
$$
 D+u_1<\cdots<D+u_{2p},\qquad D+u_{2p+1}=T,\qquad
 i\le u_i\le i+F.
$$

| Remaining duplicate | $p$ | $F$ | Omitted dates |
|---|---:|---:|---|
| None | $b$ | $m-1$ | $m-2$ short dates and $c$ |
| Long prefix triple | $b-1$ | $m+1$ | $m$ short dates and $c$ |
| Two prefix visits, $m=2$ | $b-1$ | $3$ | One short date, $c$ and the duplicate's last |

Here $p+1+F\le D$. Order the selected pairs by the [two-round procedure](hall_one_short.md), as in S. Newly enlarged final gaps span at most $p$ ranks. Move the helper's pair to position $p$ by adjacent pair interchanges, seconds then thirds in the selected order. An ordinary row's second moves earlier and intermediate pair gaps span at most $p+1$ ranks.

The fixed helper date may cease to be the actual first. During ordering the earlier selected date never moves later. If it passes $c$, the new first and the gap up to $c$ are bounded by $c\le d$. The gap after $c$ is bounded by the selected gap since the later selected visit stays above $c$. During adjacent exchanges and the shift the earlier selected date is at most $D+p+1+F\le 2D$, within $D$ of $c$ if later than $c$. Thus every intermediate sorted helper triple fits. We never permute row labels as a move.

Every selected slot in $C$ is now an ordinary long second. Indeed at most $r+2$, $r$, or $r+1$ such slots occur in the three cases of the table, respectively, each at most $p-1$. This remains true when a short last moves inside $C$.

### Prefix test

Write $U(i)=|U\cap[1,i]|$. Let $P$ consist of the indices in $A$ not used by the $p-1$ selected ordinary long firsts. Let $L$ consist of the omitted indices in $C$, including any frozen dates there. To shift the hole to a selected $C_q$, it suffices that
$$
 |P|\ge F+1,\qquad
 P(i)\ge (L\cup\{q\})(i)\quad(1\le i\le a). \tag{2}
$$
Sort the ordinary firsts into positions $1,\ldots,p-1$. Move selected visits in decreasing date order into the hole, stopping at $C_q$. For every ordinary first in $A$, the second test gives enough early second offsets after the shift. A sorted first $e_i>a$ is at least $i+|P|\ge i+F+1$, enough even for the shifted second. The initial assignment fits by the same bounds, and can be reached by decreasing lower-bound swaps. Final gaps span at most $p+1$ ranks including the hole. No omitted date moves.

Before the shift one may use the same matching test **without $q$**. In particular exchanges within $B$ are available whenever $|P|\ge F$, since they preserve feasibility for firsts in $A$. A proposed earlier replacement for a long first is implemented by testing the smaller date as in Section 1.

### Making the counts hold

Compress any specified collection of prefix triples by exchanging its latest visit with the earliest selected ordinary long first whenever earlier. Each exchange delays the displaced first through $D$ and moves a last earlier. The sum of the collection's dates decreases. At termination the triples occupy the earliest dates outside all other fixed prefix visits. We will use this when those dates are in $A$.

For ordinary short rows aligned on a common set of indices $E$ in $A,B$, sort their last visits by the same order. Delay them from right to left as in S, Section 2, skipping all fixed dates in $C$. Choose the greatest allowed index at most the target and below the previously settled index. The old date remains a candidate. Each delay is a succession of exchanges with the next selected long visit, jumping over fixed dates. This moves an ordinary second earlier with unchanged rank and final gap at most $p+F$. The resulting omitted set $L$ **contains $E$**. Indeed an unoccupied target would be available to its row, or else the next larger target's row would have stopped at or below that target. In the latter case follow successive larger rows until the last such row. It could have used the unoccupied target, a contradiction.

If $|L|\le |E|+s$ and $q$ is the first selected index in $C$, it lies among the first $s+1$ indices outside $E$. Condition (2) holds whenever $P$ contains $E$ and those first $s+1$ indices and $|P|\ge F+1$. At each cutoff there are at most $s+1$ extra omitted indices beyond $E$ after adding $q$, and taking the earliest possible ones dominates every such choice.

## 4. Eliminating the last duplicate

In both cases of this section, omit $M$ from the selected tail pairs as specified in Section 3.

**Long prefix triple $M=(f,s,v)$.** Here $y>D$ and the other $m-1$ short rows have last indices greater than $v$. In particular $v<a$. Compress $M$ into the earliest three available $A$ dates. If $X$ holds $A_k$, keep the short firsts and align the seconds to them. If $X$ holds $B_k$, keep the seconds and align the firsts. These are the two procedures of S, Section 2. The moving column is free of $X$, and every target exceeds the old $v$, so it is free of $M$. In the first case all required $B$ swaps with long firsts work since $|P|\ge m+2$.

Let $E$ be the $m-1$ aligned indices. Delay their lasts with the helper date and $y$ fixed. Compress $M$ again. Now $P$ contains $E$ and the three earliest other indices, since $X$ can account for at most one of them and the three visits of $M$ occupy the earliest available places. There are at most two extra omissions beyond $E$. Thus (2) holds at the first selected $C_q$. Moreover $q\le3$ because the original last indices were above $v\ge3$ and only increased. Move the first of $M$ to the resulting hole. Its retained latest prefix date is at least $3$, so it reaches $C_q$.

**One duplicate with two prefix visits and $m=2$.** Write $Q$ for the short prefix triple. Make days 1 through 4 unavailable to the selected ordinary long firsts. For each of those days held by such a first, exchange it with the later of the last of $Q$ and the first of $M$. That later date lies strictly beyond the day being filled because these four visits of $Q,M$ are distinct and omit that day. An earlier first of $M$ is permitted since its second is through $D$. This gives (2) at the first selected $C_q$ with $q\le4$, as there are only three omissions. Move the first of $M$ to the hole. The same split-gap argument as in Section 1 works with $t=C_q$.

In both cases put the helper's last in the released prefix date. Every long row is now represented. Apply Section 1 with the original deficient pair.

## 5. One short prefix triple and both deficient dates in the prefix

Assume there are no duplicates and $y\le D$. There is one short prefix triple $Q$.

### A congruent pair

Here $X=(A_k,B_k)$. Prepare the pairs of Section 3 and compress $Q$. On the $m-2$ ordinary short rows keep $A$ and align $B$, avoiding $B_k$. Call the resulting indices $E$. Delay their lasts with only $c$ fixed, and compress $Q$ again. The three dates of $Q$ are the earliest indices outside $E\cup\{k\}$.

The first selected $C_q$ has $q$ among the first two indices outside $E$. Choose the least $j\ge q$ outside $E\cup\{k\}$. It is among the first three outside $E$ and $A_j$ is on $Q$. Keep $A_j$ and protect the first two indices outside $E$. Exchange an unprotected date of $Q$ for $B_j$. Such a date exists since if $j$ lies beyond the first two, one of those two is $k$. The new triple is legal, as it has $A_j,B_j$ and another $A$ date, and (2) holds with $|P|\ge m=F+1$.

Shift to $C_q$. Move the other $A$ date of $Q$ to $C_q$, valid since $q\le j$. Put the helper's last in the released place and use Section 1. The original congruent pair is unchanged and no transfer is needed.

### Two short tasks and an incongruent pair

Here $m=2$. Prepare the pairs of Section 3, and compress $Q$ into the earliest three $A$ dates outside $X$. Only $c$ is omitted in the tail, so $q\le2$ for the first selected $C_q$. Keeping days 1 and 2 short suffices for (2).

If $B_2$ is free of $X$, use $j=2$. If $B_2$ is on $X$ and $X$ holds a day through 2, use $j=3$. In these cases retain the earliest date of $Q$ and another $A_f$ with $f\ge j$. When both 1 and 2 belong to $Q$ take $f=2$, as then $j=2$. Otherwise take its latest date as $A_f$. Exchange the remaining date for $B_j$. The triple is legal, and days 1 and 2 remain short. Shift to $C_q$, move the earliest date of $Q$ there and put the helper's last into the prefix hole. Apply Section 1.

The remaining case is $B_2$ on $X$ and $\min X>2$. Thus $X$ is $(A_i,B_2)$ with $i>2$ or $(B_1,B_2)$. Let $X$ take the latest date of $Q$, an $A$ date above 2. The new triple is legal, and $Q$ retains $(1,2)$. Shift to $C_q$. On the completed $X$, retain $B_2$ and one $A$ date above 2. Move its other visit to $C_q$, valid since $q\le2$. The released date is above 2 and at most $B_1$, so $Q$ takes it and finishes. The transfer used was permitted since neither initial pair here is congruent.

### Three or more short tasks and an incongruent pair

Choose any ordinary short row, available since $m\ge3$. Its first is acceptable to a legal or late pair. For a gap pair its first $A_f$ works if $f>x$, and otherwise its second $B_j$ works since $1\le j\le f<x$. Let $X$ take this visit. There are now two short prefix triples and the donor is deficient with a pair $(A_k,C_l)$ or $(B_k,C_l)$, $l\le k$. Use Section 6, which makes no further transfer.

## 6. Two short prefix triples

This is also the no-duplicate case with $y>D$ and $m\ge3$. Denote the deficient pair by $(A_k,C_l)$ or $(B_k,C_l)$, the two prefix triples by $Q_1,Q_2$, and the missing prefix mate by $z=B_k$ or $A_k$, respectively.

Prepare the selected pairs and compress both triples together. There are $m-3$ ordinary short rows and at most one other short $A$ visit. Thus at least $r+2\ge6$ dates in $A$ are available for the two triples. With $A_k$ held keep $A$ on the ordinary short rows and align $B$. With $B_k$ held keep $B$ and align $A$. In the latter case a displaced $A$ date on a compressed triple is delayed within $A$, hence legal. These operations give a common set $E$ of $m-3$ indices with $k\notin E$.

Delay the lasts with the two dates $c,C_l$ fixed. Compress the two prefix triples again. At most two indices of $L$ are outside $E$. Write $U$ for the first three indices outside $E$, so the first selected $C_q$ has $q\in U$. Take the least $j\ge q$ outside $E\cup\{k\}$. This is among the first four indices outside $E$. One of the two triples holds $A_j$. Moreover $P$ contains $E\cup U$, since the compressed triples take the earliest six available $A$ dates.

We will make one of the two triples hold
$$
                            \{A_j,B_j,z\}. \tag{3}
$$
Maintain $P\supseteq E\cup U$ so that (2) holds with $|P|\ge m$. This condition also pays for all planned exchanges with long firsts. The two triples may freely exchange dates while both lie in $A$.

* If $z=B_k$, at most four of their six $A$ dates are protected by $U\cup\{j\}$. Give the triple holding $A_j$ two unprotected dates. Both exceed $A_j$ because $j$ is among the first four outside $E$ and all earlier indices outside $E$ lie in $U$. Replace the later by $B_j$, then the other by $B_k$. The intermediate and final triples are legal.
* If $z=A_k$, ensure $A_k$ belongs to the two triples, exchanging an unprotected date for it if necessary. There is still a spare date outside $U\cup\{j,k\}$. Form the triple with $A_j,A_k$ and this spare, then replace the spare by $B_j$.

Neither $B_j$ nor a required $B_k$ conflicts with an ordinary short second or the deficient row. After reaching (3), shift the hole to $C_q$. Move $z$ to that hole, leaving $(A_j,B_j,C_q)$ legal since $q\le j$. Insert $z$ into the deficient short row. This completes the calendar **without returning the helper to the prefix**. The only possible transfer was the one in Section 5. This proves the theorem. $\square$

## 7. Sharpness and loss of the residue criterion

Take $d=D+1$ and let $E=\{4,\ldots,m+2\}$. Use ordinary short triples $(A_i,B_i,C_i)$ for $i\in E$.

**One transfer is necessary.** Give $X$ the pair $(2,B_3)$ and put the hole at $C_2$. Split the remaining dates in increasing order into three rounds of length $b$ and match equal ranks. The long prefix dates omit indices $E\cup\{2\}$ in $A$, exactly the indices omitted from $C$ by the short lasts and the hole. The first $r$ seconds therefore meet their prefix firsts at equality. The remaining seconds have offsets $a+1,\ldots,a+r$, reached by the long firsts in $B$. Last gaps cost at most $b+m=D-m$. The dropped triple $(2,B_3,C_2)$ meets $a+1$ and fails at $a$.

If $X$ kept its pair through insertion, its extension would have to lie strictly between its dates. Thus $X$ would use three prefix dates, none of them day 1. Every ordinary long row needs one prefix date, and every other short row needs two. These demands fill the prefix, forcing the helper to start at $C_1$. Day 1 cannot belong to any other short row, since (1) of S would force its third at $C_1$. Nor can it belong to an ordinary long row, since its second would have to be $C_1$. This contradiction gives the lower bound.

**Different residues can also require zero transfers.** First build a completion with $X=(1,2,B_1)$ and the helper starting at $C_1$. After the $m-1$ other short triples above are fixed, list the $b-1$ remaining prefix dates in order and append $C_1$ as the helper's first. Pair these firsts with two ordered rounds of the remaining $2b$ tail dates. In $C$ the available indices are the long $A$ indices and the extra index 2. The first $r-1$ seconds thus fit. The $j$th long first in $B$ reaches a second of offset at most $a+j-1$, and the helper reaches its second from $C_1$. Last gaps are at most $b+m$.

Drop $B_1$ from $X$ and move the long first $B_3$ to $B_1$. It is the second long first in $B$ and reaches its second of offset $a+1$. The hole is $B_3$, and $(1,2,B_3)$ meets $a+1$ and fails at $a$. Reverse the last move and insert $B_1$ with no transfer. The retained residues differ.

## 8. Verification

Run with assertions enabled from the repository root.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_saturated_helper.py
~~~

The checker constructs legal moves, checks the transfer bound and independently replays the chronological word with the verifier of the penultimate layer. It reuses the reviewed saturation procedure when the helper enters the prefix. A local reindexing of short rows for that call has no effect on the date trace.

| Family | Runs | Zero transfers | One equal transfer |
|---|---:|---:|---:|
| Generated partial calendars | 2,754 | 1,314 | 1,440 |
| Generated failing tightenings | 1,532 | 792 | 740 |
| Necessary-transfer family | 15 | 0 | 15 |
| Explicit zero-transfer family | 15 | 15 | 0 |
| **Total** | **4,316** | **2,121** | **2,195** |

The generated families are filtered, non-exhaustive samples. They include occasions where the fixed helper visit ceases to be first, a long triple entirely through $D$, both two-short subcases and jumps over omitted visits. The zero-transfer examples are replayed directly. The construction need not minimize transfers on every calendar.

The bound $r\ge4$ is sufficient for the six-date compression in Section 6. No claim about its necessity is made. With several missing longer rows the prefix can have more than two units of surplus. Their simultaneous treatment remains open here.
