# One below the sorted boundary with at least three shortest tasks

Reviewed 30 December 2026. Base [72aeb33](https://github.com/tonyfettes/pinwheel-scheduling/commit/72aeb33eac61fa0b56f9cccb6faed99fd698afc2).

## Claim and scope

There are $m$ short tasks of deadline $a$ and $b=n-m$ long tasks of deadlines $d_1\le\cdots\le d_b$. Write
$$
 D=d_1=n+2m-2=b+3m-2,\qquad T=3n=D+2b+2.
$$
Assume $a<n$, $a-m\ge5$ and $m/a+\sum_{i=1}^b1/d_i\le1$. In particular $b\ge6$ and $D\ge a+2m-1$. A legal row of deadline $d$ is a triple $f<s<t$ with $\max(f,s-f,t-s)\le d$.

Start with a calendar on $[1,T]$ with one hole $h$, legal full rows and a single short task $X$ with an extendable pair $x<y$. Use any of the four types in the [equal-donor theorem](https://github.com/tonyfettes/pinwheel-scheduling/blob/72aeb33eac61fa0b56f9cccb6faed99fd698afc2/3-Visits/notes/hall_exchange/hall_equal_donors.md).

| Type | Pair conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Late | $x=a+1,\ y\le2a+1$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Exceptional | $a-m+1\le x\le a,\ y=2a+2$ |

A full row may move one visit to the hole or exchange one visit with another full row, preserving legality. The deficient task may take a date that completes its pair. Taking the hole finishes. Otherwise the donor becomes deficient and its removed date is an extension witness. Only transfers that do not lower the deficient deadline are allowed.

**Theorem.** If $m\ge3$, every such calendar admits monotone completion. The construction needs at most **one strict increase and five equal transfers**. It accepts arbitrary starting holes. If $d_{b-1}\ge D+1$ and $d_b\ge D+2$, no transfer is needed before insertion.

**Additional case.** For $m=2$ the same conclusions hold when the other full short row lies through $D$ and either $y\le D$ or $d_b\ge D+2$. The general cases $m=1,2$ remain open at this coordinate.

The proof first reserves three early days. This makes the count of missing long rows manageable. In the main case the long rows will have a common arrangement of seconds and thirds even though their deadlines may differ. A pair of equal deadlines then allows a temporary missing first visit to change rows while the tail moves one place to the right.

## 1. Securing the first three days

Call $[1,D]$ the prefix. A long row is represented if it has a prefix visit and is a duplicate if it has at least two. Let $L$ count **visits** of short tasks after $D$. When $h>D$, long rows occupy $b-1+L$ prefix dates. Put $p=h-D$.

Use the following two left moves whenever available.

* If some long row repeats in $[p,h)$, move its rightmost occurrence there to $h$. Its predecessor in the window covers the new gap.
* Otherwise a duplicate $(f,s,t)$ represented in the window has $f<p$. Move $f$ to $h$. If $s<p$, the row becomes $(s,t,h)$ with $t\ge p$. If $s\ge p$, it becomes $(s,h,t)$ with $t>h$. Both work because $s\le D$.

Both moves strictly lower $h$ and preserve at least one prefix visit on every previously represented long row. Replacing a last visit by an earlier date is always legal after sorting, as is delaying a visit to a date through its deadline.

**Producing a full short row inside the prefix.** This is automatic under the additional $m=2$ hypothesis. For $m\ge3$ suppose all $m-1$ full short rows end after $D$. Then $L\ge2$. If $h\le D$, move a full short last into it. If $h>D$, try the left moves. Suppose neither works.

The window has length $b+3m-2$ and at most $3m-1$ short visits. At least $b-1$ different long labels occur. A duplicate exists by the prefix count. None is represented in the window, so exactly one label $M$ is missing and every short date lies in the window. All other long rows have at most one prefix visit. Thus $M=(f,s,v)$ has at least $L$ prefix visits and $s<p$.

* If $v>h$, move $f$ to the hole. The triple $(s,h,v)$ is legal because $h$ splits the gap from $s$ to $v$.
* Otherwise $v<p$. Take the earliest last visit $t$ of a full short row. At least one other full short last lies in $(t,h)$. Every day $k=t-D,\ldots,p-1$ is long. Except possibly for $v$, each such visit has an immediate successor $q_k<h$, either on $M$ itself or on a row represented in the window. These successors are distinct. There are at least $h-t-1$ of them but at most $h-t-2$ long dates in $(t,h)$. Since $t$ is short, some $q_k<t$. Swap it with $t$. The short last moves earlier, and $t-k\le D$ pays for the new gap on the long row, even if sorting puts an intervening visit between them.

The sum of $(v-D)_+$ over full short visits $v$ decreases on every short move. Otherwise the hole decreases. Thus a full short row eventually lies in the prefix.

Make days 1, 2 and 3 short in order. Whenever one of them is long or free, exchange it with the current last of that full short row, or move the last there. This last is strictly later than the target since the row has three distinct visits and does not contain the target. The displaced long visit remains through $D$.

## 2. Sweeps and prefix counts

We recall the ordered-slot lemma of the equal-donor theorem. Given $q$ rows, a hole and their sorted slots $v_1<\cdots<v_N$, let $e_i$ denote the sorted deadlines. It suffices for transport to any selected slot that
$$
 v_{i+1}\le e_i\quad(1\le i\le q),\qquad
 v_{j+q+1}-v_j\le e_1\quad(1\le j\le N-q-1). \tag{1}
$$
Here and below ignore a test with an index outside the board.

**Fixed initial visits.** We also use (1) when an initial segment of dates has been frozen and some rows have only one or two movable visits left. Count only rows with a movable visit. All frozen visits on these rows precede the board. The proof still works. Moving left, use the rightmost visit of a repeated row in the preceding $q+1$ places. If the entire earlier part has $j-1\le q$ distinct rows, one has deadline at least $e_{j-1}\ge v_j$ and can move. To advance from rank $i-1$ to $i$, try moving $i$ one place earlier. A failure requires a following visit beyond $i+q$. Move that row's last to $i-1$ instead. Protect $i-1,i$ while bringing the hole left. For hole rank $j>i+q+1$ the preceding $q+1$ places contain at most one visit of this row, so a different row repeats. At equality the $q$ places strictly between $i$ and $j$ contain none of this row, so again another repeats. Once $i<j\le i+q$, move the protected visit at $i$ to $j$. A fixed earlier visit never increases a wait compared with measuring the initial gap from zero.

**Long sweeps.** Select all long rows and the hole. If days 1 and 2 stay short, every positive-origin span in (1) is at most $b+1+(3m-1)-2=D$. The initial tests hold in either regime:

1. $d_{b-1}\ge D+1$ and $d_b\ge D+2$. Indeed $v_{i+1}\le i+3m$, at most $D$ for $i\le b-2$.
2. $L\ge1$ and $d_b\ge D+2$. At least $b$ selected slots are through $D$, and $v_{b+1}\le D+2$.

In regime 1 finish directly as in Section 2 of the equal-donor theorem. For clarity, choose an extension of $X$. If it is long or free, sweep the hole there. Otherwise compress all full short rows into the earliest places excluding $x,y$. Bring the hole to the earliest vacancy among those places using the long rows, then pull the latest full short visit there, repeating while that decreases its date. The first two days stay short. If the extension is still occupied by a short row, bring the hole to the next place after the compressed rows and apply (1) to them and the hole. The width including the origin is at most $m+2\le a$. This final short sweep no longer needs to protect days 1 and 2.

**Normalization in the remaining regimes.** Keep days 1–3 short. If $h>D$ and a duplicate exists, a left move is always available. Indeed for $p=1$ a duplicate already repeats, and for $p>1$ day 1 is outside the window. In the absence of repetition every long label must therefore occur in the window. Pull to the prefix, preserving representation.

While $L\ge2$, a duplicate exists whenever $h>D$. Bring the hole into the prefix and move a full short last from beyond $D$ there. Such a last exists since $x\le D$. Stop at $L\le1$. Now if $h\le D$, a long row is missing from the prefix, by the count $b-2+L$. Insert its last visit into the hole. If there is still a duplicate, pull the hole back and repeat. Each insertion increases representation, and the pull preserves it. Put the resulting tail hole at $T$ by moving the visit there to the hole if necessary. This visit is a long last, since short dates are at most $3a<T$.

We now have $L=1$ with one prefix date per long row, or $L=0$ with just one unrepresented long row and one prefix date on each other row. In the former case with $d_b\ge D+2$ use regime 2 and the extension procedure in Section 4. All other cases use the construction below.

## 3. Arranging the long rows

The remaining profiles have all long deadlines in $\{D,D+1\}$, or one larger deadline and all the others equal to $D$. In the latter case $L=0$. Put $K=b-1+L$. We will put the $K$ rows with prefix firsts at indices $1,\ldots,K$ with equal deadlines at indices 1 and $K$.

**Two useful reorderings.** We use the [tail ordering argument](https://github.com/tonyfettes/pinwheel-scheduling/blob/72aeb33eac61fa0b56f9cccb6faed99fd698afc2/3-Visits/notes/hall_exchange/hall_one_short.md#2-ordering-the-tail-for-unequal-deadlines) on $2b$ slots between $D+1$ and $T-1$, omitting one date. Each row has two selected visits. If their rank gap exceeds $b$, the $b$ slots before the later visit contain both visits of another row. Swap the two later visits. This reduces the sum of rank excesses over $b$. Next sort the later visits to agree with the earlier ones by swapping inverted later visits. The outer rank gap bounding each swap is now at most $b$. Finally swap adjacent later-before-earlier inversions until the two rounds separate. The earlier visits never move later. In the last step each final rank gap is at most $b$ since the $i$th earlier rank is at least $i$ and the $i$th later rank at most $b+i$. Thus a newly enlarged gap costs at most $b+1$ days.

For a row with a prefix first $f$ and second date $s$, the first is accepted exactly when $f\ge s-d_i$, using that row's actual deadline. For fixed legal tail pairs, any feasible target assignment of the same first dates is reachable. Fix the positions by decreasing lower bound, swapping each desired date into place. A displaced date fits the weaker bound. Recompute the order for each new set of fixed pairs.

**The unrepresented row when $L=0$.** Call it $M$. We need its first visit at $D+1$. If necessary fix its current first $c>D+1$ and order the other $2b$ tail visits by the preceding procedure. The two selected visits of $M$ may now pass through $c$. This is harmless. Its initial earlier selected visit was at most $c+d_M$ and never moves later. If it crosses $c$, then $c\le d_M$ covers the initial part of the sorted triple, and $c$ either splits the selected gap or comes after both visits.

The new actual first $g$ of $M$ is at most $D+b+1$. If it still exceeds $D+1$, give the owner of $D+1$ the largest prefix first, assigning the remaining prefix firsts in order to the other rows except $M$. This works because the $j$th prefix first is at least $j+3$, and its position after skipping two rows is at most $j+2$ with tail offset at most $j+3$. The largest prefix first is at least $b+2$. Exchange $D+1$ and $g$. The ordinary row can delay its second to $g$ because its first is at least $b+2$ and its third at least $D+b+1$, distinct from $g$. On $M$, if $g=c$ the new second is the earlier selected visit, at most $D+b+1$. Otherwise $c$ stays on the row and the new second is at most $c\le d_M$. Either way its gap from $D+1$ fits and the final gap is unchanged.

**Common arrangement.** Omit the sole late short visit if $L=1$, or the first $D+1$ of $M$ if $L=0$. Write the remaining days after $D$, including the terminal hole, as
$$
     v_1<\cdots<v_{2b+1}=T,\qquad D+i\le v_i\le D+i+1.
$$
Apply tail ordering to the first $2b$ of them. Index $i$ has dates $v_i,v_{b+i}$. Assign prefix firsts in sorted order, skipping $M$ if present. Each $j$th first is at least $j+3$ and the corresponding index at most $j+1$. Move $M$ to index $b$ if necessary. Pass it right one place at a time by swapping seconds then thirds with its next neighbor, keeping both firsts fixed. Its new second is at most $D+b+1$ and its first is $D+1$. The neighbor's second moves earlier and intermediate final gaps span at most $b+1$ ranks, costing at most $b+2\le D$ days.

Among the $K\ge5$ ordinary rows some deadline occurs twice. Move two such rows to indices $1,K$ by adjacent exchanges of whole triples, implemented by swapping firsts, then seconds, then thirds. At positions $i,i+1$ even the earlier first is at least $i+3$, enough for the later second through $D+i+2$. Intermediate final gaps again cost at most $b+2$. Sorted first dates stay assigned to the same positions after each whole exchange. This step does not identify labels with different deadlines.

## 4. Freeing an extension in the prefix

We explain how long firsts can act as vacancies for the short rows. Before the first transfer, any $K$ distinct prefix dates avoiding day 1 can be assigned in order to the $K$ ordinary rows since the $i$th is at least $i+1$. To exchange a short visit $u$ with a long first $v$, first assign the long dates in sorted order with $\min(u,v)$ in place of $v$. Restore $v$ in that particular position without re-sorting, and use Section 3 to reach this assignment. The row accepts both dates, so perform the exchange. This simulates one move of a short visit to a vacancy. The actual hole remains at $T$. In regime 2 of Section 2, instead transport the actual hole to the chosen vacancy and move the short visit there.

**Vacancy procedure.** Freeze some complete rows and some initial days. Consider $q$ active short rows whose unfrozen visits are all in the prefix. To free a specified eligible place, repeatedly pull the latest movable short visit into the earliest vacancy when that vacancy is earlier. If the target is still occupied after compression, use the compressed places and the very next vacancy, moving the vacancy to the target by (1). If at most $F$ dates of the prefix are excluded, the bound $q+1+F\le a$ suffices. All frozen visits of an active row precede the board. The simulated vacancy is tracked as a date. Its long owner may change at every step. For $q=0$ the target is already free.

Freeze $X$, days 1 and 2, and the row with the late short date if it differs from $X$. Choose a prefix extension of $X$ avoiding those dates. For a legal pair the prefix through $\min(D,y+a)$ offers at least $a$ places after removing $x,y$. For a late pair use $[1,a]$. A gap pair offers $[x+1,\min(D,x+a)]$ of size at least $\min(2m-1,a)$. An exceptional pair offers $[a+2,\min(D,x+a)]$ of size at least $\min(2m-2,x-1)$. For $m\ge3$ the gap interval loses at most four places and the exceptional interval loses at most two since it avoids days 1 and 2. For $m=2$ there is no other late row here. The gap interval loses at most day 2, and the exceptional interval loses nothing.

Use the vacancy procedure. With no distinct late row we have $q=m-1,F\le4$. Otherwise $q=m-2,F\le6$. Both bounds fit $a\ge m+5$. In regime 2 the late date stays fixed and days 1 and 2 remain short, so a final long sweep finishes. This settles that regime.

**The one strict transfer in the other cases.** Assign the freed date to index 1 and sort the remaining firsts into indices $2,\ldots,K$. Their $j$th date is at least $j+2$, sufficient for index $j+1$. Take the freed date into $X$. Then let row 1 take the first from row $K$, an equal transfer. Leave row $K$ deficient and sort the remaining firsts into $1,\ldots,K-1$. All short rows are now full. The vacancy simulation works again with just day 1 kept short because all $K-1$ firsts can be assigned in order to these initial positions. No simulated swap touches the deficient row.

## 5. Preparing a short row to take the first tail slot

Let $w=v_1$, either $D+1$ or $D+2$. We need a designated short triple $(f,s,t)$ in the prefix with $s\ge w-a$ and $t\ge D-2$.

**Density bounds.** If at most one long deadline exceeds $D$, then $m/a+(b-1)/D<1$, so $D<3a-a/m$ and $D\le3a-2$. If all long deadlines are at most $D+1$, then $m/a+b/(D+1)\le1$, giving $D+1\le3a-a/m$ and $D\le3a-3$. These alternatives cover the remaining profiles. When $L=1$ only the latter is needed, since regime 2 has already finished. In particular $w\le3a$ for $L=0$ and $w\le3a-1$ for $L=1$.

When $L=1$ let $A=(f_0,s_0,t_0)$ be the short row ending after $D$. The additional $m=2$ case never reaches this step with $L=1$. There is one adjustment. If $w=3a-1$ and $(f_0,s_0)=(a,2a-1)$, then $D=3a-3$ and $t_0=D+1$. Free day $2a$ by the vacancy procedure on the other $m-1$ short rows with day 1 fixed and the two prefix dates of $A$ omitted. Delay $s_0$ to $2a$. Both new gaps fit. Now freeze $A$ if present.

**Choosing the target.** Exclude day 1 and the prefix dates of $A$ if present.

* If $L=0$, use $f=a$, $s=\max(a+1,w-a)$ and $t=D$. Here $s\le2a$ and $s\le D-1$ by $D\ge a+3$ and $w\le D+2$.
* If $L=1$, choose the largest available $f\le a$ and the largest available $t\le D$. Then $f\ge a-2$ and $t\ge D-2$. Choose an available $s$ with
$$
       \max(f+1,w-a)\le s\le\min(f+a,D-3).
$$
  To see existence, $D\ge a+5$ and $D-3\ge w-a+3$ since $a\ge8$. If $s_0\le a$ then $D<2a$, and $a+1$ works. If $s_0>a$, only $s_0$ is excluded above $a$ and $f\ge a-1$. For $w\le3a-2$, the interval above $a$ offers at least two integers. For $w=3a-1$, use $2a$ if $f=a$ since then $f_0<a$ forces $s_0<2a$. If $f=a-1$ then $f_0=a$ and the adjustment ensures $2a-1$ is available.

In either case $s<t<w$ and $w-s\le a$, so the target is legal and its last can move to $w$.

**Reaching the target.** Select a full prefix short row $R$ not containing day 1. It exists since $m\ge3$ when $A$ is present and $m\ge2$ otherwise. Any legal replacement of one of its dates by an available date can be simulated. If necessary clear the destination with the other prefix short rows, omitting the current three dates of $R$, day 1 and the two prefix dates of $A$ if present. For $L=1$ the width is at most $(m-2)+1+6=m+5$. For $L=0$ it is at most $(m-1)+1+4=m+4$. Apply the vacancy simulation with the missing first at index $K$ throughout.

Compress $R$ to the earliest three available dates by replacing last visits by earlier dates. Reverse such a compression of the target to reach $(f,s,t)$, clearing each required place as just described. Restore days 2 and 3 to short rows in order whenever they are long, exchanging with the last of a different full prefix short row. Such a row exists by the same count. It may contain day 1, which stays fixed. This leaves the designated row unchanged.

## 6. Shifting the two rounds

The $K-1$ ordinary long firsts in order of date satisfy $e_j\ge j+3$. Give $E=e_{K-1}$ to index 1 and assign the others in order to indices $2,\ldots,K-1$, with $K$ still deficient. Each first on an intermediate index $i$ is now $e_{i-1}\ge i+2$, and $E\ge K+2$.

In decreasing order $j=2b,\ldots,1$, move the visit at $v_j$ to the hole $v_{j+1}$. When the moving row is deficient, first let it take $E$ from the other member of the pair $1,K$. In each round $K$ is reached before 1, so the four transfers are legal equal-deadline transfers and leave $K$ deficient again. Specifically, index $K$ takes $E$ before moving its third, index 1 takes it back before moving its third, and the same two transfers occur when moving the seconds. No deficient row directly moves to the hole.

Each shifted second at index $i$ is at most $D+i+2$ and the prefix assignments above suffice. If present, $M$ still starts at $D+1$ and its shifted second also fits. The last gap spans at most $b+1$ ranks and at most $b+2$ days. The hole is now $w$. Move the designated last $t$ to $w$ and insert $t$ into row $K$. Indeed $D-2\ge K+2$ for $m\ge2$, so its shifted second is within deadline. This proves the claim. $\square$

## Checks and limitations

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_penultimate.py
~~~

The checker constructs the row moves, checks every intermediate state and independently replays the emitted trace in chronological order. The latter pass checks occupancy, deadlines and the direction of each transfer. Sample counts refer to generated inputs retained after filtering, not exhaustive enumerations.

| Family | Replays | Without transfers | With one strict and five equal transfers |
|---|---:|---:|---:|
| Failing tightenings, $m\ge3$ | 3,762 | 2,345 | 1,417 |
| Arbitrary initial holes, $m\ge3$ | 3,759 | 2,094 | 1,665 |
| Additional $m=2$ subset | 579 | 429 | 150 |
| Targeted edge cases | 4 | 1 | 3 |

The targeted cases exercise the missing label straddling the window, the missing label wholly before it, the adjustment at $w=3a-1$, and an unrepresented helper starting after $D+1$. The tests complement the proof and do not establish that five equal transfers are necessary.

The remaining cases include a single short task at $D=n$ and the other two-short configurations. With $m=2$ there may be no second full short last to pay for the missing successor in Section 1. Even after pinning, a short row ending after $D$ can leave only one full prefix short row, which may itself hold day 1. A replacement for the two-row preparation in Section 5 would directly address this latter obstacle. No unrestricted density-one theorem follows here.
