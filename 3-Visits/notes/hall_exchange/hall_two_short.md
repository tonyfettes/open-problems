# Two short tasks one below the sorted boundary

Reviewed 30 December 2026. The reference throughout is the [penultimate layer note](https://github.com/tonyfettes/pinwheel-scheduling/blob/274c3aa3b39567441fda67a3abce65e4da042c63/3-Visits/notes/hall_exchange/hall_penultimate.md), abbreviated P.

## Statement

Let the two short deadlines be $a$, and let $b=n-2$ long tasks have integer deadlines $d_i$ with minimum $D$. Assume
$$
 7\le a<n,\qquad D=n+2=b+4,\qquad
 \frac2a+\sum_{i=1}^b\frac1{d_i}\le1.
$$
Thus $b\ge6$, $D\ge a+3$ and $T=3n=D+2b+2$. There is one hole anywhere in $[1,T]$. Every row of deadline $d$ has three visits $f<s<t$ satisfying $\max(f,s-f,t-s)\le d$, except for the short row $X$ with a pair $x<y$ of any of these types.

| Type | Conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Late | $x=a+1,\ y\le2a+1$ |
| Exceptional | $x\in\{a-1,a\},\ y=2a+2$ |

Full rows can move a visit to the hole or exchange visits with each other, preserving legality after each move. The deficient row may take a date completing its pair. Taking the hole ends the procedure. Otherwise the donor becomes deficient and must have deadline at least that of the receiver.

**Theorem.** Every such calendar admits monotone completion with at most **one strict increase and one equal transfer** before insertion.

**Corollary.** Under the assumptions of P, the same bound holds for all $m\ge2$ at $D=n+2m-2$. Section 1 below shortens the last step of P for every $m$ it covers. Sections 2–5 handle the remaining two-short calendars. The $m=1$ case at $D=n$ is outside the result.

## 1. Skip both visits of the deficient row

First consider any input covered by P, including $m=2$ when both short rows are contained in $[1,D]$. Keep Sections 1–5 of P. The branches ending by sweeps already meet the bound. In the remaining branch, one strict and one equal transfer have left index $K$ deficient, with $K=b$ or $b-1$. The long tail has slots
$$
 D+i\le v_i\le D+i+1,\qquad v_{2b+1}=T.
$$
Index $i$ holds $v_i,v_{b+i}$. When $K=b-1$ the extra row at $b$ starts at $D+1$. Days 1–3 are short. Rematch the ordinary firsts in increasing order at indices $1,\ldots,K-1$, so $e_i\ge i+3$.

Delete $v_K,v_{b+K}$ from the list of slots, leaving the two visits in place. Starting from the hole at $T$, move each preceding visit in the reduced list to the hole, from right to left. Each move advances by at most two original ranks since the deleted ranks differ by $b$. Across the entire tail there is just one omitted calendar day, so any span of $q$ original ranks costs at most $q+1$ days. Every moved second at $i<K$ is at most $D+i+3$, within reach of $e_i$. The extra row, if present, has a new second at most $D+b+3$, within reach of $D+1$. At any intermediate step a last gap spans at most $b+2$ original ranks, hence at most $b+3\le D$ days. Seconds stay before their thirds.

The hole reaches $v_1$ since $K\ge2$. As in P, move the designated short last $t\ge D-2$ to $v_1$ and insert $t$ at $K$. Its unchanged second is $v_K\le D+K+1$ and $t\ge K+1$. This removes all four equal transfers of Section 6 of P.

## 2. Reducing the two-short problem to a single late visit

Return to $m=2$. Write $Y$ for the full short row, $h$ for the hole and $L$ for the number of short **visits** beyond the prefix $[1,D]$. A duplicate is a long row with at least two prefix visits. There are $b-1+L$ long prefix visits if $h>D$, and $b-2+L$ otherwise.

When $Y$ lies in the prefix and $y\le D$, use Section 1. When $Y$ lies in the prefix and $y>D$, make days 1–3 short as in P, Section 1. For each nonshort day among them, in order, put the current last of $Y$ there. A displaced long visit only moves later through $D$. Use the normalization of P, Section 2, with $L=1$. Repeat the following rule. If $h\le D$, insert the last of a missing long row into $h$. If $h>D$ and a duplicate exists, pull the hole left as below. Otherwise stop. These pulls preserve prefix representation, and inserting a missing row increases it. This ends with $h>D$ and one prefix first on every long row.

Here are the two pulls for $h>D$, with $p=h-D$.

* If any long label repeats in $[p,h)$, move its rightmost visit in that window to $h$. Its predecessor covers the new gap.
* Otherwise, if a duplicate $(f,s,v)$ occurs in the window, move $f$ to $h$. We have $f<p$ and $s\le D$. If $s<p$ the row becomes $(s,v,h)$ with $v\ge p$. If $s\ge p$ it becomes $(s,h,v)$ with $v>h$.

In the pinned case above a pull is available whenever needed. For $p=1$ a duplicate repeats. For $p>1$ at most four short dates occur in the window since day 1 is outside. Thus all $b$ long labels occur if none repeats.

**The unpinned case.** Suppose the last $t$ of $Y$ exceeds $D$. When $h\le D$, move $t$ to $h$. When $h>D$ and no duplicate exists, the prefix count forces $L=1$ and one prefix first per long row, as desired. Otherwise try the two pulls. If neither works then at least $D-5=b-1$ different long labels occur in the window. No duplicate is among them. Consequently exactly one long label $M=(f,s,v)$ is absent, it is the unique duplicate, and all five short dates lie in the window. In particular $s<p\le x\le a+1<D$ and $t<h$.

* If $v>h$, move $f$ to the hole. The new first $s$ fits and $h$ splits the gap to $v$.
* If $v<p$ and $v\ge t-D$, **swap $s$ with $t$**, keeping the last date $v$ on $M$. Its new triple $(f,v,t)$ fits because $v<D$ and $t-v\le D$.
* If $v<t-D$, every $k=t-D,\ldots,p-1$ belongs to a long row other than $M$. Each has an immediate successor $q_k<h$ since its row occurs in the window. The $h-t$ successors are distinct, while $(t,h)$ has just $h-t-1$ places and $t$ belongs to $Y$. Some $q_k<t$. Swap it with $t$. On the long row, the interval from $k$ to $t$ has length at most $D$, including any intervening visit. A successor beyond $t$ is now closer.

Every replacement of a last by an earlier date preserves legality after sorting. The sum of $(u-D)_+$ over $u\in Y$ decreases on each change to $Y$ in this loop. All other moves decrease $h$. Thus we reach a prefix $Y$ or the desired one-late-visit state without transferring the defect. In the latter state, and after pinned normalization above, move the long last at $T$ to $h$ if necessary. All short dates are at most $3a<T$.

From now on there is just one short date $t_0>D$, every long row has one prefix first and the hole is $T$. Call the short row with $t_0$ the row $A$ and the other one $R$. If $A=X$, days 1–3 are short.

## 3. Choosing a donor and collecting three early days

List $[D+1,T-1]\setminus\{t_0\}$ as $v_1<\cdots<v_{2b}$. Thus $D+i\le v_i\le D+i+1$. Apply the tail ordering of P, Section 3, with the prefix firsts fixed. Index $i$ now has second and third $v_i,v_{b+i}$. Indices refer to positions, so a row's deadline travels with its label in a whole-row exchange.

We use two facts about prefix firsts.

1. With fixed tail pairs any feasible permutation of the firsts of full long rows can be reached by swaps. Assign the desired firsts in decreasing order of the lower bounds (second date minus actual deadline). Each displaced first fits the weaker bound. All firsts are at most $D$.
2. Suppose days 1–3 are short and at most one long row is deficient. Give the firsts in increasing order to the full rows in index order. The $k$th first $e_k\ge k+3$ fits the $k$th full position, of index at most $k+1$. Two consecutive full rows in this order can exchange entire triples, by swapping firsts, then seconds, then thirds. Their indices $i<l$ satisfy $l\le k+2$, $l-i\le2$. Even $e_k$ reaches $v_l\le D+k+3$, and intermediate last gaps cost at most $b+3\le D$. This permits passing over a deficient row without changing it.

If some deadline exceeds $D$, reserve a row $H$ of maximum deadline. We will take a prefix first into $X$ from an index $j\ne1$, avoiding $H$ if present. When all long deadlines are $D$ and $t_0>D+b$, also avoid index $b$.

**If $A=Y$**, then $y\le D$. A legal pair accepts every date through $\min(D,y+a)$ except $x,y$, giving at least $a$ choices. A gap pair accepts $[x+1,x+a]$, a late pair $[1,a]$, and an exceptional pair $[a+2,x+a]$ of size at least $a-2$. At most two choices are on $Y$. Thus at least $a-4\ge3$ distinct long firsts are available. At most two indices are excluded.

**If $A=X$**, then $t_0=y\le2a+2<D+b+1$ and $x\ge3$. Sort firsts and, if present, bring $H$ to index 1 by the exchanges above. Only index 1 needs to be avoided. For a legal pair every prefix date except $x$ works. For a late pair use $[1,a]$. For a gap pair use $[x+1,D]$ of length at least three. At most one of these latter gap choices belongs to $Y$ since it holds days 1 and 2. For an exceptional pair use $[a+2,\min(D,x+a)]$ of length at least two, with $Y$ occupying days 1–3. In every case at least two long firsts work.

Perform this **one strict transfer**. Index $j$ retains its tail pair. Now $R$ is a full prefix row, while $A$ is a full row ending at $t_0$. Compress $R$ to the earliest three prefix places outside $A$ by swapping its last with the earliest missing place. Each displaced long first moves later through $D$. This puts $R$ inside $[1,5]$. For each day of $[1,3]$ missing from $R$, exchange the visit of $A$ there with the current last of $R$. These missing days are on $A$ because of the compression. All dates of $R$ stay through 5 and delaying a visit of $A$ through $5\le a$ is legal. We have
$$
 R=(1,2,3),\qquad A=(f,s,t_0),\quad 4\le f\le a,\quad s\le D.
$$
Sort the $b-1$ firsts as above.

**Using long firsts as vacancies.** Suppose a short row can legally replace a prefix visit $u$ by a long first $z$. In the sorted list of full long firsts substitute $\min(u,z)$ for $z$ and re-sort. If this assignment fits the full positions, it works with $z$ restored at that same position too. Rematch to the restored list and swap $u,z$. The fit is automatic while days 1–3 stay short, and even with just day 1 short when $j=b$, because then the $i$th first is at least $i+1$ and needs to reach at most $D+i+1$.

## 4. When some long deadline exceeds $D$

Move $H$ to index 1 among the full positions, passing over $j$ if necessary. Our aim is to make its second an admissible first, so that its current first can be released.

If $v_1>d_H$, necessarily $t_0=D+1$, $v_1=D+2$ and $d_H=D+1$. By maximality and density,
$$
 \frac2a+\frac b{D+1}\le1,\qquad D+1\le\frac{5a}{2}<3a.
$$
Delay $t_0$ by one. If $t_0-s=a$, prepare this by delaying $s$ to $s+1\le D$. If also $s-f=a$, first delay $f$ to $f+1$, possible since $f=t_0-2a<a$. Both preparatory destinations, when needed, are long firsts since $R=(1,2,3)$. Use the vacancy simulation. Now swap $D+1$ with $D+2$. The new last gap of $H$ is $b+1$ and its new second is $D+1$. In either case write $w$ for its current second, so $w\le d_H$.

Plan to distribute the $b-1$ sorted firsts to positions $2,\ldots,b$. Each position $i$ gets a date at least $i+2$, enough for its second. For now give the date intended for $j$ to $H$ instead. This fits because $w\le d_H$. Rematch, then move that first of $H$ to $T$. The resulting triple $(w,v_{b+1},T)$ is legal since both gaps are at most $b+1$. Insert the released date at $j$. No equal transfer occurred.

## 5. When every long deadline is $D$

Density gives $2/a+b/D\le1$, hence $D\le2a$. Since $s\le D$, we have $t_0\le D+a\le D+b+1$. If $t_0=D+b+1$, index $b$ was excluded as a donor. Swap the second at $D+b$ on that full row with $t_0$. Its first is $e_{b-1}\ge b+2$, so the delayed second fits. The last of $A$ is now at most $D+b$ in every case.

If $j\ne b$, let $j$ take the first of index $b$, an equal transfer. This first reaches $v_j$ since it was assigned to a later second. Keep the pair at $b$ fixed from here on. Its dates are $D+b+1,D+2b+1$. Sort the remaining firsts at indices $1,\ldots,b-1$.

Move the last of $A$ left to $D+1$ by adjacent swaps with long seconds. Every crossed second at $i$ moves from $D+i$ to $D+i+1$ and has first at least $i+3$. Its last gap decreases. The arrangement now has seconds $D+i+1$ and thirds $D+b+i+1$ for $1\le i\le b$.

**Preparing both short rows.** Put
$$
 r=\begin{cases}
 a & D=a+3,\\
 a+2 & D\ge a+4.
 \end{cases}
$$
First move $s$ to $a+1$, skipping a move if already there. This is legal since $f\le a$ and $D\le2a$. Exchange $f$ with day 1 on $R$. This gives $A=(1,a+1,D+1)$ and $R=(2,3,f)$. On $R$ replace $f$ by $r$, then 3 by $D$. All replacements apart from the direct short exchange use the vacancy simulation. The intermediate triple $(2,3,r)$ fits and the final triple $(2,r,D)$ can even delay $D$ to $D+2$ since $r-2\le a$ and $D+2-r\le a$.

Rematch firsts in increasing order. They satisfy
$$
 e_i\ge i+2,\qquad e_{b-1}\ge D-2=b+2.
$$
Indeed days 1 and 2 are short. For $D=a+3$ the choice $r=a$ leaves $D-1$ free for a long first. For $D\ge a+4$ the choice $r=a+2$ also leaves $D-1$ free. With $r=a+2$ at the smaller endpoint the last three prefix days would all be short.

Start at the hole $T$ and move the visits in $[D+2,T-1]$ to the hole in descending order, skipping both dates of index $b$. The last active third and the last active second each move two days, all others one. A final gap never exceeds $b+2$. Each shifted second for $i<b-1$ is $D+i+2$, and the one for $b-1$ is $D+b+2$, covered by the largest first. The hole reaches $D+2$. Move $D$ on $R$ to that hole, then insert $D$ at index $b$. Its waits are $D,b+1,b$. This proves the theorem. $\square$

## Reproduction and limits

Run with assertions enabled from the repository root.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_two_short.py
~~~

The script checks each elementary move and replays its chronological word using the independent verifier from P. The last four families from P are rerun with only the final shift replaced. Counts below are replays, so families may overlap.

| Family | Replays | Using one equal transfer |
|---|---:|---:|
| Six directed examples | 6 | 4 |
| Ordered tails at $a=7,D=10$ | 10,069 | 4,133 |
| Generated partial calendars, arbitrary holes | 4,247 | 943 |
| Generated failing tightenings after pair preparation | 4,388 | 883 |
| Regression on P | 8,104 | 3,235 |

The directed examples cover all three missing-label branches, a blocked helper requiring both preparatory delays, $t_0=D+b+1$, and the exceptional pair at the smallest $a$. In the small ordered family, enumerate all allowed short placements with exactly one visit after $D$ and the hole at $T$. Fill the other dates in three rounds in the same long order. Try common deadline $D$ when feasible, then the least feasible deadlines at least $D$ with the last row required to have at least $D+1$. Retain only profiles with minimum $D$. The two generated families use fixed seeds and filter by the hypotheses. In the tightening family the original triple has maximum wait $a+1$ and its last is removed. When its first two visits were $a+1,2a+2$, exchange the former with the largest day through $a$ other than the first of $Y$ before starting the trace.

The bound counts transfers before insertion. It does not bound the number of full-row swaps by a constant or show that an equal transfer is necessary. The proof uses the stated pair conditions and the special value of $D$. It leaves the general density-one problem open.
