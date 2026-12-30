# One short task and mixed deadlines at the sorted boundary

Reviewed 30 December 2026. Based on the [equal-donor theorem](https://github.com/tonyfettes/pinwheel-scheduling/blob/72fb3c11c830acd92f2029f5fad863b99bdee917/3-Visits/notes/hall_exchange/hall_equal_donors.md).

## Statement

There is one short task $X$ with deadline $a$, and $b=n-1$ long tasks. Let
$$
  6\le a<n,\qquad D=n+1=b+2,\qquad T=3n=D+2b+1.
$$
The minimum long deadline is $D$ and at least one long task has deadline at least $D+1$. Call any such task a helper. A legal triple $f<s<t$ of deadline $d$ satisfies $\max(f,s-f,t-s)\le d$.

Start with any partition of $[1,T]$ into full legal long triples, one hole $h$, and a deficient pair $x<y$ for $X$ with $x>1$. Use one of the four types from the equal-donor theorem, specialized to a single short task.

| Type | Conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Late | $x=a+1,\ y\le2a+1$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Exceptional | $x=a,\ y=2a+2$ |

In the last row the standard initialization moves the relaxed visit at $a+1$ to $a$, since no other short task can have its first visit there.

**Theorem.** One can complete the given calendar using full-row swaps, moves of full visits to the hole, and at most **one** defect transfer before the final insertion. That transfer, if used, goes from $X$ to a long task and strictly raises the deficient deadline. In particular no equal-deadline transfers are needed. The hole may start anywhere and there is no density hypothesis in this theorem. Section 5 gives an infinite family requiring a strict transfer, even under density one and with just one available donor deadline.

**Boundary corollary.** Return to $m$ short tasks with $a<n$, $a-m\ge5$, density at most one and the four pair types of the equal-donor theorem, including its wider exceptional range. At $D=n+2m-1$, **every such initial calendar admits monotone completion with at most one strict increase**. Indeed that theorem covers a common long deadline, all mixed cases with $m\ge2$, and mixed $m=1$ with $x=1$. The present theorem supplies the rest. The common-deadline case may use equal transfers. The corollary leaves $D<n+2m-1$ open and gives no new general density bound.

## 1. Reaching the prefix or removing a duplicate

Call $[1,D]$ the prefix. A duplicate means a long row with at least two prefix visits. We use two elementary facts after sorting a modified triple. Replacing its last visit by an earlier unoccupied date is legal. Delaying any visit to a date through the row's deadline is also legal.

**Pulling the hole.** If a duplicate exists and $h>D$, we can bring the hole into the prefix without losing the last prefix visit of any represented row. Put $p=h-D$. If a long row repeats in $[p,h)$, move its rightmost visit there to $h$. Its predecessor in this window pays for the new gap. This move never removes a first visit.

Otherwise all $b$ long labels occur once and $x,y$ both lie in the window, since its length is $b+2$. Choose a duplicate $(f,s,t)$. Both $f,s$ are before $h$, so $f<p$. **Move $f$ to $h$.** If $s<p$, then $p\le t<h$, and $(s,t,h)$ works since $s\le D$ and $h-t\le D$. If $s\ge p$, then $t>h$ and $(s,h,t)$ works since $s\le D$, $h-s\le D$ and the last gap decreases. In both cases the row retains $s$ in the prefix.

The hole strictly decreases. Until it reaches the prefix, only visits beyond $D$ have been moved, so a duplicate still exists. This proves the claim.

**If $y>D$.** While $h>D$ there are $D-1=b+1$ long prefix visits and hence a duplicate. Pull the hole into the prefix. If a long row has no prefix visit, move its last visit into the hole. The new hole is past $D$, so pull again. The previously missing row is now represented, and the pull never loses a represented row. The missing count strictly decreases. At the end $h\le D$ and every long row has exactly one prefix visit.

**If $y\le D$.** With $h>D$, use the pull if a duplicate exists. Either $h\le D$, or $h>D$ and all $b$ long prefix visits are on distinct rows. In the latter case put the hole at $T$ by moving the last visit there to the hole, unless $T$ is already free. This keeps every prefix visit in place.

## 2. Ordering the tail for unequal deadlines

Suppose each long task has exactly one prefix visit. The $2b$ long visits beyond $D$ occupy slots
$$
  v_1<\cdots<v_{2b}
$$
in a tail of $2b+1$ days. The omission is $T$ when $y\le D$ and $y$ when $y>D$. A gap of $k$ ranks among the $v_i$ costs at most $k+1$ days. We can order rows so row $i$ holds the two tail dates $v_i,v_{b+i}$, using only full swaps. No second visit ever moves later during this ordering.

1. **Bound final gaps in ranks.** If a third visit at rank $t$ has its second before rank $t-b$, the preceding $b$ slots contain only the other $b-1$ labels. Some row has both tail visits there. Exchange its third with the third at $t$. The latter moves earlier but remains after its second. The other final gap now spans at most $b$ ranks, so fits every long deadline. The excessive gap strictly shrinks. The other gap was already at most $b$ and remains so. Thus the sum of positive excesses of the final rank gaps over $b$ strictly decreases. Iterate.
2. **Order the thirds.** Index by increasing seconds. Swap inverted adjacent thirds in this row order. Both new final gaps are shorter than the outer gap of the inversion, which now spans at most $b$ ranks. This bound avoids any comparison between the two deadlines.
3. **Separate the rounds.** In time order, swap adjacent third-before-second inversions. Both within-round orders are preserved. The second moves earlier while remaining past $D$. Throughout, the $i$th second has rank at least $i$ and the $i$th third has rank at most $b+i$. Hence each final gap fits. This process stops with the claimed arrangement.

**Assigning the prefix.** For fixed tail visits $s<t$, a prefix first date $f$ is accepted exactly when $f\ge s-d$ for that row's own deadline $d$. One can reach any feasible permutation of the available first dates. Fix rows in decreasing order of their lower bounds, swapping the desired date into each row. The displaced date is accepted at the weaker position. If the hole is in the prefix, include it as a dummy position accepting every date, processed last. A swap with it is a hole move. The ordering uses $s-d$, which may differ in order from $s$.

**Putting a helper first.** We need this step only in two layouts. Each row $i$ has second $D+i+c$ and third $D+b+i+c$, for a common $c=0$ or $1$. Suppose sorted prefix firsts $f_i\ge i+c$ are assigned to these rows. Choose a helper and pass it left one position at a time. If it occupies position $i+1$, swap the two first visits with row $i$, then the two seconds, then the two thirds. After the first swap the helper's wait to its second is at most $D+1$, and the other first has moved later within the prefix. After the second swap the other row's new second has predecessor $f_{i+1}\ge i+1+c$. Final gaps are at most $b+1$ until the last swap restores them to $b$. The entire assignment of dates to positions is restored, with the helper now one position earlier. These are swaps of actual visits, so unequal deadlines cause no relabeling assumption.

## 3. When both short dates are in the prefix

By Section 1 the hole is either in the prefix or at $T$ with one prefix visit per long row. In the former case open day 1, if necessary, by delaying its occupant into the prefix hole. Day 1 is available to the long rows since $x>1$.

In the latter case use Section 2 with $c=0$. The sorted prefix dates satisfy $f_i\ge i$ and $f_1=1$. Put a helper in position 1. Its triple is $(1,D+1,D+b+1)$. Move its first visit to $T$. The new first wait is $D+1$, and both subsequent gaps are $b$. Again day 1 is free.

A legal or late pair takes day 1. For a gap or exceptional pair let $u=y-a$, so $x<u<y$ and $(x,u,y)$ is legal. Take $u$ into $X$. Move the last visit $y$ of the now full $X$ to day 1. Complete the donor at $y$. This delays its old visit $u$ to a date through $D$. The entire path used just one transfer.

## 4. When only the first short date is in the prefix

Use Section 1 to get one prefix visit per long row and a prefix hole. Open day 1 as in Section 3. A legal or late pair finishes there. Otherwise set
$$
   u=y-a,\qquad
   z=\begin{cases}
       1 & \text{for a gap pair},\\
       2 & \text{for the exceptional pair}.
     \end{cases}
$$
For a gap, $u=x+1$. For the exceptional pair, $x=a$ and $u=a+2$. In either case
$$
     1\le z<x<u\le D,\qquad u-z\le a,\qquad y-u=a.
$$

Order the tail. The $i$th second is at most $D+i+1$. With day 1 free we can assign sorted prefix dates $f_i\ge i+1$. If $z=2$ and $y=D+1$, the layout has $c=1$. Put a helper in position 1 using Section 2.

Consider the prospective first dates
$$
       [1,D]\setminus\{z,u\}.
$$
Assign them in order to the $b$ rows. For $z=1$ every assigned date is at least $i+1$ in position $i$. For $z=2$ this still holds except at position 1, which gets day 1. If $y>D+1$, row 1 has its second visit on day $D+1$ and day 1 fits. If $y=D+1$, the second visit there is $D+2$ and the helper accepts day 1.

In this prospective assignment replace $x$ by $u$ on its intended row, without sorting again. That row accepts both dates since $u>x$. We now have a feasible assignment of the actual prefix dates excluding $x$ with hole $z$, reachable by the prefix swaps of Section 2. Take $u$ into $X$, move $x$ to the hole $z$, and complete the donor with $x$. The short triples are $(x,u,y)$ and $(z,u,y)$, both legal. The donor recovers its prospective triple. This proves the theorem. $\square$

## 5. One strict transfer can be necessary

For every $a\ge6$ let $n=a+2$, $D=a+3$, $b=a+1$. Use one short deadline $a$, one helper of deadline $D+1$, and $b-1=a$ tasks of deadline $D$. The density is
$$
 \frac1a+\frac{a}{a+3}+\frac1{a+4}
 <\frac1a+\frac{a+1}{a+3}<1.
$$

Give the relaxed short task the triple $(2,D,D+2)$ at deadline $a+1$. Use $1,3,4,\ldots,D-1$ as the long firsts in that order, the helper first. Assign the tail $[D+1,T]\setminus\{D+2\}$ in two consecutive rounds in the same order. The helper's second is $D+1$ and every other second is $D+i+1$ in position $i\ge2$ with first $i+1$. Final gaps are at most $b+1$. Tightening fails and drops $D+2$. The extension dates of $(2,D)$ are exactly $3,\ldots,D-1$, all held by deadline-$D$ tasks.

If there were a completion with no strict transfer, the pair $(2,D)$ would have to stay fixed until insertion, since no other task has deadline $a$. The completed short task would use three prefix days, all after day 1. The remaining $D-3=b-1$ prefix days must give one first visit each to the $b-1$ deadline-$D$ tasks. There is no spare prefix date for a second visit or for the helper. The helper must therefore start on day $D+1$. But the task on day 1 needs its second visit by day $D+1$, and no such date is left. This rules out every possible preparation with zero strict transfers.

## Reproduction and scope

From the repository root run the following with assertions enabled. The checker imports the calendar operations from the equal-donor checker and separately replays each full repair as a chronological sequence of labels.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_one_short.py
~~~

| Check | Coverage |
|---|---|
| Failing tightenings | 5,747 density-at-most-one samples with $6\le a\le16$ from 6,000 seeded attempts. The four types contribute 1,386 legal, 1,467 late, 1,509 gap and 1,385 exceptional cases. Exactly 2,894 paths have a strict transfer. |
| Arbitrary starting holes | 5,580 additional density-at-most-one samples from 6,000 attempts. These need not be tightening images. |
| Tail ordering in isolation | All 10,395 pairings of 12 slots for each of 13 possible omissions, totaling 135,135 inputs. The test checks 1,102,374 swaps with each permitted final gap set to the maximum of 8 and that row's initial gap. |
| Endpoints | 22 exceptional cases with a single helper initially in the last position, including $D=2a+1$ and $D=2a+2$. Density is unrestricted in this test. |
| Sharp family | All 55 members for $6\le a\le60$ use exactly one strict transfer. |

The counts describe finite checks. The argument for arbitrary size is in Sections 1–5. At the next smaller coordinate $D=n+2m-2$ the pull in Section 1 can fail its counting test. For $m=1$ the preceding window can then contain the two short dates and only $b-1$ distinct long labels. The omitted label and the possible extra day in the tail both require new arguments.
