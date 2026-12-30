# Equal donors and completion at the sorted deadline boundary

Reviewed 30 December 2026. Base commit [cb0f65f](https://github.com/tonyfettes/pinwheel-scheduling/commit/cb0f65f30c7f9e1b82f2fce0bac3bc1250baf8d6).

## Result

There are $m$ short tasks of deadline $a$, and $b=n-m$ long tasks. Write $D$ for the smallest long deadline and set
$$
   T=3n,\qquad C=n+2m-1=b+3m-1,\qquad r=a-m.
$$
Assume $a<n$, $r\ge5$ and density at most one. Use the [one-defect moves](https://github.com/tonyfettes/pinwheel-scheduling/blob/cb0f65f30c7f9e1b82f2fce0bac3bc1250baf8d6/3-Visits/notes/hall_exchange/hall_vacancy_transport.md). A legal triple $f<s<t$ has $\max(f,s-f,t-s)$ at most its deadline. The calendar on $[1,T]$ has a hole $h$, one deficient short task $X$ with pair $x<y$, and full legal triples elsewhere. Allow any one of the four pair types below, with **no restriction on the position of the hole** beyond disjointness.

| Type | Conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Late | $x=a+1,\ y\le2a+1$ |
| Exceptional | $r+1\le x\le a,\ y=2a+2$ |

These include every standard initialization after tightening a shortest task from $a+1$. In the exceptional case the latest day through $a$ that is not a first visit of another short task is at least $a-(m-1)=r+1$.

A full row may move one date to the hole or swap a date with another full row if the new triples are legal. The deficient row may take a date that completes it. Taking the hole finishes, otherwise the donor becomes deficient and its old date witnesses extendability. A transfer must never decrease the deficient deadline.

**Theorem.** At $D=C$ there is a path from the specified state to completion in each of these cases.

1. All long tasks have the same deadline. The path uses at most one strict increase. This includes $m=1$.
2. Some long deadline exceeds $C$, and either $m\ge2$ or $x=1$. The path uses no transfers before the final insertion. The larger task need not be an available donor.

In particular **every boundary profile with $m\ge2$ is covered**, even if every currently available long donor has the same deadline. The result concerns reachability from a prescribed calendar. A fresh feasible calendar alone would not supply the path. Sections 2 and 7 also give sufficient tests below the boundary. The general equal-donor question remains open.

The proof uses $b\ge6$ and $C\ge a+2m$. Density enters only in case 1. There
$$
    \frac{m}{a}+\frac{b}{C}\le1
    \quad\Longrightarrow\quad C\le(3m-1)a/m.
$$
It suffices to assume $C\le3a-1$ for $m\ge2$ and $C\le2a$ for $m=1$.

## 1. Two ways to move earlier

Replacing a full row's last visit by an earlier available date is always legal. Delaying a visit to a date through that row's deadline is also legal. Sort the row after each replacement. These observations apply to one side of a swap as well.

**An ordered-slot lemma.** Select $q\ge1$ full rows and the hole, in slots $s_1<\cdots<s_{3q+1}$. Let their deadlines in sorted order be $e_1\le\cdots\le e_q$. The hole can reach every selected slot by transports alone if
$$
   s_{i+1}\le e_i\quad(1\le i\le q),\qquad
   s_{j+q+1}-s_j\le e_1\quad(1\le j\le2q). \tag{1}
$$
This separates the initial wait from later gaps in the [hole transport theorem](https://github.com/tonyfettes/pinwheel-scheduling/blob/cb0f65f30c7f9e1b82f2fce0bac3bc1250baf8d6/3-Visits/notes/hall_exchange/hall_second_promotion.md#2-moving-the-hole-to-any-slot).

Move left from rank $j>1$. If there is a repeated label among the preceding $\min(j-1,q+1)$ slots, move its rightmost occurrence there to the hole. Its preceding gap starts at a positive rank, so the second inequality suffices. Otherwise $j-1\le q$ and these $j-1$ distinct labels include a deadline at least $e_{j-1}\ge s_j$. Move its visit to the hole. This reaches rank 1.

To advance from $i-1$ to $i$, try moving the visit at $i$ one slot earlier. If blocked, its next visit has rank greater than $i+q$, since the only gap that can increase starts at $i-1\ge1$. Move the label's last visit to $i-1$ instead. Keep its visits at $i-1,i$ fixed. While the hole rank $j$ exceeds $i+q$, use a repeated label strictly between $i$ and $j$ among the preceding $q+1$ slots. For $j>i+q+1$ the protected label occurs there at most once. At equality the $q$ slots strictly between $i$ and $j$ contain none of that label, as its only possible later visit had rank at least $i+q+1$ and has not moved left into this range. Thus a different label repeats. Once $i<j\le i+q$, move the visit at $i$ to $j$. Its predecessor is at $i-1$. This proves (1).

**Predecessor exchange.** Suppose $D=C$, $h>C$, and put $p=h-C$. If a long label repeats in $[p,h)$, move its rightmost occurrence there to $h$. Otherwise the $C$ places there must contain all $3m-1$ short visits and exactly one occurrence of each long label. If a full short row has last visit $t>C$, then $t<h$. Every day
$$
      k=t-C,\ldots,p-1
$$
is long and has an immediate successor $q_k<h$ on its row, since the label occurs in $[p,h)$. These successors are distinct, since a visit has only one immediate predecessor. There are $h-t$ of them and only $h-t-1$ days in $(t,h)$. Some $q_k<t$. Swap $q_k$ with $t$. The short last moves earlier. On the long row the new gap from $k$ to $t$ fits since $t-k\le C$, even if another visit falls between them. A following gap can only shrink.

For a short last $t>C$ and $h\le C$, simply move $t$ to $h$. Iterating these steps to bring all visits of a chosen full short row through $C$ terminates. The sum of excesses $(t-C)_+$ over its visits decreases whenever a short visit moves, and otherwise $h$ decreases. The same argument works with all full short rows together.

## 2. Mixed long deadlines and a test below the boundary

Suppose the first $k\ge1$ days all belong to short tasks. For the $b$ long tasks in sorted order let
$$
  D\ge C+1-k,\qquad d_{m+i}\ge i+3m\quad(1\le i\le b). \tag{2}
$$
Select all long rows and the hole. At most $3m-1$ days are omitted from the calendar, and at least $k$ of them precede the first selected slot. Hence $s_{i+1}\le i+3m$ and every span in the second test of (1) is at most $b+1+3m-1-k=C+1-k$. The hole can reach any long date.

Fix a date $u$ extending $X$. If it is a long date or the hole, finish by (1). Otherwise compress the other $m-1$ short rows into the earliest $3(m-1)$ slots excluding $x,y$. Whenever a long date or hole precedes their latest visit, bring the hole to the earliest such vacancy by (1), then move that last short visit there. The first $k$ days remain short, and the sum of short dates decreases. If $u$ is now outside the compressed rows, use (1) on the long rows again. Otherwise bring the hole to the very next slot after the compressed rows, skipping $x,y$. Now use (1) on the $m-1$ full short rows and this hole. At most two dates are omitted in that initial segment, so widths including the initial wait are at most $m+2\le a$. Reach $u$ and finish. The last sweep may release days in the first $k$, since the long rows need never move again.

At $D=C$ with some larger deadline, (2) holds with $k=1$. If $x=1$, the initial arrangement already holds. For $m\ge2$, take a full short row and bring all its visits through $C$ by Section 1. If day 1 is still long or vacant, exchange the short last with day 1 or move it there. The long visit is delayed only through $C$. This proves case 2.

**Below the boundary.** Take $k=C+1-D$. A sufficient condition for (2) and the initial arrangement is that $1\le k\le\min(b,m-1)$, the largest $k$ deadlines in increasing order dominate $D+1,\ldots,D+k$, and at least $k$ full short rows have their last visits through $D$. To fill each nonshort day among the first $k$, exchange it with a short last in $(k,D]$, using a transport if it is the hole. Initially at most as many of the $k$ chosen rows end through $k$ as there are short days there. The remaining rows suffice. Only the sorted deadline condition for the largest $k$ needs checking in (2). Alternatively the actual slots in (1) may give a smaller requirement.

## 3. Reduction for a single long deadline

For Sections 3–6 all long tasks have deadline $D=C$. Call $[1,D]$ the prefix. Keep $X$ fixed and finish whenever it accepts the hole during the reduction. Use Section 1 to remove every visit of a full short row past $D$. If $y\le D$ we are in case A. Otherwise, while $h>D$ move repeated long labels in $[h-D,h)$ to the hole as in Section 1. When no label repeats, all short visits lie in that interval and $h>y>D$. In particular $p=h-D$ must be at least 2. For $m\ge2$ exchange day 1 with any full short last. This pins a short visit on day 1, ruling out another such stop. Continue left until $h\le D$ or completion. We obtain one of three configurations.

* **A.** All $3m-1$ short dates lie in the prefix. Every long row needs a prefix date, so $h>D$ and each long row starts exactly once there.
* **B.** Only $y$ lies beyond the prefix among the short dates, and $h\le D$. Again every long row has exactly one prefix date.
* **C.** $m=1$, $y>D$, $h>D$ and every long label occurs exactly once in $[h-D,h)$.

We first prepare A and B. The tail has $2b+1$ days because $T=D+2b+1$. Its $2b$ long visits omit just $h$ in A or $y$ in B. In A first put the hole at $T$ by moving the last visit there into the hole, unless it is already free.

**Ordering the tail.** Order rows by their second visits and remove inversions of the thirds by swapping adjacent inverted thirds in this row order. The earlier second gets an earlier third still after it, and the later second can take the later third because both deadlines are $D$. In the $2b$ occupied tail slots each row now has second rank at least $i$ and third rank at most $b+i$ for its index $i$. Swap each adjacent third-before-second inversion in the time sequence until all seconds precede all thirds. These swaps preserve both orders. The second moves earlier but stays in the tail, and final gaps span at most $b+1$ ranks, hence at most $b+2\le D$ days including the possible omission. This gives the first $b$ slots for seconds and the last $b$ for thirds in matching order.

**Reassigning first visits.** With a fixed tail pair $(s,t)$ and legal final gap, a prefix date $f$ is accepted exactly when $f\ge s-D$. Any two feasible assignments of the same prefix dates are connected. Fix positions in order of decreasing lower bound, exchanging the desired date into each position. The displaced date was accepted there and so is accepted at the weaker position. A prefix hole can be represented by a dummy position of bound zero, whose swaps are transports. A missing first can instead be represented by a formal date $+\infty$ accepted at every position. Swapping that symbol with a real date means an equal-deadline transfer. The row losing a date is extendable by that very date. We use these two conventions separately.

In A the sorted bounds are $1,\ldots,b$. Any $b$ distinct prefix dates work, as do any $b-1$ dates and a missing first. In B the $i$th bound is at most $i+1$, so any $b$ distinct prefix dates avoiding 1 work. In these regimes the short rows can use long first visits as vacancies. To exchange a short visit $t$ with a long first $w$, prepare a sorted assignment with $\min(t,w)$ in place of $w$, then actually put $w$ in that position before the exchange. The row accepts both dates. The preparation uses the reassignment argument above and the row being swapped is full. If an actual hole is used, just transport. In B this argument will keep day 1 short.

## 4. Finding an extension and finishing B

**B with $m=1$.** A legal pair would take the hole, which is before $y$. For a late pair, if needed move a long visit through $a$ to the prefix hole and finish on the released date. For a gap or exceptional pair put
$$
   j=y-D,\qquad z=\min(x-1,j),\qquad u=y-a.
$$
Here $1\le z<x<u\le D$ and $u-z\le a$. For a gap, $x\ge2$ since $y>D\ge a+2$. For an exceptional pair $x=a$ and $u=a+2$. The inequality follows from $u-j=D-a\le a$ and $u-(x-1)\le3$.

Order the tail as in Section 3. Its $i$th second has offset $i$ if $i<j$ and $i+1$ otherwise. Assigning the prefix except $z,u$ in order works since $z\le j$. In this assignment replace $x$ by $u$ on the same row. This gives a feasible assignment of the actual long firsts with hole $z$, reachable by reassignment. Let $X$ take $u$, move its visit $x$ to $z$, and complete the donor on $x$. The intermediate triple $(z,u,y)$ is legal by the two bounds above and $y-u=a$.

**A, and B with $m\ge2$.** In B first put day 1 on a full short row if necessary. Indeed $x=1$ would imply $y\le a+2\le D$. If day 1 is long, move it to the prefix hole, then move any full short last to 1. If 1 is free just use the latter move. Pin this entire short row in B. Order the tail as above.

There is a prefix extension $u$ of $X$ outside the pinned row.

* In A a legal pair accepts any date distinct from $x$ before $y$ or day 3 when $y=2$. For a gap take $x+1$, for a late pair take 1, and for an exceptional pair take $a+2$.
* In B a legal pair finishes at the hole. The late interval $[1,a]$ has more than three dates. For a gap the interval $[x+1,D]$ has at least $2m$ dates. The exceptional interval $[a+2,\min(D,x+a)]$ has at least $\min(D-a-1,x-1)\ge3$ dates, of which at most two can belong to the pinned row.

In the prefix omit $X$'s dates and the pinned row if any. There are $\ell=m-1$ active full short rows in A or $\ell=m-2$ in B. If needed, compress them into the earliest $3\ell$ remaining places, pulling a last visit to an earlier vacancy each time. Use the simulated vacancies of Section 3, so no gap on a long row is left unchecked. If $u$ is still occupied by an active short row, use the first $3\ell+1$ places and apply the original hole transport theorem to these rows with the next vacancy. In A at most two dates are omitted and in B at most four, so the respective width bounds $\ell+1+2$ and $\ell+1+4$ fit $a$. Each step of this sweep is implemented by the same vacancy simulation. If $\ell=0$ no sweep is needed.

In B reassign the prefix hole to the freed extension, using that every set of $b$ firsts avoiding 1 works, and finish. In A the extension is now a long first. Take it into $X$. This is the only strict transfer. All short rows are now full in the prefix, with $b-1$ long firsts and one missing first. The hole is still $T$.

## 5. Finishing A after the strict transfer

Put $H=D+1-a$ and $F=H-a$. We will arrange a designated short triple $(f,s,t)$ with $s\ge H$, keep day 1 short and have a long first at least $b+1$. All short moves below take place in the prefix, using Section 3 whenever a long first is involved.

For $m=1$ use the triple $(1,H,H+1)$. It is legal since $D\le2a$, and $H+1\le b$ since $D=b+2$ and $a\ge6$. Compress the current triple to $(1,2,3)$ using earlier vacancies in place of last visits, then reverse such a compression of the target triple. The largest long first is $D$.

Now suppose $m\ge2$. Put day 1 on a short row by moving a short last there if needed. Choose the short row with largest first $f$, necessarily $f\ge m$. We increase this maximum until $f\ge F$, which is possible since $F\le a$. Write the chosen row as $(f,s,t)$. While $f<F$, we have $D\ge2a+f$ and $f<a$.

* If $s\le a$, exchange $f$ with a long first or another short row's third in $(a,a+s]$. The $s\ge m+1$ candidates exclude at most $m-1$ other seconds and the chosen row's own third. Its new first is $s$, and both later dates are at most $s+a$.
* If $s>a$, aim to delay $f$ to $a$. No short row starts at $a$ since $f$ was largest. A long first or a third can immediately give up $a$. If another short row $B$ has second $a$, it can take $f$ provided its last $t_B$ is at most $a+f$, since its first is less than $f$. Otherwise first exchange $t_B$ with a date in $(a,a+f]$ held by a long row or a short third able to take $t_B$. Each of the $m-1$ other short rows obstructs at most one date. If its second is in that interval, its third there can take $t_B$ since $t_B\le2a$. If its second is outside, it has at most one visit there. Thus the $f\ge m$ choices suffice. Now exchange $f$ and $a$.

Every iteration keeps 1 short and strictly increases the largest first. Indeed $f\ge m\ge2$, and the chosen row starts at $s>f$ in the first branch or at $a>f$ in the second. Recompute the chosen row and its three dates after every iteration. If any second is already at least $H$, designate its row. Otherwise take the row with $f\ge F$. Here $s<H$, $f+a\ge H$ and $s+a\ge H+1$. Every prefix date from $H$ onward is a long first or a short third. If $t<H$, first move $t$ to $H+1$. Move $s$ to $H$, except that if $t=H$ move $s$ to $H+1$ and sort. The displaced short thirds, if any, move earlier. This gives the designated row. If day 2 is long, exchange it with the last visit of a different short row. Days 1 and 2 are now short.

Thus in both cases the sorted $b-1$ long first visits $e_i$ satisfy
$$
      e_i\ge i+1,\qquad e_{b-1}\ge b+1.
$$

**Shift the tail by one.** Refer to long rows by their current tail index $i=1,\ldots,b$. Their two visits after $D$ have offsets $i,b+i$. The hole has offset $2b+1$.

1. Reassign so row 1 lacks a first and row $i+1$ has $e_i$. Delay the thirds of rows $b,b-1,\ldots,2$ by one, each moving into the hole. Let row 1 take $e_{b-1}$ from row $b$. Delay the third of row 1 by one.
2. Reassign so rows $1,\ldots,b-2$ have $e_1,\ldots,e_{b-2}$, row $b-1$ lacks a first, and row $b$ has $e_{b-1}$. Delay the second of row $b$ by one. Let row $b-1$ take $e_{b-1}$ from it. Delay the seconds of rows $b-1,\ldots,1$ by one in that order.

No deficient row moves a visit to the hole. All unshifted seconds require firsts at least $i$, shifted seconds require at least $i+1$, and all last gaps are at most $b+1\le D$. Each transfer stays at deadline $D$. The hole is now $D+1$.

Include the designated short last $t$ among the prospective long firsts. These $b$ distinct dates all avoid 1, so assigning them in order meets every shifted bound. Reassign with the recipient of $t$ deficient. Move $t$ to the hole, legal because the designated second is at least $H=D+1-a$. Insert $t$ in the missing row. This completes A.

## 6. The blocked window C

Here $m=1$, $D=b+2$, $T=3D-3$ and $p=h-D\le x<y<h$. Exactly one long row $Q$ occurs twice through $D$ and every other long row occurs once there. If day $p$ were long, its next visit would be due by $h$, impossible because each long row occurs just once in $[p,h)$ and $h$ is free. It would have to be a third through $D$, also impossible. Thus
$$
      p=x,\qquad h=D+x,\qquad j=y-D,\qquad 1\le j<x.
$$
A legal pair finishes at $h$ since $h-y=x-j\le a$.

Every day $k=x+1,\ldots,D$ is long, has a successor, and that successor lies in $(h,D+k]$. In increasing order the only possible successors are exactly $D+k$. All long visits before $x$ have a successor before $h$. Consequently the third of $Q$ is $D+w$ with $1\le w\le D$ and $w\notin\{x,j\}$. In fact its second is through $D$ and its third is later. For every non-$Q$ row starting before $x$, its second is $D+i$ with $i<x$ and $i$ at most its first. Swap its first into day $i$ if necessary. The displaced visit is delayed through $D$, and distinct targets ensure that no fixed first is disturbed.

This yields the following rows, written as sets:
$$
 Q=\{j,w,D+w\},\qquad
 B_k=\{k,D+k,2D+\ell_k\}\quad
 (1\le k\le D,\ k\notin\{x,j,w\}).
$$
Indeed all dates $D+1,\ldots,2D$ except $y,h$ are now the non-$Q$ seconds and the third of $Q$. All days after $2D$ are therefore the last visits of the non-$Q$ rows. The prefix complement gives the two early dates of $Q$ even when $w<j$. The $\ell_k$ permute $1,\ldots,D-3$ and satisfy $\ell_k\le k$.

For a late pair $X$ takes $j$ from $Q$. The pair $(w,D+w)$ accepts $h$ on either side of $D+w$, so finish.

For a gap or exceptional pair put $u=y-a$. We have $x<u<D$ and $u-j=D-a\le a$. For the exceptional case $x=a$ and $j<x$ forces $D>a+2$. Prepare last visits as follows. Start with upper bounds $k$ on $\ell_k$.

* If $w\ne u$, lower the bound of row $u$ to $j$. If also $w<u$, lower that of row $D$ to $w$.
* If $w=u$, lower the bound of row $D$ to $j$.

The new bounds are distinct positive integers, so assigning offsets in increasing order of the new bounds works. Reach that assignment by swaps in increasing order of the **original** bounds. The displaced old offset fits the still unfixed row with larger original bound.

If $w=u$, first change $w$ to $D$ by these four moves.

1. Move the second of $B_D$ from $2D$ to $D+x$.
2. Swap $u$ on $Q$ with $D$ on $B_D$.
3. Move the last of $Q$ from $D+u$ to $2D$.
4. Move $D+x$ on the former $B_D$ to $D+u$.

The last offset on the changing row is at most $j<x<u$. Its intermediate second $D+x$ is within $D$ of both possible firsts $D,u$. The other row passes through $(j,D,D+u)$ to $(j,D,2D)$. We now have $B_u$ and $w=D$.

In all cases move $D+u$ on $B_u$ to $h=D+x$, possible because $\ell_u\le j<x$. Let $X$ take $u$ and exchange $x$ on the completed row with $j$ on $Q$. The triple $(j,u,y)$ meets $a$. The other triple $\{x,w,D+w\}$ meets $D$ since $x,w\le D$ and $D+w-\max(x,w)\le D$. Let deficient $B_u$ take $x$ from $Q$. Its second is $D+x$, so this works. The hole is $D+u$ and $Q$ retains $(w,D+w)$.

* For $w>u$, insert the hole between those dates.
* For $w<u$, let $Q$ take the last visit of $B_D$, which has offset $\ell_D\le w$ past $2D$. The pair $(D,2D)$ of $B_D$ takes the hole.

This proves case 1, including the only blocked configuration that survives Section 3. $\square$

## 7. Freezing other deadlines

The common-deadline construction can also work in a mixed instance. Keep the $m$ short tasks, any $b'$ long tasks with a common actual deadline $B>a$, and the hole. Freeze every other row. Write $s_0=0$ and $s_1<\cdots<s_{3(m+b')}$ for the selected days. Try virtual deadlines $\alpha$ and $\Delta=b'+3m-1$ such that

* $\alpha-m\ge5$, $\alpha<m+b'$ and $\Delta\le3\alpha-1$ for $m\ge2$ or $\Delta\le2\alpha$ for $m=1$,
* the selected full triples are legal **in ranks** at their virtual deadlines, and the ranked pair has one of the four types for $\alpha,m$,
* $s_{i+\alpha}-s_i\le a$ and $s_{i+\Delta}-s_i\le B$ for all indices where the respective expression is defined, including $i=0$.

Apply case 1 on ranks. Every shorter rank span is contained in a tested span, so every wait of every intermediate legal triple lifts. Removed visits still witness extendability after lifting. All transfers are from the short class to the chosen long class or within that long class. The other rows never move. This is why the proof permits an arbitrary initial hole.

For example take deadlines $7,10^7,100^4$ where exponents denote multiplicities. Start with $X=(2,6,14)$ at relaxed deadline 8 and drop 14. The active days are $1,\ldots,25$ except 16. On their ranks give the seven long tasks the remaining 21 slots cyclically, omitting ranks $2,6,14$. Freeze the four rows $(16,26,27),(28,29,30),(31,32,33),(34,35,36)$. The density after tightening is $1/7+7/10+4/100<1$. All available long donors have deadline 10, below the global boundary 13. The rank test works with $\alpha=6,\Delta=9$ since crossing the omitted date costs at most one extra day. The checker replays 52 operations on both ranks and physical days, including one strict transfer.

## Verification and remaining question

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_equal_donors.py
~~~

Each constructive run checks disjointness, exact coverage including the hole, legality of the full triples, an extension witness for each deficient pair, and the monotonicity of every transfer. The runs below are regressions. The universal statements use the arguments above.

| Check | Scope |
|---|---|
| Ordered slots | Independently enumerate the transport graph for $1\le q\le3$ and spacings 1 or 2 including the first. Use only boards with $s_{q+1}$ larger than the largest positive-origin span in (1), setting $e_i$ to the maximum of that span and $s_{i+1}$. All 111 components on 127,966 labeled states reach every hole position. |
| Common deadline | 2,562 generated failing tightenings from 5,000 attempts with $6\le a\le22$, including the exceptional relocation. There are 1,676 strict transfers and no run uses two. |
| Blocked C | 7,343 canonical configurations for $6\le a\le12$, $a+2\le D\le2a$, covering all admissible nonlegal pair parameters and $w$, using one initial assignment of the last block per choice. The $w=u$ conversion occurs 315 times. |
| Mixed boundary | 4,659 generated partial calendars with $m\ge2$. In 1,667 of them the initial set of available long donor deadlines is a singleton. All finish without a transfer. |
| Below the boundary | 1,115 generated gap-pair states satisfying the sufficient test in Section 2, with $2\le k\le7$. All finish without a transfer. |

The generated calendars in the last two rows need not be tightening images. No exhaustive claim is made for them. At equality the remaining mixed case has $m=1$, $x>1$. The first short date can no longer be fixed at 1 by moving another short row. A concrete next target is to handle a failed left sweep with all long labels represented once in $[h-D,h)$ when some of their deadlines exceed $D$. The forced successors of Section 6 then need not be forced. Below equality, neither the sorted test nor the frozen-row test is known to be necessary. No general density threshold follows from these reachability results.
