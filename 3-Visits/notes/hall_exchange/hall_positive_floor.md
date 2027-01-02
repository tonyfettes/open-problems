# A positive lower bound on missing rows for one short task

Draft, 2 January 2027. Base [d32ff86](https://github.com/tonyfettes/pinwheel-scheduling/commit/d32ff86d06a3994cf523b48382ce01055c8d4875).

## Scope and results

Use the [one-defect calendar](hall_vacancy_transport.md) obtained by tightening a single shortest deadline. Put
$$
 m=1,\quad a\ge5,\quad D=2a,\quad n>D,\quad b=n-1,\quad
 k=t_{\min}=n+1-D\ge2,\quad T=3n .
$$
The other $b=D-2+k$ rows have arbitrary integer deadlines $d_i\ge D$ with
$$
             1/a+\sum_i 1/d_i\le1.
$$
This covers the case $\min_i d_i=D$. A legal triple $f<s<v$ has $\max(f,s-f,v-s)$ at most its deadline. On $[1,T]$ there is a hole $h$, a short pair $X=(x,y)$ and legal long triples. A full row may move to the hole or swap a visit with another full row, keeping all full rows legal. The deficient row may take a completing visit from a row of weakly larger deadline, leaving the donor deficient. Taking the hole finishes.

Write $A_i=i$, $B_i=a+i$, $C_i=D+i$ for $1\le i\le a$. Assume $y<h\le y+a+1$ initially, and one of

* $x\le a$ and $y-x\le a+1$,
* $x=a+1$ and $y\le D+1$,
* $(x,y)=(a,D+2)$.

Assume $1\le x<y$. These cover all starts from [direct initialization, Section 1](hall_vacancy_transport.md). In the exceptional relaxed pair $(a+1,D+2)$, the owner of day $a$ can move to $a+1$ since it is long. This leaves the third type above. We do not assume arbitrary hole positions as in [induction on missing long rows](hall_missing_induction.md).

**Reduction.** Count a long row as missing if it has no visit in $[1,D]$. With $t$ missing rows, every start with $t>k$ finishes, using at most one strict transfer and no equal transfers before insertion. More generally, the only starts left by Section 1 have no repeated long label in the prefix and have a tail hole. They split into two cases.

| Short pair | Missing rows before a transfer | Remaining problem |
|---|---:|---|
| $y\le D$ | $k$ | Repair the short pair at the lower bound. |
| $y>D$ | $k-1$ | A single transfer gives a full short row and exactly $k$ missing long rows, one deficient. |

Section 2 gives a necessary and sufficient matching test for completion with two specified tail dates retained per long row and, when $y>D$, with $y$ retained on $X$. Section 3 allows a long middle visit to move. Section 4 proves unconditional exits for small holes and for a range of sorted deadlines, uniformly in $k$. All these exits have the same transfer bound.

Section 5 rules out solving the general base by only rearranging the missing rows and the represented firsts, even allowing arbitrary changes on $X$. General repair with changes to the represented tail visits remains open.

## 1. Reduction to the two cases

Call $[1,D]$ the prefix. Let $u,w$ count long rows with exactly two and three prefix visits respectively, and let $\delta=\mathbf1_{y>D}$. Counting prefix dates while $X$ is deficient gives
$$
    t=k+u+2w+\mathbf1_{h\le D}-\delta.                    \tag{1}
$$
Indeed there are $b-t+u+2w$ long visits, $2-\delta$ short visits and possibly the hole. In a **complete** calendar the corresponding formula is
$$
    t=k+u+2w+\mathbf1_{X\subseteq[1,D]}.                   \tag{2}
$$
Every full short triple has at least two prefix dates. Thus $k$ is the compulsory lower bound in a solution. Formula (1) matters because the initial count can be one smaller. Neither formula guarantees attainability for a given set of deadlines and reservations.

### Prefix hole with $y\le D$ or $x=a+1$

Insert if possible. Otherwise take the earliest prefix extension $z$ of $X$. For $h>z$ delay its long owner from $z$ to $h$ and insert at $z$. Any delay through $D$ is legal for a long visit, even if it crosses another visit of that row. In the remaining case $h<z$, the pair has $y=x+a+1\le D$, $z=x+1$ and $h<x$. Let $X$ take $z$, move $y$ to $h$ and let the donor take $y$. The short triple $(h,x,x+1)$ is legal and the donor has only delayed a prefix visit.

### A repeated long label and a tail hole

If a row $(f,s,v)$ has $f<s\le D<v$, move $f$ to $h$. The new visit splits the gap to $v$ or follows it by at most $a+2$, since $h\le3a+3$. This yields a prefix hole.

For a prefix triple $M=(f,s,v)$, move $f$ to $h$ if $v+D\ge h$, except that for $x=a,y>D$ we use the following construction directly. When $v+D<h$ and $y\le D$ we have $v\le y-a\le a$. When $x=a+1,y=D+1$ we have $v\le a+1$ and equality is occupied by $X$, so again $v\le a$.

Choose a prefix extension $z$ of $X$ outside $M$ as follows.

* For $x=a,y=C_l$ ($l=1,2$), use $[a+l,D]$. It has at least $a-1$ dates. Here $v$ may be any prefix endpoint.
* For $y\le D$, $x\le a$, $y-x=a+1$, use an interior date of the gap.
* Otherwise use any date through $a$ outside $X$. In this branch $v+D<h$ implies $y>a$, so at least $a-1$ choices remain before excluding $M$.

In every case there are more than three choices before excluding $M$. Let $X$ take $z$, exchange $y$ with $f$, move $s$ from $M$ to $h$, then move $z$ from $X$ to the new hole $s$. The donor takes back $z$. The intermediate $(x,f,z)$ and final $(x,f,s)$ on $X$ are legal after sorting. In the gap case $z\le x+a$ and $f,s\le a$. In the first case $a$ together with any two other prefix dates works. On $M$, $v<y$, $y-v\le D$ (use $v\ge3$ when $y>D$), and $h-y\le a+1$. Both $(s,v,y)$ and $(v,y,h)$ are legal.

### Prefix hole with $x=a$, $y=C_l$

If $h$ completes $X$, insert. If there is a row $M=(f,s,v)$ with $s\le D$, borrow $z\in[a+l,D]$ outside $M$ as above. Exchange $y$ with $f$, move $z$ to $h$ and return $z$ to the donor. The retained $s\ge2$ reaches $y$ and the remaining gap to $v$ is legal in either order. The same construction works with any singly represented row of deadline at least $y$. Its two remaining visits exceed $D$, so $y$ either replaces the old first by a later legal first or follows day $D+1$.

Suppose there are no repeats. There are $D-2$ represented long rows. Some represented row $I$ has deadline at least $D+1$, since $(D-2)/D+1/a=1$ and other rows remain. We need only handle $y=D+2$ with all represented deadlines at most $D+1$. Let $J$ own day $D+1$. If $J$ is missing then $d_J\ge D+2$, since otherwise $D-1$ long rows have deadline at most $D+1$, contradicting
$$
               (D-1)/(D+1)+2/D>1.
$$
If $J$ is represented and $d_J=D+1$, use $J$ in the preceding construction. It retains $D+1$ as a legal first and accepts $y$.

In the remaining cases $J$ is missing or has deadline $D$, and $J\ne I$. If $J$ starts at 1, delay that visit to the hole, necessarily at least 2. Let $X$ take a date $z\in[a+2,D]$ outside $I,J$. The hole is outside this interval and there are at least four choices before exclusions. Exchange $y$ with day $D+1$ on $J$, which accepts $y$ as either its new first or a visit reachable from its first. Exchange this $D+1$ on $X$ with the first of $I$. Move $z$ to the hole and return $z$ to the donor. The two exchanges keep $X$ legal since $z\ge a+2$ and $X$ keeps day $a$.

This proves the reduction by (1). It also works if the hole has moved earlier, provided it is a prefix hole or the indicated tail-hole estimates still hold.

### The transfer when $\delta=1$

With no repeats and a tail hole, $X$ can take any completing prefix date. Its donor loses its only prefix visit, making the count $k$ including the deficient long pair. A full short triple ending at $C_q$ has the form
$$
                    (A_i,B_j,C_q),\qquad q\le j\le i.
$$
Exchange $B_j$ down to $B_q$, then $A_i$ down to $A_q$, skipping equalities. Each displaced long first is delayed through $D$. This puts the short row in canonical form without changing $t$. We will only make this transfer after finding a certificate for the remaining long defect.

## 2. An exact test with two retained tail dates per long row

Start in one of the two remaining cases, before transferring. Reserve both tail visits of every represented long row and any two visits of every missing row. Write $r_i<s_i$ for the two reservations and $F$ for the remaining dates, including all prefix dates, both dates of $X$ and the hole. The long row's remaining visit is called flexible. Its available interval intersected with $F$ is
$$
 I_i=
 \begin{cases}
 [r_i-d_i,d_i] & r_i>d_i,\\
 [s_i-d_i,r_i+d_i] & r_i\le d_i,\ s_i-r_i>d_i,\\
 [1,s_i+d_i] & \text{otherwise}.
 \end{cases}
$$
In the first case $s_i-r_i\le d_i$ because a valid extension exists. These are exactly the three possibilities of [the interval formula](hall_vacancy_transport.md).

**Test.** For $\delta=0$ try $P=\{1,2,3\}$ and every $P_q=\{q,B_q,C_q\}$ with $C_q\in F$. For $\delta=1$ keep $y=C_q$ and try only $P_q$. For each candidate short triple $P$, match all long rows to $F\setminus P$ in their intervals. Sweep the dates in increasing order, assigning the available row with smallest right endpoint. Fail on an expired interval or no available row. This is exact by exchanging the row assigned to the current date in a feasible matching with the greedy choice at a weakly later date.

**Claim.** Success is equivalent to existence of a complete calendar with the specified reservations (including $y$ for $\delta=1$). Success gives an actual monotone repair keeping those reservations, with at most one transfer.

For necessity, put a complete short triple ending in the tail into the canonical form of Section 1. If it lies in the prefix, repeatedly exchange its largest date with the smallest absent date in $\{1,2,3\}$. Each exchange delays a long flexible visit through $D$. For the short triple, inserting 1 before a first at most $a$ is legal. Once 1 is present, inserting 2 only splits a gap or replaces the last by an earlier date, and likewise for 3. This compression preserves all reservations.

For sufficiency fix a successful goal assignment $g$. The following two observations will be useful.

* Move into the hole the flexible visit of the long row assigned there by $g$, following the new hole. A filled goal slot never moves again on this path. With $X$ already in its goal position and a deficient long row, this ends by insertion on that row.
* On a fixed set of occupied slots, any two assignments of the same flexible rows are connected by full-row swaps. On an alternating cycle with more than two rows, inspect the smallest slot. Of its two neighboring rows, the one incident with the larger other slot can also use the smaller other slot by interval convexity. This chord splits the cycle into two smaller flips, the first along the path with matched edges at both ends. Induct to swaps as in [fixed-pair rematching, Section 3](hall_vacancy_transport.md).

For $\delta=1$ make the transfer and compress $X$ as in Section 1. Now follow the hole to insertion. The donor has precisely its two reserved visits.

For $\delta=0$ first follow long goal assignments from the hole, stopping as soon as it enters the prefix or reaches a short goal date. A prefix hole finishes by Section 1, which only moves long flexible dates here. Otherwise the hole is $C_q$. The full prefix still has one distinct long owner per date outside $X$, since each long row has two reserved tail visits.

There are at least $a$ prefix extensions of $X$. For a legal pair there are $\min(D,y+a)-2\ge a$, for a gap there are $a$ interior dates, and for a late first all $a$ first dates work. If every such owner has a tail goal, one of them has goal strictly later than $C_q$, since only $q-1<a$ tail dates precede it. That owner can move to $C_q$ by interval convexity. Finish at the resulting prefix hole.

Otherwise choose an extension $z$ whose owner $Y$ has goal $w\le D$. Let $X$ take $z$ and compress its prefix triple to $\{1,2,3\}$. Compare this with the following auxiliary calendar built from the goal.

1. Put $w$ on $X$ in place of $C_q$, leaving $Y$ deficient and $C_q$ free. The triple $\{q,B_q,w\}$ is legal because $B_q-q=a$ and $w\le D$.
2. Compress this triple to $\{1,2,3\}$ in the same way, recording the swaps.

The two compressed calendars have identical $X$, deficient pair, hole and reservations. Rematch all other long flexible visits by cycles. Undo the recorded swaps, move $w$ from $X$ to $C_q$ and insert $w$ on $Y$. This proves the claim. No enumeration of the choices of reservations is needed for a single test.

## 3. Moving one represented middle visit

These sufficient conditions change the reservations. In both cases $i=(f,s,v)$ is a represented long row with $D<s<h<v$. They can be tested by the same interval sweeps.

### Short pair in the prefix

Keep every missing row unchanged. Suppose $s=C_q$ for $1\le q\le a$. Match all represented firsts to
$$
                 [1,D]\setminus\{q,B_q\}
$$
using lower bounds $s_j-d_j$ for each represented row with middle $s_j$, except that $i$ uses $h-d_i$. If the matching succeeds, choose a prefix donor $Y\ne i$ for $X$. All the represented goals are prefix dates. Use the two compressions in Section 2 with short goal $P_q$ and the new middle $h$ on $i$ in the auxiliary calendar. For the real calendar, keep $s$ on $i$ while rematching its first. The new lower bound is stronger and compression only delays prefix firsts. Once the compressed assignments agree, move $s$ to $h$ on $i$. Its first now reaches $h$ and the gap to $v$ decreases. The holes now agree at $s$. Undo the auxiliary compression and finish as above.

### Short pair ending in the tail

Let $y=C_q$, fix reservations as in Section 2, and take a possible prefix donor $Y\ne i$. Write $I'_i$ for the interval using $(h,v)$ in place of $(s,v)$ and put
$$
                   U=F\setminus(P_q\cup\{h\}).
$$
Use the following two tests.

1. Match all long rows except $Y$ to $U$, restricting $i$ to $I_i\cap I'_i$.
2. Match all long rows to $U\cup\{s\}$ with $I'_i$ for $i$.

Transfer from $Y$ and compress $X$ to $P_q$. The occupied flexible slots are exactly $U$. Reach the first assignment by cycles using the **old** intervals, which contain the preparation goals. Move $s$ to $h$ on $i$. Now the second assignment gives a hole path to insertion.

In particular, a direct move of $s$ to $h$ need not be possible at the start. In a regression case with $a=14$, $X=(14,30)$ and $h=43$, the row $(2,32,61)$ has deadline 30. After taking 16 and exchanging 14 with 2, the same row can use $(14,43,61)$, freeing 32.

## 4. What can prevent the hole from moving earlier?

Before transferring, move any earlier long visit into the tail hole whenever legal. This strictly decreases $h$. While the hole stays in the tail the prefix is unchanged. If a prefix visit moves, Section 1 finishes at the prefix hole. Otherwise stop when no such move exists. The initial upper bound $h\le y+a+1$ still holds, even if $h$ has moved before $y$.

**A deadline criterion.** Every long label appearing before a stopped hole has $d_i<h$. Indeed if $d_i\ge h$, its first can move to $h$. In particular, writing $L_j$ for the $j$-th smallest long deadline, a necessary condition for stopping is
$$
                  L_{D-2+\delta}<h.
$$
There are that many represented rows. Consequently the two bounds
$$
           L_{D-2}\ge3a+1,\qquad L_{D-1}\ge3a+3              \tag{3}
$$
suffice for every start on the instance, using $y\le D$ and $y\le D+2$ respectively. For example, at least $k+1$ long deadlines at least $3a+3$ suffice, with the others unrestricted above the lower bound $D$.

**Structure of a stop.** At $h=D+1$ the represented deadlines would all equal $D$, impossible by density. For $h>D+1$ there are at least $h-3$ long visits before $h$. They cannot have distinct labels, since
$$
                  (h-3)/(h-1)+2/D>1.
$$
A repeated row must have the form
$$
         f\le D<s<h<v,\qquad d_i<s,\qquad f<h-d_i .         \tag{4}
$$
Indeed a third visit before $h$ could move to $h$ since the second is in the tail and $h-D-1\le a+2\le D$. If $f>D$, the second could move to $h$ for the same reason. If $s\le d_i$, the first could move to $h$ leaving a legal first $s$. Finally $h-f\le d_i$ would allow the second to move. Thus the second visits in (4) are candidates for Section 3.

**All holes through $D+2$ finish.** For a stop at $D+2$ the case $\delta=1$ would have $D-1$ represented rows of deadline at most $D+1$, impossible by density. For $\delta=0$ the repetition in (4) must have $s=D+1$, $d_i=D$ and $f=1$. Use the first test in Section 3 with $q=1$. Here $y\ge a+1$ by the upper bound on $h$, and $x\ge2$ because day 1 is occupied. Reassign the row starting at 1 to $x$, and delay the owner of $B_1$ to $y$. If $B_1$ is already on $X$, just assign the row starting at 1 to the other date of $X$. The new first reaches $h$ and all other bounds are respected. This proves the test succeeds.

## 5. Why rearranging the missing rows alone cannot suffice

**Proposition.** For every $a\ge8$ and $k\ge2$ there is a tightening start at $t=k$ for which no complete calendar keeps the two tail visits of every originally represented long row. This holds even if all visits of the originally missing rows, all represented firsts and all dates of $X$ may be chosen anew. Yet one hole move and insertion solve the start.

Put $D=2a$, $r=k-2$, $n=D+1+r$. Take $X=(a-1,D-1)$ and $h=3a$. The relaxed triple has successive waits $a-1,a,a+1$. For $1\le i\le D-2$ give the represented rows the triples
$$
 \begin{aligned}
 f_i &=
 \begin{cases}
 i+\mathbf1_{i\ge a-1} & i\le D-4,\\
 D & i=D-3,\\
 D-2 & i=D-2,
 \end{cases}\\
 s_i &= D+i+2+\mathbf1_{i\ge a-2},\qquad
 v_i=2D+i+3 .
 \end{aligned}
$$
Use deadline $D+2$ except for
$$
 d_{a-3}=3a-2,\quad d_{a-2}=3a-1,\quad
 d_{D-3}=D,\quad d_{D-2}=D+3.
$$
For $j=1,2$ give two missing rows the triples
$$
            (D+j,\ 2D+j+1,\ 3D+j+1),\qquad d=D+2 .
$$
Append $r$ consecutive triples covering $3D+4$ through $3n$, each of deadline $r(D+2)(D+3)$ when $r>0$.

The represented firsts cover the prefix outside $X$. Their seconds fill $[D+3,2D+1]$ except $h$, and their lasts fill $[2D+4,3D+1]$. They satisfy $s_i-f_i\le d_i$ and $v_i-s_i\in\{D,D+1\}$, with gap $D$ at $i=D-3$. The other triples are legal directly.

For density, start with $D$ long deadlines $D+2$ and the short deadline. The excess over one is $4/(D(D+2))$. Changing one deadline to $D$ increases the excess to $6/(D(D+2))$. The changes at $a-3,a-2$ save strictly more than
$$
       \frac{2a-7}{3a(D+2)}\ \ge\ \frac{6}{D(D+2)}
$$
for $a\ge8$. Changing one deadline to $D+3$ pays for all appended rows. The least long deadline is exactly $D$.

Now retain the represented tail pairs. Since $s_i>d_i$ for every represented row, its remaining date must lie in $[s_i-d_i,d_i]$, with $d_i<3a$. The unreserved tail dates are precisely
$$
          D+1,\ D+2,\ 3a,\ 2D+2,\ 2D+3,\ [3D+2,3n].
$$
Only the missing rows can use the last block of $2+3r$ dates. Each of the two original missing rows can put at most its last there since $2(D+2)<3D+2$. Thus all appended visits are in that block and both original missing lasts are there too. Their middles must be at least $2D$, forcing them to use $2D+2,2D+3$. Their firsts are at least $D$ and at most $D+2$.

Day $3a$ is forced onto $X$, forcing $X=(a,D,3a)$. Now $1,\ldots,a-1$ require $a-1$ represented firsts. Only $i\le a-2$ have $s_i-d_i<a$. This is a Hall violation by one.

On the original calendar move the middle $3a-1$ of row $a-3$ to $3a$. The new gap from its first is $2a+3\le3a-2$, and its last gap decreases. Insert $3a-1$ on $X$. This proves the proposition.

**A case needing more preparation for these tests.** The following start has $a=8$, $n=17$, $h=24$, $X=(7,15)$ and density $47351/48070$. Each tuple gives $(f,s,v,d)$.

~~~
( 1,19,36,18) ( 2,20,37,18) ( 3,21,38,18) ( 4,22,39,18)
( 5,23,40,18) ( 6,25,41,19) ( 8,26,42,18) (14,27,43,16)
(16,28,44,16) (11,29,45,18) (12,34,46,22) (13,31,47,18)
( 9,32,48,23) (10,33,49,23) (17,30,50,20) (18,35,51,18)
~~~

At this start no earlier long visit can move directly to the hole. The default reservations and the first test of Section 3 fail. Exchange 28 with 32, giving $(16,32,44)$ and $(9,28,48)$. Now the test succeeds with $s=23$. This illustrates why moving the hole alone may miss a useful change of the tail pairs.

## 6. Reproduction and limitation

Run [the checker](../../scripts/hall_exchange/check_hall_positive_floor.py) from the repository root with assertions enabled.

~~~sh
python3 3-Visits/scripts/hall_exchange/check_hall_positive_floor.py
~~~

It checks the two-parameter family at 45 parameter pairs, the prepared example with five choices of padding, and targeted prefix-helper branches. A separate cross-check at $a=5$, $k=2$ chooses alternative reservations on missing rows and compares Section 2 with exhaustive short-triple enumeration and subset search using the original wait inequalities. All 300 answers agree, including 286 feasible and 14 infeasible assignments. The latter concern only the chosen reservations.

For the main randomized part it generates relaxed calendars using seed 31415, sets long deadlines at least as large as the actual waits and adjusts some deadlines for density. It keeps only starts with least long deadline exactly $D$. The generator includes the exceptional normalized pair directly, so it samples the stated starting conditions without testing provenance from a relaxation in that branch.

Of 45,000 trials, 14,461 passed the input filters. Counts by $t>k$, $t=k$, $t=k-1$ were 7,987, 4,584, 1,890. The first successful branches were as follows.

| Branch | Starts |
|---|---:|
| Section 1 | 8,145 |
| Fixed tail pairs before retreat | 6,228 |
| Earlier hole, possibly followed by rematching | 83 |
| Moving one middle, short pair in prefix | 2 |
| Moving one middle, short pair ending in tail | 2 |
| One preparatory swap followed by a successful test | 1 |

All successful paths were checked after each move and replayed independently as chronological words. In the random sample 3,910 paths used one strict transfer and the rest none. No equal transfer was used. These figures are regression evidence only.

For a general proof it remains to show how to change the represented tail visits at a stop of type (4) when the two matching tests fail, or to find a different exit. Section 5 rules out a universal argument preserving those visits. It does not bound how many may have to change.
