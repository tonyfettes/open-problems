# A sharp two-relocation bound for a missing third visit

[Mixed exchange](mixed_exchange.md) · [Adaptive middle row](mixed_middle_row.md) · [Hall windows](../hall_exchange/hall_deficiency_one.md) · [Checker](../../scripts/common_deadline/check_hall_chains.py)

A rotation of many dates can cost only one middle-anchor relocation. For a specific class of compressed calendars the worst case is **exactly two** such relocations, even at density strictly below one. The first can be avoided when choosing the insertion row from scratch. This does not bound distances in the unrestricted Hall conjecture.

## 1. Starting state and scope

Use the mixed notation. There are $M=D-r$ common tasks of minimum deadline $D$, followed by $k=2r+m$ exceptions of deadlines $e_1\le\cdots\le e_k$. Take $r\ge2$, $D\ge7r$, $0<m<5r/2$. The first $r$ exceptions are the middle group, the remaining $r+m$ are outer tasks. Write
$$
L=D-2r,\qquad H=3D+2m,\qquad T=H+k+r=3(M+k).
$$
The word "middle" in a group name is unrelated to a task's middle date (its anchor). A move changes one anchor to a legal date not occupied by another anchor. First and last visits may be rematched globally. Let $\delta$ be the number of unmatched visits in a maximum matching of the three windows per task.

Assume the upstream two-visit construction removes **every outer task** in its terminal-pair loop, equivalently
$$
e_{r+i}\ge 3D-2r+2i-1 \quad (1\le i\le r+m).
\tag{1}
$$
Indeed, on removing outer rank $i$ from the end, its compressed deadline is $e_{r+i}-D$ and $M+i$ tasks remain just before removal. The common tasks stay since $D<2M-1$. Their reservations are $r+1,\ldots,D$ with complementary dates $1,\ldots,r,D+1,\ldots,2M$ in order.

Insert a row of width $D$ at cut $C=D$. The common triples are
$$
(i,r+i,D+y_i)\ (1\le i\le r),\qquad
(2r+j,D+x_j,2D+j)\ (1\le j\le L).
$$
Here $y_i\le r+i$ and $j\le x_j\le 2r+j$. We may sort the $x_j$ because the bounds increase with rank. This only permutes first and third visits among equal-deadline tasks, leaving the anchor set unchanged. The outer triples are
$$
(A_i,A_i+1,H+r+i),\qquad A_i=2D+L+2i-1.
$$
Middle rank $i$ has dates $(D+u_i,H+i,H+k+i)$. The $y,x,u$ together permute $1,\ldots,D$.

**One displaced third visit.** Give middle rank one, called $X$, the date $q=2D+h$ for $1\le h\le L$ as its new anchor. It keeps $D+u_1$ and one of its tail dates. Denote the other, now free, by $w$. Require all resulting visits legal except for the one missing common third. The original triple of $X$ need not have been legal. These are hypotheses on the starting state, not a general initialization claim.

For the exact deficiency count suppose $e_i\le H$ for $2\le i\le r$. Every common task has all three windows in $[1,H]$ since $3D\le H$. Every exception has at least one window there, and $X$ and all outer tasks have at least two. This counts
$$
3M+k+1+(r+m)=H+1
$$
windows, hence $\delta=1$. Without this extra upper bound the partial schedule still gives $\delta\le1$ and the same construction completes the schedule in at most two relocations, stopping immediately if already feasible.

## 2. Repair

The first outer task can release its second date $2D+L+2$ by taking
$$
(A_1,\min(w,H+r+1),\max(w,H+r+1)).
$$
Its first wait is legal by (1), its first gap is at most $2m+3r<8r$, and its last gap at most $k$. Both are below its deadline. The new anchor is free or was its own third visit. This is the final relocation.

To use that release we need to fit the late common thirds with ordered offsets
$$
1,\ldots,h-1,h+1,\ldots,L,L+2
$$
above $2D$. A rank $j$ third of offset $z$ fits exactly when $z\le x_j$. The last anchor has $x_L\ge L+r$: all $r$ early $y_i$ are at most $2r<L\le x_L$ and lie outside the $x$ set. Thus $x_L\ge L+2$. If $x_j>j$ for all $j\ge h$, the final relocation alone suffices.

Otherwise take the **largest** $J\ge h$ with $x_J=J$. The first $J$ columns are all late common anchors, so $x_h=h$ and $u_1>J$. Relocate the anchor $D+h$ to $D+u_1$ and move the first visit of $X$ to $D+h$. Its first wait decreases and its gap to $q$ is exactly $D$. Sort the new $x$ set. The first $h-1$ entries are unchanged, and $x'_j\ge j+1$ for every $j\ge h$ since the set omits $h$. The upper bound $x'_j\le2r+j$ holds for any $L$ distinct columns among $D$. All first visits can therefore be rematched. Keeping the old set of common thirds except $q$ works even before the release (leave rank $h$ unmatched). The early $y$ are unchanged so $x'_L\ge L+2$ as before. The final relocation now completes the word. This proves the claim with no increase in deficiency when starting at one.

**Choice of initialization.** For fixed $h$ and retained tail, assign insertion columns by earliest right endpoint among available intervals, using the stated $x,y$ bounds and the actual feasible first-visit intervals of the middle group. This succeeds whenever a valid assignment exists by the usual interval exchange proof. At column 1, $y_1$ is available with upper bound $r+1$, strictly before the only available late common interval's upper bound $2r+1$. Consequently column 1 is never used by a late common task. All $x_j\ge j+1$ after sorting. The preparatory move is unnecessary. This observation concerns initial choice and does not change a prescribed anchor state for free.

## 3. A distance criterion and sharpness

**Exact criterion.** Assume $2e_1\le H$ and $e_r\le2D+1$. The minimum number of single relocations is two if some $j\ge h$ has $x_j=j$, and one otherwise. In fact in the two-move case it suffices to have $e_r\le2D+J$ for the largest such $J$.

To see necessity take $t=2D+J$. The early common tasks contribute $3r$ windows in $[1,t]$. The late common tasks contribute $2L+J$, since exactly the first $J$ of their anchors have third upper endpoint at most $t$. Rank one contributes two and the other middle tasks at least $r-1$ together. The total is at least $t+1$. No outer window is contained as $A_1>t$ and all outer deadlines exceed $t$. Changing any single outer anchor cannot help this prefix. At $H$, all nonouter contributions used in Section 1 are unavoidable even if one of their anchors changes, since $2e_1\le H$ and $e_r\le t$. Thus no single nonouter relocation can help the other prefix. Section 2 supplies the matching upper bounds, including when the tight index does not exist.

**Infinite family.** For every $D\ge21$, let $r=3,m=1,H=3D+2$ and use
$$
(e_1,\ldots,e_7)=(\lfloor3D/2\rfloor+1,2D+1,2D+1,H,H,H,H).
$$
The exceptions cost strictly less than $2/3+1+4/3=3$ in units of $D/e_i$. Thus density is below one. Condition (1) holds. Choose
$$
(y_1,y_2,y_3)=(2,3,4),\quad (u_1,u_2,u_3)=(5,6,7),\quad
x_1=1,\quad x_j=j+6\ (2\le j\le L).
$$
Take $h=1$, keep $H+1$ for $X$ and leave $H+8$ free. The actual waits of $X$ are $D+5,D-4,D+2$ and the other two middle first return gaps are $2D-2$. These are legal. All common and outer dates obey Section 1.

Two overloaded prefixes have incompatible requirements for a single move.

* At $2D+1$ the early common tasks contribute 9 windows, late common tasks $2L+1$, $X$ two and the other two middle tasks one each. This gives $2D+2$. No outer window is contained in this prefix, so a move of any outer anchor leaves the overload.
* At $H$ the count is $H+1$ by Section 1. Moving a nonouter anchor cannot reduce it. Every common task always contributes three, both ordinary middle first windows must stay, and $X$ must still contribute at least two because $2e_1\le H$.

The bounds apply even with arbitrary global rematching. Hence there is no single relocation to zero. The path above moves $D+1$ to $D+5$, then $3D-4$ to $H+4$. For $D=21$ these are $22\to26$ and $59\to69$, with deficiencies $1,1,0$. This is a lower bound on single-anchor relocations, not on simultaneous moves or freely chosen starting states.

## 4. Several displacements from a chosen row

A separate sufficient condition allows $p$ simultaneous displacements, $1\le p\le r$. Keep (1), $D\ge7r$ and $0<m<5r/2$, now allowing $r=1$. Put
$$
s=\max(p,\lceil(2m+p)/3\rceil),\quad a=s-p,\quad b=2s-p.
$$
A full schedule exists if
$$
e_1\ge D+s,\qquad e_i\ge\max(2D-r+i,D+r+2m)\quad(p<i\le r).
\tag{2}
$$
There is no density hypothesis or upper bound on the deadlines for this construction. Use the following triples.

* Middle ranks $i\le p$ take $(D+a+i,2D+b+i,H+i)$. Their waits are at most $D+s$ since $b-a=s$ and $2m-b\le s$.
* Middle ranks $p<i\le r$ take $(2D-r+i,H+i,H+k+i)$, legal by (2).
* Outer ranks $i\le p$ take $(A_i,H+r+i,H+k+i)$, the rest keep the original outer triples. The first gaps of the changed tasks are at most $2m+3r$, their last gaps $k-r$. Unchanged first gaps are one and final gaps are also at most $2m+3r$.
* Give the early common tasks the first $r$ remaining insertion columns in order. Column $y_i\le i+p\le i+r$. Give the remaining $L$ columns to the late common tasks in order. Then $r+j\le x_j\le 2r+j$. For the last $p$ indices, $x_j=r+p+j$, since all $p$ short columns end by $s\le2r$ and the omitted high middle columns start above $D-r+p$.
* Give the late common tasks third offsets $1,\ldots,L$ with $b+1,\ldots,b+p$ deleted, followed by $L+2i$ for $1\le i\le p$. Here $b+p=2s\le4r\le L$. Before the last $p$ indices each offset is at most $j+p\le x_j$. For $j=L-p+i$ the offset $L+2i\le r+L+i=x_j$.

The removed offsets are exactly the new anchors of the first $p$ middle tasks. The appended offsets are exactly the released outer second dates. The tail dates are partitioned as well, proving feasibility. This construction does not assert a bound for arbitrary multi-defect states.

## 5. The scaled obstruction with retained outer tasks

In [the scaled obstruction](mixed_exchange.md#4-a-scaled-obstruction-to-disjoint-one-donor-exchanges-for-k2r) take $D=37u,r=4u$ with $u$ copies of each entry in
$$
u(52,73,73,73,74,110,116,120,122).
$$
Here (1) fails. In the upstream compressed calendar every common second date is at most $67u$. At any cut in $[0,D]$ every common visit is therefore at most $104u$. The remaining $5u$ dates through that day cannot contain the $6u$ required exceptional visits (two per copy of 52, one each for the three 73 groups and the 74 group, with deadlines scaled). **Arbitrary rearrangement of all exceptions fails with these common dates fixed.** At least $u$ common visits must cross this boundary.

This lower bound is attained. Use cut $36u$, the common labels in rank order, and an inserted row consisting of the first $15u$ common labels, all $4u$ middle labels in order, then the remaining common labels. For each $1\le i\le u$ rotate the ownership of dates $103u+i,105u+2i,113u+i$. The resulting triples are

| Deadline | Before | After |
|---|---|---|
| $37u$ | $(35u+i,72u+i,103u+i)$ | $(35u+i,72u+i,105u+2i)$ |
| $52u$ | $(51u+i,113u+i,122u+i)$ | $(51u+i,103u+i,122u+i)$ |
| $110u$ | $(105u+2i-1,105u+2i,118u+i)$ | $(105u+2i-1,113u+i,118u+i)$ |

The three new triples satisfy their deadlines directly. The unaffected early common triples are $(i,3u+i,36u+i)$ for $1\le i\le3u$. Later common triples before rotations are $(6u+j,39u+j,74u+j)$ for $1\le j\le12u$, and $(6u+j,43u+j,74u+j)$ for $12u<j\le30u$. The 73 groups have first gap $62u$. The 74 group has dates $(73u+i,104u+i,117u+i)$. The remaining outer groups start in consecutive pairs between $107u+1$ and $113u$, with their last dates between $119u+1$ and $122u$. This verifies every scale.

In Hall terms install all the new $52u$ anchors first, leaving $u$ common thirds unmatched. The prefix through $113u$ contains $99u$ common windows and at least $(2+3+2+8)u=15u$ exceptional windows. Each relocation of a $110u$ anchor to its new date removes exactly one of those forced windows and supplies one more common third. After $j$ such relocations the deficiency is exactly $u-j$. This is a path for these states, not a lower bound on every possible path length.

## 6. Checks and outstanding cases from the previous search

From the repository root at base commit `1bb31288792d65e148004578481f46a9b486d5e6` plus this patch, use Python 3.10 or later with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_hall_chains.py --broad
~~~

The checker replays actual dates using the upstream constructor and verifier, independently scores Hall windows by interval matching, and rules out all **743** single relocations at $D=21$ in Section 3. It replays the sharp family through $D=120$. Permuting just the first seven insertion columns at $D=21$ with the prescribed suffix, keeping $H+1$ and trying $1\le h\le4$ gives 3,160 legal test states counted with multiplicity. The procedure uses one move in 3,045 and two in 115. These are not shortest-distance counts. Section 4 is replayed on 3,130 rank-boundary cases for $1\le r\le12$, $D=7r,8r+3$, and all allowed $m,p$. Section 5 is replayed at scales 1 to 100, with intermediate Hall scores through scale 10.

The previous wide random experiment has nine residual profiles. For the three with $k>2r$ a separate construction removes a common compressed second date $z>D$ for $X$, replaces it with a donor's compressed second date $B$, and sorts all common seconds against the original sorted first dates. Check all new compressed gaps, then match insertion columns by the usual interval method with $X$ now constrained by its new second date $z+D$. The donor keeps its first and tail and takes the tail date vacated by $X$. This may change the initial anchors, so these results are not distances in the prescribed-state graph.

| $(D,r)$ | Cut | Donor deadline | $z+D$ | $B+D$ | Tail given to donor |
|---|---:|---:|---:|---:|---:|
| (42,5) | 42 | 87 | 93 | 119 | 129 |
| (37,4) | 36 | 74 | 75 | 105 | 114 |
| (45,5) | 45 | 118 | 92 | 128 | 149 |

All nine also admit a simple independent construction. Fix common columns $r+1,\ldots,D$. Process exceptions from largest deadline down, taking the largest free date $z$, then the latest free $y\le2d$ and latest free $x\le\min(d,y-1)$, checking both gaps. This is only a sufficient test across different deadlines. After round peeling, the same test on the previous four modes gives:

| Mode | Three rounds | Backward success | Backward miss |
|---|---:|---:|---:|
| Four exhaustive boxes | 21,160 | 59,268 | 5,173 |
| Boundary | 775 | 430 | 769 |
| Wide | 931 | 877 | 96 |
| Tight | 296 | 170 | 40 |

These are standalone counts before combining the backward test with other constructions. A miss says nothing about feasibility. Together the previously reported constructions and this fallback cover the 89,985 sampled profiles, counting repeats across modes. The mixed theorem for arbitrary retained outer tasks and the unrestricted deficiency-one exchange conjecture remain open.
