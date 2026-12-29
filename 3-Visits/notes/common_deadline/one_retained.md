# One retained outer pair: sharp Hall repair distances

[Zero retained pairs](hall_chains.md) · [Mixed calendars](mixed_middle_row.md) · [Round peeling](mixed_exchange.md) · [Replay](../../scripts/common_deadline/check_one_retained.py)

**Theorem.** For the one-displacement states below, with one retained outer task and any cut, the worst distance to a full matching is **two after peeling** and **three without peeling**. Each step relocates just one middle anchor without increasing the deficiency. The only case that can need three is $r=2$, $C=D$, $e_{r+1}=2D$. The two lower bounds hold for arbitrarily large minimum deadlines, even at density strictly below one.

This concerns prescribed anchor states. It assumes that a particular partial word exists. It does not initialize every mixed instance, or bound the distance from arbitrary Hall states.

## 1. Model and compressed pairs

Let $D\ge7r$, $r\ge2$, $M=D-r$, $k=2r+m$ with $0<m<5r/2$, $L=D-2r$, $H=3D+2m$. There are $M$ common tasks of deadline $D$ and $k$ exceptions $D<e_1\le\cdots\le e_k$ with $e_{r+1}\ge2D$, at total density at most one. Set $T=3(M+k)=H+k+r$. The middle group consists of the first $r$ exceptions, and outer rank $i$ has deadline $e_{r+i}$. Distinguish two operations.

* Optional initial peeling removes exceptions that can be restored after the remaining schedule. The two-step bound only requires that **no single exception is appendable**, i.e. $e_k\le T-3$. Full round-suffix peeling implies this. All parameters refer to the remaining instance.
* In the compressed two-visit schedule of the common and outer tasks with deadlines $D$ and $e_{r+i}-D$, let $b$ count outer tasks left after deleting terminal pairs. Deleted pairs still occur in the two-visit word. Here $b=1$, equivalently
$$
t=e_{r+1}-2D\in[0,L],\qquad e_{r+i}\ge 3D-2r+2i-1\quad(2\le i\le r+m).
$$
Indeed the deletion test for rank $i$ is $e_{r+i}-D\ge2(M+i)-1$.

Set $g=r-\mathbf1_{t=0}$ and let $Z$ be the increasing list of $1,\ldots,L+1$ with $t$ removed if positive. The upstream proportional-block constructor gives the following compressed pairs after rank matching within the common class.

| Class | Dates |
|---|---|
| Early common, $1\le i\le g$ | $i,g+i$ |
| Late common, $1\le j\le M-g$ | $2g+j,D+Z_j$ |
| Retained outer $R$ | $D+t,D+L+2$ |
| Outer $i\ge2$ | $2M+2i-1,2M+2i$ |

For $t=0$ the common labels precede the tied outer label, with reservations $r,\ldots,D$. For $t>0$ the common reservations are $r+1,\ldots,D$, followed by $D+t$. If $t=1$ these are one block, of budget $M/D$. The $i$th common target is $\max(r+i,\lceil iD/M\rceil)=r+i$, so the outer stays last. For $t>1$ the last reservation is a separate block. In each case the outer due date sorts last. Pairing the complementary dates in order gives the table.

Insert $D$ dates after compressed day $C$, $0\le C\le D$, shifting all later dates by $D$. Assign those dates bijectively to the common and middle groups, one each. Give middle rank $i$ tail dates $H+i,H+k+i$ and outer rank $i$ the tail date $H+r+i$.

**Displacement.** Start with legal common triples and legal outer triples. Middle ranks $2,\ldots,r$ must also be legal. Middle rank one ($X$) keeps its inserted first visit, takes the late common third $q=2D+h$ for some $h\in Z$ as its anchor and keeps either of its tail dates. Its resulting triple must be legal. Let $w$ denote the unused tail date. No legality is needed for the old triple of $X$.

Use the [three windows per anchor](../hall_exchange/hall_deficiency_one.md). All anchors are distinct, first and third visits can be globally rematched, and only relocations to dates free of other anchors count as steps. The prefix through $H$ contains $3M$ common windows, at least one per exception since $e_r\le2D+t\le H$ and the outer anchors lie in this prefix, plus the anchors of $X$ and all $r+m$ outer tasks beyond their counted first windows. This is $H+1$ windows. The displayed partial word therefore has deficiency exactly one.

## 2. Common dates and the cut

Write $D+x_j$ for the sorted late common anchors. All $x_j$ are positive: either an original first $f=2g+j$ is at most $C$ and the inserted date is the anchor (it must reach $2D+Z_j$), or $f>C$ and its expansion $D+f$ is the anchor with the inserted visit first. Sorting is legitimate by rematching the original first and third dates by rank within the class. In particular
$$
Z_j\le x_j\le 2g+j.
$$
If $C<2g$ all late anchors are $x_j=2g+j$. Keep their actual first visits unchanged in this case.

If $C\ge2g$, each early common triple is $(i,g+i,D+y_i)$ with $y_i\le g+i$. Denote middle first dates by $D+u_i$. Normalize the following way without relocating any anchor.

* When $t>0$, the shifted late firsts consume all $D-C$ inserted dates through $D$ as their new firsts. Give these firsts back in order. The $x,y,u$ partition $[1,D]$.
* When $t=0$ and $C=D$, the same partition holds, $R$ starts at $D$ and late common firsts end at $D-1$. In particular $x_j\le D-1$ and some $u_i=D$.
* When $t=0$ and $C<D$, the shifted late firsts need $D-1-C$ of the $D-C$ inserted dates through $D$. Move the sole other visit in these dates to day $D$, giving $C+1,\ldots,D-1$ to the shifted late firsts in order. That other visit is an early common third or a middle first. Either is legal at $D$ (a later first shortens the gap). Now $x,y,u$ partition $[0,D-1]$, with offset zero outside $x$.

In all three cases late common firsts can be assigned as $2g+j$. Old firsts at most $C$ correspond to inserted anchors with $x_j\le C$, the remaining ones to $x_j=2g+j>C$. The bounds also follow by counting: any sorted $M-g$ distinct positive offsets with maximum $D$ for $t>0$, or $D-1$ for $t=0$, have $x_j\le2g+j$. Thus after replacing an anchor within that range, the first visits still fit. For a sorted list of late third offsets $z_j$, feasibility is exactly $z_j\le x_j$.

## 3. Releasing one date

Except when $t=0,C=D$, move the anchor of $R$ to the earlier of $w,H+r+1$, keeping its first date $2D+t$ and using the later tail as its third. This releases offset $s=L+2$ above $2D$. Its first gap is bounded by $D+2m+r+1-t\le2D+t$, and the last by $k<D$.

When $t=0,C=D$, use outer rank two instead. Its first date is $2D+L+3$, legal by the deletion test. Replace its second and third by $w,H+r+2$ in order, releasing $s=L+4$. The new first gap is at most $2m+3r-1$, the last at most $k$. Both releases cost one relocation and use an unoccupied anchor date. Perform this step **last**. The required late thirds then have offsets
$$
Z'=(Z\setminus\{h\})\cup\{s\}.
$$
If $C<2g$, every offset in the sorted list is at most $j+2$ at rank $j$, including the last, so the release alone works.

### Positive t

Suppose $C\ge2g$. The late thirds are now $[1,L+2]$ minus $t,h$. Put $l=\min(t,h)$ and $v=\max(t,h)$. Let $c_1,c_2$ be the smallest two offsets outside $x$ in $[1,D]$. The original matching gives $c_1\le t$. We need exactly $c_1\le l$ and $c_2\le v$: in sorted order the first two missing offsets must be no later than the two omissions in the target list.

If $c_1>l$, replace $x=l$ by the largest $y_i$ and give that early third offset $l$ instead. Such an $x$ exists. There was already one omission through $v$ since $c_1\le t$. If there was only one then the largest $y_i$ is beyond $v$ since $g=r\ge2$, and otherwise removing one still leaves another. The new omission at $l$ suffices. If $c_1\le l$ but $c_2>v$, exchange $x=v$ with the largest $y_i>v$ instead. In either case the early third moves earlier and the late anchor later. This preparation preserves the partial matching by rank and costs one relocation.

### Zero t

Here $Z=[1,N]$ with $N=L+1$. Besides $x_N\ge s$, we need $x_j\ge j+1$ for $h\le j<N$. The latter holds if $x_h>h$. If $x_h=h$, moving that anchor to any larger available offset creates the required omission. Throughout, $x_N\ge N+g=L+r$ at $C=D$, and $x_N\ge N+g-1=L+r-1$ at $C<D$, by counting the early $y_i\le2g<N$ (one may be zero).

* **$C<D$.** If $x_N<s=L+2$ then $r=2$ and $x=[1,N]$. The early offset is zero and both middle first offsets exceed $N$. Exchange $x=h$ with $u_1$. Otherwise if $x_h=h$, exchange it with the largest $y_i$ if that is greater than $h$, or with $u_1$ otherwise. In the latter case $[1,h]$ is occupied by $x$ and all $y_i$ must be zero, hence $u_1>h$. Whenever $X$ receives $D+h$ its first wait decreases and the gap to $q$ is $D$.
* **$C=D$, $r\ge3$.** If $x_N\ge s=L+4$, resolve any $x_h=h$ by exchanging it with the largest $y_i$, necessarily greater than $h$. If $x_N<s$, then $r=3$, $x_N=D-3$, and the middle first offsets are $D-2,D-1,D$. Arrange $u_1<D$: if it equals $D$, all middle deadlines equal $2D$ and the inserted firsts can be interchanged (the other high first still reaches $q$). Exchange $u_1$ with $x_h$ if $x_h=h$, otherwise with $x_N$. The first of $X$ decreases and its new gap to $q$ is at most $D$. The last offset now reaches $s$.
* **$C=D$, $r=2$.** First repair $x_h=h$, if needed, by exchanging it with the early $y_1>h$. Arrange $u_2=D$ by swapping middle firsts if necessary. In that case both deadlines are $2D$ and the new first of $X$ still reaches $q$. Now move the largest late anchor $D+x_N$ to $2D$ and give its old date to middle rank two. This first reaches $H+2$ since $x_N\ge D-2$ and $2m+4\le D$. Give the last late task first date $D$ and give $R$ first date $D-1$, which reaches $2D+L+2=3D-2$ within $2D$. Thus $x_N$ becomes $D=s$. This costs at most two preparations.

All preparations increase one sorted anchor offset, keeping every old late third except $q$ assignable by rank (skip the rank formerly owning $q$). First visits fit as in Section 2 with the explicit last-rank adjustment above. This proves nonincrease of deficiency throughout.

**Why peeling matters.** For $r=2,t=0$, the first three exceptional deadlines are at most $2D$. If $e_k\le T-3=3D+3m+3$ the cost in units of $D/e_i$ is at least
$$
\frac32+\frac{(m+1)D}{3D+3m+3}>2
$$
since $D\ge14,m\ge1$. This violates density. Thus the three-move branch is absent after even single-triple peeling.

## 4. Sharpness after peeling

For every $D\ge28$ take $r=4,m=1,H=3D+2$ and
$$
(e_i)=(\lfloor3D/2\rfloor+1,(2D+1)^4,H^4),
$$
where powers denote multiplicities. The cost is strictly less than $2/3+2+4/3=4$. Here $t=1$. No round suffix can be removed: if at most four exceptions remain then the first restored deadline is at most $2D+1<3(D-4)+1$. Otherwise the first restored day is at least $3(D+1)+1>H$.

Use $C=D$, $y=(1,3,4,5)$, $u=(6,7,8,9)$, $x_1=2$, $x_j=8+j$ for $2\le j\le L$, $h=2$ and keep $H+1$ for $X$. Its waits are $D+6,D-4,D+1$. Middle ranks two to four have first return gaps $2D-3$ and the other bounds follow from the pair table.

The prefix through $2D+2$ contains $12+2L+1$ common windows, two from $X$, three first windows from the other middle ranks and one first window from $R$, totaling $2D+3$. No outer move can reduce this count because the first window of $R$ is always forced there. At $H$, all nonouter contributions are unavoidable since $2e_1\le H$, $e_r\le H$ and $3D\le H$. Hence moving any one anchor fails even with global rematching. The two moves are
$$
D+2\longrightarrow D+5,\qquad 3D-6\longrightarrow H+5.
$$

## 5. Sharpness before peeling: an interior Hall obstruction

For every $D\ge14$ take $r=2,m=2,H=3D+4$, $t=0$ and
$$
(e_i)=(\lfloor3D/2\rfloor+1,2D,2D,3D-1,32D^2,32D^2).
$$
The cost is at most $1+2D/(3D+1)+D/(3D-1)+1/(16D)<2$ because $(D-1)/(9D^2-1)>1/(16D)$. Both last tasks are appendable. Set $C=D$, $y_1=2$, $u=(3,D)$, $x=(1,4,5,\ldots,D-1)$, $h=1$, and keep $H+1$ for $X$. Its waits are $D+3,D-2,D+4$. Middle rank two starts at $2D$ and returns after $D+6$. The dates are legal apart from the specified displacement.

The following counts are numbers of whole windows inside the indicated sets. The columns name the common class, $X$, middle rank two ($Y$), $R$ and the three deleted outer pairs.

| Set | Common | X | Y | R | Outer 2,3,4 | Excess |
|---|---:|---:|---:|---:|---:|---:|
| $[1,2D+1]$ | $2D-2$ | 2 | 1 | 1 | 0,0,0 | 1 |
| $[1,3D-1]$ | $3D-6$ | 2 | 1 | 2 | 1,0,0 | 1 |
| $[1,3D+3]$ | $3D-6$ | 2 | 1 | 2 | 2,2,1 | 1 |
| $I=[D+4,2D]$ | $D-4$ | 0 | 1 | 0 | 0,0,0 | 0 |

For the first prefix a decrease must come from the common anchor at $2$ or $D+1$, or from $X$. Indeed all other common tasks must still supply two windows there, and the first windows of $Y,R$ cannot leave. For the third prefix a decrease requires an outer change: all common thirds are due by $3D$, $2e_1\le3D+3$, and $Y$ always contributes its first window. Thus with only two changed anchors precisely one must come from each group. In particular **none of the occupants of $I$ can change**. They are the singleton anchors $D+4,\ldots,2D-1$ and the first window of $Y$.

Now consider the second prefix. If the changed outer task is $R$, to decrease the third prefix it must move its anchor to at least $3D+4$. Its first window then lies wholly inside the saturated $I$. If the changed outer task is different, it cannot help the second prefix: outer rank two always contributes its first window and the rest contributed zero. A changed common task could help only by moving its anchor to $2D$, inside $I$. Alternatively $X$ would have to move its anchor to at least $3D$, forcing its first window inside $I$ since $3D-e_1\ge D+4$ and $e_1\le2D$. Every case overloads $I$. This excludes even simultaneous reassignment of two anchors, regardless of intermediate deficiency.

Section 3 attains three by
$$
D+1\to D+2,\qquad 2D-1\to2D,\qquad 3D\to H+4.
$$
At $D=14$ these are $15\to16$, $27\to28$, $42\to50$. This lower bound does not survive preliminary peeling.

## 6. More than one retained pair under separation

The following sufficient condition illustrates why the number of holes alone does not determine the length. Keep the same one-displacement setup, with $1\le b<r$ retained outer tasks, $e_r\le H$. Assume the rank-matched common compressed pairs are $(i,r+i)$ and $(2r+j,D+Z_j)$ as above with $g=r$, and **both** dates of each retained outer task are after compressed day $D$. One explicit regime giving this form is
$$
e_{r+i}\ge2D+i+1\quad(1\le i\le b)
$$
when the last $r+m-b$ pairs are deleted and the remaining $b$ stay. The backwards reservation recurrence puts the first outer reservation at least at $D+2$, separating the block of common reservations $r+1,\ldots,D$. Common due dates precede the outer due dates, so the first $r$ complementary dates pair with common tasks and the claimed form follows. Every outer second date paired with a reservation thus lies after day $D$.

Let $s$ be the earliest retained second date minus $D$ in the compressed word. Use its task as donor. Its expanded first is after $2D$ and its new anchor is at most $H+r+b$. The gap is bounded by $D+2m+r+b-1<2D$. Its last gap is at most $k$. The prefix at $H$ gives deficiency one as before. We need the sorted offsets $Z'=(Z\setminus\{h\})\cup\{s\}$ to fit.

For a set $S$ let $N_S(v)=|S\cap[1,v]|$. Matching by rank is equivalent to $N_x(v)\le N_{Z'}(v)$ for all $v$. The old inequality can get worse only for $h\le v<s$, and only by one. For $v<s$ at most $b$ dates have gone to outer tasks, so $N_Z(v)\ge v-b$. If $C<2r$ then $x_j=2r+j$, which already suffices. Otherwise put $y_*=\max_i y_i$. For $y_*\le v<s$, $N_x(v)\le v-r\le v-b-1$. Below $y_*$ exchange the smallest $x_j$ in $[h,y_*)$, if any, with $y_*$. Before that $x_j$ there is no new entry of $x$ from $h$ onward, so $N_x(v)\le N_Z(h-1)\le N_{Z'}(v)$. From that entry to $y_*-1$ the exchange lowers the count by one, and elsewhere it never raises it. It moves the early third earlier and preserves the first bounds. Hence at most one preparation plus the release suffices.

This leaves open the overlapping reservation blocks in general, and the case where many outer tasks precede the first usable release. No general bound for arbitrary $b$ is claimed.

## 7. Reproduction

Use Python 3.12 with assertions enabled on top of commit `1065d76ab127487db8511ea32a92223e06bfc053`:

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_one_retained.py
~~~

The [checker](../../scripts/common_deadline/check_one_retained.py) calls the upstream compressor, checks every proposed relocation by interval EDF and replays all final dates. The proofs do not rely on enumeration.

* The two families were replayed for $D=28,\ldots,127$ and $D=14,\ldots,113$. At $D=28$ all 1,311 one-label changes fail. At $D=14$ all 377 one-label and 67,971 two-label changes fail. These counts include simultaneous changes with labelled tasks. Each failure has an explicit Hall witness and an independent matching score.
* A seeded sweep using $D=7r$, $2\le r\le6$, $m=1$ tries every $t$ and cut with two choices of displaced date and retained tail. It checks 5,430 constructed states, including 506 with $C<2g$. Another 300 cases put middle firsts at the right edge, including seven three-step paths. These path lengths are not asserted minimal.
* The separated-block check replays 504 examples for $2\le b<r\le9$ at cut $D$. The sweep and boundary samples include appendable deadlines to test the unreduced theorem.
