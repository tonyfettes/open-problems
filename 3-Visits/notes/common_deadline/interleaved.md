# Strictly interleaved reservations: two or three relocations

[One retained pair](one_retained.md) · [Mixed row](mixed_middle_row.md) · [Hall windows](../hall_exchange/hall_deficiency_one.md) · [Replay](../../scripts/common_deadline/check_interleaved.py)

**Result.** In the single-displacement model below, under strict interleaving with $2\le b<r$ retained pairs, every prescribed state is at distance at most **three** from a full matching. If the earliest outer second date belongs to a task of deadline strictly above $2D$, **two** suffice. In particular this holds if $e_{r+1}>2D$. Both worst-case bounds are attained on infinite families that survive round-suffix peeling. Neither grows with the number of holes in the third row.

There is a specific difference between holes in the third row and a change in which task can donate a date. One anchor move handles all the holes. The extra move transfers a released date to the outer task that owns the earliest second date.

## 1. Conventions and hypotheses

Take $D\ge7r$, $M=D-r$ common tasks of minimum deadline $D$, and $k=2r+m$ exceptions $D<e_1\le\cdots\le e_k$, with $0<m<5r/2$, $e_{r+1}\ge2D$ and total reciprocal density at most one. Write $H=3D+2m$ and $T=H+k+r=3(M+k)$. The parameters refer to the instance after any optional three-visit peeling.

Use the [upstream two-visit constructor](../../../2-Visits/scripts/density_schedule.py) on the common tasks and the $r+m$ outer tasks (outer rank $i$ has original deadline $e_{r+i}$ and compressed deadline $D+t_i=e_{r+i}-D$). Common tasks precede ties. The mixed-row compression inequality gives density at most one. Let $b$ count the outer pairs left after the terminal-pair loop. Require $2\le b<r$. Retained outer pairs in compressed dates are $(A_i,B_i)$, in increasing date order within each pair. Match the common firsts and seconds by rank as usual.

**Strict interleaving** means an outer reservation occurs before the last common reservation in the assigned reservation block. Consecutive blocks that touch with all common reservations first are outside this definition. We use the actual proportional assignment, not just the set of reserved days.

For any cut $0\le C\le D$, insert $D$ days after compressed day $C$. Dates strictly after $C$ expand by $D$. Give one inserted visit to each common and each of the first $r$ exceptional tasks (the middle group), bijectively. Middle rank $i$ gets tail dates $H+i,H+k+i$, outer rank $i$ gets $H+r+i$. The common triples, outer triples and middle ranks $2,\ldots,r$ must be legal. Task $X$ of middle rank one keeps its inserted first date and one of its tail dates, takes one late common third $q=2D+h$ as its new middle date, and thus has a legal triple. Denote the unused tail date by $w$. Its old triple need not have been legal. This is a hypothesis on the starting state. This theorem does not supply a starting state for a general mixed instance.

A step changes one middle anchor to a date free of other anchors. All first and third visits may be rematched globally. Paths stop at deficiency zero and must not increase the deficiency. Permutations of identical common labels are free.

## 2. Structure of the first block

Write the first consecutive reservation block as $g+1,\ldots,D+u$, containing the $M$ common tasks and $\ell$ outer tasks. This follows from the canonical backward recurrence on the equal deadlines and the fact that the first block ends at its last compressed deadline. Thus $0\le u\le\ell$, and $u=0$ would preserve the common-first order. Put $p=\ell-u$, so that $g=r-p$ and $1\le u\le b-p<g$.

Here are details that will also identify which dates in an outer pair are reservations. Let $\alpha$ be the block density and $\beta=(D+u)\alpha-(M+\ell)$. The block is large, $\beta\ge Mu/D$, and $\beta<\alpha u$ because some deadline exceeds $D$. Thus the common labels and all compressed ties at $D$ are in the large-deficit prefix. Their assigned rows in increasing order are
$$
\max(g+j,\lceil ju/\beta\rceil).
$$
The common rows are at most $D$ and precede all the tied rows. For $j\le g$ the assigned row is $g+j$ since $ju/\beta\le jD/M\le j+j/6$. These first $g$ reservations have the earliest due dates. They pair with all complementary dates $1,\ldots,g$ through $D$. Every other complementary date exceeds $D$.

In particular there are $p$ outer reservations at most $D$, each after $2g$.

**All first-block reservations** are first dates except the first $g$ common rows: their outer dates through $D$ have partners after $D$, and a first-block reservation beyond $D$ is at most $D+u$ with no new free dates in the block. Outside that block, both dates of an outer pair exceed $D$, and only their chronological order is used.

The rank-matched common pairs have the form
$$
(i,g+i)\ (1\le i\le g),\qquad (f_j,D+Z_j)\ (1\le j\le M-g).
$$
The increasing list $f$ is $[2g+1,D]$ minus the $p$ outer reservations there. The increasing list $Z$ consists of the common offsets after $D$. Each outer **second** is after $D$, including the restored terminal pairs. The task $S$ at compressed day $D+1$ is an outer with $t_S>0$ and first date $D+1$. The earliest compressed outer reservation $A_*$ is at most $g+M-1=D-p-1$ by strict interleaving. It has positive $t_*\le u$, because all ties follow the common rows.

All common windows lie in $[1,H]$. The first windows of the middle group are contained there since $e_r\le2D+u$, and $X$ also has its anchor there. Every outer contributes its first two windows. This counts $3M+r+1+2(r+m)=H+1$ forced windows. Together with the partial word this gives deficiency exactly one.

## 3. Two outer ranks

Let $R$ own the earliest chronological outer second $B_R$, and $P$ the earliest such second among retained ranks with $t_i>0$. Both exist in the retained core, before all deleted pairs. Set $s=B_R-D$. Through offset $v<s$ after day $D$, only the firsts of at most $b-p$ outer tasks can interrupt common dates. Thus
$$
N_Z(v)\ge v-(b-p),\qquad b-p<g,\qquad N_U(v)=|\{a\in U:a\le v\}|.
\tag{1}
$$

If $P\ne R$, then $t_R=0$. The needed bridge inequality is
$$
B_P-D\le A_R.
\tag{2}
$$
Indeed consider the partner of $A_*$. Put $c=A_*+t_*$. Any reservation ranked no later in due order is at most $c$ since every compressed deadline is at least $D$. The partner therefore has complementary rank at most $c-g$, hence date at most $c-g+M+b$. It is the second date of a positive-$t$ outer, so
$$
B_P-D\le c-g-r+b\le D-p-1+u-g-r+b<D-p.
$$
A tied reservation has $A_R\ge g+M+1=D-p+1$. This proves (2) even if other pairs outside the first block have their complementary date first.


## 4. One common preparation for all holes

Write $D+x_j$ for sorted late common anchors. An original first $f_j>C$ expands to the anchor $D+f_j$, with the inserted visit first. For $f_j\le C$ the inserted visit is the anchor and must exceed $D$ to reach the late third. Thus $Z_j\le x_j\le f_j$ by rank matching. Our goal is to fit
$$
Z'=(Z\setminus\{h\})\cup\{s\}
$$
as third offsets. The rank criterion is $N_x(v)\le N_{Z'}(v)$ at all integer $v$. Its only possible worsening is by one on $h\le v<s$.

If $C<2g$, all late anchors have $x_j=f_j\ge2g+j$. Keep their actual first dates. Equation (1) suffices with no preparation. Otherwise the early triples are $(i,g+i,D+y_i)$ with $y_i\le g+i$. For $v\ge C$, $N_x(v)=N_f(v)\le v-2g$, so no new obstruction can occur there.

**All early thirds after day $D$.** Let $y_*=\max_i y_i\le2g$. For $y_*\le v<s$, the $g$ early offsets yield $N_x(v)\le v-g\le N_{Z'}(v)$. If there is any $x_j$ in $[h,y_*)$, exchange the smallest such offset with $y_*$. This gives the early task an earlier third and moves one late anchor later. The new offset is at most $2g$, so all first bounds still hold. From that $x_j$ to $y_*-1$ the count drops by one. At smaller $v\ge h$ below $y_*$ before the first such entry, $N_x(v)=N_x(h-1)\le N_Z(h-1)$. If the interval has no entry the same argument applies throughout. Thus the target fits.

**Some early third on or before day $D$.** Let $a_1<\cdots<a_\sigma$ be the outer reservations in $(C,D]$. In that part of the inserted row, normalize the late firsts to the original $f_j>C$. Assign the remaining dates $a_i$ to the early thirds there first, then to the middle firsts there in order. This is legal: the old sorted spare dates are at most the corresponding $a_i$, since through $a_i$ at most $a_i-C-i$ shifted late tasks can have their first visit. Middle firsts only move later and stay through $D$. Early thirds are legal anywhere in $(C,D]$. No anchor changes.

If the target does not yet fit, take the first $x_j\ge h$ with $x_j\le C$. Such an entry exists by the count through $C$ and the absence of an increase before the first entry. Exchange as follows, with $U$ the outer task reserved at $a_1$:

| Visit | Old day | New day |
|---|---:|---:|
| Late first | $f_j$ | $a_1$ |
| Late anchor | $D+x_j$ | $D+a_1$ |
| Early third | $a_1$ | $f_j$ |
| First of $U$ | $D+a_1$ | $D+x_j$ |

Here $2g<f_j\le C<a_1$. The late first gap is $D$. The early third is legal, and $U$ starts in $(D,2D]$, so its second at most $2D+M+b<3D$ is reachable. This reduces $N_x$ by one through $C$ starting at the selected entry and increases it nowhere. Firsts and anchors can now be sorted by rank. The same operation can be used even when the target already fits, with any $x_j\le C$, as required in Section 5.

In both preparations every old common third except the stolen one remains matchable, since a late anchor only moves right. Use the old sorted offsets skipping the stolen rank. All first bounds have been checked separately.

## 5. Release and bridge

The donor $P$ must start strictly after $2D$ to make the following uniform gap estimate. It can keep its expanded first if $A_P>D$. Otherwise give it day $2D+1$, the first of $S$. The following transfers preserve every other outer anchor for now. An outer task given a first in $(D,2D]$ reaches its old second, which lies strictly between $2D$ and $3D$ for retained pairs.

* For $C<A_P\le D$, exchange its current first with that of $S$. This works also if $P=U$ in Section 4.
* For $A_P\le C$ we have $C>2g$. If an early third currently exceeds $D$, give that day to $S$, and give the early task day $A_P$ instead. This is legal since $2g<A_P\le D$.
* Otherwise all $g\ge2$ early thirds initially lie through $D$. Use the spare-date preparation of Section 4 even if unnecessary for rank matching, choosing any $x_j\le C$ in that event. Such a late task exists because $2g+1$ is common: for the first $g+1$ common rows, $(g+1)D/M\le (g+1)+g$. Now give $S$ the day $D+x_j$ just assigned to $U$, give $U$ the second spare $a_2$, and give that early task $A_P$. The first of $U$ is later than its original $a_1$ would have been without expansion. Its remaining gap $D+B_U-a_2\le 2D+t_U$ follows from the compressed gap $B_U-a_1\le D+t_U$.

Thus $P$ has a legal first $F>2D$. Relocate its anchor $D+B_P$ to the earlier of $w,H+r+P$ and use the later as third. Its gaps are bounded by $D+2m+r+b-1<2D$ and $k<D$. This leaves $D+B_P$ free with the old common defect still unmatched. If $P=R$, assign the target common thirds immediately. Otherwise relocate the anchor of $R$ from $D+B_R$ to $D+B_P$. Its first is at least $A_R$ even if it served as $U$, so (2) proves its first gap legal. Its last gap only decreases. This frees exactly $D+B_R$ for the target.

Each preparation and release preserves a matching of at least $T-1$ visits. Stop on reaching zero deficiency, possibly before the bridge if some other rematching works. This proves at most $2+\mathbf1_{P\ne R}$ moves for all cuts.

## 6. Three are necessary even after peeling

For each $r\ge24$ put $D=7r$, $m=1$, $M=6r$, $H=3D+2$. Use the following exceptions in order. Exponents on parentheses denote multiplicities.
$$
D+5,\quad (2D-r+i)_{i=2}^r,\quad (2D)^2,\quad
(2D+7)^8,\quad (3D-r-1)^{r-11},\quad (3D+10)^2.
$$
The cost in units of $D/e_i$ is less than
$1+7(r-1)/13+5+0.36(r-11)+2/3<r$.
A round suffix retaining at most $r+9$ exceptions would start at or after $3M+1>2D+7$. Retaining at least $r+10$ would start at or after $3(D+10)+1>3D+10$. Neither is possible.

Exactly two terminal outer pairs are deleted, so $b=r-1$. The first block ends at $D+7$ and starts at $r-2$, giving $p=3,g=r-3$. For the $M+2$ equal compressed deadlines the assigned rows are
$\max(g+j,\lceil jD/(M+2)\rceil)$. For $j=M+2-i$ the target is $D-i$ for $0\le i\le6$ and $D-1-i$ for $i\ge7$, by $7D/(M+2)\ge8$ and monotonicity of the excess over $i$. The skipped row $D-7$ goes to outer rank three. Its due date ties that of rank two, which precedes it. The other reservation block consists of $r-11$ dates ending at $13r-1$. Pairing complementary dates in due order gives

| Outer rank | Compressed first | Compressed second |
|---|---:|---:|
| 1 | $D-1$ | $13r$ |
| 2 | $D$ | $13r+1$ |
| 3 | $D-7$ | $13r+2$ |
| 4 through 10 | $D+1,\ldots,D+7$ | $13r+3,\ldots,13r+9$ |

Indeed all common partners precede these four groups, taking the first $g$ dates and $D+8,\ldots,D+5r+10$. Thus $R=1$, $P=3$.

At $C=D$ choose the sorted insertion offsets
$$
y=[1,r-1]\setminus\{3,8\},\qquad x=\{8\}\cup[r,6r+1],
\qquad u_{\rm middle}=\{3\}\cup[6r+2,D].
$$
These partition $[1,D]$. The common bounds follow from $Z=[8,5r+10]$ and $f_j\ge2g+j$. Middle ranks $i\ge2$ start exactly at $2D-r+i$, with next gap $D+r+2$. Take $h=8$ and keep $H+1$ for $X$, giving waits $D+3,D+5,D-5$. The outer triples are legal by the mixed construction.

**Lower bound.** Count whole windows in the following prefixes. Each total exceeds its length by one.

| End | Common | Middle including $X$ | Outer |
|---|---:|---:|---:|
| $2D+8$ | $2M+g+1$ | $r+1$ | $10$ |
| $3D-r+1$ | $3M$ | $r+1$ | $b+2$ |
| $H$ | $3M$ | $r+1$ | $2(r+1)$ |

In the first prefix the ten counted outer firsts are unavoidable. Only $X$, an early common anchor or the late anchor $D+8$ can reduce that count. At $H$ every counted nonouter contribution is unavoidable since $2e_1\le H$ and $3D\le H$. With only two changed anchors there must therefore be exactly one from each of these two groups.

The interval $I=[D+r,2D]$ is already full: the unchanged late singleton anchors $D+r,\ldots,D+6r+1$ and the $r-1$ unchanged middle first windows from ranks $2,\ldots,r$ fill it. To reduce the second prefix a common anchor would have to move above $2D-r+1$, hence into $I$. The anchor of $X$ cannot leave the prefix. All retained outer firsts are mandatory there. So the changed outer must be rank one or two, the only counted outer anchors in this prefix.

Its new anchor must exceed $H$ to repair the last prefix. The prefix is now exactly full with the remaining forced jobs. In particular the third visit of $X$ must be later than $H$, but is at most $3(D+5)<H+r+1$. Since $H+2,\ldots,H+r$ are unchanged middle anchors, $X$ needs $H+1$. Thus the changed outer anchor must be at least $H+r+1$. Its first window is now wholly inside $I$, because its deadline is $2D$ and $H+r+1-2D=D+r+3$. Contradiction. This excludes even simultaneous changes of two anchors.

The upper construction realizes
$$
D+8\to D+r-1,\qquad 20r+2\to H+r+3,\qquad 20r\to20r+2.
$$


## 7. Two are necessary without compressed ties

For $r\ge6$, $D=7r$, $m=1$ use
$$
\lfloor3D/2\rfloor+1,\quad (2D+1)^{r+1},\quad H^{r-1}.
$$
The cost is less than $2/3+(r+1)/2+(r-1)/3<r$. A suffix retaining fewer than $r+2$ exceptions starts after $2D+1$, while retaining at least $r+2$ starts after $H$. Now $b=2$, $g=r-1$, $u=1$. Common targets $\max(g+j,\lceil 7j/6\rceil)$ leave row $D-6$ to the first outer and $D+1$ to the second. Their due order gives $P=R$. The first late common third has offset 2 and all late offsets are at most $j+3$ at rank $j$ (only one interruption is needed before the first late common third, and at most three interruptions precede the last).

Take $C=D$, $y=\{1\}\cup[3,r]$, $x=\{2\}\cup[2r,D-1]$, $u_{\rm middle}=[r+1,2r-1]\cup\{D\}$, $h=2$, and keep $H+1$. These give legal common dates by $f_j\ge2r-2+j$, and the middle waits fit directly. The prefix through $2D+2$ counts $2M+g+1$ common windows, $r+1$ middle windows and two outer firsts. Its excess is one and no outer change can help. The prefix through $H$ requires an outer change as in Section 6. This proves sharpness even at $b=2$.

## 8. Checks and limitations

Run the [checker](../../scripts/common_deadline/check_interleaved.py) with Python 3.12 and assertions enabled on top of commit 3cd9f36447e4698d7a026eb2f5c72ed4fe2b56f8.

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_interleaved.py
~~~

The script uses the upstream two-visit schedule, checks the rank rematching against the mixed constructor when its peeling hypothesis holds, scores all anchor states by interval EDF, and replays complete words day by day. For unreduced profiles it directly rank-matches the same upstream word, avoiding a separate early-reservation assertion that presupposes a bound on the largest deadline.

| Test | Starts checked | First zero in 1 | In 2 | In 3 |
|---|---:|---:|---:|---:|
| Section 6, $r=24,\ldots,123$ | 100 | 0 | 0 | 100 |
| Section 7, $r=6,\ldots,105$ | 100 | 0 | 100 | 0 |
| Cut sweep, 21 profiles | 1,656 | 1,372 | 284 | 0 |
| Seeded random, 1,861 profiles | 3,109 | 2,774 | 335 | 0 |

The last two rows report first zero along the constructed path, not shortest distances. Of the random paths 31 were already matchable before the extra transfer, with 4 paths using all three relocations to realize the prescribed final word. There were 542 and 2,474 unsuccessful attempts to form a particular start in the last two modes, respectively. They are not failed repairs. The special two-spare transfer was exercised 48 and 43 times. The analytic bounds do not depend on these tests.

The hypotheses still require a single displaced common third, strict interleaving and $b<r$. A touching block with no change of reservation order may have early outer reservations tied at $D$ and no positive-slack donor preceding the last common reservation. That case needs its own argument. No result here gives general mixed feasibility or a bound for unrestricted Hall states.
