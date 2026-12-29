# Mixed deadlines via paths of paired columns

[Outer pressure](outer_pressure.md) · [Slow pairs](slow_pairs.md) · [Calendar and exchange checker](../../scripts/common_deadline/check_mixed_paths.py)

**Proposed theorem (research draft).** Let $D$ be the minimum integer deadline, occurring $D-r$ times. Suppose $D\ge7r$ and the sum of all reciprocal deadlines is at most one. Then a three-visit schedule exists, with no restriction on the other deadlines.

Each task requires three distinct dates, with first date and both waits at most its deadline. Dates start at one and are disjoint across tasks. This note treats the case left over by *Outer pressure*, namely **more than $r$ exceptions below $2D$**. It uses the same outer counts, but allows a pair to use different columns in rows one and three. A path shifts several pairs, paying for their combined shift with one guard. Section 8 gives a Hall initialization on the resulting core.

## 1. The outer prefix

Write the exceptional deadlines as $d_1\le\cdots\le d_k$, all above $D$. For $r=0$ density leaves no exceptions. Otherwise, while $2k\ge9r$, peel the largest exception. Indeed $d_k\ge3(D-r+k)-2$, since otherwise $kD/d_k>r$ by $k(D-3r)\ge3r(D-r)$. Restore in reverse order on three consecutive dates at the end.

If $k\le r$ or $d_{r+1}\ge2D$ apply *Outer pressure*. In what follows
$$
 n=k-r<7r/2,\qquad E_j=d_{r+j},\qquad E_1<2D .
$$
Call the first $r$ exceptions middle tasks and the $n$ others outer tasks. Put
$$
 t=\max_{1\le j\le n}\{j-(E_j-3D)_+\},\qquad
 q=\max\{j-t:E_j\le3D+3r+j-t\}.
$$
At a maximizing index $t+v$ we have $E_{t+v}\le3D+v$ and $0\le v\le q$. In particular $t\ge1$. The tail starts after three rows of width $D$. We can delay the first visits of ranks above $t$ by the following amounts.
$$
 E_j\ge3D+j-t\quad(j>t),\qquad
 E_j>3D+3r+j-t\quad(j>t+q).                         \tag{1}
$$

Measure costs in units of $2D/d_i$, with total exception budget $2r$. For any subset $J$ of the first $t$ outer ranks,
$$
 \sum_{j=1}^n 2D/E_j\ \ge\
 2t/3+q/2+\sum_{j\in J}(2D/E_j-2/3).                \tag{2}
$$
Indeed charging the first $t+v$ at $2D/(3D+v)$ gives
$(2/3)(t+v(3D-t)/(3D+v))$. The coefficient of $v$ is at least $1/2$ since $4t+3v\le4n<3D$. The next $q-v$ each cost at least $2D/(3D+3r+q)>1/2$. Replacing the uniform charge on $J$ by actual cost proves (2). Every middle task costs more than one, hence $2t<3r$ and $t+q<2r$.

## 2. The active suffix

Let $s_i=\min(D,d_i-D)$ through rank $r+t$. Keep the longest suffix of this list satisfying
$$
 s_{d+i}\ge\max(i,q)\qquad(1\le i\le a+t),\qquad a=r-d ,
$$
where $d$ is the number removed. These $d$ inactive tasks will use common triples with all waits at most $D$. If $d>0$, failure to prepend one task gives some $0\le I\le a+t$ with $s_{d+I}\le\max(I,q-1)$.

We may account for the first $d$ at cost $2d$ by the following adjustments.

* If $I<q$, allow a loss $2dq/D$, covered by reducing $q/2$ in (2) to $\beta q$, where $\beta=1/2-2d/D$.
* If $I\ge q$, all first $d+I$ deadlines are at most $D+I$. Deduct $2d/(D+I)$ from each of the first $I$ active costs to pay the entire loss. Each still costs at least $2(D-d)/(D+I)>1$ since $d+I\le r+t<5r/2$.
* For $d=0$ no adjustment is needed. We may always use $\beta q$.

First check $d<r$. If $d\ge r$ and $I<q$, the first $r$ alone cost at least $2r-2rq/D$. Together with (2) this exceeds $2r$. If $d\ge r$ and $I\ge q$, the adjusted first $d$ already use $2r$ or more, with strictly positive adjusted costs left over unless the suffix is empty. An empty suffix would require $I=0\ge q$ and $s_d\le0$, impossible. Thus $a>0$. Now count at least one on each of the $a$ active middle tasks. This gives
$$
 2t\le3a,\qquad \beta\ge3/14+2a/(7r)\ge a/(2r).       \tag{3}
$$

**If $a\ge2t$**, treat all but the last $3t$ of the first $r+t$ exceptions as common. Give $t$ common tasks consecutive triples on dates $1,\ldots,3t$ and use fixed columns $3t+1,\ldots,D$ for the other $D-3t$ common-style tasks. The last $3t$ exceptions receive $(D+i,2D+i,3D+q+i)$ in order. The suffix test ensures both bounds on their slack. Give the remaining $n-t$ outer tasks firsts in order, the first $q$ immediately after $3D$ and the others after the $3t$ thirds, then two full rounds of these outer tasks. Use (1), $3t\le3r$, and $3n<2D$ for the tail waits. All outer tasks after rank $t$ have deadline above $3D$. This completes the case $a\ge2t$.

## 3. Paying for guards, pairs and crossings

Assume $a<2t$. Let $u$ count active slacks below $2a$. Put
$$
 w=(a-t)_+,\quad H=(t-a)_+,\quad
 C_0=\max_{1\le j\le t}\{j-(E_j-2D-u)_+\},\quad C=\max(w,C_0).
$$
Thus $1\le C\le t$. All outer deadlines below $2D$ occur through $C$, and
$$
 E_{C+i}\ge2D+u+i\qquad(1\le i\le t-C).             \tag{4}
$$
Use $S_i=s_{d+i}$ for $1\le i\le a+C$. Define
$$
 P=C-w,\quad g=t-C-H,\quad G=3w+g-H,\quad R=G+g+P+H.
$$
We will use $G$ guards, $P$ pairs, $H$ crossing tasks and $g+H$ long outer firsts. The identities are
$$
 G+2P+H=a+C,\quad G+P=2a-t,\quad
 R=a+g+w=2a-w-P,\quad G+g+H=3w+2g.
$$
In particular $G\le3a/2$ and $H\le a/2$. If $C>C_0$, then $P=H=0$, $g\ge0$ and $G=a+C\ge u$. Skip the cost estimate in this case.

For $C=C_0$ we prove $G\ge u$ and $g\ge H$. Then put, in both cases,
$$
 z=\max(\{0\}\cup\{1\le i\le g:E_{C+i}<2D+u+G+H+i\}),\qquad U=u+z .
$$
For $C=C_0$ the main estimate is
$$
 \sum_{i=1}^{a+C}\min\left(\frac{D-S_i}{D+S_i},\frac13\right)
       +U/9+\beta q+H/3\ \le\ G/3 .                   \tag{5}
$$

**Proof.** At cost $2d$ for the inactive tasks, one per task through active rank $a+C$, and $2/3$ on the remaining $t-C$, the budget left is $(G-H)/3$. Pick a maximizing index $C+y_0$ for $C_0$. The corresponding deadline is at most $2D+u+y_0$. Replacing actual slacks by capped slacks in the first $C$ outer costs overcharges by at most $(u+y_0)/(2D)$ each. The next $y_0$ gain at least $1/3-(u+y_0)/(2D)$ each over $2/3$ by (2). Since $C+y_0\le t<3r/2$, the combined error is at most $3(u+y_0)/28$.

Write $L_i=(D-S_i)/(D+S_i)$, less the deduction from Section 2 when applicable. The deducted ranks are all within $a+C$ since $I<D$ and their slacks are at most $I$. We have
$$
 \sum L_i+\beta q+(1/3-3/28)y_0
 \le (G-H)/3+3u/28.                                  \tag{6}
$$
Each deducted $L_i$ is at least $(D-I-2d)/(D+I)\ge9/19$ by $I\le5a/2$. If such an $I$ exceeded $2a$, then $t>a$, $G\le a$ and the left side would exceed $18a/19$ while the right side is at most $a/3+15a/56$. Thus $I\le2a$ for a deduction. Now every deducted term and every term of slack below $2a$ contributes at least $5/9$. The others are nonnegative. Since $5/9-1/3-3/28>1/9$, (6) gives (5) with $u$ in place of $U$. In particular $G\ge u$ and $G\ge H$, giving $g\ge H$ when $H>0$. When $H=0$ this follows from $C\le t$.

If $z>y_0$, the outer ranks $C+y_0+1,\ldots,C+z$ cost at least $2D/(2D+u+G+H+g)\ge4/5$ apiece since $u\le G\le3a/2$ and $G+g+H\le2a$. By (2) this adds at least $2/15$ per such rank to the left of (6). The coefficient of $y_0$ already exceeds $1/9$. This proves (5). $\square$

## 4. Column margins and crossings

The first $G$ active tasks are guards. A guard is available if $S_i\ge D/2$. The next $2P$ tasks are paired consecutively, with deadlines at least $2D-A_i,2D-B_i$ where
$$
 A_i=D-S_{G+2i-1},\quad B_i=D-S_{G+2i},\quad
 A_1\ge B_1\ge A_2\ge\cdots\ge B_P\ge0.
$$
The last $H$ tasks of the list $S$ are crossing tasks, taken in reverse order with deficits $b_j=D-S_{a+C+1-j}$.

Suppose $P+H>0$. Then (5) holds. In particular $q+H\le r$ by $\beta\ge a/(2r)$ and $G\le3a/2$ if $H=0$, or $G\le a-H$ if $H>0$. In the latter case also $q+H\le2a$ by $\beta\ge3/14$. The number $M$ of available guards satisfies $M\ge3\beta q+H$, since each unavailable guard costs $1/3$ in (5). Every task after the guards has slack at least $D/2$, since otherwise the first $G+1$ terms alone would exceed $G/3$.

For a pair we have
$$
 D/2-A_i\ \ge\ i+U/2+q+H .                            \tag{7}
$$
In fact put $N=G+2i-1$ and $B=G/3-U/9-\beta q-H/3$. By order, $NA_i/(2D-A_i)\le B$. Consequently
$$
 D/2-A_i\ge \frac{D(N-3B)}{2(N+B)}
 \ge \frac D{4a}(2i-1+U/3+3\beta q+H).
$$
Use $4G/3+2P\le2a$, $D\ge7r$ and (3). For the smallest crossing slack the same argument gives (7) with $A_i=b_H$ and $i=P+1$. Here $2a-4G/3-2P=2(g+2H)/3\ge2$ when $H>0$.

Give crossing task $j$ the dates $D+x_j$ and $3D+q+u+j$, and give outer rank $a+j$ the date $2D+x_j$, where
$$
 x_j=\max(g+u+j,\ b_j+q+u+j).
$$
These offsets increase strictly. By (7) and $g+u+H\le2a$, $x_j\le\lfloor(D+U)/2\rfloor$ and $x_j\le D-b_j$. The first wait after the crossing task starts is legal by definition.

**Outer deadline at a crossing.** We need $E=E_{a+j}\ge2D+x_j$. The first term follows from $C+g=a$ and (4). If the second fails, $E<3D$ by the preceding bounds. Put $\delta=1-2D/E\in[0,1/3)$ and $\epsilon=(q+u+j)/(2D)$. Then
$$
 \frac{2D}{2D-b_j}+\frac{2D}{E}
 \ge\frac{8D}{2D-b_j+E}\ge2-\epsilon .
$$
At least the first $a-j+1$ active middle tasks thus cost at least $1+\delta-\epsilon$ each, by the order of $S$. They include all $u$ urgent tasks since $u\le G\le a-H$. After the Section 2 adjustment each urgent task costs at least $1+5/9$, improving this bound by at least $2/9$. Any deducted term has the same lower bound, and all other middle costs exceed one. Use (2) on the first $a+j$ outer tasks at cost at least $1-\delta$ each. Total cost minus $2r$ is at least
$$
 j-(2j-1)\delta+2(H-j)/3+\beta q+2u/9-a\epsilon>0,
$$
since $a\epsilon\le(q+u+j)/14$. This contradiction proves the outer deadline.

## 5. Initial columns and path selection

Reserve the crossing offsets. Assign the following list to the earliest remaining offsets in order. Guards take row two, and each long outer task takes row three.

1. The $u$ urgent guards of slack below $2a$.
2. Outer ranks $C+1,\ldots,C+z$.
3. The first $\min(P,M)$ available guards, called promoted guards.
4. Outer ranks $C+z+1,\ldots,C+g$.
5. All remaining guards.

The first $U$ offsets are uninterrupted. Urgent guards meet their first deadline by the suffix test, and other guards start by offset $G+g+H\le2a$. The $i$-th of the $g$ outer tasks has offset at most $G+H+i$, and exactly $u+i$ for $i\le z$. Use (4) and the definition of $z$. Denote each guard's initial offset by its source.

A path starts at a promoted source $x$. At a step with predecessor $y$ (initially $x$) choose a fresh column $p$ and give the first member of pair $i$ dates $p,2D+y$, the second member date $D+p$. We require
$$
 y+A_i\le p\le D-B_i.                                 \tag{8}
$$
Continue with $y=p$. The guard takes row three at the final column. Guards without paths keep their own row-three offsets. Hence the set of occupied offsets in rows two and three will agree once the long outer tasks have common visits opposite them.

**Choosing paths.** Set aside the pairs with $A_i=0$. If there are enough promoted guards, make each positive pair a special singleton. Otherwise $M<P$ and
$$
 8(R+q+H)\le3D .                                      \tag{9}
$$
Indeed $3\beta q+H\le M<P$ and $R\le2a-P$. If $\beta\ge1/3$ this suffices. Otherwise $a<5r/12$ by (3), $q+H\le14P/9$ and $P\le a$, which also suffices.

In this second case use the available guards in order. For a guard of slack $s$ take the longest remaining prefix of positive pairs satisfying
$$
 \sum A_i\le s-R-q-H.                                 \tag{10}
$$
If empty, take the next pair as a special singleton.

Here is the counting argument from *Slow pairs* with the extra $q+H$ included. On failure every available guard has closed a path with a further positive pair waiting. On any such path normalize the displacements by $D$, writing $a_i,b_i'$ for $A_i/D,B_i/D$, $a_*$ for the next positive displacement and $l=1-s/D\in[0,1/2]$. By (9) and maximality, even for a special path,
$$
 l+\sum a_i+a_*>5/8.
$$
Let $f(x)=x/(2-x)$. The guard and pairs contribute $f(l)+\sum(f(a_i)+f(b_i'))$ to (5). This exceeds $1/3$.

* For one pair, $b_1'\ge a_*$ and convexity gives more than $3f(5/24)=15/43$.
* For a longer path put $c=5/8-l$. The paired displacements sum to more than $c$ since the last $b_i'$ covers $a_*$. For $l\ge3/10$ use $f(x)\ge x/2+x^2/4$ to get more than $5/16+l^2/4>1/3$.
* For $l\le3/10$, the $a_i$ after the first sum to more than $(c-l)/2$ since $a_1\le l$ and $a_*$ is at most that sum. The $b_i'$ cover these later $a_i$ as well as $a_*$. The paired displacements therefore sum to more than $c+(c-l)/2$. The charge exceeds $15/32-l/2+l^2/4$, decreasing here and still above $1/3$ at $3/10$.

Each unavailable guard already contributes $1/3$. The unplaced positive pair contributes strictly positively, ruling out failure by (5) even if $M=0$.

## 6. Realizing paths and filling common visits

Reassign the promoted sources among the promoted guards so that special paths come first in their original relative order, then ordinary paths, then unused promoted guards. This preserves all first deadlines. Reserve the first $G+g+H$ offsets in row one for common visits.

* For special path number $l$, its pair index $i$ is at least $l$ and its source satisfies $U+l\le x\le U+H+l$. Take $p=\lfloor(D+U)/2\rfloor+l$. These columns are distinct, after the crossings and after all noncrossing initial offsets. By (7), $p-x\ge A_i$ and $p\le D-B_i$. Also $p-x\le D/2\le s$.
* For ordinary paths let $L$ end the longest consecutive occupied prefix of offsets in rows two and three, counting both sides of a reserved offset as occupied. It includes every guard source. Mark the next $q+H$ **unused** offsets as forbidden for path steps, and let $T$ be the last one, or $L$ if there are none. Use the same $T$ for all ordinary paths. Start each at virtual predecessor $T$ and at each step take the least fresh $p$ at least the virtual predecessor plus $A_i$, updating the virtual predecessor to $p$. The real first predecessor is the source $x$, so the first step even has $p\ge x+q+H+A_i$. Since $L\ge G+g$, steps avoid the common prefix in row one. Allowing unbounded columns provisionally, the last point is at most $R+q+H+\sum A_i\le s$. Indeed $T$ counts occupied offsets and the $q+H$ forbidden ones, and each later blocked offset delays this increasing path at most once. There are at most $R$ occupied offsets in total. Order gives $s\le D-A_i\le D-B_i$. This proves (8) and the guard wait bound.
* For a set-aside pair use $p=y$ in the largest remaining free column, repeating from the right. These offsets exceed $D-R$ and avoid the forbidden offsets since $T\le R+q+H\le3r$ whenever the reservation is needed.

Every guard now has its second visit at most $D+s$ days after its first. To complete the common assignments use $w$ triples $(i,w+i,2w+i)$. For each of the $g$ noncrossing outer firsts, in order, with offset $x_i$, use a common triple
$$
 (3w+i,\ 3w+g+i,\ D+x_i).
$$
Its last gap is legal since $x_i\le G+H+i=3w+g+i$. The first row has used its initial $3w+2g$ slots and the $P$ pair columns. Each of the next two rows has used the same $R$ offsets, including those pair columns. Thus in the sorted complements the row-two offset $y$ is at most the corresponding row-one offset $x$. Fill with triples $(x,D+y,2D+y)$. There are $w+g+D-R=D-a$ common-style tasks. Assign the first $d$ such triples to the inactive exceptions, then the rest to the actual common tasks.

## 7. The tail

Use these consecutive lists, with increasing rank within each group unless specified. Dates already assigned in the tail are included here exactly once.

1. Firsts of outer ranks $t+1,\ldots,t+q$.
2. Thirds of the $u$ urgent guards, then seconds of the $H$ crossing tasks in crossing order.
3. Remaining guard thirds and seconds of second members of pairs, sorted by offset. A guard uses its final row-three offset. A pair uses its predecessor $y$.
4. Thirds of first members of pairs.
5. Firsts of the remaining outer ranks above $t+q$.
6. Thirds of second members of pairs, then crossing thirds in increasing active index.
7. Two rounds of outer ranks $C+1,\ldots,n$.

Lists 2 through 4 have length $G+H+2P=a+C\le2a$. Hence (1) proves all tail first deadlines. The total length is $3n$ by counting visits.

For list 3 count the urgent guards as the first $u$ ranks and write $\rho(y)$ for rank in this ordering. Each key occurs once, because a path replaces the guard's key by its endpoint and gives the intermediate keys to pairs. Thus $\rho(y)\le y$. The tail position is $q+H+\rho(y)$. A nonurgent guard can afford the extra $q+H$ by the suffix test if $H=0$ and by $q+H\le2a$ otherwise. An urgent guard needs only $q$.

For a second member of a pair we need $q+H+\rho(y)+B_i\le p$.

* A special path has $\rho(y)=u+l$, since the promoted sources of the special paths come first after the urgent guards among keys. Use (7), $U\ge u$ and $i\ge l$ to obtain the bound for $p=\lfloor(D+U)/2\rfloor+l$.
* On the first ordinary step use $p\ge y+q+H+A_i$. For subsequent steps $\rho(y)\le y-q-H$ since the forbidden offsets precede $y$ and never become keys. Now apply (8).
* For a zero pair $q+H+\rho(y)\le q+H+R\le3r<p$.

List 4 ends by position $q+a+C\le3r$ whenever pairs occur. Thus first members wait at most $D+3r<3D/2$ after row three. List 6 ends at position $n+2C<D$, so all those third visits are legal. In list 7, seconds of outer ranks through $t$ occur by position $n+t+C<D$. These tasks started in row three and have deadlines at least $2D$. All other remaining waits are inside the tail and at most $3n<2D$. This completes the schedule. $\square$

## 8. A Hall chain on the ordinary core

Use the [anchor windows](../hall_exchange/hall_deficiency_one.md) with the second visit fixed and first and third visits free within their allowable intervals. For the ordinary case of Sections 3–7, take all tasks among the first $a+t$ active ranks whose seconds are in the tail. The number of donors is
$$
 N=P+H+(g+H)=t-w+H .
$$
The two occurrences of $H$ count different tasks sharing a column. Move their anchors bijectively to the last $N$ actual common thirds, omitting those thirds and leaving the donors' old second dates vacant. Release any donor by moving its anchor back and restoring the omitted third.

The last $2a$ row-three columns contain at least $N$ actual common thirds. Indeed only $P$ pair columns can be used there before filling the complements, since initial offsets are at most $\max(2a,(D+U)/2)\le D-2a$. We have $N+P\le2a$ by $g\ge H$ and the counts in Section 3. Inactive exceptions take the earliest common-style triples. Their anchors are at most $D+d+R\le D+3r$ and their deadlines at most $D+5r/2$ by the suffix witness. This also ensures their third windows end by $3D$.

All donor firsts precede the stolen dates, so moving a second earlier preserves its first wait. Pair and crossing donors finish by tail position $n+2C$, with new final wait at most $n+2C+2a<3D/2$. The remaining donors have deadline at least $2D$ and wait at most $3n+2a<2D$.

With $j$ displaced donors there is a partial matching missing exactly $j$ visits. For the reverse inequality count whole windows in the prefix ending at $3D+v$.

| Windows | Count |
|---|---:|
| Common-style triples including inactive tasks | $3(D-a)$ |
| Firsts of active tasks through outer rank $t+v$ | $a+t+v$ |
| Guard and first pair member anchors in row three | $G+P$ |
| Displaced anchors | $j$ |

The first windows fit by $E_{t+v}\le3D+v$. The counts sum to $3D+v+j$ by $G+P=2a-t$. Thus deficiency is exactly $j$ for **every** subset of remaining donors. This is an existence statement for this initialization on the reduced core. It does not assert an escape from arbitrary Hall states or preservation of deficiency when restoring peeled tasks.

## 9. Example and replay

For $D=84$, $r=12$ take exceptional deadlines
$$
 167^{\times18},\quad 170,\quad 252^{\times6},\quad 253 .
$$
Then $a=12$, $t=13$, $v=q=1$, $C=P=g=6$, $G=5$, $H=z=1$, $u=0$. The first guard starts at offset 2. Its path goes through columns $15,16,17,18,19,20$. The guard receives $(86,188,265)$. The first pair receives $(15,170,266)$ and $(99,255,272)$. The second pair's first member receives $(16,183,267)$, using the previous column 15 in row three. Reusing column 16 would make the wait 168 instead of 167. Offset 7 is shared by the crossing task $(91,254,278)$ and the outer task $(175,285,293)$. There are fourteen donors.

Run the checker alongside the one from *Outer pressure* with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_mixed_paths.py
~~~

The script checks every date and gap against the original deadlines. With chain checks enabled it also recomputes the maximum interval matching after each reversed release in one order. The small grid uses $2\le r\le5$, $D=7r$, $r+1\le k\le2r+3$ and the eight deadlines listed in the script, keeping feasible-density profiles with $d_{r+1}<2D$. The exact family uses $r+j$ copies of $7(r+j)$ at $D=7r$ for $1\le j<r$. Seeded trials use exact rational density and sometimes add one more task to approach equality.

The default run verifies 19,446 profiles, including 1,837 at density one and 19,326 in the new regime. There are 2,486 calendars using a path of length at least two, 524 with crossings and 156 with both. There are 35 with both features and positive $q,z$. The default exchange sample uses $r\le60$ and covers 433 ordinary cores and 6,902 releases. Counts overlap.

The finite checks are regression evidence. The main proof obligations for independent review are the prefix adjustment in (5), the crossing inequality, and the reserved offsets for the first ordinary step.
