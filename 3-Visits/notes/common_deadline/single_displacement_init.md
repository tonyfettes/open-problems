# Initializing a single displacement under strict interleaving

[Repair of prescribed states](interleaved.md) · [Mixed row](mixed_middle_row.md) · [Checker](../../scripts/common_deadline/check_single_displacement_init.py)

**Results.** In the strict model of [the repair theorem](interleaved.md), one interval matching at an explicit cut decides existence over *all* cuts, stolen late thirds and choices of retained tail. If $b+2p\le r$, a matching involving only the $r$ middle tasks decides existence. In that range we can also choose a starting state at distance exactly **one** from a full schedule, even when the earliest outer second belongs to a tied task.

Density alone cannot ensure a start. Already at $b=2$, the minimum number of simultaneous displacements in this template is unbounded after round peeling. We give a batch construction attaining that lower bound on a family. This is a restriction of the starting calendar, with no lower bound on the deficiency of arbitrary anchors.

## 1. Setup and the choice of date

Use $D\ge7r$, $M=D-r$ common tasks of deadline $D$, and $k=2r+m$ exceptions $D<e_1\le\cdots\le e_k$, where $0<m<5r/2$, $e_{r+1}\ge2D$ and $\sum D/e_i\le r$. Put $H=3D+2m$ and $T=H+k+r$. Use the compressed construction and rank matching of [Sections 1–2](interleaved.md), with $2\le b<r$ retained outer pairs and an outer reservation strictly before the last common reservation.

Write $A=(A_1,\ldots,A_p)$ for the increasing **dates** of outer reservations through $D$, $g=r-p$, and $N=M-g$. These subscripts index dates, independently of the outer task labels. The common pairs are
$$
(i,g+i)\quad(1\le i\le g),\qquad
(f_j,D+Z_j)\quad(1\le j\le N),
$$
where $f$ lists $[2g+1,D]\setminus A$, $Z$ is increasing and $Z_j\le f_j$. Here $p\ge1$ and $g\ge2$. Write $N_U(v)$ for the number of entries of $U$ at most $v$.

Insert $D$ slots after compressed day $C\in[0,D]$, expanding subsequent dates by $D$. Each common and each middle rank $1,\ldots,r$ gets one inserted slot. Keep the fixed tails $H+i,H+k+i$ for middle rank $i$ and $H+r+i$ for outer rank $i$. The expanded outer triples are legal as in the mixed construction. Require all common triples legal *before* stealing a date. Rank one takes $2D+h$, $h\in Z$, as second visit and keeps one tail as third. The resulting triples of all exceptions must be legal. One common third is missing. The $H+1$ forced windows through $H$ in the repair theorem give deficiency exactly one.

It suffices to keep $H+1$ and take
$$
h=\min\{z\in Z:2D+z+e_1\ge H+1\}.
$$
The earlier tail is easier to reach. Among eligible dates, an earlier second only relaxes the lower bound on the inserted first. The common triples before displacement do not depend on this choice. Reject a missing $h$ or any empty interval among
$$
J_1=[2D+h-e_1,e_1],\qquad J_i=[H+i-e_i,e_i]\quad(2\le i\le r).
$$
These are absolute dates. In the actual test intersect them with the inserted row $[C+1,D+C]$. All firsts then precede their seconds and the remaining tail gaps are legal.

## 2. The latest possible cut

Put $F(v)=|\{i\le r:e_i\le D+v\}|$ and define
$$
\sigma=\max_{0\le v\le D}\big(F(v)-\min(v,g)-N_A(v)\big),\qquad
C_*=\begin{cases}
D&\sigma=0,\\
A_{p-\sigma+1}-1&\sigma>0.
\end{cases}
$$
The maximum includes zero at $v=0$. Below $g$ only rank one can be counted, since $2e_i\ge H+i$ for $i\ge2$. From $g$ on the expression is at most $r-g=p$. Thus $0\le\sigma\le p$ and $C_*\ge2g$.

**Test.** At $C=C_*$ match the clipped middle intervals and the following common intervals to distinct inserted dates.

| Common pair | Allowed inserted dates |
|---|---|
| Early rank $i$ | $[C+1,D+g+i]$ |
| Late rank $j$, $f_j\le C$ | $[D+Z_j,D+f_j]$ |
| Late rank $j$, $f_j>C$ | $[f_j,D]$ |

The test is necessary and sufficient. On success $C_*$ is the largest feasible cut. The cost after compression is $O(D\log D)$ with sorted counts and an earliest-deadline queue.

**Prefix proof.** For $C\ge2g$ put $s_C=|\{a\in A:a>C\}|$. Through $D+v$, $0\le v<C$, subtract from the $D+v-C$ slots the $D-C-s_C$ shifted late firsts, the early thirds with $g+i\le v$, and the $N_f(v)$ late anchors due. This leaves
$$
s_C+\min(v,g)+N_A(v)
$$
places for the $F(v)$ middle jobs due. Earlier prefixes ending before $D$ have no due jobs. For $v\ge C$ the expression is at least $r$, and at the row end total demand equals total capacity. Thus the prefix inequalities are equivalent to $s_C\ge\sigma$ when all intervals are nonempty. Every larger cut fails. At $C_*$ any empty clipped middle interval has its lower bound beyond the row and stays empty at smaller cuts.

**Interior proof.** Otherwise, a failed matching at $C_*$ gives an overloaded interval $[l,R]$ with $l>C_*+1$. Indeed a Hall violation for intervals has an overloaded consecutive component of the union of the affected neighborhoods. No early common job is counted. At a smaller cut $C'$ the new dates on the left are below $l$. Each counted middle job remains inside unless it becomes impossible, since its original lower bound was at least $l$. Counted late firsts with $f_j>C_*$ keep $[f_j,D]$, even for $C'<2g$. A counted late anchor can leave only when $C'<f_j\le C_*$. In that case its distinct old endpoint $D+f_j$ also disappears from the overloaded interval. Hence the number of lost jobs is at most the number of lost slots. Overload persists, including the case where the intersection becomes empty and a job has no slot. This excludes every smaller cut.

**An interior obstruction.** Take $r=30,D=210,m=1,V=H/2=316$ and
$$
(e_i)=((V+1)^2,(V+2)^2,(2D+1)^{r-2},H^{r-1}),
$$
where exponents mean multiplicity. This peeled strict instance has $b=2$. The individual intervals are nonempty but ranks two through four require $\{317\},[317,318],\{318\}$. They cannot all fit. Checking only each rank's ability to reach its second date misses this obstruction.

## 3. A smaller test and a one-move construction

Assume $b+2p\le r$. At $C=C_*$ it suffices to match the $J_i$ to distinct elements of
$$
S_C=(A\cap(C,D])\ \cup\ [D+1,D+C].
$$
Use the indices of this sorted list for an interval matching. Existence here means there is *some* joint assignment. An arbitrary middle assignment need not extend.

First normalize the shifted late firsts to $f_j>C$. Through the $i$th date $a$ of $A\cap(C,D]$, at most $a-C-i$ shifted firsts can occur by their lower bounds. Thus the $i$th other occupied date through $D$ was at most $a$. Move those occupants in order to the spare dates. Early thirds are legal throughout that range, and middle firsts only move later through $D$. This proves necessity. On the remaining slots the prefix test is unchanged from day $D$ onwards.

For sufficiency we impose stronger requirements that will pay for the repair. Let $P$ own the earliest retained outer second among deadlines strictly above $2D$, at compressed date $D+s$. Put
$$
Z'=\operatorname{sort}((Z\setminus\{h\})\cup\{s\}),\qquad
W_j=\max(Z_j,Z'_j).
$$
We have $W_j\le j+b$. To see this, through the last common partner after $D$ there are at most $b$ interruptions. At most $b-p$ are reservations after $D$ and at most $p$ are partners of reservations through $D$. Partners of later reservations follow every common partner by due order, and terminal pairs are later still. Thus $Z_j\le j+b$. Before $D+s$ at most $b-p$ outer firsts and at most $p-1$ outer seconds occur after $D$. Each earlier second belongs to a tie at $2D$ reserved through $D$, and at least one of the $p$ reservations is strictly positive in excess over $2D$. Therefore before offset $s$ the removal of $h$ leaves at most $b$ missing offsets. At and beyond $s$ the cumulative count does not decrease. This proves the bound for $Z'$ as well (if $s$ is beyond the last old offset, apply the preceding count at $s-1$).

Now impose $[D+W_j,D+f_j]$ for each unshifted late anchor. Shifted anchors already have offset $f_j\ge2g+j\ge W_j$. No right endpoint changes. The prefix counts still hold, since all intervals are nonempty for the common jobs and the middle test succeeds. Consider a nonprefix interval of the remaining slots. It contains no whole early-third interval. If it contains no whole late interval either, the middle matching suffices. Otherwise write its right end $D+c$ and let $a$ be the least positive offset in it. By increasing endpoints, the number of contained late intervals is
$$
N_f(c)-N_W(a-1)\le c-2g-(a-1-b).
$$
Here $N_W(a-1)\ge a-1-b$ follows from $W_j\le j+b$ and the presence of a contained late job. There are at least $c-a+1$ slots. The surplus is at least $2g-b\ge r$, enough even for all middle jobs. This proves the stronger joint matching.

**Release.** Start with this stronger assignment, using the original thirds except for the stolen date. Move $P$'s anchor to $H+r+P$ (here $P$ denotes its outer rank), and give it $H+k+1$ as third. If its compressed first exceeds $D$ keep its expanded first. Otherwise use the first $2D+1$ of the outer task at compressed day $D+1$.

* If $P$'s first was shifted, exchange these two firsts.
* If it was unshifted, give that first to an early common task whose third exceeds $D$, and give the latter third to the outer task at $2D+1$. Such an early third exists because $s_C\le p<g$.

These are the legal transfers of [Section 5](interleaved.md). The donor starts after $2D$ and reaches its new anchor with gap at most $D+2m+r+b-1<2D$. The sorted late anchors dominate $W$ and hence $Z'$, so the released date completes the matching immediately. This works even if a tied task owned an earlier outer second. No preparation or bridge is required for this chosen row.

## 4. A scalar criterion after peeling

Assume also $e_k\le T-3$, as holds after removing appendable single triples. The first compressed block ends at $D+u$ and includes $p+u$ outer tasks, with $1\le u<g$. The first $r+p+u$ exceptions cost at least
$$
\frac{(r+p+u)D}{2D+u}\ \ge\ \frac{r+p}{2}+\frac u3
$$
by $D\ge7r$. Each remaining exception costs at least $D/[3(D+r+m)]$. Thus $(g+m)D/[3(D+r+m)]\le g/2$, giving
$$
m(2D-3g)\le g(D+3r),\qquad m\le g.
$$

Keep $b+2p\le r$ and suppose
$$
e_2\ge\left\lceil\frac{H+r}{2}\right\rceil=D+K,\qquad
K=\left\lceil\frac{D+2m+r}{2}\right\rceil .
$$
Then existence is equivalent simply to $2D+h\le2e_1$ with the earliest eligible $h$ of Section 1.

Indeed $C_*\ge\lfloor gD/r\rfloor$. The common reservation target of rank $j$ in the first block is at most $\max(g+j,\lceil jD/M\rceil)$ by [the block budget](interleaved.md). For $j\le\lfloor gM/r\rfloor$ this equals $g+j$, leaving no earlier outer reservation. Also $b\ge p+1$ implies $3g\ge2r+1$. Consequently $\lfloor gD/r\rfloor\ge K$ (substituting $D=7r$ gives $2gD/r-D-2g-r\ge4$, and this difference increases with $D$).

Use middle offsets from $D$ given by
$$
u_1=\max(1,h-(e_1-D)),\qquad u_i=K-r+i\quad(2\le i\le r).
$$
The target for $h$ is at most $2m$ and there are at most $b$ missing offsets through the last common partner, with $N\ge5r$. Hence $h\le2m+b$. Under the scalar test $u_1\le\max(1,h/2)<K-r+2$. The other firsts and their next gaps are at most $D+K$. This gives distinct eligible slots of $S_C$, so Section 3 applies.

### Two retained pairs

In the strict $b=2$ case necessarily $p=u=1$ and $g=r-1$. Both retained deadlines are $2D+1$, since a tie at $2D$ would follow all common reservations, precluding strict interleaving. Put $L=D-2r$. The common targets $\max(g+j,\lceil jD/M\rceil)$ skip exactly
$$
A_1=D-\lceil M/r\rceil
$$
through $D$. Indeed at $j=M-i$ the row is $D-i-\min(1,\lfloor ir/M\rfloor)$. Outer ranks one and two take $A_1,D+1$. Their partner offsets after $D$ are $A_1-2g+2$ and $L+4$. The first ties in due date with the common reservation at $A_1+1$, which takes its partner first. The second is last in due order. In particular $Z$ contains $[2,3g+1]$ since $A_1-2g+2\ge3g+2$ for $D\ge7r$, and $Z_j\le j+2$.

For $r\ge4$ and the two extra hypotheses of this section,
$h=\max(2,2m+1-(e_1-D))$. The necessary and sufficient condition becomes
$$
\boxed{3e_1\ge H+1}.
$$
Necessity also follows by adding the three gaps to reach the earliest tail. Here the slot geometry makes this elementary bound sufficient.

## 5. Several forced early seconds at $b=2$

The following construction uses $m\le g$, without the bound on $e_2$. Choose $1\le n\le r-3$, put $s_1=e_1-D$, $B=\max(1,2m-s_1)$ and $a=\max(0,B-s_1)$. Suppose
$$
e_i\ge D+a+i\quad(1\le i\le n),\qquad
e_i\ge\max(2D-r+i,D+r+2m)\quad(n<i\le r).
$$
At $C=D$ assign middle triples
$$
(D+a+i,2D+B+i,H+i)\quad(i\le n),\qquad
(2D-r+i,H+i,H+k+i)\quad(i>n).
$$
For the first group $B-a\le s_1$ and $2m-B\le s_1$, giving both gap bounds. The stolen offsets $B+1,\ldots,B+n$ lie in $[2,3g+1]\subseteq Z$. The unused tails are $H+k+i$ for $i\le n$.

Assign the earliest $g$ remaining row offsets to the early common thirds in order, and the remaining $N=L+1$ offsets $x_j$ to late common anchors in order. The early offsets are at most $i+n\le i+g$. We have
$$
g+j\le x_j\le g+n+j\le2g+j\le f_j.
$$
Indeed the last $r-n$ middle firsts occupy the right end of the row. Since $a+n\le3g$, the last $n$ late offsets are $x_{N-n+i}=D-r+i$ for $1\le i\le n$. The original thirds fit since $Z_j\le j+2$.

For $i=1,\ldots,n$, take outer rank $i+1$. Retain its expanded first, replace its second and third with $H+r+i+1,H+k+i$, and release offset $L+2i+2$ above $2D$. For $i=1$ this is the last retained second. Later ones come from restored terminal pairs. Each donor starts at least at $2D+1$ and its new first gap is at most $D+2m+2r<2D$. Its last gap is $k-r-1$.

After $t$ releases, match the surviving $N-n$ original third offsets and the $t$ released offsets in order to the first $N-n+t$ late anchors. The surviving offsets at rank $j$ are at most $j+n+2\le j+g$. The released ones follow all of them and satisfy
$$
L+2i+2\le D-r+i=x_{N-n+i}.
$$
Thus exactly $n-t$ visits are missing. Through $H$ there are $3M+r+n+2(r+m)-t=H+n-t$ forced windows. Each release costs one relocation and drops deficiency by exactly one.

### An unbounded lower bound in this template

For any $n\ge1$ take $r=6n+6,D=7r,m=1$ and
$$
(e_i)=((D+n)^n,(2D+1)^{r-n+2},H^{r-1}).
$$
The exceptional cost is less than $n+(r-n+2)/2+(r-1)/3<r$. No round suffix can be peeled. Retaining fewer than $r+2$ exceptions leaves a first deadline at most $2D+1<3M+1$. Retaining at least $r+2$ would require the next deadline to reach at least $3(D+2)+1>H$. Exactly two outer pairs remain in the compression, with strict interleaving.

Since $2(D+n)<H+1$, all $n$ short tasks need second visits before **any** tail date, even if the tails are permuted. When all outer anchors are kept and each such second displaces a late common third, the prefix through $H$ forces deficiency at least $n$. The preceding construction has $B=1,a=0$ and attains $n$, then repairs it. This disproves a uniform one-displacement initialization lemma even on schedulable peeled instances. It leaves open how to choose more general starting anchors when the batch inequalities fail.

## 6. Reproduction

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_single_displacement_init.py
~~~

The checker uses the actual two-visit constructor. For 41 profiles it scans every cut, both tails and every tail-compatible stolen offset. For another 846 seeded and 45 targeted cases it scans every cut at the dominant date. It compares the largest successful cut as well as existence. The row solver is shared between the tests. The constructive checks separately replay the resulting dates, recompute Hall deficiency and verify complete words. The 19 tied cases with a different earliest donor exercise both the older two-step path and the new direct release. Batch checks include $n=1,\ldots,40$ on the family and 282 other parameter choices. The proofs above do not rely on these finite checks.
