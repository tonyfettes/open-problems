# The exact threshold for twelve visits

Set $C=7/8=5/6+1/24$ and $S=131/150$. Every integer deadline multiset of density strictly below $C$ admits twelve visits per task. At equality the only infeasible multiset, up to reordering, is $(3,4,4,24)$. Thus $\theta_{12}=7/8$. The [thirteen-visit theorem](k_visits_13.md) already gives a closed twelve-visit guarantee at $S$, since its endpoint obstruction $(3,4,4,25)$ admits twelve visits. We close the remaining $C-S=1/600$.

The cases are organized by the minimum deadline $a$. For $5\le a\le12$, the proof uses a bounded periodic scheduling theorem for deadlines from 11 through 132. For $a\ge13$ the nine-period certificate from the preceding proof applies to a prefix whose density can exceed $S$. In both cases a perpetual core releases dates once its shortest task finishes twelve visits.

## The shortest deadlines

The empty instance is feasible, and a deadline of one exceeds the cap. Use strong induction on the number of tasks. For two threes with a five, the word **ABC** repeated twelve times finishes the core on day 36. The remaining density is at most $1/120$, so consecutive 12-day blocks meet every tail deadline. Without a five the remaining deadlines are at least six, since two threes and a four already exceed the cap. Reserve two of every three days for the threes. On the multiples of three the other tasks have transformed density is at most $4(C-2/3)=5/6$, the closed perpetual bound.

For a two without three or five, use the even days for the other labels. For $d=4$ or $d\ge6$, the ratio $d/\lfloor d/2\rfloor$ is at most $7/3$, with equality only at seven. The transformed density is strictly less than $(7/3)(C-1/2)=C$ because equality would require $7(3/8)=21/8$ tasks of deadline seven. Apply the induction hypothesis to the smaller instance.

For a two and five, place the two on odd days and the five on days $2\bmod4$. After the two's twelfth visit on day 23, its odd days can be used in 12-slot blocks in increasing tail deadline order. Tail task $j$ starts on day $24j+1\le25j$ and has return gaps of two. This works whenever its tail budget $r$ satisfies $25r\le1$.

* If six or seven occurs, give it the remaining even days by repeating **ABAC**. The remaining budget is at most $9/280<1/25$.
* Without six, seven or eleven, $d/\lfloor d/4\rfloor\le5$ for every other deadline, with equality only at 10 and 15. The transformed density is strictly below $5(C-7/10)=C$ because the density of tens and fifteens is an integer multiple of $1/30$, and $7/40$ lies strictly between $5/30$ and $6/30$. Apply induction.
* If eleven occurs, reserve days $4\bmod8$ for it and let $r=37/440$. If all subsequent deadlines are at least 24, then $d/\lfloor d/8\rfloor\le31/3$ and $(31/3)r=1147/1320<S$. For a shortest remaining deadline $e$ from 12 through 22 use **ABACABAD** and odd-day blocks, since $25(r-1/22)=85/88<1$. No smaller $e$ is possible.
* If $e=23$, give it days $8\bmod16$. Put $r'=411/10120$. If all subsequent deadlines are at least 48, then $d/\lfloor d/16\rfloor\le21$ and $21r'=8631/10120<S$. Otherwise the next deadline lies between 25 and 47. Schedule it on the multiples of sixteen by repeating **ABACABADABACABAE**. The inequality $25(r'-1/47)<1$ permits odd-day blocks.

For the prefixes $(2,3)$ and $(3,4,4)$, the [general two-prefix construction](k_visits_14.md#two-exceptional-prefixes-for-every-quota-from-four-onwards) gives the complete classification with $b=24$. Only $(3,4,4,24)$ fails in these branches.

For exactly one three and at most one four, the single-three tree covers 5,954 sorted prefixes, comprising 2,792 finite words, 2,313 balanced filters, 457 finite calendars with vacancies, and 392 periodic calendars. The bounds for transformed instances are $S$ without a minimum restriction and $C$ for minimum four or greater. Of the 5,954 records, 3,119 are reconstructed from the thirteen-visit tree and 2,835 are supplied separately. A representative new leaf $(3,7,10,17,17,19,21,21,32)$ is served by the 17-day cycle **ABCADEABFACGABHAI**. [Twelve-visit corrections](../../scripts/sharp_threshold/k_visits_12_min3_delta.json) · [Inheritance and replay](../../scripts/sharp_threshold/verify_k_visits_12_three.py)

## Minimum four

Put $P=17/20$ and let $H$ contain the deadlines at most 51. The perpetual minimum-four theorem handles total density at most $P$. If $\rho(H)>P$, the remaining density is strictly below $C-P=1/40$. Thus the $j$th remaining deadline is at least $\max(52,40j+1)$. For $|H|\le4$, twelve round-robin passes finish $H$ in at most 48 days. Append the tail in blocks of twelve, starting by day 49 for the first task and day 61 for the second. For $5\le |H|\le8$, the finite words schedule $H$ together with auxiliary deadlines 52 and 81. Assign them to the two shortest tail tasks, deleting unused letters and compacting when necessary. After the two auxiliary tasks, the first appended block starts by day $(8+2)12+1=121$, the lower bound on the third tail deadline. Later blocks start twelve days apart while the deadline bounds increase by forty. The verifier checks initial waits, return gaps and all visit counts in 9, 49, 155 and 469 finite words for sizes five through eight, and exhausts every sorted core in the density range. [Finite words and five new cycles](../../scripts/sharp_threshold/k_visits_12_four.json)

For $|H|\ge9$, the potential (density omitting the last reciprocal) is at most $U=C-1/51=349/408$. Fold the two largest periods down to nine tasks, preserving minimum four since $2U/9<1/4$, and tighten the ninth period to the eighth. The first claim in the proof of Fujiwara et al.'s Lemma 12 covers potential at most $P$. For larger potentials the verifier replays the bounded grid with limit 51 and cap $U$. It reuses the 534 thirteen-visit cycles and adds five cycles. Their power-of-two gap bounds lift to the integer descendants as in the thirteen-visit proof. Some finite words derive from the same authors' MIT-licensed schedule library. [Folded-grid argument](k_visits_13.md#minimum-four) · [Lemma 12](https://arxiv.org/html/2611.10624#S5) · [Scheduling library](https://github.com/grzegorz-gutowski/pinwheel_scheduling/tree/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_17_20)

The only tightened vector requiring a separate check is again $z=(4,9,21/2,11,13,13,13,13,13)$. If its original ninth period exceeds 13, it is at least $27/2$, the next point of the grid with numerator at most 51. This relaxation is covered by a checked cycle. If the ninth period is 13, the half-integer entry forces a last fold. Its output $p$ satisfies $2p\ge13$, hence $p\ge9$ among these entries. The predecessor would have potential $\rho(z)-1/(2p)\ge31579/36036>U$. This proves that $H$ is perpetual.

If $\rho(H)\le P$ and the whole instance exceeds $P$, take the first prefix exceeding $P$ and write $e$ for its last deadline. Then $e\ge52$, the preceding prefix is perpetual, and the tail after $e$ has density below $1/40$. In both perpetual-core cases we thus have a sparse tail with all deadlines at least 52, and the task $e$ is needed only in this last case.

In a four-day opening, give a shortest core task at least two visits as in the thirteen-visit proof. Its first released occurrence after twelve visits is by day $4+4(12-2+1)=48$, and successive released dates are at most four days apart. Index them from zero. Give the even indices to $e$ when present and indices $1\bmod4$ to the shortest tail task of deadline $x$. Their first visits are by days 48 and 52, with gaps at most eight and sixteen. [Opening-window construction](k_visits_13.md#minimum-four)

The remaining stream starts by day 60 and has gaps at most sixteen. Every remaining deadline $d$ is at least 81. Its virtual deadline $f=1+\lfloor(d-60)/16\rfloor$ gives first date at most $60+16(f-1)\le d$ and return gaps at most $16f\le d$. Since $d\le16f+59$, if $x<120$ then $f\ge2$ and the transformed density is at most $(91/2)(1/40-1/120)=91/120$. If $x\ge120$, then $f\ge4$ and the bound is $(123/4)/40=123/160$. Both are below $5/6$, so the perpetual theorem supplies the remaining visits. [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)

## Minimum deadline from five through twelve

At density at most $P=13/15$, Arisan's minimum-five perpetual theorem applies. Otherwise let $B=(D,e)$ be the shortest sorted prefix with density greater than $P$. If $\rho(D)=P$, use $D$ as a perpetual core with remaining tail density at most $C-P=1/120$. Assume henceforth $\rho(D)<P$.

For $e\le28$ the potential of $B$ is at most $C-1/28<17/20$. Fujiwara et al.'s potential lemmas again cover dimensions at least ten and dimension nine with minimum five or six. Round robin covers at most five tasks. For the remaining dimensions the verifier replays the 1,018 periodic words from the preceding proof and shortens its four seven-task finite words to twelve visits. Two first-crossing vectors escape these words, $(6,6,7,7,7,15,22)$ and $(6,6,7,7,7,17,19)$. One new word covers both. Every finite seven-task core finishes on day 84. The $j$th tail deadline is at least $120j$, so it can receive twelve consecutive visits beginning on day $85+12(j-1)$. [Potential lemmas](https://arxiv.org/html/2611.10624#S5) · [Preceding minimum-five proof](k_visits_13.md) · [Twelve-visit certificates](../../scripts/sharp_threshold/k_visits_12_min5.json)

For $e>28$, enlarge $e$ until the resulting prefix has density at most $P$. Both prefixes have identical folds through Arisan's stage 28. A periodic witness gives a perpetual core. An absorption record, or a cell still residual at stage 28, exposes one of the five short prefixes from the thirteen-visit proof. In particular, every stage-28 residual has small part $(5,6,6,6,11)$. The verifier rechecks each entire absorption tree at $C=7/8$. The thirteen records comprise ten balanced filters using the closed twelve-visit bound $131/150$ and three finite words. The one auxiliary task has deadline 60 at $(5,5,6,6,8)$. Absorption settles the full input. Each unresolved case now has a perpetual core and a tail of density at most $1/120$. [Arisan, Appendix F.2](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf) · [Fold transfer](k_visits_13.md)

### A periodic core with deadlines from 11 through 132

Every integer instance with minimum at least 11, maximum at most 132, and density at most $7/8$ admits a periodic schedule, with no restriction on the number of tasks. Up to nine tasks round robin suffices. For a larger instance, repeatedly replace its two largest periods $u\le v$ by $u/2$, until nine remain. The initial potential $V=\rho-1/\max_i d_i$ is at most $U=7/8-1/132=229/264$. A fold gives density $V+1/u$ and a new maximum at most $u$, so the potential cannot increase.

Write $p_1\le\dots\le p_9$ for the folded periods. If $p_1\ge9$, round robin at the root unfolds as usual. Otherwise $p_1<9<11$, so a fold produced it. The successive newly produced periods are nonincreasing, hence the final fold produced a copy of $p_1$. Immediately beforehand the second-largest period was $2p_1$. The nine entries other than the largest were all at most $2p_1$, hence $9/(2p_1)\le U$. The final maximum is at most $2p_1<18$. The two necessary potential inequalities are
$$
\sum_{i=1}^8\frac1{p_i}\le U,\qquad
\frac1{2p_1}+\sum_{i=2}^9\frac1{p_i}\le U.
$$
The second is the potential immediately before the final fold. Every folded period equals an original integer divided by a power of two, by following the smaller child at each fold. Also, a descendant at depth $j$ has original deadline at least $2^jp_1$. Since $32p_1>132$, only depths zero through four occur. Thus $x_i=16p_i$ are integers. An admissible coordinate has $hx_i/16$ equal to an integer from 11 through 132 for at least one $h\in\{1,2,4,8,16\}$.

Compute each label's maximum $h$-step gap $g_h$ from a cycle or balanced tree as in the [thirteen-visit proof](k_visits_13.md). An original descendant assigned every $h$th occurrence has deadline at least $\max(11,\lceil hp_i\rceil)$, and no descendant at that depth is possible if $hp_i>132$. For $g_h>11$ both alternatives are covered when $hp_i>\min(132,g_h-1)$. Thus a label's sufficient grid coordinate is the maximum of zero and $\lfloor16\min(132,g_h-1)/h\rfloor+1$ over these gaps. The checker recomputes the nine coordinates from each record and sorts them to match the ordered folded periods. It checks the full admissible grid under the two potential inequalities, using either a covering record or two balanced round-robin groups. The C++ checker rounds each reciprocal down at scale $10^8$ before excluding a box on potential grounds, so every excluded box violates a necessary inequality. The complete replay visits 2,020,301 parameter boxes. Alternating at every fold recovers all original tasks.

The checker reuses the thirteen-visit records after recomputing their thresholds for this grid. The supplement adds 2,915 cycles and 541 balanced trees. [Bounded checker](../../scripts/sharp_threshold/verify_k_visits_12_mid.py) · [Additional records](../../scripts/sharp_threshold/k_visits_12_bounded.txt.gz)

### Attaching the tail

Write $B$ for the perpetual core just obtained. Its remaining deadlines are in nondecreasing order and their density is at most $r=1/120$. An empty tail needs no extension. Choose a core task with shortest deadline $a$. The opening-window argument gives it at least $F=1+\lceil a(1-C)\rceil$ visits in the first $a$ days. Once it has received twelve visits, its subsequent dates $s_0,s_1,\ldots$ are free, with first date at most $L=a\max(2,14-F)$ and gaps at most $a$. In particular $L\le110$ for $5\le a\le10$ and $L\le132$ for $11\le a\le12$. [Opening-window proof](k_visits_14.md#releasing-slots-for-a-sparse-tail)

On any stream with first date at most $\ell$ and gaps at most $h\le\ell$, a deadline $d\ge\ell$ may use the virtual deadline $v_d=1+\lfloor(d-\ell)/h\rfloor$. Its first visit then occurs by $\ell+(v_d-1)h\le d$, and its return gaps are at most $hv_d\le d$. When every $d\ge t>\ell$, the virtual density is at most $ht/(t-\ell)$ times the original density, since $1/v_d\le h/(d-\ell)$. We use the perpetual $5/6$ theorem on these virtual deadlines. [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)

Let $x$ be the shortest tail deadline, so $x\ge120$.

* If $x\ge180$, use all released dates with $(\ell,h)=(132,12)$. The virtual density is at most $12\cdot180r/(180-132)=3/8$.
* If $L\le x<180$, give $x$ the dates $s_0,s_2,\ldots$. Its first visit is by $L\le x$ and its return gaps are at most 24. The other tasks have total density at most $r-1/180=1/360$, so each deadline is at least 360. On $s_1,s_3,\ldots$ use $(\ell,h)=(144,24)$. The virtual density is at most $24/(360-144)=1/9$.
* If $x<L$, then $120\le x<L\le132$ forces $a=11$ or $12$. All deadlines of $B$ precede $x$ in sorted order. Thus the entire core $B$ together with $x$ has deadlines in $[11,132]$ and density at most $C$. The bounded theorem above gives this enlarged core a periodic schedule. Its shortest deadline is still $a$, so it again releases a stream with $(\ell,h)=(132,12)$. The remaining tail has density at most $r-1/132=1/1320$. Its virtual density is at most $12/(1320-132)=1/99$.

All three bounds are below $5/6$. Retain the first twelve visits to each task and close unused slots.

## Minimum deadline at least thirteen

Write $C=7/8$, $P=131/150$ and $C-P=1/600$. The preceding nine-task certificate gives a perpetual schedule whenever the minimum deadline is at least thirteen and the **potential** is at most $P$. The potential omits one largest deadline. Indeed each largest-pair fold preserves the potential upper bound. In the nine-root proof the two inequalities follow from the potential bound after and immediately before the last fold. The bound $p_1\ge9/(2P)$ on a newly created period uses the same pre-fold potential bound. These are the only density hypotheses used by the grid certificate. If there are at most nine original tasks, round robin suffices. [Nine-root proof and certificate](k_visits_13.md)

For example, if all deadlines lie in $[13,600]$, density at most $7/8$ gives potential at most $7/8-1/600=P$, so the entire instance is periodic. In general, if the full density exceeds $P$, let $B=(D,e)$ be the shortest sorted prefix that does so. Its potential is $\rho(D)\le P$, hence $B$ has a perpetual schedule. The remaining tail has density at most $1/600$. Inputs of density at most $P$ already have a perpetual schedule.

For minimum deadline $a\ge135$, the shifted bucket construction schedules the whole input directly. Give a bucket of $n$ labels $12n$ service dates and rotate the labels on them. The matching and gap bound from the fourteen-visit proof hold for this quota as soon as the total rate is at most one. Choose $q=8/7$. The expected total rate is less than one since
$$
(q-1)C+q/135=1/8+8/945
<2(1/15+1/(3\cdot15^3))<\log(8/7).
$$
For $13\le a\le134$, apply the opening-window construction to a shortest task in the periodic calendar of $B$. The first released date is at most
$$
\max\{2a,\ a(12-a+aC)+(a+1)/2\}
=\max\{2a,\ 313-(a-50)^2/8\}\le313.
$$
Later released dates have gaps at most $a\le134$. Each tail deadline $d$ is at least 600. Give it the virtual deadline $v_d=1+\lfloor(d-313)/134\rfloor$. A virtual first visit meets the original deadline because its date is at most $313+134(v_d-1)\le d$. A virtual return also meets it since $134v_d\le d-313+134\le d$. Finally
$$
\sum_d\frac1{v_d}\le \sum_d\frac{134}{d-313}
\le \frac{134}{1-313/600}\sum_d\frac1d
\le\frac{134}{287}<\frac56.
$$
Kawamura's theorem schedules the virtual tail. Keeping twelve visits per task and compacting gives the required finite calendar. [Opening window and bucket matching](k_visits_14.md#randomly-shifted-deadline-buckets)

## Endpoint and reproduction

The cases exhaust every instance of density at most $7/8$. The four-task criterion gives feasibility of $(3,4,4,M)$ exactly when $M>b_k=2k-(k\bmod2)$. Taking $k=12$ and $M=24$ gives the matching obstruction. At eleven visits $b_{11}=21<24$, so this same multiset is feasible. Truncating every other twelve-visit schedule gives a closed guarantee at $7/8$ for all smaller quotas. In particular $7/8\le\theta_{11}\le5/6+1/21=37/42$, of width $1/168$. [Four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks)

Run these commands from the repository root with Python 3 and a C++17 compiler available as `c++`.

~~~sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_13.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_12.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_sharp.py
~~~

The first command replays the preceding theorem, including the unbounded nine-period certificate used for minimum thirteen. The second replays the new finite words, prefix trees and bounded periodic certificate. The third independently exhausts the four-task family at both sides of the deadline boundary for every quota from two through nineteen, including $(3,4,4,24)$ and $(3,4,4,25)$ for twelve visits. [Twelve-visit checker](../../scripts/sharp_threshold/verify_k_visits_12.py) · [Four-task checker](../../scripts/sharp_threshold/verify_k_visits_sharp.py)
