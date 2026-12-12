# The exact threshold for eleven visits

Write $C=37/42$. Every positive integer deadline multiset of density at most $C$ admits an eleven-visit schedule, except $(3,4,4,21)$ up to reordering. Hence $\theta_{11}=37/42$.

Truncating the [twelve-visit schedules](k_visits_12.md) gives feasibility at every density up to and including $S=7/8$, because the twelve-visit exception $(3,4,4,24)$ itself admits eleven visits. The new density interval has width $C-S=1/168$. As before, we combine finite reductions with Kawamura's $5/6$ theorem, Fujiwara et al.'s $17/20$ theorem for minimum four, and Arisan's $13/15$ theorem for minimum five, keeping the first eleven visits to each task and compacting idle days. [Kawamura](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf) · [Fujiwara et al.](https://arxiv.org/html/2611.10624#S1) · [Arisan](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf)

## Shortest deadlines

A deadline of one exceeds $C$. Suppose next that two threes occur. With a five, the core $(3,3,5)$ has density $13/15$, **ABC** repeated eleven times finishes on day 33, and $(3\cdot11+1)(C-13/15)=17/35\le1$ schedules the tail in consecutive eleven-day blocks. Without a five, $2/3+1/4>C$ forces every remaining deadline to be at least six. Reserving two days in every three for the threes leaves virtual deadlines $\lfloor d/3\rfloor$ of density at most $4(C-2/3)=6/7<S$.

Suppose the minimum is two and there is no three. We induct on the number of tasks at fixed quota eleven.

* Without a five, put the two on odd days. Since $1/2+3/7>C$, at most two sevens occur. On the even days every $d\in\{4,6\}\cup[8,\infty)$ satisfies $d/\lfloor d/2\rfloor\le9/4$, with equality only at $d=9$, whereas each seven contributes $1/3-(9/4)/7=1/84$ beyond that ratio. With $m_7\in\{0,1,2\}$ sevens, the even-day density is at most $(9/4)(C-1/2)+m_7/84=(72+m_7)/84$. For $m_7\le1$ this is at most $73/84<S$. For $m_7=2$ equality with $74/84=C$ would require the remaining budget $C-1/2-2/7=2/21$ to consist entirely of nines, impossible since $9\cdot(2/21)\notin\mathbb{Z}$. Thus the reduced multiset has strictly smaller density on fewer tasks.
* With a five and $e\in\{6,7\}$, cycle **ABAC** with the two on odd days. After day 21 the released odd days serve successive eleven-visit tail blocks because $23(C-\rho(2,5,e))\le92/105\le1$.
* With a five and none of $6,7,10,11$, reserve odd days for the two and $2\bmod4$ for the five, leaving multiples of four and budget $19/105$. For $d\ge8$ outside $\{10,11,15\}$ we have $d/\lfloor d/4\rfloor\le19/4$, giving $(19/4)(19/105)=361/420<S$, while each fifteen adds $1/3-(19/4)/15=1/60$. With no fifteen the bound is below $S$; with one fifteen it is $92/105<C$, handled by induction. With two fifteens the core $(2,5,15,15)$ leaves $r_{15}=1/21$, so further deadlines start at $21$. For $e\in\{21,22,23\}$ cycle **ABACABADABAE** and use released odd days via $23(r_{15}-1/e)\le1$. When all further deadlines are at least $24$, **ABACABADABA\*** leaves multiples of twelve with virtual density at most $(35/2)r_{15}=5/6$.
* With $(2,5,10)$, reserve $4\bmod8$ for the ten. The remaining budget $r_{10}=17/210$ forces next deadlines at least $13$. For $e\in[13,23]$ use **ABACABAD** and released odd days via $23(r_{10}-1/e)\le181/210\le1$; from $24$ onward multiples of eight give $(31/3)r_{10}=527/630<S$.
* With $(2,5,11)$ and no ten, the remaining budget $r_{11}=104/1155$ forces next deadlines at least $12$. For $e\in[12,21]$ use **ABACABAD** and released odd days. Retiring each label of $(2,5,11)$ after eleven visits in **ABACABA\*** produces a finite-core free stream whose exact cutoff at backend $S$ is $22$, covering all remaining deadlines from $23$ onward. At $e=22$ the core $(2,5,11,22)$ leaves $r_{22}=103/2310$ (next deadline at least $23$), and retiring eleven visits per label from **ABACABADABACABA\*** has cutoff $22<23$.

With a single three and at most one four, the checker reconstructs inherited witnesses from the thirteen- and twelve-visit trees by truncating finite words and finite-core streams to eleven visits, and applies **26,224** replacement records. The replayed tree has **27,750** reachable nodes: 12,761 balanced splits, 11,773 finite words, 2,951 finite-core streams and 265 periodic words, using $S$ on general streams and $C$ on minimum-four and minimum-five subproblems as their branches close below. [Single-three checker](../../scripts/sharp_threshold/verify_k_visits_11_three.py) · [Delta certificate](../../scripts/sharp_threshold/k_visits_11_min3_delta.json)

For the exceptional prefixes $(2,3)$ and $(3,4,4)$, $b=b_{11}=21$ leaves endpoint budget $1/21$. The odd-quota two-prefix argument applies because $21\ge\lceil34/2\rceil$, $34\le42$, and $56\le63$, while the explicit 89-letter schedule handles $(3,4,4,22,42)$. Only $(3,4,4,21)$ fails. [Two-prefix construction](k_visits_14.md#two-exceptional-prefixes-for-every-quota-from-four-onwards) · [Four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks)

## Minimum deadline of four

Set $P=17/20$ and $r=C-P=13/420$, and let $H$ be the sorted prefix of deadlines at most $47$. Inputs of density at most $P$ are scheduled perpetually by Fujiwara et al.'s theorem.

When $\rho(H)>P$, the strict crossing bounds tail deadline $j$ by $\lfloor420j/13\rfloor+1$, giving $33,65,97,130,\ldots$ together with $d_j\ge48$. Up to four tasks in $H$ finish by round robin within $44$ days, after which eleven-day blocks start by $45+11(j-1)\le d_j$. For $5\le|H|\le6$ the certificate checks **9** and **32** finite words with auxiliary deadlines $(48,65)$, finishing by day $88$ so the third tail block starts by $89\le97$. For $7\le|H|\le8$ it checks **93** and **160** finite words with auxiliary deadlines $(48,65,97)$, finishing by day $121$ so the fourth tail block starts by $122\le130$, and $11<1/r$ handles all later blocks.

For $|H|\ge9$, largest-pair folding to nine periods on $G=\{a/2^s\ge4:4\le a\le47,\ 0\le s\le4\}$ preserves potential at most $U=C-1/47=1697/1974$. Lemma 12 of Fujiwara et al. covers potentials at most $P$. Over $(P,U]$ the checker combines the 576 nine-letter cycles from thirteen and twelve visits with **215** new cycles. Tightening the ninth period to match the eighth leaves **140** non-integer points $z=(p_1,\ldots,p_8,p_8)$ uncovered at equality. None can arise with ninth period equal to $p_8$: at least one fold occurred because $z$ is non-integer, and the final fold produced some entry $p_{\mathrm{new}}\in z$ with $2p_{\mathrm{new}}\ge p_8$, so the predecessor potential was at least $\sum_{p\in z}1/p-1/(2\min\{p\in z:2p\ge p_8\})>U$. Replacing the last entry by the next element of $G$ above $p_8$ is covered by the checked cycles. [Minimum-four checker](../../scripts/sharp_threshold/verify_k_visits_11_four.py) · [Minimum-four certificate](../../scripts/sharp_threshold/k_visits_11_four.json)

When $\rho(H)\le P$, take the shortest prefix exceeding $P$; its last task $e\ge48$ follows a perpetual core of minimum four, and the remaining tail has density below $r$. In both perpetual-core cases, a four-day opening window ($4C<4$) gives a deadline-four task at least two visits in $[1,4]$, so after eleven visits its released dates $s_0,s_1,\ldots$ satisfy $s_0\le44$ with gaps at most $4$. Assign $e$ (when present) indices $0\bmod8$, and assign the shortest tail task $x\ge48$ slot $s_1$ followed by indices $4\bmod8$ (first visit by $48$, gaps at most $32$). Further tail tasks have deadlines at least $65$ and use $\{s_i:i\ge2,\ i\not\equiv0\pmod4\}$, which starts by $52$ with gaps at most $8$. Virtual deadlines $1+\lfloor(d-52)/8\rfloor$ are at least $2$ from $65$ and at least $7$ from $105$, bounding virtual density by $(67/2)(r-1/105)=201/280<5/6$ when $x<105$ and by $(115/7)r=299/588<5/6$ when $x\ge105$.

## Minimum deadlines from five through twelve

Set $P=13/15$ and $r=C-P=1/70$. At density at most $P$ Arisan's theorem gives a perpetual schedule. Otherwise let $B=(D,e)$ be the shortest sorted prefix exceeding $P$; if $\rho(D)=P$, use $D$ as the perpetual core with tail budget $r$, and assume $\rho(D)<P$ below.

For $e\le28$, potential is at most $C-1/28<17/20$. Lemmas 12 and 13 cover dimensions at least ten and dimension nine with minimum five or six; round robin covers up to five tasks. In dimensions six through nine the checker adds **2**, **9**, **12**, and **0** periodic words to the 1,018 inherited cycles, making every bounded first-crossing core periodic. For $e>28$, fold transfer through Arisan's stage 28 either yields a periodic core or exposes one of the five absorption roots, rechecked across **28** records (24 balanced splits at backend $S$ and 4 finite words). [Minimum-five checker](../../scripts/sharp_threshold/verify_k_visits_11_five.py) · [Minimum-five certificate](../../scripts/sharp_threshold/k_visits_11_min5.json)

### Bounded periodic cores for minimum seven through twelve

Every integer instance of density at most $C$ with deadlines in $[7,83]$ and minimum in $\{7,8\}$, in $[9,99]$ and minimum in $\{9,10\}$, or in $[11,119]$ and minimum in $\{11,12\}$ admits a periodic schedule (combined with $[13,278]$ below, every integer instance of density at most $C$ on any of those three intervals is periodic). Up to seven tasks (or up to nine when the minimum is at least nine) round robin suffices; eight-task instances in $[7,83]$ with minimum seven are verified directly against the 286 eight-letter cycles. For nine or more tasks, the corresponding potential bounds are $U=C-1/83=3029/3486$, $C-1/99=1205/1386$, and $C-1/119=623/714$. Fold largest pairs until nine periods $p_1\le\dots\le p_9$ remain. If $p_1\ge9$, round robin unfolds; if $p_1\ge4$ and $\sum_{i=1}^81/p_i\le17/20$, Lemma 12 applies.

In all remaining cases $\sum_{i=1}^81/p_i>17/20$ and $p_1<9$. When no fold occurred (possible only in $[7,83]$), $\sum_{i=1}^91/p_i\le C$ forces $1/p_9<C-17/20=13/420$, hence $p_9\ge33>2p_1$. When at least one fold occurred and the final fold created $p_r\ge p_1$, pre-fold potential satisfies $\frac1{2p_1}+\sum_{i=2}^9\frac1{p_i}\le\sum_{i=1}^9\frac1{p_i}-\frac1{2p_r}\le U$. Whenever $p_9>2p_1$, $p_1<9$ was never folded and so $p_1\in\{7,8\}$ is an original integer; tightening $p_9$ to $\tilde p_9=2p_1\in\{14,16\}\subset[7,83]$ preserves $\sum_{i=1}^81/p_i\le U$ and gives $\frac1{2p_1}+\sum_{i=2}^8\frac1{p_i}+\frac1{\tilde p_9}=\sum_{i=1}^8\frac1{p_i}\le U$. On each band $[m,M]$ with minimum deadline $a\in\{m,m+1\}$, if a copy of $a$ is never folded then $p_i=a$ survives (even after tightening $p_9$), whereas if $a$ is folded at some step then all remaining nine or more periods after that step are at most $a\le m+1$; thus every reachable vector satisfies $p_9\le m+1$ or contains $m$ or $m+1$. Moreover $p_1>9/(2U)>5.15$ implies $32p_1>119$, restricting leaves to depths zero through four ($x_i=16p_i\in\mathbb{Z}$). On $[m,M]$, a depth-zero leaf ($h=1$) can exist only when $p_i$ is an integer at least $m$ ($16\mid x_i$ and $x_i\ge16m$). For each witness label the C++ checker records both its depth-$1..4$ threshold $b_2$ and its depth-zero threshold $b_1$ (clamped at $18\cdot16$), enforcing $b_1$ on a coordinate interval only when that interval contains a multiple of $16$ at least $16m$, and pruning boxes failing the minimum-deadline condition or having ceiling-rounded potential at most $17/20$.

Every cell of $[11,119]$ and all but **3** cells of $[7,83]$ and **14** cells of $[9,99]$ are covered directly at nine periods. Each of the 17 remaining cells has $p_1=11/2<p_2$ and $p_9=11=2p_1<14$, so no tightening occurred and $(11,v)\mapsto11/2$ was uniquely the final fold from a ten-period predecessor $Q_{10}(v)=(p_2,\ldots,p_9,11,v)$ with $v\ge11$ on the dyadic grid of $[m,M]$. Either $Q_{10}(v)$ consists of original integers of density at most $C$, or an earlier fold $(2q_\star,w_\star)\mapsto q_\star\in Q_{10}(v)$ satisfied $v\le2q_\star\le M$ and pre-fold potential $\sum_{q\in Q_{10}(v)}1/q-1/(2q_\star)\le U$. Across all 17 cells, **9** ten-letter cyclic words cover all 237 predecessors $Q_{10}(v)$ meeting this necessary condition, and alternating at the remaining folds recovers a periodic schedule.

### Attaching the tail

From a periodic core $B$ of shortest deadline $a\in[5,12]$, the opening-window bound $L(a)=\min\bigl(a\max(2,13-F),\ \max(2a,\lfloor a(11-a+aC)+(a+1)/2\rfloor)\bigr)$ gives $L(a)\le66$ for $a\in\{5,6\}$, $L(a)\le84$ for $a\in\{7,8\}$, $L(a)\le100$ for $a\in\{9,10\}$, and $L(a)\le120$ for $a\in\{11,12\}$, with gaps at most $a$.

* For $a\in\{5,6\}$, $L(a)\le66\le70$. Giving tail task $j$ ($x_j\ge70j$) consecutive blocks of eleven released slots starts block $j$ by $66+66(j-1)=66j\le x_j$ with gaps at most $6$.
* For $7\le a\le12$, $L(a)\le120$ and gaps are at most $12$. Let $x_1\ge70$ be the shortest tail deadline.
  * If $x_1\ge180$, virtual deadlines on $(120,12)$ have density at most $12\cdot180r/(180-120)=18/35<5/6$.
  * If $L(a)\le x_1<180$, give $x_1$ released indices $0\bmod5$ (first date at most $L(a)\le x_1$, gaps at most $60\le70$). When the second tail deadline satisfies $x_2\ge240$ (or is absent), the surviving stream $\{i\ge1:i\not\equiv0\pmod5\}$ has $(\ell,h)=(132,24)$ and virtual density at most $24\cdot240(r-1/180)/(240-132)=88/189<5/6$. When $x_2<240$ ($x_2\ge140$), give $x_2$ indices $1\bmod5$ (first date at most $132\le140$, gaps at most $60$); further deadlines are at least $\lceil(r-1/180-1/240)^{-1}\rceil=220$ and use $\{i\ge2:i\not\equiv0,1\pmod5\}$ with $(\ell,h)=(144,36)$, giving virtual density at most $36\cdot220(23/5040)/(220-144)=253/532<5/6$.
  * If $70\le x_1<L(a)$, then $B\cup\{x_1\}$ lies in $[7,83]$ when $a\in\{7,8\}$, in $[9,99]$ when $a\in\{9,10\}$, and in $[11,119]$ when $a\in\{11,12\}$, so the bounded theorem above gives $B\cup\{x_1\}$ a periodic schedule. The remaining tail has density at most $r-1/119=1/170$, deadlines at least $170$, and virtual density on $(120,12)$ at most $12\cdot170(1/170)/(170-120)=6/25<5/6$.

## Minimum deadline at least thirteen

For minimum deadline $a\ge147$, randomly shifted deadline buckets $[t_j,qt_j)$ with $q=9/8$ schedule the entire input directly, since
$$
(q-1)C+q/147=\frac{277}{2352}<\frac{1736}{14739}=2\left(\frac1{17}+\frac1{3\cdot17^3}\right)<\log(9/8).
$$

For $13\le a\le146$, the grid checker establishes four additional nine-period theorems alongside the [thirteen-visit unbounded grid](k_visits_13.md) at potential $131/150$:

1. **Bounded $[13,278]$** (`grid = 32`, potential $U=C-1/278=2561/2919$, since $64p_1>278$ restricts leaves to depths zero through five).
2. **Bounded $[33,650]$** (`grid = 64`, potential $U=C-1/650=11981/13650$, since $128p_1>650$ restricts leaves to depths zero through six).
3. **Unbounded $[66,\infty)$** (`grid = 32`, potential $U=7/8$, leaving tail budget $C-7/8=1/168$).
4. **Unbounded $[118,\infty)$** (`grid = 32`, potential $U=4049/4620$, leaving tail budget $C-4049/4620=1/220$).

Accordingly, let $M=278$ for $13\le a\le32$ and $M=650$ for $33\le a\le146$, and let $P_a$ be $131/150$ on $[13,65]$, $7/8$ on $[66,117]$, and $4049/4620$ on $[118,146]$, with spare budget $\delta_a=C-P_a$. If the full instance exceeds $P_a$ and all deadlines at most $M$ already exceed $P_a$, the bounded theorem gives that prefix a periodic schedule and every tail task exceeds $M$. Otherwise the shortest sorted prefix exceeding $P_a$ has potential at most $P_a$ (so the unbounded theorem makes it periodic) and last deadline above $M$, again forcing every tail deadline above $M$ with tail density below $\delta_a$.

On the periodic core, the opening window releases a stream of gaps at most $a$ starting by
$$
L(a)=\min\Bigl(L_{\mathrm{det}}(a),\ \max\bigl(2a,\ \lfloor a(11-a+aC)+(a+1)/2\rfloor\bigr)\Bigr),
$$
where $F=1+\lceil a(1-C)\rceil$ and $L_{\mathrm{det}}(a)=a$ when $F\ge12$ (an eleventh-plus free slot already lies inside $[1,a]$) and $a\max(2,13-F)$ otherwise. Fixing a modulus $m$ with $ma\le M+1$, peeling $p<m$ shortest tail tasks onto residue classes $0,1,\ldots,p-1\pmod m$ gives the $r$th peeled task first visit by $L(a)+(r-1)a$ and return gaps at most $ma$, while the surviving classes $\{p,\ldots,m-1\}+km$ assign each remaining deadline $d$ virtual deadline
$$
v_d=\min\left(1+\left\lfloor\frac{\lfloor(d-L(a)-pa)/a\rfloor(m-p)}{m}\right\rfloor,\ \left\lfloor\frac{\lfloor d/a\rfloor(m-p)-p(m-p-1)}{m}\right\rfloor\right).
$$
Indeed $(v_d-1)$ steps from index $p$ advance raw stream indices by at most $m(v_d-1)/(m-p)$, bounding the first visit by $d$, and any $v_d$ surviving steps advance raw indices by at most $(mv_d+p(m-p-1))/(m-p)$, bounding every return gap by $d$. For each $13\le a\le146$ the top-level checker verifies an explicit modulus $m\le15$ and rational cutoff sequence keeping the virtual tail density at most $S$, where the closed eleven-visit theorem applies. Across all seven bounded and unbounded grids, the supplemental certificate adds **30,594** nine-letter cycles, **500** balanced trees, and **9** ten-letter pre-fold cycles to the thirteen- and twelve-visit libraries. [Grid checker](../../scripts/sharp_threshold/verify_k_visits_11_mid.py) · [Supplemental witnesses](../../scripts/sharp_threshold/k_visits_11_bounded.txt.gz)

## Endpoint and reproduction

The cases above cover every positive integer deadline multiset of density at most $37/42$. By the four-task criterion, $(3,4,4,21)$ is infeasible for eleven visits and feasible for ten visits since $21>b_{10}=20$. Truncating all other eleven-visit schedules establishes closed feasibility at $37/42$ for every $3\le k\le10$, narrowing the ten-visit threshold interval to $37/42\le\theta_{10}\le53/60$ of width $1/420$.

Run these commands from the repository root with Python 3 and a C++17 compiler available as `c++`.

~~~sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_13.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_12.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_11.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_sharp.py
~~~

The first two commands replay the thirteen- and twelve-visit theorems and their periodic certificates. The third checks the new rational reductions, finite words, single-three delta tree, minimum-four and minimum-five certificates, and all seven nine-period grid checks for eleven visits. The fourth independently exhausts $(3,4,4,21)$ and $(3,4,4,22)$ at quota eleven. [Eleven-visit checker](../../scripts/sharp_threshold/verify_k_visits_11.py) · [Four-task checker](../../scripts/sharp_threshold/verify_k_visits_sharp.py)
