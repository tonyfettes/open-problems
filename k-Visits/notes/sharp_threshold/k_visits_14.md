# The exact threshold for 14 visits

Let $C=73/84=5/6+1/28$. Every instance of density at most $C$ admits 14 visits, except for the multiset $(3,4,4,28)$. Hence $\theta_{14}=73/84$. The [15-visit theorem](k_visits_15.md) gives a closed 14-visit guarantee of $S=151/174$. Its sole exception for 15 visits, $(3,4,4,29)$, admits 14 visits. The difference $C-S$ is $1/812$.

## Two exceptional prefixes for every quota from four onwards

Fix $k\ge4$, let $b=2k-(k\bmod 2)$, and take either core $(2,3)$ or $(3,4,4)$ at total density at most $5/6+1/b$. The sorted tail deadlines $d_j$ satisfy $d_j\ge jb$ because the whole tail has density at most $1/b$. If $d_1=b$, there is only one tail task. The triple $(2,3,b)$ is feasible since $b\ge\lceil(3k+1)/2\rceil$. The instance $(3,4,4,b)$ is infeasible. [Three-task criterion](k_visits_theta.md) · [Four-task criterion and schedule](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks)

In every other nonempty tail $d_1\ge b+1$. It suffices to construct a schedule for the core with two extra tasks $X,Y$ of deadlines $b+1,2b$. For the core $(2,3)$, schedule it with $X$ using the three-task criterion and then append $k$ consecutive visits to $Y$. Its first day is $3k+1\le2b$.

For $(3,4,4)$ let $m=\lfloor k/2\rfloor$, $h=k-m$. Take the length-$b$ prefix $P=(ABCA)^m$ for even $k$ and $P=(AABC)^m A$ for odd $k$. Use the word
$$
P\ XBCYX\ (BCX)^{h-1} X^{m-1}Y^{k-1}.
$$
Inserting the first $Y$ after $XBC$ leaves the initial waits and the visits across the end of $P$ as in the four-task construction. Each affected later gap of $B,C,X$ increases from three to four. Task $A$ has already finished. The first $Y$ is on day $b+4$, its second is on day $4k+2$, and its remaining visits are consecutive. Both its initial wait and first return gap are at most $2b$ since $b\ge2k-1$ and $k\ge4$. If the tail has fewer than two tasks, drop the unused letters and compact.

Subsequent tail tasks each take $k$ consecutive days. For $j\ge3$, the first visit to task $j$ is by $(j+2)k+1\le jb\le d_j$. Indeed $3b\ge5k+1$ for even $k\ge4$ and for odd $k\ge5$, and $b\ge k$ propagates this inequality to all later ranks. This proves the claim for both exceptional prefixes at every such quota.

## Minimum two or two copies of three

A deadline of one exceeds $C$. The [short-core schedules for 15 visits](k_visits_15.md#smaller-minima-and-the-endpoint) also work at quota 14 with the following budgets. When appending complete blocks in deadline order to a core of $m$ tasks, a residual density $r$ with $(14m+1)r\le1$ suffices because the $j$th block begins by $14m+1+14(j-1)\le j/r$.

* With two threes, a five leaves only $1/420$ after $(3,3,5)$. Cycle **ABC**, keep 14 visits per label, compact and append the tail. Otherwise the remaining deadlines are at least six. Reserving two days in three for the threes gives a transformed density of at most $4(C-2/3)=17/21<5/6$.
* With a two and neither three nor five, put the two on odd days. On the even days the transformed deadline is $\lfloor d/2\rfloor$ and the transformed density is at most $(7/3)(C-1/2)=31/36<S$. For $(2,5,6)$ repeat **ABAC** and append blocks after the core, again with residual budget $1/420$. For $(2,5,7)$ repeat **ABAC** and use the odd days released after the first 14 visits to the two. Tail task $j$ starts by $28j+1$ and $29(C-\rho(2,5,7))<1$.
* In the remaining $(2,5)$ case, all other deadlines are at least eight. Reserve the odd days and the days $2\bmod4$ for the core. If eleven is absent, $d/\lfloor d/4\rfloor\le5$, giving transformed density at most $5(C-7/10)<S$. If eleven occurs, reserve days $4\bmod8$ for it. Let $r=C-\rho(2,5,11)$, so $\lceil1/r\rceil=13$. For a next deadline $e\in\{13,14,15\}$ use the core word **ABACABAD**, truncate, compact and append blocks using $57(r-1/e)\le1$. Otherwise $d\ge16$. Without 23 one has $d/\lfloor d/8\rfloor\le11$ and $11r<S$.
* If 23 occurs in the last case, reserve days $8\bmod16$ for it. Put $r'=r-1/23$, so $\lceil1/r'\rceil=29$. For a next deadline $e\in\{29,30,31\}$ use **ABACABADABACABAE**, then truncate and append blocks using $71(r'-1/e)\le1$. Otherwise $d\ge32$ and the remaining stream has density at most $(47/2)r'<5/6$.

## One three and at most one four

Reserve one day in three for the task of deadline three. Each remaining deadline $d$ becomes $f(d)=\lfloor2d/3\rfloor$ on the free days. If no four, five or seven occurs, all these virtual deadlines are at least four. For $d\ge16$ we have $f(d)\ge(2d-2)/3\ge5d/8$. Among the remaining possible smaller deadlines, only 10 and 13 have $d/f(d)>8/5$. Their excesses $1/f(d)-8/(5d)$ are $1/150$ and $1/520$ respectively. Thus the transformed density is at most
$$
(8/5)(C-1/3)+m_{10}/150+m_{13}/520
=6/7+m_{10}/150+m_{13}/520,
$$
where $m_d$ denotes multiplicity. In the absence of a ten there are at most six thirteens. One ten and at most two thirteens also fits the budget, since both $6/520$ and $1/150+2/520$ are below $C-6/7=1/84$. The minimum-four and minimum-five arguments below give a 14-visit schedule for all such transformed instances.

The remaining cases contain one of the five designated cores below. Remove the designated labels and sort all *other* deadlines. They may be smaller than a deadline in the designated core. For example, the $(3,7)$ certificate permits a six as its first remaining deadline.

| Designated deadlines | Minimum remaining deadline | Certificate nodes |
|---|---:|---:|
| $(3,4)$ | 5 | 1,060 |
| $(3,5)$ | 5 | 195 |
| $(3,7)$ | 6 | 2,133 |
| $(3,10,10)$ | 6 | 435 |
| $(3,10,13,13,13)$ | 6 | 25 |

The four case uses the hypothesis of at most one four. The five case may then assume there is no four. The remaining three cases may assume both four and five are absent. With no seven either, the rounding estimate proves feasibility unless at least two tens occur, or one ten and at least three thirteens occur. This proves that the table is exhaustive. Overlap between its classes is harmless.

At each of the 3,848 nodes the [verifier](../../scripts/sharp_threshold/verify_k_visits_14.py) recomputes the available density and uses the [prefix and free-slot checks](k_visits_30.md#exhausting-the-prefixes). A word with finite auxiliary tasks checks initial waits, gaps, exact visit counts and the first appended tail deadline. A periodic word or balanced filter can instead reserve the designated tasks and transform the other deadlines. A finite core word with vacancies uses the [finite free-slot bound](k_visits_below_30.md#minimum-deadline-of-three). The checker uses the previous closed guarantee $S$ for unrestricted transformed instances, and the independently proved guarantee $C$ below when the transformed minimum is at least four. It visits every possible next deadline through the last failure and checks that exactly the stored nodes are reachable. At density $C$ with no remaining budget it checks a finite word for the core. The [five trees](../../scripts/sharp_threshold/k_visits_14_min3.json) contain the witnesses used in this replay.

## Minimum four

Let $P=17/20$, $C=73/84$ and $r=C-P=2/105$. List the deadlines in increasing order and let $H$ be the sublist of all deadlines at most 59. If the total density is at most $P$, the perpetual minimum-four theorem supplies a schedule.

Suppose first that $\rho(H)>P$. Every tail task has deadline at least 60, and the $j$th tail deadline is at least $\lceil j/r\rceil$. If $|H|\le4$, fourteen round-robin cycles finish $H$ in at most 56 days. Append each tail task in a block of fourteen. The first block starts by day 57, the second by day 71, and the lower bounds on subsequent deadlines increase by at least fourteen each time.

For $5\le |H|\le8$, schedule $H$ with two auxiliary deadlines 60 and 105. The shortest tail tasks can take their places since $\lceil 2/r\rceil=105$. Delete spare auxiliary tasks and compact if there are fewer than two. Any further tail can be appended in successive blocks of fourteen, since the third begins by day 141 and $\lceil3/r\rceil=158$. In each of the 276 finite words for fifteen visits, retain the first fourteen visits per label and compact. One new word covers $(4,5,5,5,53,60,105)$.
$$
(AABCD)^7(BCDEF)^7(EFG)^7G^7.
$$
The verifier recomputes the first waits and return gaps and exhausts every sorted $H$ in the specified range. The resulting word counts in dimensions five through eight are 6, 21, 75 and 175. [Fifteen-visit certificate](../../scripts/sharp_threshold/k_visits_15_four.json)

For $|H|\ge9$, the potential of $H$ (its density minus the reciprocal of its largest deadline) is at most $C-1/59<151/174-1/64$. The [bounded-core proof for fifteen visits](k_visits_15.md#minimum-four-at-15-visits) uses only this potential bound, minimum four and maximum at most 64 in its folds and nine-dimensional grid. Its 506 periodic words and its low-potential theorem therefore give a perpetual schedule for $H$. The tail has density at most $r$.

If instead $\rho(H)\le P$ and the entire instance exceeds $P$, let $e$ be the final deadline of the shortest prefix exceeding $P$. Then $e\ge60$. The prefix preceding $e$ has a perpetual schedule. The tasks after $e$ have deadlines at least 60 and total density at most $r$. In both perpetual-core cases we attach this tail as follows, including the additional task $e$ only in the latter case.

Choose a core label $A$ of deadline four. In a four-day opening of the periodic calendar, keep a label's last opening occurrence if its first date after the opening exceeds its deadline measured from day zero. The [opening-window averaging argument](k_visits_15.md#attaching-the-sparse-tail) bounds the mean number of such labels by $4\rho(\mathrm{core})\le4C<4$. Choose a phase with at most three mandatory labels. One is $A$, so all slots except those kept for other labels may be assigned to $A$, giving at least two visits by day four. After fourteen visits to $A$, the first free original occurrence following this opening is by day $4+13\cdot4=56$. The gaps between subsequent occurrences are at most four. Denote these slots by $s_i$, indexed from zero, so $s_i\le56+4i$.

If $e$ is present give it the even slots. Give the shortest tail task of deadline $x$ the slots indexed by $1\bmod4$. The first visits are by days 56 and 60 respectively, and subsequent gaps are at most eight and sixteen. Every further deadline $d$ is at least $105$. On the slots indexed by $3\bmod4$, give it the largest dyadic period $p\le(d-52)/16$. In every phase the first date is at most $56+4(3+4(p-1))=52+16p\le d$, and the gaps are at most $16p$. Since $p>(d-52)/32$, for $x<150$ the total dyadic load is bounded above by
$$
32\frac{105}{105-52}\left(r-\frac1{150}\right)<1.
$$
For $x\ge150$, all remaining deadlines are at least 150, so the load is bounded by $32[150/(150-52)]r<1$. Assign disjoint phases in increasing order of dyadic periods, truncate to fourteen visits per task and compact.

## Minimum deadline at least five

Write $C=73/84$, $P=13/15$ and $\delta=C-P=1/420$. At density at most $P$, Arisan's perpetual theorem gives all 14 visits. Above $P$, let $B=(D,e)$ be the shortest sorted prefix of density greater than $P$. Here $e$ denotes its last deadline. If $\rho(D)=P$, use $D$ as a perpetual core. Its entire remaining tail has density at most $\delta$. Assume henceforth that $\rho(D)<P$. [Arisan, Theorem 1.3 and Appendix F.2](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf)

For $e\le48$, the potential of $B$ (its density with the largest deadline omitted) is at most $C-1/48<17/20$. Fujiwara et al.'s Lemmas 12 and 13 yield a perpetual schedule in dimensions at least ten. In dimension nine their proof of Lemma 12 also covers minimum five or six, since the minimum period belongs to $[4,20/3]$. Up to dimension five round robin suffices. For dimensions six through nine the verifier replays the 1,018 cyclic words from the 15-visit certificate and exhausts the remaining sorted first-crossing vectors. In dimension seven it can also use a finite 14-visit word for $(6,6,6,7,7,17,21)$. Every core that dominates this vector finishes in 98 days. Its $j$th tail deadline is at least $420j$, so the tail can follow in consecutive blocks starting on days $99+14(j-1)$. [Potential lemmas](https://arxiv.org/html/2611.10624#S5) · [Periodic words](../../scripts/sharp_threshold/k_visits_15_min5.json) · [New finite words](../../scripts/sharp_threshold/k_visits_14_min5.json)

For $e>48$, enlarge $e$ until $(D,e)$ has density at most $P$. At every level $12,14,\ldots,48$ of Arisan's minimum-five run, the first fold removes the largest entry. The original and enlarged prefixes therefore have identical folded vectors, even when the original maximum is repeated. A periodic word or splitting tree from the accepted run gives a perpetual schedule of $B$ by unfolding this common vector. The absorption cases expose one of the same five short prefixes in the original instance. The verifier replays their 15-visit trees with the new cap $C$ and the closed 14-visit guarantee $151/174$ for every transformed instance. The same filter records cover all sufficiently large next deadlines. Two finite leaves, $(5,5,6,6,9)$ and $(5,5,6,6,10)$, receive replacement words with auxiliary deadlines $(41,82)$ and $(28,56,84,112)$ respectively. At the other finite leaf the old word is truncated to 14 visits. The absorbing trees schedule the entire instance. In each remaining case we have a perpetual core and a tail of density at most $\delta$. [Transfer of the folded certificates](k_visits_15.md#minimum-at-least-five) · [Author's verification archive](https://doi.org/10.5281/zenodo.23406104)

### Randomly shifted deadline buckets

Let $a$ be the minimum deadline of the whole instance. For $a\ge122$ we schedule all tasks together. Choose $q>1$ and a shift $u$ uniformly in $[0,1)$. Use buckets $[t_j,qt_j)$ with $t_j=a q^{j-u}$ for $j\ge0$. A nonempty bucket with $n_j$ tasks receives service rate $(n_j+1)/t_j$. For a task of deadline $d$ in bucket $j$, the fractional part of $\log_q(d/a)+u$ is uniform. Thus $\mathbb E[d/t_j]=(q-1)/\log q$. The expected sum of the terms $1/t_j$ over all buckets, including empty ones, is $q/(a\log q)$. Consequently the expected total service rate is at most
$$
\frac{(q-1)C+q/a}{\log q}.
$$
For $q=8/7$ and $a\ge122$ the numerator is less than $2(1/15+1/(3\cdot15^3))<\log(8/7)$, using the series for $2\operatorname{atanh}(1/15)$. Some shift therefore has total rate below one. The existing bucket matching assigns distinct service dates. Rotating the labels of each bucket gives every task its 14 visits with initial wait and return gaps at most $\lceil t_j\rceil$, which meets every integer deadline in that bucket. [Integral service-date matching](k_visits_15.md#minimum-deadline-at-least-240)

### Releasing slots for a sparse tail

For $5\le a\le121$ choose a shortest core task $A$. Use a periodic calendar of the core and consider an opening window of $a$ days with a uniformly random phase. Let $N$ be the number of core labels for which the next visit after the window is later than their initial deadline. Keep the last occurrence of each such label in the window, and fill every other day there with $A$. Task $A$ is among the retained labels, so it receives $f=a-N+1$ visits. For a task of deadline $d$, a cyclic gap $g$ requires retention at $(g-d+a)_+\le ag/d$ of its $g$ cuts. Summing gives $\mathbb E N\le aC$. Let $x$ be the wait from the end of the window until the next $A$. Each return gap $g\le a$ contributes waits $1,\ldots,g$, hence $\mathbb E x\le(a+1)/2$. [Opening-window construction](k_visits_15.md#attaching-the-sparse-tail)

After 14 visits of $A$, its free dates beyond the window have gaps at most $a$. If $f\ge14$, the first free date is by $2a$. Otherwise it is by $a+x+(14-f)a=(14-a+N)a+x$. Choose a phase minimizing the latter expression. Linearity of expectation bounds the first free date for that phase by
$$
\max\left(2a,\ a\bigl(14-a+aC\bigr)+(a+1)/2\right)\le402.
$$

On a stream with first free date at most $L$ and gaps at most $h\le L$, give deadline $d\ge L$ the virtual deadline $\lfloor(d-L)/h\rfloor+1$. This bounds the original first visit by $d$ and all return gaps by $d$. If the smallest tail deadline is at least 640, take $(L,h)=(402,121)$. The virtual density is at most $121\,(640/(640-402))\delta<5/6$. Otherwise give the shortest tail task every other free date, starting with the first. Its first visit is by 402 and its gaps are at most 242, within its deadline of at least 420. The remaining tasks have total density at most $r=\delta-1/640$. Their stream has $(L,h)=(523,242)$ and their deadlines are at least $1/r>L$. Their virtual density is at most $242r/(1-523r)<5/6$. In both cases apply the perpetual $5/6$ theorem on the indicated stream, keep the first 14 visits to each task, and compact. [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)

## Endpoint and reproduction

The cases exhaust every positive integer deadline multiset of density at most $C$. The exceptional multiset $(3,4,4,28)$ has density exactly $C$, so the threshold equals $C$ and equality has this unique obstruction up to reordering. Since $28>b_{13}=25$, the obstruction itself admits 13 visits. Keeping the first 13 visits from each other schedule therefore gives a closed density guarantee $73/84$ for every smaller quota. The resulting interval at $k=13$ is $[73/84,131/150]$, of width $3/700$.

From the repository root run

~~~sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_14.py
~~~

The local replay uses Python's standard library. The mathematical proof also uses the [previous closed guarantee](k_visits_15.md), the [four-task obstruction](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks), and the perpetual scheduling theorems and folded certificates cited above. The [independent four-task checker](../../scripts/sharp_threshold/verify_k_visits_sharp.py) exhausts both $(3,4,4,28)$ and $(3,4,4,29)$ at 14 visits.
