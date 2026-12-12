# The exact threshold for thirteen visits

Let $C=131/150=5/6+1/25$ and $S=73/84$. The fourteen-visit theorem gives a closed thirteen-visit guarantee at $S$. Its only fourteen-visit obstruction at equality, $(3,4,4,28)$, admits thirteen visits. We prove that every instance below $C$ is feasible and that $(3,4,4,25)$ is the only obstruction at equality. [Fourteen-visit theorem](k_visits_14.md) · [Four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks)

## The shortest deadlines

We prove the classification by strong induction on the number of tasks. The empty instance is feasible. The only branch that uses the induction hypothesis is the two without a three or five.

With two threes, a five leaves tail density at most $1/150$. Repeat **ABC** for 13 rounds, then give each tail task a block of 13 days in deadline order. Task $j$ starts on day $40+13(j-1)\le150j$. Without a five, all remaining deadlines are at least six. Reserving two of every three days for the threes gives tail deadlines $\lfloor d/3\rfloor$ and density at most $4(C-2/3)=62/75<5/6$.

With a two and neither a three nor a five, reserve the odd days for the two. The other deadlines are four or at least six, so $d/\lfloor d/2\rfloor\le7/3$. The transformed instance has one fewer task and density at most $(7/3)(C-1/2)=196/225<C$. The induction hypothesis schedules it, since the exceptional instance has density exactly $C$.

Suppose next that a two and a five occur. In a periodic core word with the two on odd days, it finishes on day 25. Give the next 13 odd days to the shortest remaining task, the following 13 odd days to the second, and so on. Task $j$ gets its first visit on day $26j+1$ and its return gaps are two. If the tail has density at most $r$ with $27r\le1$, its $j$th deadline is at least $j/r\ge27j$.

* If six or seven occurs, put it and the five on the even days by repeating **ABAC**. The residual density is at most $C-\rho(2,5,7)=16/525<1/27$.
* Otherwise all remaining deadlines are at least eight. Reserve the five on days $2\bmod4$. Without an eleven, $d/\lfloor d/4\rfloor\le5$, so the virtual density on the multiples of four is at most $5(C-7/10)=13/15<S$.
* If eleven occurs, reserve it on days $4\bmod8$. The remaining density is at most $r=C-\rho(2,5,11)=68/825$. For deadlines $d\ge24$ the ratio $d/\lfloor d/8\rfloor$ is at most $31/3$, and $(31/3)r<S$. If instead the shortest remaining deadline $e$ is at most 22, it is at least $\lceil1/r\rceil=13$. Give it all multiples of eight. The word **ABACABAD** meets the four core deadlines, and $27(r-1/22)<1$ allows odd-day blocks.
* The only remaining case has $e=23$. Give it days $8\bmod16$ and put $r'=r-1/23=739/18975$. If the other deadlines are all at least 48, then $d/\lfloor d/16\rfloor\le21$ and $21r'<5/6$. Otherwise put the shortest further deadline $f$ on the multiples of sixteen. Here $26=\lceil1/r'\rceil\le f\le47$. The word **ABACABADABACABAE** meets the five core deadlines, and $27(r'-1/47)<1$ allows odd-day blocks.

A deadline of one already exceeds the density budget. For a two with a three or a three with two fours, apply the two exceptional-prefix constructions with $k=13$ and $b=25$. The latter has the unique candidate obstruction $(3,4,4,25)$. For exactly one three and at most one four, the verifier begins with the prefix $(3)$ and lower bound four. Once a four has been chosen, the next deadline is at least five. Its 6,778 records consist of 3,047 finite schedules, 2,531 splits, 620 finite schedules releasing a stream of slots and 580 periodic words. Each record is replayed against the exact remaining density budget. Tail reductions use $S$ for unrestricted instances, and the minimum-four and minimum-five cases at $C$ where specified. [Exceptional-prefix lemma](k_visits_14.md#two-exceptional-prefixes-for-every-quota-from-four-onwards) · [Certificate](../../scripts/sharp_threshold/k_visits_13_min3.json) · [Prefix checker](../../scripts/sharp_threshold/verify_k_visits_30.py)

## Minimum four

Let $P=17/20$, $r=C-P=7/300$, and let $H$ contain all deadlines at most 55. If the whole instance has density at most $P$, apply the perpetual minimum-four theorem.

Suppose $\rho(H)>P$. The $j$th deadline after $H$ is at least $\max(56,\lceil j/r\rceil)$. When $|H|\le4$, round robin finishes $H$ in at most 52 days. Consecutive blocks of thirteen meet all subsequent deadlines since the first starts by day 53, the second by day 66, and $1/r>13$. For $5\le |H|\le7$, schedule $H$ with auxiliary deadlines $(56,86)$. For $|H|=8$, use $(56,86,129)$. Assign the shortest tail tasks to these places, deleting unused letters and compacting. The first subsequent block starts by day 118 in the first case and 144 in the second, within $\lceil3/r\rceil=129$ and $\lceil4/r\rceil=172$, respectively. The verifier exhausts the sorted integer cores in these ranges. It checks first waits, consecutive gaps and thirteen visits per label in 9, 63, 298 and 642 finite words for sizes five through eight. [Finite and cyclic words](../../scripts/sharp_threshold/k_visits_13_four.json)

For $|H|\ge9$, the potential (the density with the last reciprocal omitted) is at most $U=C-1/55=1411/1650$. Fold the two largest periods $u\le v$ to $u/2$ until nine remain. Potential and maximum never increase, and the minimum stays four since $2U/9<1/4$. Tighten the ninth period to the eighth. The low-potential case up to $P$ follows from the first claim in the proof of Fujiwara et al.'s Lemma 12. Above $P$, use the folded-grid check for fifteen visits with limit 55 and potential cap $U$. The 534 cycles cover every tightened vector except possibly
$$
z=(4,9,21/2,11,13,13,13,13,13).
$$
The checker compares each letter's maximum cyclic $h$-step gap with $\lceil hp\rceil$ whenever $hp\le55$ for $h=1,2,4,8,16$. Alternating the letters' visits down the fold tree therefore serves every original integer deadline. The certificate includes projected cycles from the authors' MIT-licensed library. [Fold construction and grid proof](k_visits_15.md#minimum-four-at-15-visits) · [Fujiwara et al., Section 5](https://arxiv.org/html/2611.10624#S5) · [Scheduling library](https://github.com/grzegorz-gutowski/pinwheel_scheduling/tree/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_17_20)

If the ninth period before tightening $z$ exceeded 13, it was at least $53/4$, the next grid point. A checked cycle covers this relaxation. If it equalled 13, the half-integer entry implies a last fold occurred. Write $p$ for the period created in that fold. Its smaller parent $2p$ had to be at least every other surviving period, so $p\ge9$. The predecessor's potential was $\rho(z)-1/(2p)\ge31579/36036>U$, impossible. This proves perpetual feasibility of the bounded core.

If $\rho(H)\le P$ and the whole instance exceeds $P$, take the first prefix exceeding $P$, with last deadline $e\ge56$. Its preceding prefix is perpetual. The deadlines after $e$ are at least 56 and have total density at most $r$. Thus both perpetual-core cases leave a tail of density at most $r$, with an additional task $e$ only in this latter case.

Use the four-day opening from the fourteen-visit proof to give a deadline-four label at least two visits by day four. After its thirteen visits the first released occurrence is by day $4+4(13-2+1)=52$. Write the released dates $s_0,s_1,\ldots$ with gaps at most four. Give $e$ the even indices when present, and give the shortest tail task, of deadline $x$, the indices $1\bmod4$. Their first visits are by days 52 and 56 and their gaps at most eight and sixteen. [Opening-window argument](k_visits_14.md#minimum-four)

The slots $3\bmod4$ begin by day 64 with gaps at most sixteen. Every remaining deadline $d$ is at least $\lceil2/r\rceil=86$. Its virtual deadline $f=1+\lfloor(d-64)/16\rfloor$ gives first date at most $64+16(f-1)\le d$ and subsequent gaps at most $16f\le d$. Since $d\le16f+63$, if $x<120$ then $f\ge2$ and the virtual density is at most $(95/2)(r-1/120)=57/80$. If $x\ge120$ then $f\ge4$ and it is at most $(127/4)r=889/1200$. Both fit the previous closed guarantee $73/84$. This supplies thirteen visits on the remaining slots.

## Minimum five through twelve

Assume the minimum deadline is between five and twelve, and put $P=13/15$. At density at most $P$, Arisan's perpetual theorem applies. Above $P$, take the shortest sorted prefix $B=(D,e)$ of density greater than $P$. If $\rho(D)=P$, use $D$ as a perpetual core. Its remaining tail has density at most $C-P=1/150$. We may now assume $\rho(D)<P$.

If $e\le28$, the potential $\rho(B)-1/e$ is at most $C-1/28<17/20$. Lemmas 12 and 13 of Fujiwara et al. cover dimensions at least ten, and the first case of their proof of Lemma 12 covers dimension nine with minimum five or six. Round robin covers up to five tasks. In dimensions six through nine the verifier exhausts the remaining first-crossing vectors, testing the 1,018 cyclic words from the 15-visit certificate and four additional finite words for seven tasks. Each finite word gives 13 visits per task in 91 days. The $j$th remaining deadline is at least $150j$, so a block of 13 consecutive visits can start on day $92+13(j-1)$. [Potential lemmas](https://arxiv.org/html/2611.10624#S5) · [Periodic words](../../scripts/sharp_threshold/k_visits_15_min5.json) · [Finite certificates](../../scripts/sharp_threshold/k_visits_13_min5.json)

If $e>28$, enlarge one occurrence of $e$ until the resulting prefix has density at most $P$. At each threshold $12,14,\ldots,28$, the first fold removes that largest entry, producing the same folded vector from either prefix. A periodic schedule or splitting tree accepted at one of these stages therefore transfers to $B$. An absorption certificate exposes one of the five short prefixes already listed in the 15-visit proof. If the folded cell is still residual after the stage at 28, Appendix F.2 records that its small part is $(5,6,6,6,11)$. These entries are below $28/2$ and survive unchanged from the original input by Lemma B.1. This supplies the fifth short prefix directly, so the run need only be followed through stage 28. For each of the five prefixes, the verifier checks an entire absorption tree at cap $C$, using the closed 14-visit guarantee $73/84$ on the transformed instances. The 13 tree records consist of four finite words and nine filter reductions. This resolves the entire instance at absorption. All remaining cases give a perpetual core with tail density at most $1/150$. [Arisan, Lemma B.1 and Appendix F.2](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf) · [Fold transfer](k_visits_15.md#minimum-at-least-five)

For $5\le a\le12$, let $a$ be the minimum deadline and fix a shortest core task. The opening-window construction gives it $F=1+\lceil a(1-C)\rceil$ visits in the first $a$ days. Once it has its thirteen visits, its released days start by $a\max(2,15-F)\le144$ and have gaps at most twelve. The $j$th remaining deadline is at least $150j$. [Opening-window construction](k_visits_15.md#attaching-the-sparse-tail)

On a stream starting by $L$ with gaps at most $h\le L$, a deadline $d\ge L$ can use virtual deadline $1+\lfloor(d-L)/h\rfloor$. If all remaining deadlines are at least 200, their virtual density is at most $12(200/(200-144))/150<5/6$. Otherwise serve the shortest tail task on the even-indexed released days starting with index zero. Its first visit is by day 144 and its gaps are at most 24. The other labels have total density at most $r=1/150-1/200=1/600$. Their stream starts by day 156 with gaps at most 24, and their virtual density is at most $24r/(1-156r)<5/6$. In each case the perpetual $5/6$ theorem supplies the remaining visits. [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)

## A perpetual schedule when all deadlines are at least thirteen

Let the original integer deadlines have minimum at least thirteen and density at most $C$. With at most nine labels, round robin serves every task. Otherwise, repeatedly replace the two largest current periods $u\le v$ by $u/2$ until nine remain. These periods can be real. In the reverse operation the two children take alternate visits to their parent. A descendant at depth $j$ therefore receives one residue class among every $h=2^j$ visits to its root, and its original period is at least $hp$, where $p$ is that root's period. [Pair folding](https://arxiv.org/html/2611.10624#S5)

Write $V$ for the sum of all reciprocals except the largest period's reciprocal. After a fold the total density is the old $V+1/u$ and the new largest period is at most $u$. Thus $V$ never increases from its initial value at most $C$. Before every fold there are at least ten periods, so the nine or more non-largest periods each contribute at least $1/u$. In particular every generated period is at least $9/(2C)$.

Write $p_1\le\cdots\le p_9$ for the remaining periods. If $p_1\ge9$, each root can take every ninth day. Otherwise $p_1<9$ was generated, and the maximum at its creation was at most $2p_1$. Subsequent maxima never increase. If $u/2$ was produced by the last fold, then $u/2\ge p_1$, so the two necessary density inequalities are
$$
 \sum_{i=1}^8\frac1{p_i}\le C,\qquad
 \frac1{2p_1}+\sum_{i=2}^9\frac1{p_i}
 =\sum_{i=1}^9\frac1{p_i}-\frac1{2p_1}
 \le\sum_{i=1}^9\frac1{p_i}-\frac1u\le C.
$$
It suffices to cover this region with $9/(2C)\le p_1<9$ and $p_9\le2p_1$.

**Testing a calendar.** For each of its nine labels let $g_h$ bound the maximum cyclic distance between visits $h$ occurrences apart. For $h=1,2,4,8,16$, the condition $g_h\le\max(13,\lceil hp\rceil)$ suffices for every original leaf at that depth, since its integer deadline is at least both thirteen and $hp$. The extra condition $g_{32}\le32p$ suffices at every greater depth: for $h=32m$, concatenate $m$ intervals of 32 occurrences. Serving each leaf on its assigned residue class now gives a perpetual calendar and hence its first thirteen visits.

After removing dominated boxes, the certificate contains 52,949 cyclic words and 6,404 balanced trees. Its cycle library includes words derived from Fujiwara, Gutowski, Ouchi and Wolff's scheduling library. [Original cycles](https://github.com/grzegorz-gutowski/pinwheel_scheduling/tree/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_17_20) · [License](../../scripts/sharp_threshold/pinwheel_words_LICENSE.txt)

For a word the checker computes $g_h$ from the cyclic positions. A tree leaf of size $m$ runs $m$ labels in round robin, giving $g_h=hm$. An internal node assigns its two children complementary balanced streams of rates $u/v$ and $1-u/v$. For a child of rate $w$, a gap of $g$ child slots costs at most $\lceil g/w\rceil$ parent slots. Indeed the $j$th occurrence of a rational mechanical stream has position $\lceil(j+\alpha)/w\rceil$ for a fixed phase, up to an integer translation. The complementary stream has the same gap property at its own rate. Rational rates permit periodic calendars throughout the tree.

**Covering all periods.** Set $x_i=\lfloor32p_i\rfloor$. A witness gives an upward-closed box. For $h<32$ with $g_h>13$, its coordinate threshold is $\lfloor32(g_h-1)/h\rfloor+1$. At $h=32$ the threshold is $g_{32}$. Take the largest threshold for each label and sort the nine thresholds to match the ordered periods. A second direct check can split the labels at rank $r$ whenever $r/(x_1/32)+(9-r)/(x_{r+1}/32)\le1$. Each of the two balanced streams then rotates its group. Its $h$-step gaps are at most $\lceil hp_i\rceil$ at every depth.

The checker recomputes these boxes from the witnesses. It subdivides the sorted integer indices covering the whole region above. On an index box with upper bounds $y_i$, each reciprocal is greater than $32/(y_i+1)$. Rounding each such lower bound down to a multiple of $10^{-8}$ permits a box to be discarded whenever either necessary density sum exceeds $C$. The same test tightens one coordinate at a time using the sorted order. Every other box must be covered by a witness or by the two-group check, or be partitioned into two smaller integer boxes. An uncovered singleton fails the verification. [Gap calculation](../../scripts/sharp_threshold/verify_k_visits_13_large.py) · [Integer coverage checker](../../scripts/sharp_threshold/check_k_visits_13_grid.cpp)

## Endpoint and reproduction

Together the cases cover every integer deadline multiset of density at most $C$. The four-task criterion excludes $(3,4,4,25)$ at thirteen visits, so $\theta_{13}=131/150$. At twelve visits the same multiset is feasible since $25>b_{12}=24$. Truncating the other thirteen-visit schedules proves closed feasibility at $131/150$ for every $3\le k\le12$. In particular $131/150\le\theta_{12}\le7/8$, a gap of $1/600$. [Four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks)

Run the checker from the repository root with Python 3 and a C++17 compiler available as `c++`.

~~~sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_13.py
~~~

The command uses the Python and C++ standard libraries. It recomputes gaps from the stored witnesses, checks the finite cases, compiles the coverage checker in a temporary directory and exhausts the nine-period region. The mathematical inputs include the fourteen-visit theorem and the published perpetual-scheduling results cited above. The independent four-task checker also exhausts both $(3,4,4,25)$ and $(3,4,4,26)$ at thirteen visits. [Folded-period witnesses](../../scripts/sharp_threshold/k_visits_13_large.txt.gz) · [Independent boundary checker](../../scripts/sharp_threshold/verify_k_visits_sharp.py)
