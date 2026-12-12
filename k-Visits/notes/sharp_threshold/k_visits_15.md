# The exact threshold for 15 visits

Put $C=151/174=5/6+1/29$. Every instance of density less than $C$ admits 15 visits. At density $C$ the only infeasible multiset is $(3,4,4,29)$. Together with the [result for 16 or more visits](k_visits_below_30.md), this establishes the sharp formula for every $k\ge15$.

We use the closed 15-visit guarantee $83/96$ from the 16-visit result. Its unique exception for 16 visits, $(3,4,4,32)$, admits 15 visits since $32>29$. We also use the perpetual guarantees $5/6$ for general instances, $17/20$ for minimum four, and $13/15$ for minimum five. The argument for minimum five uses the **structure of Arisan's checked proof** in addition to the numerical bound. [Four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks) · [Kawamura](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf) · [Fujiwara et al.](https://arxiv.org/html/2611.10624#S5) · [Arisan, Theorem 1.3 and Appendices A–F](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf)

## Minimum at least five

Let $P=13/15$. If the total density is at most $P$, truncate the perpetual schedule. Otherwise let $B$ be the shortest sorted prefix whose density exceeds $P$, let $e$ be its last deadline and let $D$ be the prefix obtained by removing that last task. When $\rho(D)=P$, use $D$ as a perpetual core. Its whole tail, including $e$, has density at most $C-P=1/870$. In the remaining cases $\rho(D)<P$.

**A bounded last deadline.** If $e\le48$ and $|B|\ge10$, its potential (sum of reciprocals except for the last task) is at most $C-1/48<17/20$. Since its minimum is at least five, Fujiwara et al.'s Lemmas 12 and 13 give a perpetual schedule of $B$. With at most five tasks round robin works. For six through nine tasks the verifier covers all sorted integer prefixes with last deadline at most 48 that first exceed $P$ at their last task, up to total density $C$. It recomputes cyclic gaps from 12, 56, 274 and 676 words respectively. These schedules give a perpetual core $B$. [Potential lemmas](https://arxiv.org/html/2611.10624#S5) · [Cycle and absorption certificates](../../scripts/sharp_threshold/k_visits_15_min5.json)

**A larger last deadline.** Suppose $e>48$. Replace this one occurrence of $e$ by a finite integer $M\ge e$ large enough that $\rho(D)+1/M\le P$. Arisan's accepted run for minimum five classifies $(D,M)$ at levels $\theta=12,14,\ldots,48$. At **every** such level its fold equals the fold of $B=(D,e)$. Indeed the largest entry exceeds $\theta$ in both lists. The first operation deletes it and either halves the next entry or inserts $\theta$ if there is no further entry greater than $\theta$. Everything after that first deletion is identical. This also works when $e$ ties the preceding deadline. [Arisan, Lemmas A.8 and B.1 and Appendix F.2](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf)

If the accepted cell uses a periodic word or a splitting tree, it gives a schedule for the common folded vector. The folded density test also holds because the vector is identical. Unfolding gives a perpetual schedule of $B$. If the cell uses absorption, its small entries are actual entries of $(D,M)$ below $\theta/2$. They are also the same sorted prefix of the original instance. Appendix F.2 lists exactly seven absorption prefixes. The following five roots cover them all, since the two longer prefixes append 22 or 23 to $(5,6,6,6,11)$.
$$
 (5,5,6,6),\quad (6,6,7,7,7),\quad (6,7,7,7,7),\quad
 (5,6,6,6,10),\quad(5,6,6,6,11).
$$
For each root the local verifier schedules the **entire original instance** of density at most $C$, with an arbitrary sorted tail. Four roots each use a single balanced-filter record. The first uses five records. This checks the increased budget directly. In all other cases above we have a perpetual core and a tail of density at most $1/870$.

### Attaching the sparse tail

An infinite feasible calendar on finitely many integer-deadline tasks has a periodic feasible calendar because its finite vector of times since last visit must repeat. Let $a$ be the minimum deadline and take $5\le a<240$. Fix a task $A$ of deadline $a$. We first select a phase of a periodic core calendar and replace some of its first $a$ days by visits to $A$.

For each task $i$, write $x_i$ for the wait from the end of those $a$ days to its next scheduled visit. If $a+x_i>d_i$, retain its last visit within those $a$ days. Such a visit exists and bridges to the next one, since their gap is at most $d_i$. If $a+x_i\le d_i$, all its initial visits may be removed. Any retained visit meets its initial deadline because $a\le d_i$. In a cyclic return gap $g\le d_i$, exactly $(g-d_i+a)_+$ of the $g$ possible cuts require this retention. This number is at most $ag/d_i$. Averaging over all cuts, the number of labels requiring retention has mean at most $a\rho(\mathrm{core})\le aC$. Label $A$ always requires retention. Thus at some cut we can fill all other available days with $A$, giving at least
$$
F=1+\lceil a(1-C)\rceil
$$
visits to $A$ within the first $a$ days. Later core visits continue in their original order.

After the first 15 visits to $A$, use its available occurrences after the initial window for the tail. Their gaps are at most $a$, and their first date is at most $L=a\max(2,17-F)$. If the window already contains 15 visits, the next original visit is by day $2a$. Otherwise at most $16-F$ further visits are needed to reach the first free one. For a tail deadline $d\ge870$ use the transformed deadline $f(d)=\lfloor(d-L)/a\rfloor+1$. The first visit is by $L+(f(d)-1)a\le d$ and a later gap is at most $af(d)\le d$ since $L\ge a$. The verifier finds $L\le480$ throughout this range. Since $f(d)>(d-L)/a$, the transformed tail density is at most $a/(870-L)\le239/390<5/6$. Apply the perpetual theorem, truncate each task and compact.

### Minimum deadline at least 240

A direct construction covers the whole instance. In buckets $[t,qt)$ with $t=240q^j$, $j\ge0$, $q=13/12$, let $n$ be the number of tasks in a nonempty bucket and assign it rate $w=(n+1)/t$. The sum of rates is at most
$$
qC+\sum_{j\ge0}\frac1{240q^j}
=qC+\frac{13}{240}=\frac{20761}{20880}<1.
$$
Give the bucket $15n$ unit services. Its $j$th service can use any day from $\lfloor(j-1)/w\rfloor+1$ through $\lceil j/w\rceil$. A fractional matching exists by filling each service at rate $w$ over its interval $[(j-1)/w,j/w)$, intersected with unit days. Every service gets one unit and the total load on any day is at most one. Bipartite matching integrality gives distinct days. Within a bucket, sort its assigned days. Exchanging inversions preserves feasibility because both ends of the service windows are nondecreasing. Rotate the $n$ labels through these days. Each first visit is by $\lceil n/w\rceil$, and visits $n$ services apart differ by at most $\lceil(n+1)/w\rceil=\lceil t\rceil$. Both bounds meet the integer deadlines in that bucket.

## Minimum four at 15 visits

Put $C=151/174$, $P=17/20$, and $r=C-P=31/1740$. For a sorted instance with minimum four and density at most $C$, let $H$ consist of all tasks with deadlines at most 64. If the entire instance has density at most $P$, apply the perpetual theorem. Otherwise use the following cases.

**If $H$ exceeds $P$.** Every subsequent task has deadline at least 65 and their total density is smaller than $r$. When $H$ has at most four tasks, round robin finishes it in at most 60 days. Consecutive 15-visit blocks meet the tail deadlines. The first starts by day 61 and the $j$th for $j\ge2$ by $61+15(j-1)\le\lceil j/r\rceil$. For $5\le |H|\le8$ the certificate supplies a finite word for $H$ together with two auxiliary tasks of deadlines 65 and 113. The two shortest tail tasks can use those places because $\lceil2/r\rceil=113$. Delete surplus auxiliary tasks when the tail is shorter. The first later block starts by day 151, within $\lceil3/r\rceil=169$, and $1/r>15$ handles subsequent blocks. The verifier covers every sorted $H$ with $P<\rho(H)\le C$ by its finite words, checking initial waits, return gaps and quotas. The numbers of words in dimensions 5 through 8 are 5, 21, 75 and 175.

For $|H|\ge9$ the bounded-core lemma below gives a perpetual schedule. Use its deadline-four task to serve the remaining tail by the released-slot construction below.

**If $H$ has density at most $P$.** Take the shortest prefix exceeding $P$. Its final task, of deadline $e$, has $e\ge65$. The preceding prefix has a perpetual schedule by the minimum-four theorem. The tail after $e$ has density less than $r$ and its deadlines are at least 65. Use the released-slot construction with the additional task $e$.

**Released slots.** Orient the perpetual schedule with a four on day 1. Its spare occurrences after the first 15 have dates $s_i\le61+4i$, indexed from zero, and gaps at most four. Give the additional task $e$ the even slots when it is present. Give the shortest tail task of deadline $x$ slots indexed $1\bmod4$. Its first date is at most 65, and its gaps at most 16. If there are more tasks, every such deadline $d$ is at least $\lceil2/r\rceil=113$. On slots indexed $3\bmod4$, assign it a dyadic period $p$, the largest power of two at most $(d-57)/16$. This is at least one. Any phase gives first date at most $57+16p\le d$ and subsequent gaps at most $16p$. Since $p>(d-57)/32$, when $x<150$ the total dyadic load is bounded by $32(113/56)(r-1/150)<1$. When $x\ge150$, it is bounded by $32(150/93)r<1$. Assign disjoint phases in increasing dyadic order and keep the first 15 visits to each label.

**Bounded-core lemma.** Every integer instance of dimension at least nine, minimum four, maximum at most 64 and density at most $C$ has a perpetual schedule. Its potential (omit the last reciprocal) is at most $U=C-1/64$. Repeatedly combine the last two periods $u\le v$ into $u/2$ and reorder until nine tasks remain. To see that potential never increases, observe that the sum of all densities changes by $1/u-1/v$ and the new smallest density is at least $1/u$. The minimum period stays four because with $m\ge10$ tasks, $1/u\le U/(m-1)$ and $2U/9<1/4$. The maximum period never increases. Every folded period belongs to $G=\{a/2^h:4\le a\le64,\ a\in\mathbb{Z},\ 0\le h\le4,\ a/2^h\ge4\}$. Every merged task had period at least half the new maximum immediately after its creation. Thus every final period strictly less than half the final maximum is an original integer period.

Tighten the ninth period to the eighth without changing the potential. Calling their common value $M$, the condition that periods smaller than $M/2$ are integers still holds. If the potential is at most $P$, the first claim in the proof of Fujiwara et al.'s Lemma 12 applies to this real nine-task instance with minimum four. Alternating at each merge recovers the original deadlines. [Fujiwara et al., Section 5](https://arxiv.org/html/2611.10624#S5)

For potentials in $(P,U]$ the certificate handles the finite grid directly. In a candidate nine-letter cycle let $g_t$ be a letter's maximum cyclic distance to its $t$th subsequent occurrence. To support a folded period $p$, require $g_t\le\lceil tp\rceil$ for every $t\in\{1,2,4,8,16\}$ with $tp\le64$. A leaf at depth $j$ in the unfolding receives every $2^j$th visit to the letter, and its integer deadline is at least $2^jp$ and at most 64. The test therefore suffices for every such leaf. Larger periods preserve all the tests, so the tightening of the ninth period is safe. Equivalently $16p$ must strictly exceed $\max_t (16/t)\min(64,g_t-1)$, giving a sortable threshold per letter. The verifier recomputes the thresholds from 506 cycles and exhausts the ordered grid. It fixes $M$ and bounds the next $j$ unfixed densities by the available budget after reserving $1/M$ for each later position. It prunes a branch if one checked cycle works over the entire remaining box. All potentials are evaluated in integer multiples of $1/\operatorname{lcm}(1,\ldots,64,174)$.

The certificate includes projected cycles from the authors' [MIT-licensed scheduling library](https://github.com/grzegorz-gutowski/pinwheel_scheduling/tree/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_17_20).

## Smaller minima and the endpoint

A deadline of one exceeds the cap. With one three and at most one four, the [3,814-node certificate](../../scripts/sharp_threshold/k_visits_15_min3.json) uses the finite $83/96$ bound and the perpetual minimum-five bound. The checker recomputes each cutoff, branches on every possible next deadline through the last failure, and verifies finite words with their initial waits and return gaps. This is the [same classification argument](k_visits_below_30.md#minimum-deadline-of-three) as for the preceding quotas. With two threes, the additional deadline five is now possible. The core $(3,3,5)$ has density $13/15$ and is scheduled by cycling **ABC**. After its 45 visits the tail of density at most $1/870$ can be appended in successive blocks of 15 in deadline order. Otherwise all further deadlines are at least six. Giving one day in three to the tail transforms each deadline into $\lfloor d/3\rfloor$ and leaves density at most $4(C-2/3)\le5/6$.

For minimum two without a three, the following estimates include the new boundary cases. In each use of consecutive blocks the $j$th tail deadline is at least $j/r$ for tail budget $r$.

* Without a five, use odd days for the two and schedule the other tasks on the even days. The transformed density is at most $(C-1/2)7/3<83/96$.
* The new core $(2,5,6)$ again has density $13/15$. Repeat **ABAC**, keep 15 visits per task, compact the core to 45 days and append the tail as for $(3,3,5)$. For $(2,5,7)$ the same word releases the odd days after the two retires, giving tail task $j$ its first visit on day $30j+1$. The bound $31(C-\rho(2,5,7))\le1$ suffices.
* With a five and neither six nor seven, reserve odd days for the two and days $2\bmod4$ for the five. Without an eleven all other deadlines are at least eight and $d/\lfloor d/4\rfloor\le5$, yielding density below $83/96$.
* With an eleven use days $4\bmod8$ for it. Write $r=C-\rho(2,5,11)$. Since $13r<1$, the remaining deadlines start at fourteen. If $e=14$ or $15$ is present, finish $(2,5,11,e)$ using **ABACABAD** and append the tail using $61(r-1/e)\le1$. Otherwise all remaining deadlines are at least sixteen. If 23 is absent, $d/\lfloor d/8\rfloor\le11$, and $11r<83/96$. If 23 occurs, give it days $8\bmod16$. The remaining budget $r'=r-1/23$ satisfies $29r'<1$. For $e=30$ or $31$, give that task the multiples of sixteen, truncate and compact the core, then append the tail using $76(r'-1/e)\le1$. Otherwise $d\ge32$ and $d/\lfloor d/16\rfloor\le47/2$, giving transformed density below $5/6$.

For $(2,3)$ and $(3,4,4)$, the [finite-prefix proof](k_visits_below_30.md#remaining-minima-and-the-endpoint) applies with $b=29$. Its three required inequalities are $29\ge\lceil46/2\rceil$, $47/58\le5/6$, and $1/29-1/46\le5/306$. It schedules every tail within the budget $1/29$ except the singleton deadline 29 after $(3,4,4)$. The [four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks) proves that exception infeasible. This gives both the threshold and endpoint uniqueness. Since the same instance admits 14 visits, truncation guarantees feasibility at every density up to and including $151/174$ for all smaller quotas. The [14-visit proof](k_visits_14.md) extends this guarantee up to its unique obstruction at $73/84$.

## Reproduction

From the repository root run

```sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_15.py
```

This uses Python's standard library and the checked-in words. It replays the new local certificates and rational inequalities. Arisan's accepted minimum-five run, Fujiwara et al.'s real-period potential lemmas, and the previous 16-visit result are inputs to the mathematical proof. [Arisan's verification archive](https://doi.org/10.5281/zenodo.23406104) · [Fujiwara et al.'s proofs](https://arxiv.org/html/2611.10624#S5) · [Previous certificate replay](k_visits_below_30.md#reproduction)
