# The exact threshold for k ≥ 16

Write $b_k=2k-(k\bmod2)$ and $C_k=5/6+1/b_k$. This note proves that every instance of density at most $C_k$ admits $k$ visits, with the single exception $(3,4,4,b_k)$, for $16\le k\le29$. Thus $\theta_k=C_k$ for every $k\ge16$. A deadline of one is excluded by $C_k<1$. The [threshold theorem for $k\ge30$](k_visits_30.md) covers larger quotas.

## Minimum deadline of three

With two threes, all other deadlines are at least six. Reserving two days in every three for the threes leaves transformed density at most $4(C_k-2/3)\le5/6$. Three threes exceed the cap. The exceptional prefix $(3,4,4)$ is handled below.

With one three and at most one four, we use the [sorted prefix classification and auxiliary finite tasks](k_visits_30.md#exhausting-the-prefixes). The table gives consecutive quota bands. For each band $[l,u]$ the tree branches at the largest density $C_l$. A uniform finite word supplies $u$ visits to each task and can be truncated to the requested quota. At a quota-specific leaf the verifier computes $C_k-\rho(\text{prefix})$ separately for each $k$ and requires a witness for every nonnegative budget, including zero.

| Quotas | Classification nodes |
|---|---:|
| 16–19 | 7,196 |
| 20–23 | 998 |
| 24–29 | 403 |

For 16–19 the tree can also use a finite core word with free slots. After its last letter, every subsequent day is free. Let $B$ be the number of occupied days and $r$ the remaining density budget. In a $d$-day window let $M(d)$ be the maximum number of occupied days, computed directly from the word. The guaranteed free-slot count is $f(d)=d-M(d)$. With backend density $S$, every $d\ge\lceil BS/(S-r)\rceil$ satisfies $f(d)S\ge dr$, since $M(d)\le B$. The checker scans below this bound and branches through the last failure, including any smaller passing deadlines. It checks exactly $u$ visits to every core label and every first wait and return gap.

The transformed deadlines on a free stream can use the finite guarantee of $17/20$ for every quota below 30. Indeed the only bad instance at density at most $17/20$ for 30 visits is $(3,4,4,60)$, and that instance admits 29 visits. When the transformed minimum is at least five, the perpetual bound is $13/15$. Both arguments lift to the original days because every window of $d$ days contains at least the specified $f(d)$ free slots, including the first window. Keep the first $k$ visits to each reserved task and compact. [Closed finite guarantee](k_visits_30.md#endpoint-and-the-next-quota) · [Arisan, Theorem 1.3, p. 2](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf#page=2)

## Minimum deadline of four

Put $P=17/20$ and $\delta=C_k-P$. If the total density exceeds $P$, take the shortest sorted prefix $B=(d_1,\ldots,d_n)$ of density greater than $P$. Its proper prefixes have density at most $P$, and the tail following $B$ has density at most $\delta$. At total density at most $P$ use Fujiwara et al.'s Theorem 4 directly. [Fujiwara et al.](https://arxiv.org/html/2611.10624#S1)

The **potential** of $B$ is its density with the last reciprocal omitted, hence at most $P$. For $n\ge10$, Lemmas 12 and 13 of Fujiwara et al. give a perpetual schedule for $B$. For $n=9$ the first claim in the proof of Lemma 12 gives the same conclusion when $4\le d_1\le20/3$, which includes $d_1=4$. For $n\le4$ use round robin. For $5\le n\le8$ and $d_n\le4k$, the accompanying cycles cover all possible first-crossing prefixes. Each cycle is checked by its sorted maximum gaps, including wraparound. After a prefix of density $s$, its $j$th further deadline is at least $\lceil j/(C_k-s)\rceil$. If one cycle dominates these simultaneous lower bounds the whole branch is covered. Otherwise the verifier tries each possible next deadline. When there are $h$ tasks left and $s<P$, a next deadline $d$ with $s+h/d\le P$ cannot give a crossing. [Potential lemmas and the nine-task domain](https://arxiv.org/html/2611.10624#S5) · [Certificate of 427 cycles](../../scripts/sharp_threshold/k_visits_four_cycles.json)

Orient such a perpetual core schedule with a deadline-four task $A$ on day 1. Keep its first $k$ visits. Its first released slot is by day $4k+1$ and successive slots are at most four days apart. Give each tail task $k$ successive released slots in increasing deadline order. The $j$th starts by day $4jk+1\le j(4k+1)$ and has deadline at least $j/\delta$. The verifier checks $(4k+1)\delta\le1$.

It remains to consider $5\le n\le8$ with $e=d_n>4k$. The prefix before $e$ has a perpetual schedule by its density. Orient and truncate $A$ as above and index its released slots $s_0,s_1,\ldots$, so $s_i\le4k+1+4i$. Give the task of deadline $e$ the even-indexed slots. Its first visit meets $e$ and its gaps are at most eight. If tasks remain, give the shortest of them slots indexed by $1\bmod4$. Its deadline is at least $\lceil1/\delta\rceil\ge4k+5$ and its gaps are at most 16.

Every further deadline $d$ is at least $\lceil2/\delta\rceil\ge2(4k-3)$. Use the slots indexed by $3\bmod4$ and let $p$ be the largest power of two at most $(d-4k+3)/16$. This is positive. Any phase modulo $p$ in that stream has first visit by $4k-3+16p\le d$ and gaps at most $16p$. Since $p>(d-4k+3)/32\ge d/64$, the sum of $1/p$ is at most $64\delta<1$. Allocate a disjoint phase for each task in order of increasing period. Every previously assigned period divides the current one and occupies exactly its proportional share of residues. Truncating each label to its first $k$ visits and compacting finishes this case.

The bounded-case words project the MIT-licensed periodic schedules of Fujiwara, Gutowski, Ouchi and Wolff onto the needed letters. The certificate includes the license. The proof uses their potential lemmas as external results. [Pinned source schedules](https://github.com/grzegorz-gutowski/pinwheel_scheduling/tree/c133a7159fc26d41612111a412ee3e57c720414d/packing_plans/proof_17_20)

## Remaining minima and the endpoint

**Minimum five or greater.** For every quota here $C_k\le13/15$. Arisan's Theorem 1.3 supplies a perpetual schedule that we truncate and compact. [Manuscript, p. 2](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf#page=2) · [Author's certificate archive](https://doi.org/10.5281/zenodo.23406104)

**Minimum two, without a three.** Use induction on the number of tasks for the fixed quota. Whenever a reduced instance has fewer tasks and density strictly below $C_k$, the induction hypothesis gives a finite schedule. The singleton case is immediate.

* Without a five, put the two on odd days. The transformed density is at most $(C_k-1/2)7/3<C_k$.
* With $(2,5,7)$, repeat **ABAC** in deadline order. Give the $j$th tail task its $k$ visits in consecutive odd slots after $A$ retires. Its first visit is on day $2kj+1$, within its deadline since $(2k+1)(C_k-\rho(2,5,7))\le1$.
* With a five and no seven, there are no other deadlines below eight. Give the two the odd days and the five days $2\bmod4$. If eleven is absent, $d/\lfloor d/4\rfloor\le5$ for every remaining $d$, so their transformed density is at most $5(C_k-7/10)\le5/6$.
* If eleven occurs, reserve days $4\bmod8$ for it. The remaining density is at most $r=C_k-\rho(2,5,11)$, with $13r<1$. If a deadline $e\in\{14,15\}$ occurs, use the four-letter cycle **ABACABAD**, truncate and compact the core, then append each tail task in one block of $k$ visits. The check $(4k+1)(r-1/e)\le1$ guarantees its first visit. Otherwise all remaining deadlines are at least sixteen. The free days are multiples of eight, and $d/\lfloor d/8\rfloor\le23/2$, giving density at most $23r/2<C_k$ on fewer tasks.

**The two exceptional prefixes.** For $(2,3)$ and $(3,4,4)$ the remaining budget at the endpoint is $1/b_k$. The existing [finite-prefix construction](k_visits_sharp.md#from-a-single-tail-task-to-an-arbitrary-tail) only needs the following arithmetic. Put $b=b_k$. A smallest tail deadline $e=b$ forces a singleton tail. The triple $(2,3,b)$ is feasible since $b\ge\lceil(3k+1)/2\rceil$, while $(3,4,4,b)$ is infeasible. For $b<e\le3k+1$, complete the core and that task within $4k$ days. The rest has density at most $1/b-1/(3k+1)\le5/(20k+6)$, so subtracting $4k$ from its deadlines leaves density at most $5/6$. For $e\ge3k+2$ finish the core in at most $3k$ days; after subtracting $3k$ the tail density is at most $(3k+2)/(2b)\le5/6$. The verifier checks all three inequalities at each quota. The four-task criterion gives the matching upper bound and uniqueness follows from the preceding cases. [Three-task criterion](k_visits_theta.md) · [Four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks)

## The next quota

At $k=16$ the threshold is $83/96$ and the unique exception is $(3,4,4,32)$. This instance admits 15 visits because $32>b_{15}=29$. Truncating all the other 16-visit schedules therefore establishes feasibility through the closed density bound $83/96$ for every $k\le15$. In particular
$$
\frac{83}{96}\le\theta_{15}\le\frac{151}{174}.
$$
The upper bound comes from $(3,4,4,29)$. At 15 visits the target density exceeds the minimum-five perpetual guarantee $13/15$ by $1/870$. The [15-visit proof](k_visits_15.md) covers this additional density range and establishes equality at the upper bound.

## Reproduction

From the repository root run both commands with Python 3. The first establishes the finite backend used in the second. The replay checks the schedules and all infinite-tail cutoffs with integer or rational arithmetic.

```sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_30.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_below_30.py
```
