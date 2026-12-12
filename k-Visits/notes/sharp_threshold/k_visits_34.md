# The exact threshold for k ≥ 34

Let $b_k=2k-(k\bmod2)$. For every $k\ge34$ the exact density threshold is
$$
\theta_k=\frac56+\frac1{b_k}.
$$
Every instance below this threshold has a finite schedule. At equality the only infeasible multiset, up to reordering, is $(3,4,4,b_k)$.

This note covers $34\le k\le43$; the [previous computer-assisted proof](k_visits_44.md) covers $k\ge44$. The [Agda theorem](../../agda/KVisits.agda) is unchanged and covers $k\ge94$.

## Classification up to $173/204$

For the ten new quotas, the target density $5/6+1/b_k$ is at most $C=5/6+1/68=173/204$. The [smallest-deadline reductions](k_visits_44.md#reductions-by-the-smallest-deadline) still work at $C$; the verifier checks the inequalities at this larger cap. They use the perpetual $5/6$ bound and [Fujiwara et al.'s $17/20$ bound when the minimum is at least four](https://arxiv.org/html/2611.10624#S1). The $(2,3)$ and $(3,4,4)$ cases use the [existing finite-prefix argument](k_visits_sharp.md#from-a-single-tail-task-to-an-arbitrary-tail), including the proof that $(3,4,4,b_k)$ is the unique endpoint obstruction among these cases.

It remains to classify instances with exactly one three and at most one four. The tree starts at the sorted prefix $(3)$ with next deadline at least four. For a prefix with remaining density budget $r>0$, a nonempty tail has first deadline at least $\lceil1/r\rceil$. Each periodic word checks all core gaps, then bounds the number of free slots in every window. Each balanced filter assigns equal-deadline tasks to a mechanical stream and reduces every other deadline $d$ to $\lfloor(a-m)d/a\rfloor$, where $m$ tasks of deadline $a$ were assigned. The tests for the transformed tail are the same as in the previous proof, now at $C$.

For a word, the last failing deadline is computed on each residue class of the period: adding one period adds exactly the number of free slots per period. For a filter sequence an affine bound on the transformed deadline gives a finite upper bound on the last failure. **Every** possible next deadline from its lower bound through the last failure is assigned a child, including any passing value below a later failure. Above that range all deadlines of the tail pass. Empty tails are also feasible by the same core certificates.

The exact replay reaches 601 nodes: 330 balanced-filter nodes, 242 ordinary cyclic-word nodes and 29 special leaves. The special leaves use the actual quota-dependent density rather than the shared cap.

## The 28 periodic special leaves

Each of these prefixes has a checked periodic schedule for its core, and its first task A has deadline three. Keep only the first $k$ visits to A. Use the vacated A slots for tail tasks in increasing deadline order, giving each $k$ consecutive visits **in that subsequence**. The $j$th tail task first appears by day $3(jk+1)\le3j(k+1)$, and later gaps are at most three. If its tail density is $r$, its deadline is at least $j/r$. At every one of the new quotas the verifier checks $3(k+1)r<1$ whenever the tail budget is positive. Discard surplus visits of other core tasks and compact. Only the first $k$ visits to each label are required, and compaction cannot increase a wait.

## The $(3,4,7,9)$ leaf

Use the 25-day initial word **AAABACABDAABCAABDACBAACBA**, followed by **DABCAB** repeated indefinitely. The initial word contains 13 occurrences of A, with subsequent A slots on days $27,30,33,\ldots$. All first waits and return gaps across the initial and periodic parts meet their deadlines. Thus after the first $k$ visits to A, the first free slot is day $t=3k-12$.

The tail density is at most $R=1/b_k-1/252$. The shortest tail deadline is at least $\lceil1/R\rceil\ge t$, so give that task its $k$ visits on $t,t+6,t+12,\ldots$. If there are other tail tasks, each has deadline $d\ge\lceil2/R\rceil\ge2(t-3)$. On the alternate stream $t+3,t+9,\ldots$, assign such a task a dyadic period $p$, the largest power of two at most $(d-(t-3))/6$. The period is positive on the checked range. A periodic phase then has first visit at most $t-3+6p\le d$ and subsequent gaps $6p\le d$.

Since $p>(d-(t-3))/12\ge d/24$, the sum of the reciprocals of the dyadic periods is at most $24R<1$. Assign disjoint congruence classes in order of increasing dyadic period: each earlier period divides the next, and the used classes cannot exhaust the next modulus when there is capacity for this task. The verifier checks the three inequalities involving $R$ separately at each quota. After truncation and compaction, this gives a valid finite schedule.

## Reproduction

From the repository root, with Node.js 18+ and unzip:

~~~sh
curl -fL https://raw.githubusercontent.com/FanShuwi/finite-pinwheel-scheduling/1f9ba6a0352b227e66c3655b76b386a8d651dead/proofs-and-certificates.zip -o /tmp/k-visits-upstream.zip
unzip -p /tmp/k-visits-upstream.zip large-quotas/two-visits/stability/min3-certificate.json > /tmp/k-visits-min3.json
node k-Visits/scripts/sharp_threshold/verify_k_visits_34.mjs /tmp/k-visits-min3.json
~~~

The checker authenticates the input JSON by its pinned SHA-256 and reuses records from [FanShuwi's archive](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/proofs-and-certificates.zip) and the earlier $k\ge44$ certificate. It checks their validity at the new density rather than trusting the old ranges. The new supplement references reused records without copying the upstream archive. No schedule search, MILP solver or Agda replay is needed for this computation.
