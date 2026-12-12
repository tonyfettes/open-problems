# The exact threshold for k ≥ 44

Let $b_k=2k-(k\bmod2)$ and let density be the sum of reciprocals of the integer deadlines, counting multiplicities. In the [finite k-Visits model](../../README.md), for every $k\ge44$,
$$
\theta_k=\frac56+\frac1{b_k}.
$$
Every instance below the threshold is feasible. At equality, the unique infeasible multiset is $(3,4,4,b_k)$. This proof uses an exact finite certificate and external perpetual scheduling theorems. The existing [Agda proof](../../agda/KVisits.agda) still covers $k\ge94$.

## Reductions by the smallest deadline

Let $C=5/6+1/88=223/264$ and assume $\rho\le5/6+1/b_k\le C$. We use the perpetual density guarantee $5/6$ of [Kawamura](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf), and the guarantee $17/20$ for minimum period at least four of [Fujiwara et al., Theorem 4](https://arxiv.org/html/2611.10624#S1). We can truncate and compact any perpetual schedule to get a finite schedule.

* **Minimum at least four:** use the $17/20$ theorem directly. A period of one is impossible under the density cap.
* **Minimum two:** if a three occurs, the [existing finite-prefix proof](k_visits_sharp.md#from-a-single-tail-task-to-an-arbitrary-tail) applies to $(2,3)$. Otherwise assign the two to the odd days. A deadline $d$ then becomes $\lfloor d/2\rfloor$ on the even days. If there is no five, the multiplier $d/\lfloor d/2\rfloor$ is at most $7/3$ for $d\ge4$ other than five, so the new density is at most $(C-1/2)(7/3)<5/6$. If there is a five but no seven, the five is unique, and every other unassigned deadline is at least eight. The bound is then $1/2+(C-1/2-1/5)(9/4)<5/6$. Finally, $(2,5,7)$ has density $59/70=5/6+1/105$ and is scheduled by repeating **ABAC**, with letters in deadline order. It can occur only for $k\le53$. Finish the core and append the remaining tasks using the concatenation rule below: $(3\cdot53+1)(C-59/70)<1$.
* **Minimum three with two threes:** every other deadline is at least six. Reserve two positions in each three-day block for the threes. The remaining tasks have multiplier $d/\lfloor d/3\rfloor\le4$, giving density at most $4(C-2/3)<5/6$. Three threes exceed the cap.
* **One three with at least two fours:** the [existing finite-prefix proof](k_visits_sharp.md#from-a-single-tail-task-to-an-arbitrary-tail) applies to $(3,4,4)$ and gives the stated unique obstruction.
* **One three with at most one four:** use the classification below.

**Concatenation rule.** If a core of $m$ tasks can be completed in $mk$ days, and the remaining density is $r$ with $(mk+1)r\le1$, give each remaining task its $k$ visits consecutively in increasing deadline order. The $j$th such deadline is at least $j/r$, and its first visit is on day $mk+(j-1)k+1\le j(mk+1)$. The empty tail is immediate.

## Classification at density C

We reuse [FanShuwi's pinned classification data for minimum three](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/proofs-and-certificates.zip), with a supplement of 272 records. At a sorted prefix the largest possible remaining density is $V=C-\rho(\text{prefix})$. A nonempty tail therefore starts at a deadline at least $\lceil1/V\rceil$. The checker handles an empty tail as part of each positive certificate.

A filter takes $m<a$ known jobs of period $a$ and schedules them cyclically on a balanced binary stream of rate $m/a$. The complementary stream transforms each other deadline $d$ to $\lfloor(a-m)d/a\rfloor$. Filters compose. After a sequence of filters, let $f(d)$ be the transformed deadline and let $S$ be the remaining room under the applicable perpetual bound. Above an explicit cutoff the checker certifies both $f(d)\ge m_0$ and $f(d)\ge Vd/S$ for every possible $d$, where the transformed minimum $m_0$ is one or four. For sufficiently large $d$ the conditions follow from an affine lower bound $f(d)\ge Rd-L$. Below that analytic bound, the checker finds the last deadline that fails either test. It branches on **every** possible next deadline up to and including that last failure, so a passing small deadline cannot mask a later failure. When the next deadline exceeds the last failure, all subsequent deadlines do as well.

A cycle with free slots has an analogous check based on the minimum number of free slots in a window of length $d$. All cyclic gaps and window bounds are checked exactly. The only plain finite record is $(3,4,7,15,20)$, also of density $59/70$: its explicit cyclic core and the concatenation rule suffice for $k\le53$, and it cannot occur for larger $k$.

## Retiring the deadline-three task in the third core

The remaining exceptional prefix $(3,4,7,9)$ has density $5/6+1/252$ and is scheduled by repeating **ABDABC**. The task A occurs exactly on days congruent to 1 modulo 3. Keep its first $k$ visits, then use its released positions to give each tail task $k$ consecutive visits in that subsequence, in increasing deadline order. The $j$th tail starts on real day $3kj+1\le j(3k+1)$, and its later gaps are 3. Keep only the first $k$ visits of B, C and D and compact the result.

If the tail is nonempty, its density is $r\le1/b_k-1/252$ and its $j$th deadline is at least $j/r$. Thus $(3k+1)(1/b_k-1/252)\le1$ suffices. At $k=44$ use $b_k=88$. For $k\ge45$, use $b_k\ge2k-1$; the relaxed expression $(3k+1)/(2k-1)-(3k+1)/252$ decreases with $k$ and is already below one at 45. If the upper bound on the tail density is nonpositive, the core is alone.

## Reproduction

From the repository root, use Python 3 and the pinned upstream archive:

~~~sh
curl -fL https://raw.githubusercontent.com/FanShuwi/finite-pinwheel-scheduling/1f9ba6a0352b227e66c3655b76b386a8d651dead/proofs-and-certificates.zip -o /tmp/k-visits-upstream.zip
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_44.py /tmp/k-visits-upstream.zip
~~~

The verifier checks the upstream JSON hash and all reached records with standard-library rational arithmetic. It needs neither a schedule search nor an optimization solver.
