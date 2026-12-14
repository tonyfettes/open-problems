# Perpetual pinwheel scheduling: minimum-period density thresholds

Literature snapshot: 2026-12-15. See also [finite quotas](../k-Visits/README.md) and the [three-visit application of the 13/15 theorem](../3-Visits/notes/density_bounds/density_13_15.md).

## Problem and status

A perpetual integer pinwheel instance is a multiset of positive integer periods $a_i$. At most one task is executed per day; every window of $a_i$ consecutive days must contain task $i$. Its density is $\rho=\sum_i1/a_i$. Define $T(m)$ to be the infimum of the densities of infeasible instances with every period at least $m$. Equivalently it is the supremal universal density guarantee for that class; feasibility at the endpoint is a separate question. $T(m)$ is nondecreasing.

Kawamura's minimum-period conjecture asserted feasibility for integer instances with smallest period $m$ and density at most

$$
f(m)=1-\frac{m-1}{m(m+1)}=\frac1m+\frac{m-1}{m+1}.
$$

On integers $m\ge2$, $f$ is nondecreasing (but $f(1)=1$). Thus the exact-minimum conjecture for all $m\ge2$ is equivalent to the corresponding inclusive guarantee for each lower cutoff $m\ge2$. The exact-minimum-one branch is trivial and is treated separately. The conjecture is false in general.

| Minimum-period cutoff | Lower guarantee (inclusive) | Upper bound on $T(m)$ | Evidence |
|---:|---:|---:|---|
| 1 | 5/6 | 5/6 | Kawamura; $(2,3,M)$ |
| 2 | 5/6 | 5/6 | Kawamura; $(2,3,M)$ |
| 3 | 5/6 | 5/6 | Kawamura; $(3,4,4,M)$ |
| 4 | 17/20 | 17/20 | Fujiwara et al.; $(4,5,5,5,M)$ |
| 5 | 13/15 (reported) | 13/15 | Arisan Theorem 1.3; $(5,6,6,6,6,M)$ |
| 6 | 13/15 (reported) | 3091/3510 | Independent replay below |
| 7 | 13/15 (reported) | 2297/2576 | Independent replay below |
| 8 | 13/15 (reported) | 421/468 | Independent replay below |

The cutoff $m=1$ is distinct from the exact-minimum-one branch: a task of period one consumes every day, so the conjecture at exact minimum one is trivial, but $T(1)=5/6$ because the class includes minimum two. For $m=5$ and higher, the lower guarantee in the table is conditional on the external integer theorem of Arisan, already cited by this repository. The independently accessible four-distinct-period theorem does not establish the unrestricted case. Without using Arisan, the Fujiwara et al. $17/20$ guarantee for minimum at least four applies throughout these rows. No claim about a complete classification for $m\ge9$ is made here.

### Classical obstruction, for every exact minimum $m$

The core consists of one task of period $m$ and $m-1$ distinct tasks of period $m+1$; its density is $f(m)$. For $m=1$ the core is the single daily task. For $m\ge2$, suppose a perpetual core schedule has an idle at day $t\ge m+1$. Every window of length $m+1$ containing $t$ must contain all $m$ core labels exactly once, together with that idle. Sliding the window one position at a time from start $t-m$ to start $t$ forces the label at each day $s=t-m,\ldots,t-1$ to equal the label at day $s+m+1$. In particular the two occurrences of the period-$m$ task on either side of the idle are $m+1$ days apart, a contradiction. Thus the core cannot idle infinitely often. Appending a task of arbitrarily large finite period $M$ gives an infeasible instance of density $f(m)+1/M$ and establishes $T(m)\le f(m)$. This upper bound does not by itself decide endpoint feasibility.

## Literature

- A. Kawamura, [Proof of the density threshold conjecture for pinwheel scheduling](https://arxiv.org/abs/2606.27104), STOC 2024; PNAS 2026, [DOI](https://doi.org/10.1073/pnas.2530214123). Universal inclusive integer bound $5/6$; computer-assisted proof. The PubMed record also lists a [November 2026 erratum](https://doi.org/10.1073/pnas.2634138123); its content was not audited here. [Supporting data](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/).
- H. Fujiwara, K. Miyagi, K. Ouchi, [Pinwheel Scheduling with Real Periods](https://arxiv.org/abs/2510.24068), DMTCS 2026, [published version](https://doi.org/10.46298/dmtcs.17657). Introduces the real-period conjecture and quotes the minimum-period conjecture (Conjecture 3). The real-period definition requires at least $r$ visits in every window of $\lceil r a_i\rceil$ days for every positive integer $r$, not just a rounded single-visit deadline.
- A. Mishra, P. Rho, R. Kleinberg, [Improving Pinwheel Density Bounds for Small Minimums](https://arxiv.org/abs/2508.18422), August 2025. Integer guarantee $21/25$ for minimum at least four; discussion of the asymptotic density gap.
- H. Fujiwara, G. Gutowski, K. Ouchi, A. Wolff, [A Simple Computer-Assisted Proof of the 5/6-Bound for Real-Period Pinwheel Scheduling](https://arxiv.org/abs/2611.10624), 2026-11-07, [HTML](https://arxiv.org/html/2611.10624v1), [software](https://github.com/grzegorz-gutowski/pinwheel_scheduling/tree/c133a7159fc26d41612111a412ee3e57c720414d). Theorems 3–4 give the inclusive real-period bounds $5/6$ in general and $17/20$ for minimum at least four, with period lengths less than $4\cdot2^n$ and $19\cdot2^n$ respectively. Conjecture 2 states the minimum-period formula. The proof uses folding, the density excluding the largest period (potential), a finite covering by cyclic-word certificates, and SMT over linear real arithmetic. This is a preprint; its certificates were not replayed in this investigation.
- C. D. Arisan, [Kawamura's pinwheel density conjecture holds for smallest period at most five and fails from six](https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/387.pdf), STOC 2027 submission 387 ([submission list](https://sigact-stoc.github.io/stoc2027/)), [verification archive](https://doi.org/10.5281/zenodo.23406104). The repository's [earlier note](../3-Visits/notes/density_bounds/density_13_15.md) identifies Theorem 1.3 as an inclusive perpetual integer guarantee $13/15$ for minimum at least five. The current investigation could confirm the submission title and subsequent citation but could not retrieve the manuscript or archive directly; this is not an independent audit or a claim of conference acceptance. The title alone is not evidence for which larger minima fail.
- D. P. Singh, [Kawamura's minimum-period density conjecture for pinwheel scheduling fails for a_1 = 6, 7, 8](https://isitsolved.com/journal/2611.00431/kawamuras-minimum-period-density-conjecture-for-pinwheel), report dated 2026-11-29 with independent reviewer replay. Explicit cores and finite-state verification of no recurrent idle. The report is computer-checked, not formally proved in Lean; it discloses AI assistance. We independently reproduced the core verdicts below rather than assuming priority relative to Arisan.
- P. Wu and Q. Peng, [A sharp density threshold for pinwheel scheduling with four real period values](https://hexagonmath.org/2612.00093v2), 2026-12-01 v2, [Lean archive](https://doi.org/10.5281/zenodo.24711210). Reports inclusive $13/15$ for real periods at least five with at most four distinct values and arbitrary multiplicities, using batching and finite covers. The classical obstruction proves sharpness in this restricted class. This is not an unrestricted real-period theorem; Lean sources were not replayed here.

This survey distinguishes the packing problem (maximum gaps) from pinwheel covering (minimum gaps); their thresholds cannot be interchanged.

## Independent computation: three counterexamples

Let $C$ denote the core and $M$ an appended task. The source report lists these three cores. Exact reciprocal sums give:

| $m$ | $C$ | $\rho(C)$ | $f(m)$ | $f(m)-\rho(C)$ | Smallest $M$ meeting the conjectured density bound |
|---:|---|---:|---:|---:|---:|
| 6 | (6,7,7,7,7,13,27,35) | 3091/3510 | 37/42 | 4/12285 | 3072 |
| 7 | (7,7,8,8,8,8,16,23) | 2297/2576 | 25/28 | 3/2576 | 859 |
| 8 | (8,8,9,9,9,9,9,18,26) | 421/468 | 65/72 | 1/312 | 312 |

If an infinite schedule of $(C,M)$ exists, turn the visits to $M$ into idles. This yields an infinite core schedule with infinitely many idle edges. A negative verdict for that property rules out every finite positive $M$, without including $M$ in the state space. Taking $M\to\infty$ gives $T(m)\le\rho(C)<f(m)$; the same upper bounds apply to the exact-minimum branch.

### Exact state graph

The independent [checker](check_idle.cpp) uses C++17 and the standard library only. At the end of a day the age of task $i$ is in $[0,a_i-1]$. Initialize all ages to zero, which encodes the first-visit deadlines; the virtual day zero is not part of the schedule. Each step increments every age, except that a served task is reset to zero. An age reaching $a_i$ is forbidden, hence at most one due task can be handled. An idle increments every age. Enumerate all reachable legal states, identifying states that differ only by permuting equal-period tasks (sort ages in each such group). The quotient is exact: task relabeling preserves every transition and its idle/non-idle type, and each quotient edge can be lifted from every representative. Paths can therefore be lifted successively.

A reachable idle edge lies on a directed cycle iff its endpoints belong to the same strongly connected component (SCC). A finite graph has a path with infinitely many idle edges iff it has a reachable cycle with an idle edge: the forward direction follows by recurrence of an edge, and the reverse by repeating a reachable cycle. The checker uses iterative Tarjan SCCs, not the nested-fixed-point method of the original report.

When there is no internal idle edge, all idle edges cross SCCs. Contract SCCs to form an acyclic graph and give each cross-component idle edge weight one and each service edge weight zero. Every path's idle count is bounded by the longest weighted path starting at the initial component. Conversely such a path can be lifted using paths inside the SCCs, which contain only service edges. Thus the computed $B$ is the exact maximum number of idles in any legal finite prefix, including prefixes that cannot be extended indefinitely. The code asserts reverse topological order of cross-component edges before computing this maximum.

### Reproduction

From the repository root:

~~~sh
c++ -std=c++17 -O2 -Wall -Wextra Pinwheel/check_idle.cpp -o /tmp/check_pinwheel_idle
/tmp/check_pinwheel_idle 6 7 7 7 7 13 27 35
/tmp/check_pinwheel_idle 7 7 8 8 8 8 16 23
/tmp/check_pinwheel_idle 8 8 9 9 9 9 9 18 26
# Controls:
/tmp/check_pinwheel_idle 2 3
/tmp/check_pinwheel_idle 2 4 8
/tmp/check_pinwheel_idle 4 5 5 5
/tmp/check_pinwheel_idle 5 6 6 6 6
/tmp/check_pinwheel_idle 7 7 8 8 8 8 16 24
/tmp/check_pinwheel_idle 6 7 7 7 7 13 27 36
~~~

All commands were actually run on 2026-12-15. Output statistics:

| Periods | Reachable quotient states | SCCs | Internal idle edges | $B$ |
|---|---:|---:|---:|---:|
| (6,7,7,7,7,13,27,35) | 364486 | 329935 | 0 | 6 |
| (7,7,8,8,8,8,16,23) | 66542 | 59259 | 0 | 6 |
| (8,8,9,9,9,9,9,18,26) | 169629 | 154208 | 0 | 7 |
| (2,3) | 6 | 4 | 0 | 2 |
| (2,4,8) | 45 | 33 | 1 | unbounded |
| (4,5,5,5) | 60 | 51 | 0 | 3 |
| (5,6,6,6,6) | 155 | 141 | 0 | 4 |
| (7,7,8,8,8,8,16,24) | 69692 | 61215 | 70 | unbounded |
| (6,7,7,7,7,13,27,36) | 377299 | 340838 | 5 | unbounded |

The checker supports at most ten tasks and periods at most 64 (six bits per age); it is exact within those limits subject to memory, and does not constitute a search over all cores. The source and arithmetic are reproducible, but not formally verified. Independent review of the implementation remains desirable.

The density arithmetic can be replayed using only Python's standard library:

~~~python
from fractions import Fraction as F
from math import ceil
for C in [(6,7,7,7,7,13,27,35),
          (7,7,8,8,8,8,16,23),
          (8,8,9,9,9,9,9,18,26)]:
    m = min(C)
    d = sum(F(1,a) for a in C)
    f = 1-F(m-1,m*(m+1))
    print(m,d,f,f-d,ceil(1/(f-d)))
~~~

## Transfer to finite quotas

This repository's finite model bounds both first visits and inter-visit gaps, and retires a task after its $k$-th visit. An infinite feasible schedule yields every finite quota by retaining the first $k$ occurrences of each label and compacting. Conversely, if a fixed integer instance has finite schedules for every $k$, then it has arbitrarily long legal perpetual prefixes: the first $k-1$ days occur before any task retires. A finite state graph with arbitrarily long paths from the fresh state has a reachable cycle, giving a perpetual schedule. For a fixed infeasible perpetual instance, some finite quota therefore fails (and all larger quotas fail by truncation).

Write $\theta_k(m)$ for the supremal density guarantee for finite $k$-Visits with all deadlines at least $m$. The above gives $\theta_k(m)\ge T(m)$ and $\theta_{k+1}(m)\le\theta_k(m)$. Given any $\epsilon>0$, choose an infeasible perpetual instance of density below $T(m)+\epsilon$. It becomes infeasible at a sufficiently large finite quota, showing

$$
\lim_{k\to\infty}\theta_k(m)=T(m).
$$

**Quantitative consequence of the computed idle bounds.** For one of the verified cores, suppose a finite $(C,M)$ instance is feasible for quota $k$. If $k>(B+1)M$, the first $(B+1)M$ days are before any task can have retired, while task $M$ must have appeared at least $B+1$ times by that day (first visit by $M$, successive visits at gaps at most $M$). Relabeling these occurrences as idle gives a legal core prefix exceeding the computed maximum $B$, a contradiction. Consequently:

$$
k>(B+1)M \quad\Longrightarrow\quad (C,M)\text{ is infeasible for }k\text{-Visits}.
$$

For example, choosing the smallest $M$ values in the counterexample table produces finite counterexamples for $k\ge21505,6014,2497$ respectively, at densities at most the refuted perpetual formula. More generally, for $M_k=\lfloor(k-1)/(B+1)\rfloor\ge m$ this proves $\theta_k(m)\le\rho(C)+1/M_k$. The integer-density and SCC calculations above establish the premises; the finite transfer is a direct argument. This is a minimum-period-specific upper bound, not an improvement to the global finite-quota threshold in the repository.

## Open directions

1. Establish the actual value and endpoint status of $T(6),T(7),T(8)$; current upper bounds are witnesses, not claims of optimality. Verify the full scope of Arisan's manuscript and replay its certificates before treating all its claimed branches as audited.
2. Search for lower-density cores at larger minima with exact no-idle certificates, and determine which families admit structural hand proofs. Equal-period symmetry and small SCCs make the current examples practical targets. Compare against the classical $m,m+1,\ldots,m+1$ core rather than assuming it is extremal.
3. Develop lower bounds using folding, potential and cyclic-word covers. A bound for minimum at least $m$ must survive the folding reduction's possible reduction in minimum period; a finite cover alone is not a general proof.
4. Study finite-quota thresholds with a minimum-deadline parameter, including how far $\theta_k(m)$ can exceed $T(m)$, and compare the global obstruction cores in [finite quotas](../k-Visits/notes/obstruction_cores/README.md). The perpetual no-idle condition is different from a local insertion obstruction, and neither is assumed to characterize the other.
