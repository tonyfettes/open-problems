# Towards a 9/10 density guarantee for 3-Visits

**Subsequent result.** [Prefix scaling](prefix_scale.md) proves the $9/10$ guarantee and a stronger universal bound by a different finite reduction. The ledger and open cases below describe the original minimum-based search.

**Status (2026-12-12).** The full guarantee remains open. This note proves a smaller finite reduction and supplies a standalone integer box search for that reduction. It uses the repository at commit [`58b5753`](https://github.com/tonyfettes/open-problems/commit/58b5753c3093e80831e929fda427edbc525f636b) as its mathematical baseline.

**New bounds.** Every instance of density at most $9/10$ and minimum deadline at least 152 is feasible. If any instance of density at most $9/10$ is infeasible, a counterexample of globally minimum task count has

$$6\le a\le148,\qquad a+2\le n<21a/5,\qquad d_j\le n+2j-3\quad(2\le j\le n).$$

In particular $n\le621$ and $d_n\le1860$. The finite check below excludes minima 6 through 12 in this *minimum-task* search, conditional on the cited earlier lemmas. The remaining minima 13 through 148 are not closed. None of these statements alone establishes a new numerical universal density guarantee of $9/10$.

## 1. A paired augmentation lemma

Let the occupied deadline classes be $d_1<\cdots<d_q$ with positive multiplicities $m_j$ and density $\sigma=\sum_jm_j/d_j$. Suppose

$$\sigma+\max_{1\le j\le q}\frac{2j-1}{d_j}\le1.\tag{1}$$

Then the instance has a three-visit schedule.

Set $s=1-\sigma$. On days $1,\ldots,3d_j$, allocate a baseline fractional mass $m_j/d_j$ per day to class $j$. Total baseline mass on any date is at most $\sigma$. In addition, choose nonnegative phase weights $e_{j,r}$ for $1\le r\le d_j$ with sum 1, placing the weight on both dates $r$ and $r+d_j$. The total added load on every date will be at most $s$.

To see this, process classes in increasing order. If $b(t)$ is the already allocated additional load, then the capacity for the next phase $r$ is $\min(s-b(r),s-b(r+d_j))\ge s-b(r)-b(r+d_j)$. The sum of these capacities is at least $s d_j-2(j-1)\ge1$: each previous class contributes exactly two units overall, and the two ranges of dates are disjoint. Greedily fill the phase capacities until one unit has been allocated. The construction is finite and uses rational arithmetic.

Each class now has total mass $3m_j+2$. Write $W(u)$ for the fractional mass of its window $[u+1,u+d_j]$. Then

* $W(0)=m_j+1$;
* $W(u)=m_j+1$ for $0\le u\le d_j$ because the first two periods have identical profiles;
* $W(d_j+v)\ge m_j$ for $0\le v\le d_j$ by nonnegative additional mass.

Apply the simultaneous prefix rounding matching from [quota_rounding.md](../anchors/quota_rounding.md#simultaneous-prefix-rounding-by-bipartite-matching). That matching only needs integer row totals, not the assumption that each row total is $3m_j+4$. It changes each prefix by strictly less than one and preserves the row total, assigning disjoint sets of dates $S_j$. The rounded first window is exactly $m_j+1$ since its original mass is integral. A noninitial window changes by strictly less than two, so its integer count is at least $m_j$ in the first family and at least $m_j-1$ in the second. Consequently the rounded counts satisfy

$$W(0)+2W(u)\ge3m_j+1,\qquad W(0)+W(u)+W(d_j+v)\ge3m_j.$$

The second inequality is valid in particular for $0\le v\le u\le d_j$. Also $|S_j|=3m_j+2\ge3m_j$. The capacity theorem in [quota_rounding.md](../anchors/quota_rounding.md#capacity-of-a-deadline-class-with-extra-days-available) now extracts $m_j$ legal triples from $S_j$. Combine the classes and compact empty days. This proves (1).

For comparison, a uniform augmentation of one task per class suffices when $\sigma+\sum_j1/d_j\le1$. In that construction each class has constant mass $(m_j+1)/d_j$ on its first three periods, its initial window is integral, and every other rounded window contains at least $m_j$ dates. Neither sufficient condition implies the other in every configuration. The new condition can be strictly stronger for fixed classes (see the regression below).

## 2. A random logarithmic partition and a cutoff of 152

Fix $h=1/10$. Draw $t$ uniformly from $[0,h)$ and place bin boundaries at $a e^{t+kh}$ for nonnegative integers $k$, with an initial boundary at $a$. Ignore empty bins. Replace each deadline by the smallest actual deadline of its bin, obtaining sorted occupied representatives $d'_1<\cdots<d'_q$, and let $\sigma(t)$ be the rounded density. This tightening can only make scheduling harder.

For an original deadline $d$, the preceding *unclamped* logarithmic grid boundary is $X=d e^{-V}$ with $V$ uniform on $[0,h)$ (include negative grid indices for this calculation only). The actual representative is at least $X$, including in the initial clamped bin. Thus with $L=(e^h-1)/h$,

$$\mathbb E\sigma(t)\le L\rho.$$

The first representative equals $a$, except on a null set of boundary phases. For $j\ge2$, $d'_j\ge a e^{t+(j-2)h}$; empty bins only strengthen this inequality. Put $B(t)=\max_j(2j-1)/d'_j$. The integer maximum

$$M=\max_{j\ge2}(2j-1)e^{-(j-2)/10}=21e^{-9/10}$$

occurs at $j=11$, since the ratio between consecutive terms is $((2j+1)/(2j-1))e^{-1/10}$, decreasing in $j$, and $23/21<e^{1/10}<21/19$. Because $M e^{-h}>1$, the first bin's contribution $1/a$ never exceeds the bound $Me^{-t}/a$ for the maximum. Hence

$$\mathbb E B(t)\le\frac{M(1-e^{-h})}{ha}=\frac{210(e^{-9/10}-e^{-1})}{a}=\frac{B_0}{a}.$$

For $\rho\le9/10$ and $a\ge152$,

$$\mathbb E(\sigma+B)\le 9(e^{1/10}-1)+\frac{B_0}{152}<1.$$

The last upper bound is approximately $0.9999918541250584$. The accompanying constants script verifies the strict inequality using rational Taylor bounds, not floating point. Some phase therefore satisfies (1); the rounded instance and thus the original one have schedules. No minimality or upper deadline bound was required.

## 3. Integer endpoints improve the minimum-task cutoff to 149

For an integer deadline $d$, the actual rounded representative is at least $\lceil X\rceil$ (including in the clamped bin). Since $X\le d$ and $d$ is integral,

$$\mathbb E(1/X-1/\lceil X\rceil)\ge\frac{1}{h d^3}\int_{d e^{-h}}^d(\lceil x\rceil-x)\,dx\ge\frac{(1-e^{-h})-1/d}{2h d^2}.$$

For the last inequality, the interval ending at the integer $d$ contains at least $d(1-e^{-h})-1$ complete unit intervals, each contributing $1/2$. For $d\ge149$ and $h=1/10$ the coefficient of $1/d^2$ is greater than $\eta=11/25$; see the exact constants check.

For one designated shortest task, use instead the exact rounding cost $1/a$, gaining $(L-1)/a$ against the initial expected upper bound. For every other task apply the integer-endpoint gain. The [minimum-task prefix bound](../counterexamples/minimal_counterexample.md#splitting-off-a-prefix) supplies $\sum_i d_i^{-2}>1/(3a)$ for a globally minimum-task counterexample at any fixed density cap $c\le1$. Therefore such a counterexample at $c=9/10$ with $a\ge149$ would satisfy

$$\begin{aligned}
\mathbb E(\sigma+B)&\le cL+\frac{B_0-(L-1)-\eta/3}{a}+\frac{\eta}{a^2}\\
&\le cL+\frac{B_0-(L-1)-\eta/3}{149}+\frac{\eta}{149^2}<1.
\end{aligned}$$

The coefficient of $1/a$ is positive. The last numerical inequality is certified by rational Taylor bounds (upper bound approximately $0.999756539$). This contradicts the paired augmentation lemma, so a minimum-task counterexample must have $a\le148$. This improved cutoff is conditional on *minimum-task* counterexample selection, unlike the universal cutoff of 152.

## 4. Keeping the density cap in the span bound

Set $c=9/10$, $p=1/(3c)=10/27$, $r=n/a$. A minimum-task counterexample has $n>a$ and $R_{i+1}>R_i(1+p/i)$ by [prefix splitting](../counterexamples/minimal_counterexample.md#splitting-off-a-prefix), where $R_i=\sum_{j\le i}1/d_j$. Bernoulli's inequality $(1+p/i)^{1/p}\ge1+1/i$ gives $R_i\le c(i/n)^p$. Use the majorization argument of [three_date_span.md](three_date_span.md#bounding-the-sum-by-the-prefix-densities) with

$$F(t)=\min(t/a,c(t/n)^p),\qquad\Phi(y)=\begin{cases}3y^2&y\le1/3,\\(5y-1)/2&1/3\le y\le1.\end{cases}$$

That argument yields $a<\int_0^n\Phi(aF'(t))\,dt$. The branches meet at $t_0=a c^{1/(1-p)} r^{-p/(1-p)}$. There is an extra integration region in this calculation: $p>1/3$, so the tail does not enter the quadratic part of $\Phi$ immediately. Its argument is $p(t/t_0)^{p-1}$. It reaches $1/3$ at $t_1=t_0(3p)^{1/(1-p)}=a r^{-p/(1-p)}<n$ (using $3pc=1$).

Put $z=t_1/t_0$. Integrating the constant, affine, and quadratic regions gives

$$\int_0^n\Phi(aF'(t))dt=\left(\frac5{6p}-\frac12+\frac1{3(1-2p)}\right)t_1-\frac{3p^2c^2}{1-2p}\frac{a^2}{n}.$$

Here $z^p=z/(3p)$ and $z^{2p-1}=z/(9p^2)$ were used to simplify the first coefficient. Dividing by $a$ gives

$$1<\frac{85}{28}r^{-10/17}-\frac9{7r}.$$

The right side is strictly decreasing for $r\ge1$ (differentiate and use $85/28\cdot10/17>9/7$). Its value at $21/5$ is less than one, as checked by raising the equivalent positive rational inequality to the 17th power. Thus $n<21a/5$. Also $n\ge a+2$ by the [minimum-deadline theorem](../fixed_count/unit_short_deadlines.md). If $d_j\ge n+2j-2$ for some $j\ge2$, finish the first $j-1$ tasks and then perform three fixed-order rounds of the remainder. The prefix is feasible by minimum-task selection, and the rounds meet their first waits and return gaps. This gives the coordinate bounds above. The [minimum-five theorem](../small_minima/minimum_five.md) handles $a\le5$.

## 5. Grouping DP and exact box search

For a fixed sorted list $l_1,\ldots,l_n$, a consecutive group $l_{j+1},\ldots,l_i$ can be rounded to deadline $l_{j+1}$. The uniform one-extra-task criterion yields the dynamic program

$$F(i)=\min_{j<i}\left(F(j)+\frac{i-j+1}{l_{j+1}}\right),\quad F(0)=0.$$

Each transition is a line in the query index $i$ with nonincreasing slope as $j$ advances. Equal deadlines need not be split. A monotone lower envelope computes this recurrence in $O(n)$ operations after sorting. The C++ implementation uses reciprocal ceilings in units $Q=10^{12}$, so the computed minimum is an **upper** bound on true optimal cost. An upper bound at most $Q$ is a valid sufficient certificate for the entire box whose lower corner is $l$.

For paired augmentation, fix a nonnegative extra capacity $s$. Group number $g$ may start at $l_{j+1}$ only if $s l_{j+1}\ge2g-1$. The recurrence becomes

$$P_g(i)=\min_{j<i:\ s l_{j+1}\ge2g-1}\left(P_{g-1}(j)+\frac{i-j}{l_{j+1}}\right),$$

with $P_0(0)=0$ and all other base states infinite. The same hull method works in $O(ng_{\max})$ operations for each tested $s$. The checker tries a small list of exact fixed-point capacities and checks $P_g(n)+s\le1$; failing this sufficient test is not evidence of infeasibility. One can instead exhaust all candidate capacities $(2g-1)/l_j$ to decide this particular grouping certificate exactly.

The standalone [box checker](../../scripts/density_bounds/check_density_09.cpp) uses all of the following safe rules at density cap $c=9/10$:

1. Sorted coordinate bounds, lower bounds on density, the backward prefix product $R_i<c\prod_{j=i}^{n-1}(27j/(27j+10))$, and the known theorem for at most one deadline below $n-1$.
2. Prefix splitting with shift $3i$ and a chord bound on the tightened suffix reciprocals; upper chord slopes are decreasing for ordered coordinate intervals. See [minimum_five.md](../small_minima/minimum_five.md#certifying-a-whole-box-of-sorted-deadlines). Reciprocal lower and upper bounds use respectively floor and ceiling in units $Q$; 128-bit products avoid overflow in the tested range.
3. Balanced periodic reservation of the first $m<a$ tasks, all assigned to the first three periods of length $a$. The binary mechanical word $\lfloor tm/a\rfloor-\lfloor(t-1)m/a\rfloor$ has $m$ slots in each period and at most $\lceil em/a\rceil$ in every $e$-day window. After truncation it also has at most $3m$ slots in any window. Every removed task has true deadline at least $a$. The remaining virtual deadlines $e-h(e)$, $h(e)=\min(3m,\lceil em/a\rceil)$, suffice. Bound their density by $\lambda(c-R_m)+\sum\max(1/(e-h(e))-\lambda/e)$ over suffix coordinate intervals. For fixed $h$, the objective is convex in $1/e$, so check endpoints and both sides of jumps. The removed tasks' actual density is bounded below using their upper coordinate bounds. If the virtual density bound is at most $c$, the smaller instance is feasible by minimality and lifts through the reservations.
4. [Retiring-column reinsertion](../counterexamples/retiring_column_reduction.md), choosing $p\in\{1,2,3\}$ for each suffix task. The box-wide forbidden-phase bound is $\min(3-p,\lfloor3(n-1)/(l_j-p)\rfloor)\max(0,u_j-pa)$ for $p<3$, requiring $u_j-pa\le a-1$, and zero for $p=3$. A small knapsack minimizes the density upper bound subject to total risk at most $a-2$. At a successful bound the smaller virtual instance is schedulable by minimality; at least one reinsertion phase remains. See the linked lemma for physical lifting. Again use a rational multiplier $\lambda$ and endpoint maxima of the convex function of $1/e$ for fixed $p$.
5. Monotone grouping certificates and day-by-day word replay. Heuristics or bounded DFS only *propose* a word; all accepted words are checked, and their sorted requirement vectors may certify later boxes. Failure to find a word leaves the box open or causes subdivision. Splitting at an integer midpoint with sortedness propagation covers the original region.

The implementation is not a general infeasibility oracle. Its correctness is relative to minimum-task selection at cap $9/10$ and the existing lemmas explicitly cited here. The code has not been Agda-formalized.

## 6. Reproduction and current ledger

From `3-Visits/`:

```sh
python3 -B scripts/density_bounds/check_density_09_constants.py
python3 -B scripts/anchors/check_paired_rounding.py
c++ -O3 -std=c++17 -Wall -Wextra scripts/density_bounds/check_density_09.cpp -o /tmp/check-density-09
/tmp/check-density-09 --self-test
/tmp/check-density-09 6 0 500000 1
```

The last command takes a minimum, an optional task count (0 means all), a per-root box budget, and grouping mode (0 disabled, 1 uniform, 2 uniform plus paired). Mode 1 reproduces the completed native ledgers in `data/density_09_a*.csv`. `closed` is required for every task count from $a+2$ through $\lfloor(21a-1)/5\rfloor$ to close a minimum. A time limit or an `unresolved` status does not close any unverified root. The partial $a=13$ ledger records only $n=15,16,17$.

The search was run with the strengthened reservation and phase-knapsack rules for every minimum 6–12. The ledgers preserve the counters from that run; the final paired mode is opt-in, so mode 1 leaves those search decisions unchanged. Minima 6–8 were also replayed against the final source and the resulting CSVs matched exactly. The two DP implementations agree with separate quadratic reference recurrences on 20,000 uniform and 4,000 fixed-capacity paired seeded tests. The paired augmentation replay constructs exact fractional allocations, performs integer bipartite matching, extracts triples and verifies every actual first date and return gap for 292 inputs. One separating example has 27 classes and 161 tasks, density approximately 0.945049, uniform augmented density 1.008519, and paired augmented density 0.994918. These are regression tests rather than a proof for every input; the analytic lemmas above supply the universal guarantees.

**Limits of this approach.** The minimum-task searches for $13\le a\le148$ are unfinished here. The [universal guarantee](prefix_scale.md) does not depend on this pruning code or these searches.
