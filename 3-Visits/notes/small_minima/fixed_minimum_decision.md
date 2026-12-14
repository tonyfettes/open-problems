# Finite searches at density one with a computable global cutoff

Let $a$ be the smallest integer deadline and $n$ the number of tasks. At density at most one, set $A=\max\{A_{\rm ent},\lceil100U(B)/99\rceil\}$. The large-minimum theorem gives $a_0\le A$, where a terminating single-band coverage search determines $U(B)$. The value of $A$ has not been computed. The following independent argument gives a finite decision for **each specified value of $a$**. [Computable global cutoff](../large_minimum/computable_large_minimum.md)

**Improved task-count bounds.** The [logarithmic prefix comparison](../counterexamples/log_prefix.md) gives $n+11<67.205a$ for a specified exact minimum, and $n<4.89a$ in the global search. [Retiring the prefix](../counterexamples/prefix_retirement.md) also gives $n<4a+90$ globally. The original arguments and the search ranges used in the ledgers are preserved below.

## A finite decision with minimum exactly a

**Theorem.** If there is a counterexample with minimum exactly $a$, one has
$$
                      n<6912(a+1)^2,\qquad d_n\le3n-3 .
$$
Thus every prescribed finite list of minima has a terminating exhaustive test. This assertion about an exact minimum uses no cases of the large-minimum theorem.

Suppose a counterexample exists and choose one with the fewest tasks **among those with minimum exactly $a$**. Write $a=d_1\le\cdots\le d_n$. Every nonempty proper prefix is feasible by this choice. In particular $d_n\le3n-3$, since otherwise three consecutive visits to its task could follow a compacted schedule for the other $n-1$ tasks.

Set $\varepsilon=1/(a+1)$, $M=9(a+1)^2$, $R_i=\sum_{j\le i}1/d_j$ and $r_i=R_i-\varepsilon$. Then $0<r_i<1$. Every instance of minimum at least $M$ and density at most $1-\varepsilon$ has a perpetual schedule by [Gąsieniec et al., Corollary 1](https://hal.science/hal-04242338v1/document#page=19). Keep three visits to each task. At a cut $1\le i<n$, write $D=d_{i+1}$. If $D\ge M+3i$ and $D r_i\ge3i(1-\varepsilon)$, the suffix with all deadlines reduced by $3i$ has minimum at least $M$ and density at most
$$
             (1-R_i)D/(D-3i)\le1-\varepsilon .
$$
Its schedule can follow the prefix. Thus at least one of the two inequalities must fail. Either failure implies $D<(M+3i)/r_i$ and hence
$$
 r_{i+1}>r_i\left(1+\frac1{M+3i}\right),\qquad
 r_i\le\left(\frac{M+3i}{M+3n}\right)^{1/3}.                 \tag{1}
$$
For the second bound, cube each factor, use $(1+1/x)^3\ge1+3/x$ and telescope to $r_n<1$.

We can assume $n>4M$. Put $x_t=1/d_t$ and $j=\#\{t:d_t\le4M/3\}$. The first term of $r_i$ is $r_1=1/[a(a+1)]\ge3/(4M)$.
If $j\ge M/9$, take $i=M/9$. The first $i$ terms of $r_i$ are each at least $3/(4M)$, so $r_i\ge1/12$. By (1), $M+3n\le12^3(4M/3)$, giving $n<768M$.

Otherwise $1\le j<M/9$. After subtracting $3j$ from the suffix deadlines, their minimum exceeds $M$. Its density must then exceed $1-\varepsilon$, so the density increase exceeds $r_j\ge3j/(4M)$. Since $3j/d_t<1/4$ for $t>j$,
$$
 \frac{3j}{4M}\ <\ \sum_{t>j}\frac{3j x_t^2}{1-3j x_t}
             \ \le\ 4j\sum_{t>j}x_t^2 .
$$
Take $i=4M$. In $j<t\le i$, every $x_t\le3/(4M)$ and their sum is at most $r_i$. For $t>i$, all $i$ terms of $r_i$ are at least $x_t$, including $r_1$, and $\sum_{t>i}x_t\le1$. These two ranges give
$$
          \frac3{16M}<\sum_{t>j}x_t^2
             \le\frac{3r_i}{4M}+\frac{r_i}{4M}=\frac{r_i}{M}.
$$
Equation (1) with $r_i>3/16$ now gives $M+3n<13M(16/3)^3$, whence $n<658M$. Both cases prove $n<768M=6912(a+1)^2$.

## The smaller search for the whole conjecture

If the aim is to decide whether **any** counterexample exists, choose one with the fewest tasks over all minima. The [stronger global span](../density_bounds/three_date_span.md) then gives
$$
    n\le\left\lfloor\frac{7+3\sqrt5}{2}\,a\right\rfloor,\qquad
    d_j\le n+2j-3\quad(2\le j\le n).
$$
Indeed if $d_j\ge n+2j-2$, finish the prefix of length $j-1$ and give the remaining $n-j+1$ tasks three ordinary rounds. The latest first visit is on day $n+2j-2$. Also $d_2<3a$: otherwise the first task could finish on days 1,2,3 and the shortened suffix would have density at most $(1-1/a)d_2/(d_2-3)\le1$ and fewer tasks. The small-minimum theorems and the cutoff $A$ leave the integer boxes for $6\le a<A$. Sorted vectors of density at most one are decidable inside each box by checking words of length $3n$ with three copies of each label. Eliminating a box using global minimality excludes a *least* counterexample there; the fixed-minimum theorem above also works when other minima are unknown.

For $a=6$ the upper count is 41 and the second deadline $p$ is between 6 and 17. The [second-deadline theorem](../fixed_count/second_minimum.md) covers $n\le p+1$. The [box checker](../../scripts/small_minima/check_least_minimum.cpp) closes every remaining box, with $p+2\le n\le41$. It starts with the coordinate bounds above, excludes boxes by density, proves a suffix tightened by $3i$ has density at most one, or checks a three-visit word against the lower endpoints of a box. Subdivision preserves every sorted candidate. The suffix test uses the [reciprocal chord bound](minimum_five.md#certifying-a-whole-box-of-sorted-deadlines), with integer rounding in the direction that increases the bound. The final run visited 303,226 boxes. A separate Python calculation using exact least-common-multiple units also closed all twelve branches. This eliminates 6 as the minimum of a globally least counterexample. To replay the C++ check from the repository root, run

```sh
c++ -O3 -std=c++17 3-Visits/scripts/small_minima/check_least_minimum.cpp -o /tmp/check-least
CHECK_LEAST_CACHE=0 /tmp/check-least 6
```

For the minimum-seven search another certificate reserves fixed legal dates for one or both of the first two labels, whose deadlines are $a,p$. Write $h(d)$ for the largest number of reservations in any $d$ consecutive days. On the free days it suffices to give an unreserved label of true deadline $d$ a deadline $d-h(d)$. For any $\lambda\ge0$, the contribution of all labels after the first two to this tightened density is at most
$$
 \lambda(1-1/a-1/p)+
 \sum_{j\ge3}\ \max_{l_j\le d\le u_j}
          \left(\frac1{d-h(d)}-\frac{\lambda}{d}\right).
$$
Add the tightened density of either of the first two tasks that was left unreserved. If the result is at most one, the free-day instance is feasible by global minimality and lifts through the reservations. Each maximum is over a finite interval of integers; the checker uses upward bounds. This test also applies to a smaller box obtained by assuming a proposed lower bound on a coordinate.

For $a=7$ the global span gives $n\le47$. The checker closes all fourteen second-deadline branches $7\le p\le20$, over $p+2\le n\le47$. The combined run visited 7,446,967 boxes. A second deadline of at least 21 allows the one-task prefix split. In the boundary branch $p=15$, for example, $1,8,14$ and $15,30,45$ are disjoint legal triples for the first two tasks and can be used in the window test. Run the same executable as `/tmp/check-least 7`. With the Pareto cache and prefix bound below, the minimum-seven regression visits 101,193 boxes. Later exact replays close $8\le a\le 13$ in the globally fewest-task search. See the [replay status](fixed_minimum_replay_status.md) for coverage and remaining profiles.

## Closing the minimum-eight search by Pareto word caching

At $a=8$, the global span gives $n\le54$, $d_n\le159$ and the second-deadline reduction leaves the 600 pairs $8\le p\le23$, $p+2\le n\le54$. The reservation and multiplicity certificates used at minimum seven apply here as well. In a globally least counterexample the prefix densities satisfy $R_{i+1}>R_i(1+1/(3i))$. Starting from $R_n\le1$, this gives upper bounds for every prefix; the checker computes these backwards with upward rounding and uses the rounded-down density of the upper corner as a lower bound.

For any legal word $w$ with exactly three visits to every task, put

$r_i(w)=\max\{t_{i,1},t_{i,2}-t_{i,1},t_{i,3}-t_{i,2}\}.$

Sort these requirements and relabel the word accordingly. If $r_i(w)\le l_i$ at every rank of a sorted deadline box, the same word certifies the entire box. Store such canonical words with their requirements, discard a stored requirement vector if another is componentwise no larger, and replay the physical word on every cache hit. The cache is optional: deleting a word never removes a search obligation. A capacity limit of 1024 suffices for the following run, whose largest frontier contains 211 words.

The complete minimum-eight run, without any external word proposals, verifies all sixteen second-deadline branches and all 600 pairs. It visits 678,962 boxes, with 265,984 word certificates (including 253,046 cache hits), 2,170 cuts and 71,415 structural certificates. A full run with undefined-behavior and bounds sanitizers gives identical non-time metrics. The [per-pair ledger](../../data/least_minimum_eight.csv) records the run; an independent audit compares the non-time counters and verifies coverage and complete binary-tree accounting. Replay from the repository root:

```sh
c++ -O3 -pthread -std=c++17 3-Visits/scripts/small_minima/check_least_minimum.cpp -o /tmp/check-least
unset CHECK_LEAST_WORDS CHECK_LEAST_DUMP_WORDS
CHECK_LEAST_CACHE=1024 /tmp/check-least 8 > /tmp/check-least-eight.log &&
python3 3-Visits/scripts/small_minima/audit_least_minimum_eight.py /tmp/check-least-eight.log
```

Thus a globally least counterexample to density-one 3-Visits must have minimum at least 9.

To audit the canonical word records as well, rerun with `CHECK_LEAST_DUMP_WORDS` pointing to a new, empty file and pass that filename as the second argument to the Python audit. The audit checks coverage accounting and canonical physical words, not an independent proof of every theorem-based pruning step. A fresh serial run on December 10 reproduced all 600 recorded non-time counters.

### Extending the native checker through minimum eleven and closing minimum fourteen

For $a\ge9$ the [same native checker](../../scripts/small_minima/check_least_minimum.cpp) adds theorem-based box propagation and internal-box word repair while keeping the exact historical execution paths for $6\le a\le8$:

- Boundary and multiplicity propagation enforces $d_{n-3}\ge n$ ([two long deadlines](../fixed_count/two_long_deadlines.md)), $d_{n-2}\ge n+1$ ([one long deadline](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline)), $d_{n-1}\ge\max(n+2,a+5)$ ([upper deadline](../fixed_count/upper_deadline.md) and [span four](../fixed_count/width_four.md)), $d_2\le n-2$ ([one deep short deadline](../fixed_count/second_minimum.md#second-construction)), and $m_D\le\min(D-5,n-7)$ ([six exceptions](../common_deadline/six_exceptional_tasks.md) and [four vacant columns](../common_deadline/deficiency_four.md)).
- Upper endpoints $u_i$ are tightened dynamically inside each box by the prefix-cut bound $d_i\,\text{prefix}[i]<3iQ$, alongside the [retiring-column reinsertion criterion](../counterexamples/retiring_column_reduction.md) on fixed ranks and three-task reservation tables indexed by $l_3$.
- At internal boxes whose lower corner passes the $O(n)$ prefix-demand test across days $1,\dots,3n$ and has density near one (or lies close to a cached Pareto requirement vector), deterministic day-swap local repair and slack polishing search directly for a physical word certifying the entire box. At singletons, backtracking uses exact FIFO dominance within each `(deadline, visit_count)` class.

Setting `CHECK_LEAST_JOBS=8` distributes `(second, n)` pairs across worker threads with isolated per-pair caches and identical deterministic counters. Complete standalone runs close $a=9$ (all 765 pairs, 249,684 boxes, 19,204 canonical words), $a=10$ (all 950 pairs, 851,858 boxes, 47,491 canonical words), and $a=11$ (all 1,155 pairs, 2,716,422 boxes, 105,804 canonical words), and also close all 27 previously unresolved root profiles of $a=14$ (5,900,629 boxes, 81,677 canonical words; zero cache evictions at capacity 8192). Replay and audit from the repository root:

```sh
CHECK_LEAST_JOBS=8 /tmp/check-least 9 > /tmp/check-least-nine.log &&
python3 3-Visits/scripts/small_minima/audit_least_minimum.py --minimum 9 --ledger 3-Visits/data/least_minimum_nine.csv /tmp/check-least-nine.log
CHECK_LEAST_JOBS=8 /tmp/check-least 10 > /tmp/check-least-ten.log &&
python3 3-Visits/scripts/small_minima/audit_least_minimum.py --minimum 10 --ledger 3-Visits/data/least_minimum_ten.csv /tmp/check-least-ten.log
CHECK_LEAST_JOBS=8 /tmp/check-least 11 > /tmp/check-least-eleven.log &&
python3 3-Visits/scripts/small_minima/audit_least_minimum.py --minimum 11 --ledger 3-Visits/data/least_minimum_eleven.csv /tmp/check-least-eleven.log
```

Together with the [later replay exclusions](fixed_minimum_replay_status.md) for $a=12,13$ and the earlier 2,322 profiles of $a=14$, every root profile through $a=14$ is now certified, leaving $15\le a<A$ for any globally fewest-task counterexample (and $12\le a<A$ from the standalone native ledgers alone). Computing $A$ and completing that remaining search are still outstanding.

## An explicit saving for separated sparse exceptions

In the [reservation argument](../binary_bands/off_resonance_outliers.md#the-shared-price-distribution-restricts-the-compatible-ratios), let the original outlier count be $q$ and let $Q\le3q$ include the transferred anchors ($q$ per populated band). Suppose every ratio $e_i/g$ of these $Q$ reserved tasks, including the transferred anchors, is in $[c,B_0]$, $0<c\le1\le B_0$. For each allowed harmonic candidate, at least $\delta q$ true outliers are at distance at least $\epsilon$ from it, with $0<\delta\le1$. The allowed triples are $\{1,3/2,3\}$, $\{2/3,1,2\}$, $\{1/3,1/2,1\}$ for a single anchor and only $\{2/3,1,2\}$ for anchors at both one and two. Put
$$
 \tau=\min(10^{-8},\epsilon/16384),\quad
 \eta=\min(1/200,\epsilon/32),\quad
 \kappa=\delta\tau/B_0 .
$$
On an auxiliary grid of length $D$ per row, let all effective deadlines $E_i$ be at least 200 with $E_i/D\le B_0$. Suppose each anchor's grid ratio is within $\eta$ of its center and the separated outliers are still at distance at least $\epsilon/2$. The [price-deficit argument](../large_minimum/harmonic_concentration.md#one-set-of-ratios-for-all-good-classes) then saves at least $\kappa q$ against the sum of the grid reciprocal weights. In fact choose the least-deficit member from each anchor group and from each group of separated outliers. If all selected deficits are at most $\tau$, their harmonic labels $r_i$ belong to a single copy of $\{1,2\}$ or $\{1,3/2,3\}$. Relative to the selected first anchor $*$, the pairwise bound gives $|E_i/E_*-r_i/r_*|\le1200\tau$. Hence $E_i/D$ is within $3\eta+2400\tau<\epsilon/2$ of $r_i/r_*$. If present, the second anchor must have label ratio exactly two since $4\eta+2400\tau<1/6$ and the possible ratios have separation at least $1/6$. In either case some allowed candidate contains every selected label ratio, contradicting its separated witness. Thus one group, of size at least $\delta q$, has deficits above $\tau$, and $\sum_i(D/E_i)b_{E_i}\ge\kappa q$.

For explicit rounding, let $w$ bound the actual anchor widths in days, let $h=\lceil\lceil g+w\rceil/D\rceil$, and use $E_i=\lfloor(e_i-6Q-1)/h\rfloor$. Choose
$$
 T=\min(c/2,\eta/2,\epsilon/2,\kappa c^2/24),\qquad
 D\ge\max(400/c,2/T).
$$
It suffices that
$$
 w/g\le\eta/2,\qquad B_0(w+D+1)+6Q+1\le gT/2,\qquad q\ge24D/\kappa .
$$
Indeed $0\le e_i/g-E_i/D\le[B_0(w+D+1)+6Q+1]/g+1/D\le T$. Thus $E_i/D\ge c/2$, all effective deadlines are at least 200, the separation hypotheses hold, and rounding the $Q$ reciprocal weights increases their sum by at most $2QT/c^2\le\kappa q/4$. The six extra visits per grid slot from [integral rounding](../binary_bands/off_resonance_outliers.md#choosing-and-rounding-the-reservations) increase the window charge by at most $6D\le\kappa q/4$. Write $I$ for the reservations in the first window and $J$ for the largest window count. The resulting bound is $(I+2J)/3\le g\sum_{i=1}^Q1/e_i-\kappa q/2$. The formula takes the separation parameters as inputs; obtaining tolerances for the complementary near-resonant constructions is a separate step.

## From quantitative concentration to the global cutoff

The [explicit concentration estimate](../quantitative/quantitative_concentration.md) gives $n<65a$, $d_n<195a$ for a least counterexample preserving any prescribed lower bound on the minimum. At $a\ge10^{40}$ its two or three harmonic bands have half-width $w<1.1\cdot10^{-7}a$ and fewer than $1.1\cdot10^{-7}a$ exceptions. In the three-center case $g\ge(a-w)/6$ because at least one ordinary deadline lies in a band with largest center $6g$. Put $u=w+q+1$ (round the width up if necessary). Then $g\ge2000u$ and every deadline exceeds $100u$. The [three-band construction](../harmonic/three_bands_with_outliers.md) shows that one of the outer populations must be less than $2000u$. Its removal leaves two centers in ratio $1:2$ or $2:3$ and fewer than $0.00045a$ exceptions in total. All these are bounds on necessary structure.

At the one-band end, let $B$ be the number outside one narrow band of $m$ ordinary deadlines and let $N=m+B$. Under [the numerical width hypotheses](../large_minimum/finite_exception_cap.md), any failure has $\sum_i(1-d_i/N)_+<63B$. For decreasing deficits $b_i$, a target $\eta>0$ and starting index $L$, one of the dyadic cuts up to $2^{\lceil126B/\eta\rceil}L$ has $\ell b_{\ell+1}<\eta$. This replaces waiting for a convergence rate of the whole sequence by a finite choice. A flat deficit list of height $1/T$ and length $T$ illustrates why a tail bound valid for *every* index beyond a fixed one does not follow from summability with a known norm.

For globally least counterexamples the [sampling argument](../large_minimum/sampling_template_bound.md) bounds the number outside the union of three fixed-width harmonic neighborhoods. At the single-populated-band entry the [uniform count for one window](../large_minimum/ratio_independent_exception_bound.md) applies to all proportions between the two other centers, including an empty group. Its three finite coverage searches define a computable $B$, and thus a computable $63B$ for the deficit cutoff above. An [alternative witness estimate](../large_minimum/bounded_template_exceptions.md) handles prescribed narrow anchor bands.

The [effective reduction to the single-band entry](../large_minimum/general_to_single_band.md) applies to arbitrary infeasible inputs above $10^{400000}(T+2)^{180}$, for a computable finite-coverage stopping depth $T$ that has not been evaluated. Restricted minimization and concentration restore the span below twenty. Sampling around both binary centers and scheduling the surviving third group bound the absolute deviations required by the populated-binary calendar. The resulting single-band counterexample has minimum at least $0.99$ times the original minimum.

The final single-band search uses $B$ and the deficit bound $63B$. Each finite or infinite admissible profile has a certificate that covers an open neighborhood and lifts to integer dates at a computable scale. A finite subcover proves termination and determines the uniform threshold $U(B)$. For $a\ge A$, the entry reduction would preserve a minimum of at least $0.99a\ge U(B)$, where the single-band construction supplies a schedule. This gives a stopping rule for the finite box searches. With the later replay exclusions and the closing of the 27 remaining minimum-fourteen profiles, the residual range for globally fewest-task counterexamples is $15\le a<A$. Computing $A$ and exhausting those remaining boxes are both outstanding. [Single-band certificates and global bound](../large_minimum/computable_large_minimum.md)
