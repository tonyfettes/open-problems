# Initial results for 3-Visits and higher $k$-Visits

This note studies density thresholds and combinatorial structure in finite $k$-Visits scheduling, especially $k=3, 4$. Each task receives exactly $k$ visits. Its initial wait and successive visit gaps are at most its integer deadline $d_i$, and the density is $\rho=\sum_{i=1}^n 1/d_i$.

For prior results, Section 7 of the ICALP 2026 paper gives 3-Visits examples where canonical dates and first-visit ordering fail. Section 5 studies density thresholds for general $k$. [Kanellopoulos et al., Hardness, Tractability and Density Thresholds of Finite Pinwheel Scheduling Variants](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## Overview of results

| Result | Scope and conclusion | Evidence |
|---|---|---|
| [Prefix scaling](prefix_scale.md) | Universal guarantee $\rho\le19/20$ for three visits | Scaling proof and exact verification with at most 38 tasks |
| Exact threshold for $\{2,3,M\}$ | $k$-Visits is feasible exactly when $M\ge M^*(k)=\lceil(3k+1)/2\rceil$ | Proof and Z3 verification through $k=10$ |
| First failure of density $1$ | For $k=4$, $\{2,3,6\}$ ($\rho=1$) and $\{4,5,5,5,7\}$ ($\rho=139/140$) are infeasible. For $k\ge 5$ there are explicit three-task counterexamples with $\rho<1$. | Proof and exhaustive check |
| [Distinct deadlines and limited repetition](distinct_returns.md) | Density $\log(71/25)>1$ for distinct deadlines. At density one, every interval of $k$ deadline values may contain up to $k+\lfloor d_{\min}/16\rfloor$ tasks. | Analytic proof and finite checks |
| [Three arbitrary deadline classes](../few_classes/three_classes.md) | Density one suffices for all positive multiplicities and arbitrary deadlines. | Proof and day-by-day checks |
| 3-Visits with minimum deadline at least $n-1$ | With arbitrarily many distinct deadlines, $d_{\min}\ge n-1$ and $\rho\le 1$ guarantee feasibility by an explicit $O(n)$ construction. For 4-Visits there is a counterexample for every $n\ge 3$. | Proof and 48,403 day-by-day checks |
| [3-Visits with deadline span at most four](../fixed_count/width_four.md) | For any $n$ and multiplicities, $\rho\le1$ suffices | Explicit construction and finite boundary check |
| [Six arbitrary exceptions and one common deadline](../common_deadline/six_exceptional_tasks.md) | Any number of common tasks and six arbitrary deadlines are feasible at density at most one. | Fourteen unbounded rows, 273 visit words and an independent elimination check |
| [Five arbitrary exceptions and one common deadline](../common_deadline/five_exceptional_tasks.md) | If all but at most five tasks share a deadline, density at most one suffices. Exceptional deadlines and the common multiplicity are unbounded. | 128 visit words, negative-cycle check and independent elimination |
| [At least $D-4$ tasks sharing deadline $D$](../common_deadline/deficiency_four.md) | $D\ge5$. The other tasks may have arbitrary counts and deadlines. Density at most one suffices. | Finite-width box checks and six unbounded certificate rows |
| [At least $D-3$ tasks sharing deadline $D$](../common_deadline/deficiency_three_finite.md) | $D\ge4$. The other tasks may have arbitrary counts and deadlines. Density at most one suffices. | Prefix decomposition, finite certificates and coverage of four unbounded parameter families |
| One-day offsets in two deadline bands | Around [$g$ and $2g$](../harmonic/harmonic_off_count.md) or [$g$ and $3g$](../harmonic/ternary_harmonic_perturbations.md) each band may vary by one day in either direction. Density at most one suffices for all multiplicities. | Explicit construction and boundary checks |
| [A single band near the task count](../fixed_count/cumulative_rows.md) | If $\lvert d_i-n\rvert\le W$ then $n\ge7W$ suffices for all multiplicities | Three-row construction with cumulative capacities |
| [One populated middle band and two sparse outer bands](../sparse_bands/sparse_outer_secondary.md) | Growing $q=o(N)$ deadlines near $2N/3$ and $2N$ fit beside the main band $N+o(N)$, together with $o(q)$ arbitrary further deadlines. All splits are covered at density at most one with diverging minimum. | [Fast-majority dates](../sparse_bands/fast_majority_secondary.md), [two-anchor reduction](../sparse_bands/secondary_outer_profile.md), and [slow-majority return dates](../sparse_bands/slow_majority_secondary.md) |
| [One ordinary band with sparse deadlines near three halves and three times its period](../sparse_bands/sparse_slow_pair.md) | Every split fits at density one. If the total sparse count grows, a further list of size little-oh of that count also fits for every split. | Three-row calendars, weighted reciprocal bounds and a two-anchor reduction |
| [One populated band with a growing sparse half-period group](../sparse_bands/sparse_half_secondary.md) | At density at most one, $q\to\infty$, $q=o(N)$ tasks of deadlines $N/2+o(N)$ fit beside the ordinary $N+o(N)$ band together with $o(q)$ further tasks of arbitrary deadlines. | [Four-row construction](../single_band/single_sparse_half_period.md), prescribed exceptional dates and [third-period groups](../single_band/single_sparse_thirds_and_halves.md) |
| [Structural reduction for general single-band outliers](../single_band/single_band_sparse_reduction.md) | On a reduced counterexample sequence, each fixed relative neighborhood of $N$ contains all but boundedly many tasks. At most $A$ deadlines exceed $N+A$ for some fixed $A$, and $\sum_i(N-d_i)_+=O(N)$. | [Infinite summable profiles with any fixed number of slower tasks](../single_band/fixed_slow_carry.md), [bounded faster tasks](../single_band/single_band_fast_chains.md) and [slower tasks](../single_band/single_band_slow_chains.md) |
| [Two bands near single and double periods](../binary_bands/binary_bands.md) | Within $g\pm w,2g\pm w$, the construction handles $w=o(\sqrt g)$ when both group counts are fixed positive fractions of $g$. For each fixed $w$ and arbitrary counts there is a [terminating algorithm](../binary_bands/binary_band_decision.md). | Explicit construction and finite reduction |
| [Two populated binary bands and boundedly many arbitrary outliers](../binary_bands/binary_bounded_outliers.md) | Deadlines in $g\pm o(g)$ and $2g\pm o(g)$ may vary independently. With a fixed upper bound on all other tasks and minimum deadline tending to infinity, density at most one suffices. | Shared third-row visits, displacement bounds and a construction for zero limiting surplus |
| [Two populated binary bands and a sublinear number of arbitrary outliers](../binary_bands/binary_growing_outliers.md) | If the minimum deadline tends to infinity, density at most one suffices for $g+o(g),2g+o(g)$ and $q=o(g)$ unrelated deadlines. Both ordinary populations are at least a fixed multiple of $g$. | Shared return dates spaced on the scale $g/n$ for a slowly growing prefix of $n$ tasks, and a bound on each intervening interval |
| [Two bands near double and triple periods](../two_three/two_three_frame.md) | Within $2g\pm w,3g\pm w$, assume $g\ge2000(w+1)^2$ and group counts at least $250(w+1),50(w+1)$ respectively. For each fixed width and arbitrary counts there is a [terminating algorithm](../two_three/two_three_decision.md). | Two small six-row schedules |
| [Exact 2-to-3 deadlines and an arbitrary third deadline](../two_three/two_three_rare_reduction.md) | $a$ tasks of deadline $2g$, $b$ of $3g$, and $k$ of $e$. Density at most one suffices for $k\le6$ or $4k\le\min(a,b)$, with arbitrary $e,g$. | [Four small schedules](../two_three/sparse_exact_two_three.md) and finite reduction |
| [Deadlines $2g,3g-1$ and one arbitrary deadline](../harmonic/offset_one_rare.md) | Feasible at density at most one for all positive integers $g,e$ and all ordinary counts | Five-column table and 22 scalable small calendars |
| [Two bands near 2 to 3](../two_three/two_three_nine_rows.md) and [two bands near 1 to 3](../harmonic/ternary_rare.md) | The third deadline $e$ is arbitrary. Sufficiently large ordinary groups explicitly absorb $k$ tasks of deadline $e$. Fixed $k$ and a fixed offset bound give a [finite decision procedure](../two_three/affine_two_three_decision.md) for all counts. | Nine-row construction and reserved dates |
| [The first nine multiples of one time unit](../harmonic/integral_periods.md) | $d_i\in\{g,2g,\ldots,9g\}$, arbitrary $g$ and multiplicities, density at most one | Remove whole columns and verify all remainder instances day by day |
| [Three simultaneously perturbed bands](../harmonic/fully_perturbed_tiers.md) | Within each band deadlines can differ from $2g,3g,6g$ by up to $w$ days if the two outer bands each have at least $200w$ tasks. With one-day offsets only in the longest band the [counts are arbitrary](../harmonic/three_harmonic_tiers.md). | Explicit schedule |
| [Positive density bound for each deadline class](../counterexamples/rare_deadline_class.md) | For fixed $\sigma>0$, feasibility holds if every class present has density at least $\sigma$ and the minimum deadline is sufficiently large. For rational $\sigma$ all scales admit a finite decision procedure. | Day prices and explicit constructions for the ratios |
| Large exhaustive 3-Visits checks ($\rho\le 1$) | Arbitrary deadlines $n\le 9$ (3,728,100 instances), three deadlines $n\le 16,a\le 20$ (162,850), four deadlines $n\le 13,a\le 14$ (1,373,065) | **0 counterexamples** |
| Failure of canonical reserved dates for 3-Visits | Smallest examples at $n=3$, $d=(2,4,4)$ ($\rho=1$), and at $n=4$, $d=(3,4,5,5)$ ($\rho=59/60$) | Three-line proof and exhaustive check |
| Failure of within-class round robin for 3-Visits | $(15,18,20)$ with multiplicities $(5,3,10)$ ($\rho=1$) is feasible for 3-Visits but admits no order-preserving round-robin schedule within classes | Exact Z3 check |
| Distinct deadlines for 3-Visits | The counting condition $H(u)+H(\lfloor u/2\rfloor)+H(\lfloor u/3\rfloor)\le u$ already fails to suffice at $n=3$ for $\{2,3,4\}$. The family $\{2,3,4,M\}$ gives a distinct-deadline threshold bound of $\le 13/12$. | Proof and exhaustive check for $n\le 8$ |

---

## 1. Exact $\{2,3,M\}$ threshold for $k$-Visits and failure of density one for $k\ge 4$

**Theorem 1.** For every integer $k\ge 2$, the three-task instance $\{2,3,M\}$ is feasible for $k$-Visits if and only if

$$
M \ge M^*(k) = \left\lceil\frac{3k+1}{2}\right\rceil .
$$

It follows that for every $k\ge 2$, the exact $k$-Visits density threshold $\theta_k$ satisfies

$$
\frac{5}{6}\ \le\ \theta_k\ \le\ \frac{5}{6}+\frac{1}{\lceil(3k-1)/2\rceil}\ \xrightarrow{k\to\infty}\ \frac{5}{6}.
$$

In particular,
- **$k=3$.** Here $M^*(3)=5$. The instance $\{2,3,5\}$ ($\rho=31/30>1$) remains feasible, so this family has not yet produced a counterexample at or below $1$.
- **$k=4$.** Here $M^*(4)=7$, so **$\{2,3,6\}$ ($\rho=1$) is infeasible for 4-Visits**.
- **$k=5$.** Here $M^*(5)=8$, so **$\{2,3,7\}$ ($\rho=41/42\approx0.9762<1$) is infeasible for 5-Visits**.

**Proof.** Call the tasks $A(d=2)$, $B(d=3)$ and $C(d=M)$.

**Blocking lemma.** If $A$ and $B$ both have visits remaining after day $t$ in a valid schedule, then day $t\ge 2$ cannot visit $C$.
Indeed, if day $t$ visits $C$, then $A$ is unfinished after $t$ and $d_A=2$ forces day $t+1$ to visit $A$. If $t=2$ then $a_1\le 2$ forces day $1$ to visit $A$. The first three days are `A C A`, contradicting $b_1\le 3$. If $t\ge 3$ then $A$ has started by $t-1$, again forcing $t-1$ to visit $A$, so $(t-1,t,t+1)$ is `A C A`. The last visit to $B$ before $t$ is at most $t-2$, and the next is at least $t+2$, a gap of at least $4>3$, a contradiction.

**Necessity.** First, $B$ cannot finish before $A$ earlier than day $M^*(k)$. If $B$ finishes on day $T_B$ with $A$ still unfinished, then in $[1,T_B]$ task $A$ occupies at least $\lfloor T_B/2\rfloor$ days, leaving at most $\lceil T_B/2\rceil$ for $B$ and requiring $T_B\ge 2k-1$. For $k\ge 3$ we have $2k-1\ge M^*(k)$. (For $k=2$, $T_B=3$ forces $A$ onto days $2$ and $4$ only. Then $C$ first visits on day $5$ or later, or conflicts with $b_1=1$.) Similarly when $c_1=1$ the task $B$ cannot finish before $A$ earlier than day $M^*(k)+1$. This settles the case where the deadline-three task finishes first. In the remaining case the blocking lemma places the first $C$ at $t\ge 2$ after the last of the $k$ visits to $A$. Denote that final visit day by $T_A$.

- **Case 1 ($c_1\ge 2$).** Only $A,B$ occupy $[1,T_A]$. Since $d_B=3$, task $B$ appears at least $\lfloor T_A/3\rfloor$ times in $[1,T_A]$, leaving at most $T_A-\lfloor T_A/3\rfloor$ visits for $A$.
  - For $k=2m$ we need $T_A\ge 3m-1$. If $T_A=3m-1$ then $B$ occurs in $[1,3m-1]$ only $m-1$ times. Its $m-1$-th visit is by $3m-3$, forcing day $3m$ to visit $B$ and giving $c_1\ge 3m+1=M^*(2m)$. If $T_A\ge 3m$ then directly $c_1\ge T_A+1\ge 3m+1$.
  - For $k=2m+1$ we need $T_A\ge 3m+1$, so $c_1\ge T_A+1\ge 3m+2=M^*(2m+1)$.
- **Case 2 ($c_1=1$).** Only $A,B$ occupy $[2,T_A]$. There $B$ appears at least $\lfloor T_A/3\rfloor$ times, leaving at most $(T_A-1)-\lfloor T_A/3\rfloor$ visits for $A$.
  - For $k=2m$ we need $T_A\ge 3m+1$, giving $c_2\ge 3m+2$ and a gap of $c_2-c_1\ge 3m+1=M^*(2m)$.
  - For $k=2m+1$ we need $T_A\ge 3m+2$. When $T_A=3m+2$, task $B$ occurs in $[2,3m+2]$ only $m$ times, forcing day $3m+3$ to visit $B$. In either case $c_2\ge 3m+4$, a gap of at least $3m+3>M^*(2m+1)$.

**Sufficiency (explicit schedules).**
- For $k=2m+1$ and $M=3m+2$ take $m$ copies of `A A B`, then `A C B`, then $m$ copies of `C B`, then $m$ copies of `C`.
- For $k=2m$ and $M=3m+1$ take `C A B`, then $m-1$ copies of `A A B`, then `A C B`, then $m-1$ copies of `C B`, then $m-1$ copies of `C`.

Checking the first visit and consecutive gaps task by task verifies the deadlines.

### Lower-density counterexamples for 4-Visits

Exhaustion finds infeasible 4-Visits instances of density **strictly below one** already at $n=5$. The lowest density found within $q=3,n\le 12$ is $535/546\approx0.979853$.

| $n$ | Deadline multiset | Density $\rho$ | 4-Visits | 3-Visits |
|---:|---|---:|---|---|
| 3 | $(2,3,6)$ | $1$ | Infeasible | Feasible |
| 4 | $(3,4,4,6)$ | $1$ | Infeasible | Feasible |
| 5 | $(4,5,5,5,7)$ | $139/140\approx0.9929$ | Infeasible | Feasible |
| 5 | $(4,4,5,6,8)$ | $119/120\approx0.9917$ | Infeasible | Feasible |
| 6 | $(4,5,5,9,9,9)$ | $59/60\approx0.9833$ | Infeasible | Feasible |
| 9 | $(6,7^3,13^5)$ | $535/546\approx0.9799$ | Infeasible | Feasible |

For every $n\in\{3,4,5,6,7,8\}$ the single-short-task family $(n-1, n^{n-2}, \lceil n(n-1)/(n-2)\rceil)$ with minimum deadline exactly $n-1$ is infeasible for 4-Visits (when $n\ge 5$ it has $\rho<1$).

---

## 2. Density one for 3-Visits when $d_{\min}\ge n-1$ and the boundary with 4-Visits

Where 4-Visits fails at $d_{\min}=n-1$, the minimum-deadline construction for 2-Visits ([proofs.md](../../../2-Visits/notes/constructions/proofs.md#4-a-construction-for-minimum-deadline-at-least-n-1)) extends to 3-Visits.

**Theorem 2.** For $n$ arbitrary tasks with $d_{\min}\ge n-1$ and $\rho=\sum_{i=1}^n 1/d_i\le 1$ there is an explicit $O(n)$-time construction of a 3-Visits schedule with any number $q$ of distinct deadlines.

**Proof.** If $d_{\min}\ge n$ repeat the $n$ tasks in the same order three times. For at most two deadlines ($q\le 2$) the two-deadline virtual clocks already give an infinite schedule, hence three visits.

Assume $q\ge 3$. There are $r\ge 1$ tasks of deadline $n-1$, denoted $A_1,\ldots,A_r$. The other $m=n-r$ tasks have deadlines $n+s_1\le\cdots\le n+s_m$, with $s_1\ge 0$ and $s_m>s_1$. From $\rho\le 1$ we get $m\ge 2$. Put $K=\sum_{j=1}^m s_j$. Since the $s_j$ are not all equal, the Cauchy inequality is **strict**.

$$
1\ \ge\ \frac{r}{n-1}+\sum_{j=1}^m\frac{1}{n+s_j}
\ >\ \frac{r}{n-1}+\frac{m^2}{mn+K}.
$$

Rearranging gives $(m-1)K>mr$. Since $s_1<K/m$,

$$
K-s_1\ >\ \frac{m-1}{m}K\ >\ r\quad\Longrightarrow\quad K-s_1\ \ge\ r+1 .
$$

Let **$A_1$ appear twice in round one and complete its third visit at the start of round two**. Once $A_1$ retires in round two, only $n-1$ active tasks remain for round three. Repeating the round-two order gives every remaining task a gap at most $n-1$. Split by $s_m$.

- **Case A ($s_m\ge 2$, equivalently $d_n\ge n+2$).** Set $t=\min(r,s_m-1)\ge 1$. Write $B_1=(A_2,\ldots,A_t)$ of length $t-1$. The remaining $r'=r-t$ short tasks must be assigned to $L_2,\ldots,L_{m-1}$. The available slack is
  $$
  \sum_{j=2}^{m-1}s_j = K-s_1-s_m \ge (r+1)-s_m .
  $$
  Whether $t=r$ (then $r'=0$) or $t=s_m-1$ (then $r'=r-s_m+1$), we have $\sum_{j=2}^{m-1}s_j\ge r'$. Divide the $r'$ short tasks into blocks $S_2,\ldots,S_{m-1}$ with $|S_j|\le s_j$. Use three rounds of exactly $n$ days each as follows.
  ```text
  Round 1  A₁, A₁,  B₁,        L₂, S₂, ..., L_{m-1}, S_{m-1},  L₁
  Round 2  A₁,      B₁,  L_m,  S₂, L₂, ..., S_{m-1}, L_{m-1},  L₁
  Round 3           B₁,  L_m,  S₂, L₂, ..., S_{m-1}, L_{m-1},  L₁,  L_m
  ```
  Check the constraints individually.
  - Task $A_1$ visits on $1,2,n+1$ with gaps $1,n-1$, finishing at the start of round two.
  - Members of $B_1$ occupy days $3,\ldots,t+1$ in round one, $n+2,\ldots,n+t$ in round two and $2n+1,\ldots,2n+t-1$ in round three. They start $\le n-1$ and both gaps are $n-1$.
  - Task $L_m$ visits on days $n+t+1$, $2n+t$ and $3n$. Its first visit satisfies $n+t+1\le n+s_m=d_n$ and the two gaps are $n-1$ and $n-t\le n-1<d_n$.
  - When $L_j$ ($2\le j\le m-1$) swaps with its block $S_j$, from round one to round two the $L_j$ gap is $n+|S_j|\le n+s_j$ and tasks in $S_j$ have gap $n-1$. With $L_1$ on day $n$ all short tasks start $\le n-1$. From round two to round three retirement of $A_1$ moves everything one slot left, giving gaps $n-1$.
  - Task $L_1$ visits on days $n,2n,3n-1$ with gaps $n,n-1\le n+s_1$.

- **Case B ($s_m=1$).** Now $s_j\in\{0,1\}$ and $s_1=0$, with $K\ge r+1\ge 2$ tasks having $s_j=1$. From $\frac{1}{n-1}+\frac{1}{n}+\frac{1}{n+1}\le 1$ we get $n\ge 4$, so $2\le n-1$. Choose two $s_j=1$ tasks called $L_{m-1},L_m$, then among the other $K-2\ge r-1$ tasks with $s_j=1$ choose $r-1$ and call them $P_2,\ldots,P_r$. Write $Q$ for the other long tasks excluding $L_1$. Use the following rounds.
  ```text
  Round 1  A₁,  L_{m-1},  A₁,       P₂, A₂, ..., P_r, A_r,  Q,  L₁
  Round 2  L_m, A₁,       L_{m-1},  A₂, P₂, ..., A_r, P_r,  Q,  L₁
  Round 3  L_m,           L_{m-1},  A₂, P₂, ..., A_r, P_r,  Q,  L₁,  L_m
  ```
  Task $A_1$ visits on days $1,3,n+2$ (gaps $2,n-1\le n-1$), $L_m$ on $n+1,2n+1,3n$ (first visit $n+1$, gaps $n,n-1$), and $L_{m-1}$ on $2,n+3,2n+2$ (gaps $n+1,n-1$). Swapping each $P_i,A_i$ gives gaps $n+1,n-1$ respectively from round one to two. From round two to three retirement of $A_1$ shifts all one slot left, giving gaps $n-1$. This completes the proof.

The [verifier](../../scripts/calendars/verify_theorems.py) checked this construction day by day on 48,403 test instances, including all boundary cases for $n\le 8$ and extremal slack distributions for $n\le 15$.

---

## 3. Large computational checks for 3-Visits at density one

The C++ backtracking solvers with exact multivisit Hall pruning ([solver through eight tasks](../../scripts/search/search_3visits_n8.cpp), [nine-task solver](../../scripts/search/search_3visits_n9.cpp) and [frontier probes](../../scripts/search/probe_3visits_frontiers.cpp)) and the [Z3 verifier](../../scripts/search/check_z3_3visits.py) checked the following boundary instances with $\rho\le 1$. For each fixed prefix of $n-1$ tasks, keep only the smallest last deadline giving density at most one and satisfying $\le 3(n-1)$.

| Range | Boundary instances | Infeasible | Timeouts |
|---|---:|---:|---:|
| Arbitrary deadlines, $n=3..7$ (exhaustive) | 54,462 | 0 | 0 |
| Arbitrary deadlines, $n=8$ (exhaustive) | 392,866 | 0 | 0 |
| Arbitrary deadlines, $n=9$ (exhaustive) | 3,280,772 | 0 | 0 |
| Three deadlines, $n\le 16, a\le 20$ (exhaustive) | 162,850 | 0 | 0 (Z3 found schedules for both DFS timeouts) |
| Four deadlines, $n\le 13, a\le 14$ (exhaustive) | 1,373,065 | 0 | 0 |
| Targeted hard cases, including the 18-task 2-Visits instance $(15,18,20;5,3,10)$ and tight cases with $n\le 21$ | 23 | 0 | 0 (all SAT by Z3 or the round-robin Z3 model) |

Among the more than **5.26 million** boundary instances with $\rho\le 1$, no 3-Visits counterexample was found. For 4-Visits the corresponding searches found 16 counterexamples with $n\le 6$ and 197 with $q=3,n\le 12$. A combination of greedy EDF and virtual clocks also solved about **99.88%** of the $n=9$ boundary instances in one pass.

---

## 4. Three structural differences between 3-Visits and 2-Visits

The search found no 3-Visits counterexample at $\rho\le 1$. Nevertheless, each of three structural tools used for 2-Visits has a small 3-Visits counterexample.

1. **Canonical reserved dates already fail at $n=3$ and $\rho=1$.**
   Consider $d=(2,4,4)$ ($\rho=1$), feasible for 3-Visits via `B1 A B2 A B1 A B2 B1 B2`. The backward 2-Visits formula $p_i=\min(d_i,p_{i+1}-1)$ gives canonical reserved dates $(p_1,p_2,p_3)=(2,3,4)$. Requiring each task to visit its own reserved date forces $A$ on day 2, $B_1$ on day 3 and $B_2$ on day 4. The two consecutive occupied days 3 and 4 prevent $A$ ($d=2$) both from completing three visits by day 2 (only two slots) and from returning on day 5 across those days (gap $3>2$). There is also a strictly subunit example at $n=4$, namely $d=(3,4,5,5)$ ($\rho=59/60$). For 2-Visits, $A$ needs only two visits and can retire on days $1,2$ before the blocked days.

2. **Order-preserving within-class round robin ceases to suffice at $\rho=1$.**
   For three deadlines $(15,18,20)$ of multiplicities $(5,3,10)$ ($\rho=1$), the classical hard 2-Visits instance has an order-preserving two-round schedule for 2-Visits. An exact prefix-count Z3 model shows that for 3-Visits it has **no within-class order-preserving round-robin schedule**, while the unrestricted 3-Visits model finds a schedule. Reaching density one here requires breaking the within-class rotation and allowing some tasks to retire early.

3. **For distinct deadlines the counting condition ceases to suffice and the threshold drops.**
   For a distinct deadline set $D$ let $H(u)=|\{d\in D:d\le u\}|$. The necessary condition $H(u)+H(\lfloor u/2\rfloor)+H(\lfloor u/3\rfloor)\le u$ holds for every $u=1,\ldots,9$ on the $n=3$ instance $\{2,3,4\}$ of density $\rho=13/12\approx1.0833$, yet Theorem 1 ($M^*(3)=5$) shows $\{2,3,4\}$ is infeasible. The blocking lemma allows arbitrarily many idle days, so for arbitrarily large $M$ the distinct set $\{2,3,4,M\}$ is infeasible for 3-Visits. Its density tends to $13/12\approx1.0833$, well below the exact distinct-deadline 2-Visits threshold $\log 4\approx1.3863$. Exhaustion of all distinct sets with $n\le 8$ ($\rho\le 1.15$) found $\{2,3,4\}$ as the only inclusion-minimal infeasible set.

---

## Reproduction commands

Run the following from `3-Visits/`.

```sh
python3 -B scripts/calendars/verify_theorems.py
python3 -B scripts/calendars/check_3visits_structure.py
python3 -B scripts/search/test_hard_3visits.py
g++ -O3 -std=c++17 scripts/search/explore_3visits.cpp -o /tmp/explore_3visits && /tmp/explore_3visits
g++ -O3 -std=c++17 scripts/search/search_3visits_n8.cpp -o /tmp/search_3visits_n8 && /tmp/search_3visits_n8
g++ -O3 -std=c++17 scripts/search/search_3visits_n9.cpp -o /tmp/search_3visits_n9 && /tmp/search_3visits_n9
```

## Further results on the density-one conjecture

- For [minimum deadline at most four](../small_minima/small_minima.md) and [minimum deadline five](../small_minima/minimum_five.md), periodic schedule decompositions and replayable finite certificates cover arbitrary task counts.
- For [second-smallest deadline at least $n-1$](../fixed_count/second_minimum.md) there is an explicit construction even if the shortest deadline is far below $n$.
- The [deadline span in a minimal counterexample](../counterexamples/minimal_counterexample.md) gives $n<14d_1$ and $d_n<42d_1$ and excludes $d_1=5$ from a globally minimal counterexample. Combined with infinite scheduling results, any density ceiling $c<1$ reduces to a finite decision problem. All 3-Visits instances of density at most $0.85005$ are feasible.
- [Date allocation within a deadline class](../few_classes/class_dates.md) characterizes the date sets a class can occupy, reducing the general problem to an integer program indexed by dates and deadline classes.
- With [one long and several short deadlines](../single_band/one_fast_one_slow.md), unit density suffices for a three-round schedule. If only two tasks have deadlines differing from the task count, namely $(n-h,n^{n-2},M)$ with $1\le h\le n/2$, the exact feasibility condition is $M\ge n+h+1$.
- For [maximum deadline at most $n+1$](../fixed_count/upper_deadline.md) there is a day-by-day construction. Together with the [span-four exchanges](../fixed_count/width_four.md) this covers all instances of span at most four and density at most one. For arbitrary fixed span a [three-row finite automaton](../fixed_count/fixed_width.md) reduces the density-one conjecture to finite decision. [Three rounds from deadline offsets](../fixed_count/fixed_width_packets.md) gives explicit sufficient conditions.
- The [dual of fractional time-block scheduling](../anchors/phase_prices.md) characterizes spare capacity at density one. The [normalized deadline limit theorem](../large_minimum/large_period_limits.md) then restricts the positive-mass deadlines in large counterexamples of bounded span ratio to two ratio families and gives finite decision for every fixed multiplicity cap.
- The [construction for deadlines $g,2g-1,2g,2g+1$](../harmonic/harmonic_perturbations.md) handles one-day offsets near one of these ratios. A separate [residue-class construction](../counterexamples/dilations.md) shows that scaling the deadlines and multiplicities of any fixed instance by the same integer gives feasibility for all sufficiently large factors.
- For one-day offsets on both sides of $g$ and $2g$, all multiplicities are covered by the [general construction and unbalanced case](../harmonic/harmonic_off_count.md) and the [balanced case](../binary_bands/binary_harmonic_exact.md). For the two bands near $g$ and $3g$ the [one-day offset theorem](../harmonic/ternary_harmonic_perturbations.md) covers arbitrary counts. [Delaying some short third visits](../harmonic/growing_ternary_bands.md) gives sufficient conditions when the offset grows with $g$.
- For the full $2:3:6$ ratio the [residue-class schedule](../harmonic/three_harmonic_tiers.md) allows arbitrary variation of the $6g$ deadlines within $6g\pm1$. With at least $2w$ tasks of deadline $2g$ the offset may reach $w<g$ days. The [three-band construction](../harmonic/fully_perturbed_tiers.md) and [terminal reservation lemma](../counterexamples/terminal_packet.md) use density to select visits that can be delayed. The [separated-deadline corollary](../counterexamples/separated_deadlines.md) combines this with price concentration.
- [Finite stability of day prices](../counterexamples/multiplicity_growth.md) shows a counterexample must repeat some deadline at least $c\sqrt{d_{\min}}$ times. [Quantitative harmonic concentration](../large_minimum/harmonic_concentration.md) bounds the truncated average deviation by $O(1/\sqrt{d_{\min}})$ even for unbounded longest-to-shortest deadline ratio. [Day-by-day quota rounding](../anchors/quota_rounding.md) reduces the relative error to $O(1/d_{\min})$ for a fixed number of distinct deadlines.
- The [reserved-date construction for distinct deadlines](distinct_anchors.md) explicitly schedules all instances of density at most $\log(8/3)$ and gives the exact threshold for its counting condition.
- If [all but at most two tasks share a deadline](../common_deadline/two_exceptional_tasks.md) density at most one suffices. For [any fixed exception count](../large_minimum/fixed_exception_count.md) there is a terminating decision algorithm.
- The single- and double-period bands also have direct constructions for [fixed short deadline under balanced counts](../binary_bands/binary_long_band.md), [two consecutive long deadlines](../binary_bands/binary_consecutive.md) and [positive and negative offsets with fixed long deadline](../binary_bands/binary_pair_lift.md). For finitely many tasks deviating from standard deadlines, [inserting the same column in every block](../sparse_bands/sparse_harmonic_pumping.md) gives an explicit small-counterexample bound.
- When every deadline class has density bounded below, [day prices reduce sufficiently large candidates to two bands in ratio $2:3$](../counterexamples/separated_deadlines.md). The [tight day prices for this ratio](../two_three/two_three_prices.md) give the allowed visit patterns in six rows. [Insertion at six cuts](../two_three/two_three_frame.md) covers simultaneous bounded offsets and thus [rules out all such candidates](../counterexamples/rare_deadline_class.md).
- With two common deadlines one can [reserve evenly spaced phases](../two_three/two_three_exchange.md) for a new deadline, or [insert long tasks after the faster virtual clock finishes](../harmonic/two_clock_absorption.md). For ordinary deadlines $2g,3g$, [reducing to a calendar with $g\le R<9k$](../two_three/two_three_rare_reduction.md) gives a finite decision for each specified third multiplicity $k$.
- With three deadlines, if two classes each have density bounded below by a fixed positive constant, in a sufficiently large counterexample [they differ from a simple ratio by a bounded nonzero number of days](../binary_bands/two_populated_periods.md). Thus any fixed exact integer ratio between them permits an arbitrary third deadline at sufficiently large scales.
- If all deadlines are prescribed integer multiples $p_i$ of one unit $g$, each multiplicity need only be tested [modulo $p_i$](../harmonic/integral_periods.md). Thus a counterexample to the general conjecture with the fewest tasks must have deadline gcd smaller than the number of distinct deadlines.
- Even if each task in two bands near $2:3$ has a different deadline, [nine rows can absorb several exceptions with distinct deadlines](../two_three/two_three_exceptional_set.md). For band width $w$ and $k$ independently feasible exceptions, the schedules combine whenever $g\ge100000(w+k+1)^2$ and each ordinary group has at least $1000(w+k+1)$ tasks.
- For two ordinary deadlines $d\le f$ and **one** arbitrary deadline $e$, feasibility holds when $f\ge3d$, when $f$ is an [integer multiple](../single_band/single_outlier.md) of $d$, or when $f$ [differs by exactly one day](../harmonic/near_harmonic_outlier.md) from a multiple of the shorter deadline with integer factor at least two. The [construction for triple and more widely separated deadlines](../harmonic/separated_period_outlier.md) gives another sufficient condition depending only on the number of remaining phases.
- For three arbitrary deadlines, given positive rational density lower bounds $\sigma$ for two ordinary classes and third multiplicity $k$, the density-one conjecture is [decidable at all scales](../binary_bands/binary_rare_decision.md). The three-row feasibility constraints have an effective semilinear representation, and density adds only one quadratic inequality.
- With two ordinary deadlines and one arbitrary deadline, uniform spacing leaves just two critical multiplicities. For each there is an [infinite family of density exactly one](../binary_bands/balanced_short_obstruction.md) where every uniform phase fails but unevenly spaced free columns give a schedule.
- At each critical multiplicity there is also an [infinite family where every fixed column choice fails](../single_band/fixed_residue_limits.md). Allowing one short task to change dates restores feasibility. Every feasible instance admits a [common bound](../common_deadline/fixed_column_normal_form.md). For each class of deadline $D$ and multiplicity $m$ at most $2(D-m)$ tasks need change columns, simultaneously for all classes.
- For a common deadline and $k$ arbitrary exceptions, feasibility holds at all scales for [$k=3$](../common_deadline/three_exceptional_tasks.md), [$k=4$](../common_deadline/four_exceptional_tasks.md), [$k=5$](../common_deadline/five_exceptional_tasks.md) and [$k=6$](../common_deadline/six_exceptional_tasks.md). For a single input [fixed columns and difference constraints](../common_deadline/fixed_column_normal_form.md) also give an exact decision algorithm parameterized by $k$, allowing the common task count in binary.
- For a common deadline $D$ occurring $D-1$, $D-2$, $D-3$ or $D-4$ times there are density-one theorems for [one](../common_deadline/deficiency_reduction.md), [two](../common_deadline/deficiency_two.md), [three](../common_deadline/deficiency_three_finite.md) and [four free columns](../common_deadline/deficiency_four.md) respectively, with a nonempty designated common class and arbitrary remaining task counts. For each fixed $D-m$ or prescribed deadline $D$ required to occur, the conjecture is decidable in this subclass. [Finite reduction](../common_deadline/deficiency_reduction.md)
- For two ordinary deadlines $d\le f$ and one arbitrary deadline, the [two-column](../common_deadline/two_free_residues.md) and [three-column](../common_deadline/three_free_residues.md) constructions cover all long-task multiplicities for $d-m=2,3$. The [arbitrary-count theorem](../common_deadline/deficiency_four.md) rules out four free columns as well.
