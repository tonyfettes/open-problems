# Reductions and constructions for 2-Visits

Write $n$ for the task count, $m_i$ for the multiplicity of deadline $d_i$, and $\rho=\sum_i m_i/d_i$ for density. Time starts on day 1. Each task occupies two days $p<q$, subject to $p\le d_i$ and $q-p\le d_i$. Throughout, schedulability means existence of a schedule satisfying both integer inequalities.

## 1. A clock for tasks with a common deadline

Assign virtual events $h d_i/m_i$ to group $i$, where $h=1,\ldots,2m_i$. Cycle through the group's $m_i$ tasks. Merge the groups' events in virtual-time order, breaking ties by a fixed group order. Execute one task per day in that order.

By virtual time $t$ there are at most $\sum_i\lfloor t m_i/d_i\rfloor\le\rho t$ events. Thus when $\rho\le1$ all first visits meet their deadlines. The virtual time between two visits to the same task is $d_i$. Their separation in actual days is at most

$$
m_i+\sum_{j\ne i}\left\lceil d_i m_j/d_j\right\rceil.
$$

The task's own group contributes exactly $m_i$ events. For another group the counting window is open on the left and closed on the right or vice versa, according to the tie order. An equally spaced sequence contributes at most the ceiling of the corresponding count in such a window. Truncating the sequence only decreases its contribution.

With two deadlines the bound contains only one ceiling and the sum does not exceed the integer $d_i$. This gives an independent proof of the two-deadline density-one theorem used below. Extending the event sequences indefinitely gives an infinite schedule by the same proof.

With three deadlines the bound is strictly less than $\rho d_i+2$. Thus when $\rho\le1$ every gap is at most $d_i+1$. If $(1-\rho)d_i\ge1$, gaps in that group are at most $d_i$. More generally, for $k\ge2$ deadlines, group $i$ meets its original deadline whenever $(1-\rho)d_i\ge k-2$. These are sufficient conditions for this construction.

## 2. Reductions at the two ends

Write the three deadlines as $a<b<c$ and their multiplicities as $x,y,z$.

**Complete short tasks first.** If $b\ge2a$ and $\rho\le1$, perform the $x$ short tasks twice in the same order. This uses $2x$ days, with first visits and gaps at most $x\le a$. Temporarily assign deadlines $b-2x,c-2x$ to the remaining two groups. For $d\ge2a$ we have

$$
d-2x\ge d(1-x/a),\qquad
\frac{y}{b-2x}+\frac{z}{c-2x}
\le \frac{y/b+z/c}{1-x/a}\le 1.
$$

The remaining two groups are schedulable. Shift their schedule by $2x$ days and restore the original deadlines. First visits remain timely, and gaps retain their lengths.

**Place long tasks at the end.** If $c\ge2(x+y)+z$, complete the first two groups, then perform the $z$ long tasks twice in the same order. The last long task has its first visit on day $2(x+y)+z$ and its gap is $z$.

**Finite enumeration for a fixed shortest deadline.** Only $a<b<2a$ remains. Write $u=x/a+y/b$. Necessarily $0<u<1$. At target density $\delta\le1$ take $R=\delta-u>0$. For fixed $a,b,x,y,z$ we need only check the tightest legal deadline

$$
c_0=\max\{b+1,\lceil z/R\rceil\}.
$$

Any larger $c$ can reuse its schedule. If $c_0$ is outside the tail construction, then $z/R\le c_0<2(x+y)+z$, or

$$
z(1-R)<2(x+y)R.
$$

This is the strict upper bound on $z$ used by the program. Since $x<a$ and $y<b$, enumerating a fixed $a$ covers arbitrary task counts. A looser bound convenient for cross-checking is $z<2b$ because $1-R\ge u\ge(x+y)/b$.

## 3. Giving the short tasks their own evenly spaced days

Define the number of short-task slots through day $t$ to be $\lfloor tx/a\rfloor$. Serve the short tasks cyclically on these slots. Every $a$ consecutive days contain exactly $x$ short-task slots. Schedule the other two groups in the remaining slots. Set $v=1-x/a$. Any $d$ consecutive days leave at least $\lfloor vd\rfloor$ available slots. Therefore, whenever

$$
B=\lfloor vb\rfloor,\quad C=\lfloor vc\rfloor,\qquad
B,C>0,\quad y/B+z/C\le1,
$$

we can use the two-deadline schedule of Section 1 in the remaining slots. The same window bound covers first visits. Retaining only the first two occurrences of each task and removing surplus slots yields a finite schedule.

In particular, if $\rho\le1-1/b$, then $y/b+z/c\le v-1/b$. Also $B\ge b(v-1/b)$ and $C\ge c(v-1/b)$, so the sufficient condition holds. This restricts computation at target $\delta=(D-1)/D$ to **middle deadlines $b<D$**.

Before enumerating $z$ the program also uses a conservative estimate of the same inequality. Write $e=a-\gcd(a,x)$. Then $\lfloor vc\rfloor\ge vc-e/a\ge c(v-e/(a(b+1)))$. If substituting this lower bound and $z/c\le R$ still gives $y/B+z/C\le1$, the entire $(a,b,x,y)$ branch can be skipped. The self-check compares small instance sets against enumeration without this pruning.

## 4. A construction for minimum deadline at least $n-1$

This section permits arbitrarily many distinct deadlines. If all deadlines are at least $n$, repeat the same permutation twice. Otherwise let $r>0$ short tasks have deadline $n-1$, write the other $m=n-r$ deadlines as $n+s_j$, and set $K=\sum_j s_j$. By the density bound and the Cauchy–Schwarz inequality,

$$
1\ge \frac{r}{n-1}+\sum_j\frac1{n+s_j}
\ge \frac{r}{n-1}+\frac{m^2}{mn+K}.
$$

The density bound guarantees $m\ge2$, which rearranges to $(m-1)K\ge mr$. Reserve a task with minimum $s_j$ for last. The other tasks have total $s_j$ at least $K-K/m\ge r$, enough to distribute the $r$ short tasks among them with each task $j$ receiving at most $s_j$.

Schedule two rounds of length $n$. If long task $L$ receives the block $S$ of short tasks, place $L,S$ in the first round and replace the block at the same position with $S,L$ in the second round. Put the reserved task last in both rounds. All short tasks are first visited by day $n-1$ and their second visits occur exactly $n-1$ days later. Long task $j$ has gap $n+|S|\le n+s_j$. This gives a unit-density special case without a restriction on the number of deadline classes.

## 5. Exact decision only requires grouping dates

For the $m$ tasks with deadline $d$, let $F(t)$ count dates allocated to the group in the first $t$ days. Set $F(0)=0$ and keep the count constant at $2m$ after day $2n$. Given the group of each day, this group's dates can be paired into legal tasks if and only if for every integer $0\le s\le d$,

$$
2m-F(d+s)\le F(d)-F(s).
$$

The left side counts visits after day $d+s$. Each must be paired with a distinct day in $(s,d]$, proving necessity. Conversely, sort all dates later than $d$, select the same number of latest dates no later than $d$, and pair them in order. If a pair $(p,q)$ had $q>d+p$, take $s=p$. The late dates starting at this $q$ would outnumber the available early dates strictly later than $p$, a contradiction. An even number of early dates remains, which can be paired consecutively.

The implementation gives each class an integer prefix-count variable for each day. Consecutive differences are 0 or 1, and the prefix counts across classes on day $t$ sum to $t$. The condition above now gives an exact decision procedure. The solver decodes the model into a schedule with task IDs and rechecks each task's two occurrences, first deadline, and gap. It invokes this model only when the heuristics fail to find a schedule.

An instance ruling out an incorrect simplification has deadlines $(10,11,13)$, multiplicities $(2,2,8)$, and density $713/715$. The paper's reserved days are days 2 through 13. The complementary days are day 1 and days 14 through 24. Forcing complementary days to be assigned in deadline order requires reserved days at least 4 for the last 11 tasks, but days 4 through 13 contain only 10 positions. Here is a valid schedule for the original instance. Tasks 0–1, 2–3, and 4–11 belong to the three respective deadline groups.

```text
0 0 4 5 1 6 7 2 3 8 9 10 11 1 4 2 5 6 7 3 8 9 10 11
```

## 6. A fixed number of classes and target density strictly below one

Sections 1 and 2 also give a general finiteness result. Fix an upper bound $k\ge3$ on the number of classes and a target density $\delta<1$. If unschedulable instances exist, take one having the fewest deadline classes and write $h$ for its number of classes. By Section 1, $h\ge3$ and the shortest deadline is less than $(h-2)/(1-\delta)$.

If a deadline is at least twice its immediate predecessor, split the instance at that point. Suppose the first group has $M$ tasks, maximum deadline $d$, and density $u$. It has fewer classes and density at most $\delta$, so it is schedulable. Every deadline $e\ge2d$ in the second group satisfies $2M/e\le M/d\le u$. Subtracting $2M$ from all deadlines of the second group leaves positive deadlines, density at most $(\delta-u)/(1-u)\le\delta$, and still fewer classes. This group is also schedulable. Concatenating the schedules gives a contradiction.

Thus the largest deadline in this counterexample is strictly below $2^{h-1}(h-2)/(1-\delta)$. Its task count is at most the largest deadline times $\delta$. This gives a finite decision procedure for the density guarantee at any fixed $k$ and rational $\delta<1$. For $\delta=1$ the bound ceases to apply.

## References

- [Kanellopoulos et al., SODA 2026, problem definition and Position Matching](https://arxiv.org/abs/2507.11681)
- [ICALP 2026, known density guarantee for arbitrary classes, reserved-day algorithm, and open problem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)
- [Kawamura, infinite scheduling theorem for two deadlines](https://arxiv.org/abs/2606.27104)

## 7. Limits of a single swap

Give task 0 deadline 5, tasks 1 and 2 deadline 7, and tasks 3–6 deadline 8. The density is $69/70$. The clock algorithm of Section 1 gives the following schedule.

```text
3 1 4 0 5 2 6 0 3 1 4 2 5 6
```

Task 1 runs on days 2 and 10, exactly one day late. All other tasks are legal. Exhausting all $\binom{14}{2}=91$ swaps yields no legal schedule. First swap days 1 and 10. Task 1 becomes legal but task 3's first visit is one day late. Then swapping days 8 and 9 gives a legal schedule. This rules out the claim that there is always a swap strictly decreasing total lateness. The script's self-check verifies all 91 swaps and the stated two-step repair.

## 8. The three-index model and fractional feasibility for arbitrary deadlines

Suppose there are $n$ tasks and $q$ deadlines $d_j$ with multiplicities $m_j$. List the task deadlines in ascending order as $s_1,\ldots,s_n$. Use $p_{n+1}=2n+1$ and $p_i=\min(s_i,p_{i+1}-1)$ to choose canonical reserved days $P$ and slots $T=[2n]\setminus P$. Assume $p_1\ge1$. At density $\rho=\sum_jm_j/d_j\le1$ we have $s_i\ge i$, which ensures this assumption. Introduce variables only for triples satisfying $p\in P$, $t\in T$, $p\le d_j$, and $t\le p+d_j$. We allow $t<p$, in which case both visits occur no later than $d_j$. The integer model is

$$
\sum_{t,j}x_{ptj}=1\quad(p\in P),\qquad
\sum_{p,j}x_{ptj}=1\quad(t\in T),\qquad
\sum_{p,t}x_{ptj}=m_j\quad(1\le j\le q),\qquad
x_{ptj}\in\{0,1\}.
$$

Assign actual tasks by class to the selected date pairs to obtain a schedule. The converse follows from the canonical reserved-day lemma. Replace the last condition with $x_{ptj}\ge0$ and denote the resulting feasible region by $X(D)$, where $D$ is the original deadline multiset. [ICALP 2026, Lemma 10 and Corollary 11](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

**Scaling and projection.** Let $D^{(L)}$ denote the instance obtained by multiplying each deadline $d_j$ and its multiplicity $m_j$ by the positive integer $L$. This preserves density. The backward recurrence expands every original reserved day $p$ into exactly $L(p-1)+1,\ldots,Lp$ in the new instance. Indeed, going backward one group of $L$ copies of an equal deadline at a time, the last position in the group is $Lp$ and the preceding $L-1$ positions are consecutive with it. Original slots expand into blocks of the same length. If the scaled instance is schedulable, the canonical reserved-day lemma gives a matching with class labels. Project every date $u$ back to $\lceil u/L\rceil$ and give each projected edge weight $1/L$. Since $\lceil(p'+Ld_j)/L\rceil=\lceil p'/L\rceil+d_j$, each triple remains eligible. Each reserved day and slot receives total weight 1, and class $j$ receives total weight $m_j$. Hence $X(D)$ is nonempty.

**A fractional solution from density.** Take $L$ to be a common multiple of the $d_j$. Divide time into blocks of length $L$. In each block reserve $L/s_i$ fixed slots for each original task $i$. The total number of slots needed is $L\rho\le L$, so distinct tasks can use disjoint positions. In repeated blocks, serve the $L$ copies of that task cyclically in a fixed order. The first $s_i$ blocks give exactly $L$ visits, so every copy is first served by day $Ls_i$. After $s_i$ blocks the same slot serves the same copy, with gap exactly $Ls_i$ days. Keep only the first two visits of each copy and remove idle days and surplus visits. First-visit dates and gaps can only decrease. This gives an integral schedule for $D^{(L)}$. Projecting as in the preceding paragraph gives fractional feasibility for every $q$.

Conversely, if $X(D)$ is nonempty, choose a rational feasible point and clear denominators using their common denominator $L$. For each triple take $Lx_{ptj}$ parallel edges labeled $j$. Every vertex on either side of $P,T$ has degree $L$. Repeatedly extract a perfect matching by Hall's theorem to partition all edges into $L$ matchings. For edge $(p,t,j)$ in matching $r$ schedule the dates $L(p-1)+r$ and $L(t-1)+r$. They satisfy deadline $Ld_j$, each date is used exactly once, and across the matchings class $j$ receives $Lm_j$ tasks. Thus we have the exact equivalence

$$
X(D)\ne\varnothing\quad\Longleftrightarrow\quad
\text{there is a positive integer }L\text{ such that }D^{(L)}\text{ is schedulable}.
$$

The class counts in a single matching may differ from $(m_1,\ldots,m_q)$. The density conjecture requires schedulability at the original scale $L=1$ when $\rho\le1$.

## 9. The exact threshold when each deadline occurs once

Let $D=\{s_1<\cdots<s_n\}$ and write $H(u)=|\{i:s_i\le u\}|$. For each integer day $u\in[1,2n]$, at least $H(u)$ first visits and $H(\lfloor u/2\rfloor)$ second visits must be complete by then. A necessary condition is therefore

$$
H(u)+H(\lfloor u/2\rfloor)\le u.
$$

When the deadlines are distinct, this condition is also sufficient. For each task with $s_i\le2n$ reserve day $s_i$. Match these tasks in increasing deadline order to the remaining dates from earliest to latest. If $2s_i\le2n$, there are $2s_i-H(2s_i)\ge H(s_i)=i$ unreserved days by day $2s_i$, so the $i$-th unreserved day is no later than $2s_i$. If $2s_i>2n$, all unreserved days already lie within that bound. For tasks with deadline greater than $2n$, pair the remaining dates arbitrarily. The paper also gives a linear-time decision procedure and construction for distinct deadlines. [SODA 2026, Section 4.3](https://arxiv.org/pdf/2507.11681#page=12)

**Corollary.** The condition holds automatically when $\rho\le1$ because each task contributes at most $u/s_i$ to the left-hand side. In a general instance with multiplicities, we may also select one task from each class and apply this result. Combined with the flow guarantee of $n-q+1$, at least $\max(q,n-q+1)$ complete tasks can be scheduled. [Flow deficit bound](../rounding/flow_rounding.md#2-rounding-all-class-prefixes-with-one-unit-capacity-flow)

**Theorem.** Among instances with distinct deadlines, the exact density threshold guaranteeing schedulability is $\log 4$ (natural logarithm).

If an instance is unschedulable, some $r=s_i$ in the construction above satisfies $H(2r)+i\ge2r+1$, where $i=H(r)$. In addition to the $i$ deadlines at most $r$, there are at least $2r-2i+1$ in $(r,2r]$, so $i\ge\lceil(r+1)/2\rceil$. To minimize density, take the largest available integers in each range. Hence

$$
\rho\ge F_r(i)=\sum_{j=r-i+1}^{r}\frac1j+\sum_{j=2i}^{2r}\frac1j.
$$

When $i<r$, $F_r(i+1)-F_r(i)=1/(r-i)-1/(2i)-1/(2i+1)>0$ and the minimum occurs at $i=\lceil(r+1)/2\rceil$. If $r=2k-1$ the minimum is $S_k=\sum_{j=k}^{4k-2}1/j$. If $r=2k$ the minimum exceeds $S_k$ by $1/(4k-1)+1/(4k)-1/(2k+1)>0$.

For every $k\ge1$ we have $S_k>\log 4$. Strict convexity of $1/u$ places $\int_k^{4k}du/u$ below the trapezoidal sum of step size 1. Moreover $S_k$ exceeds that sum by $3/(8k)-1/(4k-1)>0$. This proves that every distinct-deadline instance of density at most $\log 4$ is schedulable.

Take $D_k=\{k,k+1,\ldots,4k-2\}$. Each of the $3k-1$ tasks must receive a first visit by day $4k-2$, and the $k$ shortest also require a second visit by then. This would take $4k-1$ days, so the instance is unschedulable. Its density is precisely $S_k$, a Riemann sum tending to $\int_1^4du/u=\log 4$. Thus the bound is sharp.
