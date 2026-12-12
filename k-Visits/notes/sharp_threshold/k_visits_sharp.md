# The exact density threshold for sufficiently large $k$

> This note records the original proof for $k\ge308$ and its Agda counterpart. An [extension](k_visits_94.md) uses the same four-task criterion to cover $k\ge94$.

Let $b_k=2k-(k\bmod 2)$. For every integer $k\ge308$, the density threshold for $k$-Visits is

$$
\theta_k=\frac56+\frac1{b_k}.
$$

Every instance of strictly smaller density admits a schedule. At the endpoint, $(3,4,4,b_k)$ is infeasible and is the only counterexample up to reordering. In particular, $\lim_{k\to\infty} k(\theta_k-5/6)=1/2$. The four-task criterion below applies to every $k\ge2$. The [isolation radius of the two exceptional prefixes](k_visits_theta.md) supplies the sufficient cutoff $308$ for the global formula.

## An exact feasibility criterion for four tasks

Assign $A,B,C,X$ deadlines $3,4,4,M$, respectively. For every $k\ge2$ they are feasible if and only if $M\ge b_k+1$.

**Construction.** Let $m=\lfloor k/2\rfloor$ and $h=k-m$. For even $k$, start with $(ABCA)^m$. For odd $k$, start with $(AABC)^m A$. Both prefixes have length $b_k$, exhaust all $k$ visits to $A$, and use $m$ visits each to $B,C$. Append

$$
X\,(BCX)^h\,X^{k-1-h}.
$$

The first $X$ visit is on day $b_k+1$, and subsequent gaps are at most 3. The maximum $A$ gap in either prefix is 3. The tasks $B,C$ recur with period 4 in the prefix. Their gaps across the first $X$ are also 4, and subsequent gaps are at most 3. Every task receives exactly $k$ visits.

**Necessity.** By monotonicity it suffices to rule out $M=b_k$. Write $k=2m+r$, where $m\ge1$ and $r\in\{0,1\}$, so $b=b_k=4m+r$. If $X$ is visited in the first three days, let $s$ be its visit day. Otherwise set $s=0$.

First, $s\in\{0,1,2\}$, and there has been no visit to $A$ by day $s$. The first four days must accommodate the initial visits to $A,B,C$, leaving room for at most one early $X$. If $A$ is on day 1 and $X$ is on day 2 or 3, $A$ must recur by day 4, leaving five visits to fit in four days. If $A$ is on day 2 and $X$ on day 3, days 1 and 4 must be occupied by $B,C$ in some order. The day-1 task and $A$ must both recur by day 5. This rules out every case with $A$ before an early $X$. Nor can $X$ first appear on day 3, since $A$ would miss its initial deadline of 3. [Five-day local lemma](../../agda/KVisits/ObstructionPrelude.agda)

Set $H=s+b$. The next visit to $X$ after day $s$ occurs at some $4\le t\le H$, since the initial wait or return gap is at most $b$ and $k\ge2$. Count the visits within the first $H$ days. For any deadline $d$, the first $jd$ days contain at least $\min(j,k)$ visits. While the task is unfinished, every consecutive window of length $d$ contains a visit. Once it is finished there have already been $k$ visits. This gives the table below. The extra visit to $A$ when $s=2$ follows from $3(m+1)\le4m+2\le H$ and $m+1\le k$.

| $s$ | Minimum for $A$ | Minimum for $C$ | Minimum for $X$ | Minimum total if $B$ already has $k$ visits |
|---:|---:|---:|---:|---:|
| 0 | $m$ | $m$ | 1 | $b+1$ |
| 1 | $m$ | $m$ | 2 | $b+2$ |
| 2 | $m+1$ | $m$ | 2 | $b+3$ |

Each total exceeds $H$ by exactly one day. Hence $B$ is unfinished at $H$. Interchanging $B,C$ gives the same conclusion for $C$.

If $A$ were still unfinished on day $t$, the three days before $t$ and the three days after it would each permute $A,B,C$. Every task must appear in the preceding three days because the four-day window ending at $t$ must contain it. The last visits are at most $t-1$, so the next ones are at most $t+3$. The three gaps across $t$ would sum to 12, but the deadlines sum to only $3+4+4=11$. Thus $A$ has finished by $t$. [Seven-day local lemma](../../agda/KVisits/ObstructionLocal.agda)

All $k$ visits to $A$ therefore lie in $[s+1,s+b]$. Since $B,C$ are unfinished, each occurs at least $\lfloor b/4\rfloor=m$ times in this window. Counting the $X$ on day $t$ as well requires $k+2m+1=b+1$ days, a contradiction. This proves necessity for every $k\ge2$. [Agda proof](../../agda/KVisits/Obstruction.agda) · [Independent exhaustive check for small parameters](../../scripts/sharp_threshold/verify_k_visits_sharp.py)

## From a single tail task to an arbitrary tail

Assume $k\ge20$ and write $b=b_k$. Suppose the instance starts with $(2,3)$ or $(3,4,4)$. Call this prefix the core. Its density is exactly $5/6$. Let the tail have total density $r\le1/b$. If the tail is empty, repeat the core in order for $k$ rounds. Otherwise let $e$ be its minimum deadline. Then $e\ge b$, and if $e=b$ the tail consists of that single task.

- **If $e\ge3k+2$**, finish the core first, in at most $3k$ days. Tighten every tail deadline $d$ to $d-3k$. Since $d/(d-3k)$ decreases with $d$, the tightened density is at most
  $r(3k+2)/2\le (3k+2)/(2b)\le5/6$. The last inequality follows for $k\ge11$ from $b\ge2k-1$. Apply the infinite pinwheel $5/6$ theorem, keep the first $k$ visits of each task and compact the schedule before appending it to the core.
- **If $b<e\le3k+1$**, schedule the core together with this task first. For $(3,4,4)$ use the construction above. For $(2,3)$ use the [three-task criterion](k_visits_theta.md) since $e\ge b+1\ge\lceil(3k+1)/2\rceil$. This segment takes at most $4k$ days. The remaining density $r'$ satisfies
  $$
  r'\le\frac1b-\frac1{3k+1}\le\frac{k+2}{(2k-1)(3k+1)}\le\frac5{20k+6}.
  $$
  The last step is equivalent to $10k^2-51k-17\ge0$, which holds for $k\ge6$. If tasks remain, their deadlines all exceed $4k$. Subtracting $4k$ from every remaining deadline gives density at most $r'/(1-4kr')\le5/6$. As in the preceding case, this schedules all remaining visits.
- **If $e=b$**, there is only one tail task. The triple $(2,3,b)$ satisfies the three-task criterion, while $(3,4,4,b)$ is infeasible by the necessity argument.

Thus for both prefixes any tail of density strictly below $1/b$ is feasible. At $1/b$ the four-task instance above is the only obstruction.

## The global threshold

The [isolation proof](k_visits_theta.md) gives an infinite schedule for every instance of density at most $5/6+1/616$ that avoids both prefixes. For $k\ge308$ we have $b_k\ge616$. Thus isolation and the preceding section cover all instances with $\rho\le5/6+1/b_k$. Since $\theta_k$ is the supremum of the guaranteed densities, it equals $5/6+1/b_k$ even though the endpoint has a counterexample.

Using only the original isolation radius $1/2500$ gives the same proof starting at $k=1250$. Determining the global threshold for smaller $k$ requires controlling instances of higher density that avoid both prefixes.

For every $k\ge2$ the argument also gives

$$
\frac56+\min\!\left(\frac1{616},\frac1{b_k}\right)
\ \le\ \theta_k\ \le\ \frac56+\frac1{b_k}.
$$

The four-task counterexample gives the upper bound. For $2\le k<308$ the lower guarantee includes the endpoint $5/6+1/616$. Within this density bound every instance except $(3,4,4,616)$ admits 308 visits, and the exception itself admits 307 visits since $616>b_{307}=613$. Keep the first $k$ visits of each task and compact the calendar to obtain a schedule for $k$ visits. [Agda proof of the full-range bounds](../../agda/KVisits/AllK.agda)

From `k-Visits/` run `python3 -B scripts/sharp_threshold/verify_k_visits_theta.py` to check the isolation templates. Run `python3 -B scripts/sharp_threshold/verify_k_visits_sharp.py` to exhaust the small-parameter boundary cases of the four-task criterion and replay the even and odd constructions.
