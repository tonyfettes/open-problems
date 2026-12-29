# Two donor tasks at the first strict transfer in 3-Visits

[Hall exchange](README.md) · [Regression](../../scripts/hall_exchange/check_hall_first_promotion.py)

This local lemma concerns the first strict increase in the deficient deadline. Escape from the resulting state and the density-one conjecture remain open.

## Statement

Let $a<n$ be the shortest deadline, $m$ its multiplicity and $r=a-m$. Suppose $r\ge5$. Start with **any** compact legal schedule after relaxing a shortest task from $a$ to $a+1$. Tighten it back and use the [one-defect initialization](hall_vacancy_transport.md#1-a-direct-initialization-after-tightening).

A state has one hole, one deficient task with two retained dates, and legal triples elsewhere. A date extends a pair if adding it gives a legal triple. A transfer takes such a date from a full task, making its owner deficient. The moves used below before the first strict transfer are transfers between minimum tasks and exchanges of two full minimum tasks' dates.

A strict transfer raises the deficient deadline. A monotone transfer never lowers it. The local argument needs no density hypothesis beyond the stated conditions on the calendar and $r$. The application to the density-one problem uses the results listed below.

**Claim.** We can finish or reach a state in which at least $r-1$ distinct dates extend the deficient minimum pair and are held by tasks with deadlines strictly above $a$. In particular there are at least two different donor tasks. The number of dates improves to $r+1$ in the ordinary deletion cases.

## Why the bound applies at the conjectured boundary

If a counterexample exists, take one with globally fewest tasks and repeatedly relax one shortest deadline until the first feasible instance. This terminates by round robin. The last infeasible instance still has globally fewest tasks. Use its parameters throughout. The following argument needs only the standalone finite results, independently of the replays for minima 12 to 14.

* The [fixed-count certificates](../fixed_count/box_counts.md) give $n\ge31$. The [native small-minimum checks](../small_minima/fixed_minimum_replay_status.md) together with the small-minimum theorems give $a\ge12$.
* The [shifted-guard theorem](../common_deadline/shifted_guards.md) gives $m<3a/4$, hence $r\ge5$ for $a\ge16$.
* For $12\le a\le15$, suppose $m\ge k=a-4$. The [sorted deadline bound](../small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) gives $d_j\le n+2j-3$ for $j>k$. Their upper bounds average $2n+k-2$. By convexity,
  $$
  \rho\ge \frac{k}{a}+\frac{n-k}{2n+k-2}
  \ge \frac{a-4}{a}+\frac{35-a}{56+a}>1 .
  $$
  The middle fraction increases with $n$ since $3k-2>0$. The strict inequality is equivalent to $a(31-a)>224$ in this range. This contradicts the density assumption.

## Proof of the claim

A minimum triple is written $(f,s,t)$ in time order. A legal first pair $(x,y)$ has $x\le a$ and $y-x\le a$. The three ordinary cases arise by deleting the relaxed task's last visit. The first two waits are at most $a+1$, so the only other case is that both equal $a+1$. Every extension date of a minimum pair lies in $[1,3a]\subseteq[1,3n]$. We stop at any available completion.

**Legal first pair.** Maximize $y$ over legal first pairs reachable by minimum transfers alone. All dates in $(y,y+a]$ extend the pair. Each other minimum task holds at most one of them by the [short-window improvement argument](hall_monotone_frontier.md#2-a-constructive-improvement-of-a-legal-deficient-pair). For clarity, suppose two visits are in the window. If they include $s,t$, take $t$, leaving $(f,s)$ with $s>y$. Otherwise they are $f,s$. Take $f$ and then return day $y$ from the completed row. The new triple $(y,s,t)$ is legal since $y<f\le a$ and $s\le y+a$, and the pair $(x,f)$ improves $y$. This uses only minimum transfers even when longer donors are available. This gives $a-(m-1)=r+1$ dates.

**Late pair.** Here $x=a+1$ and $y\le2a+1$. All of $[1,a]$ extends the pair. If a minimum task has two visits there, take its first visit. The remaining $(s,t)$ is a legal first pair since $s\le a$. Otherwise the same count gives $r+1$.

**Gap pair.** Here $x\le a$ and $y=x+a+1$. All of $(x,x+a]$ extends the pair. Taking any minimum third visit in this window leaves a legal first pair. If a minimum task has both $f,s$ in the window, take $f$ and then let that task take $x$ from the newly completed task. Its triple $(x,s,t)$ is legal since $x<f<s\le x+a$. The deficient pair is now $(f,y)$ with $f\le a$ and $y-f\le a$. Otherwise the same count again gives $r+1$.

**Exceptional initialization.** The relaxed first two dates are $a+1,2a+2$. After the prescribed initial move the pair is $(x,2a+2)$, where $x$ was the latest date through $a$ that was not a first visit of a full minimum task. Thus $x\ge r+1$ and every date in $(x,a]$ is a first visit of a full minimum task. Indeed the suffix after $x$ through $a$ uses $a-x$ of the $m-1$ other first visits. Moving the former owner of $x$ to day $a+1$ preserves its legality by the initialization lemma. Maintain both properties of $x$. The extension interval is
$$
I=[a+2,x+a],\qquad |I|=x-1\ge r .
$$

A minimum third visit in $I$ reduces to the legal case. All other minimum visits in $I$ are seconds. If at most one is present, at least $r-1$ dates belong to longer tasks. Otherwise there are at least two such seconds.

Suppose one such second $s$ belongs to a task $B$ with first date $f>x$. Take a **different** minimum second $v$ in $I$ from task $C$ to complete the deficient task $X$. Swap the first dates $x,f$ of the now full $X,B$. Then let $C$ take $v$ back from $X$. The swap is legal because $s,v\le x+a$, $x<f\le a$ and the final gaps of the two rows are unchanged. Task $C$ recovers its original triple. Task $X$ is deficient again with pair $(f,2a+2)$. Every date in $(f,a]$ is still a first visit of a full minimum task. Repeat with strictly larger $x$.

If at least two minimum seconds are present and no such $f$ exists, the $a-x$ tasks starting in $(x,a]$ supply no seconds in $I$. At most $m-1-(a-x)$ minimum tasks can contribute there, leaving at least
$$
(x-1)-(m-1-(a-x))=r
$$
longer-task dates. This terminates the exceptional case. Every donor has at most three visits, so $r-1\ge4$ guarantees two owners. $\square$

## What survives the first transfer

Choose a donor $Y$ of smallest deadline among the available longer donors. Let $u$ be its chosen date and let $v$ be an available date of another donor $Z$. Write $D=d_Y\le d_Z$ and $P=Y\setminus\{u\}$, identifying full tasks with their date sets.

After taking $u$ from $Y$, there is a packing of all tasks of deadline below $D$ avoiding $P\cup\{u\}$. In the projection onto those shorter tasks just replace $u$ by $v$ in $X$. This is legal because $v$ extended the old pair, and $Z$ is absent from the projection. Date $u$ extends $P$. This is the two-owner packing argument. It rules out a shortage of room for the shorter rows alone at this first promotion. It leaves open whether the packing can be reached while keeping all other rows legal.

**A sufficient test for a real next move.** Write $E_Y(u)$ for the extension dates of $Y\setminus\{u\}$ and define $E_Z(v)$ similarly. Either of the following conditions allows an actual nondecreasing second transfer.

* If $v\in E_Y(u)$, let $Y$ take $v$ from $Z$.
* If $u\in E_Z(v)$, first swap $u$ in $X$ with $v$ in $Z$. Then let $Y$ take $u$ from $Z$. This reaches exactly the state obtained by taking $v$ directly from $Z$ at the start.

For example, two dates from different longer donors in $[1,a]$ always pass this test. The earlier date can be replaced by the later one in its original triple. Indeed every extension interval of a longer task containing a date at most $a$ reaches at least day $a$ before excluding its retained dates. Hence the late case with two donors in that interval admits the second transfer.

The second transfer can have equal deadlines. Even a second strict transfer need not imply eventual escape. A useful next test is to find a genuine tightening start with $r\ge5$ where **every** first promotion passing the packing test gets stuck before completion or a second strict rise, allowing all same-deadline preparations. Search on actual full configurations, keeping the hole and the retained dates. Finding one bad choice does not refute the existential statement.

## Verification scope

Run `python3 -B 3-Visits/scripts/hall_exchange/check_hall_first_promotion.py` from the repository root. The standalone search tries legal minimum transfers and full swaps directly, without using the extension formulas or the choice of moves in the proof. It projects away the longer rows since only their occupied dates matter before the strict rise. All possible minimum dates are through $3a$, and all relaxed dates are through $3a+3\le3n$.

For $a=6,7$ it checks every choice of a relaxed triple and the other $m-1$ disjoint minimum triples with $r\ge5$. This includes starts that could already have used the original deadline. Among 93,444 projected starts (68,222 legal, 11,473 gap, 11,753 late, 1,996 exceptional), 13,427 need preparation to meet the stated date count or finish. The script also replays two successive increases of $x$ at $a=8$ using six moves, checks the four boundary inequalities and verifies 156,876 early replacements for longer deadlines through 17. The packing argument and the general result above are analytic. These checks do not test full escape or reproduce the older finite certificates.
