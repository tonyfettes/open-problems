# A range of exceptional counts valid for unbounded deficiency

Suppose $D-r$ tasks have deadline $D$ and $k$ further tasks have individual deadlines $e_1\le\cdots\le e_k$. Assume $r\ge1$, $D\ge1000r^2$, and $\sum_i D/e_i\le r$.

**Theorem.** If $47r/16\le k\le3r$ and $e_k\le3D+6r$, there is a three-visit schedule in which **all** $D-r$ common tasks stay in fixed columns. The width of this range of counts grows with $r$.

In particular, for these $D,r$, any counterexample reduces by deleting appendable tasks to one with $k<47r/16$. Indeed, after deletion a nonempty core satisfies $e_k\le3(D-r+k)-3$. The [core bound](deficiency_reduction.md) gives $k\le3r$ at these scales, hence $e_k<3D+6r$. The theorem applies whenever the remaining count is in the displayed range.

## Choosing how many visits come before day $3D$

Write $B=8r$, $M=e_{\lceil k/2\rceil}$ and $\tau=\max(0,3D-M)$. Let $P=\sum_i(3D/e_i-1)_+$. The total signed sum is at most $3r-k$, and the negative part has absolute sum at most $2kr/D$, using $e_k\le3D+6r$. Thus
$$
     P\le r/16+6r^2/D\le r/14.
$$
In particular fewer than $11P$ deadlines are strictly below $11D/4$ if that set is nonempty. This gives $M\ge11D/4$ and $\tau\le D/4$.

Give a task three early visits if $e_i<D+\tau+B$, two if $D+\tau+B\le e_i<3D/2+B$, and one otherwise. Write $u,v$ for the numbers given three and two. Since $D+\tau+B<4D/3$ and $3D/2+B<8D/5$, we have $u\le4P/5$ and $u+v\le8P/7$. Similarly $5D/2+B<18D/7$, so at most $6P$ deadlines are below $5D/2+B$.

Let $q_i\in\{1,2,3\}$ be this allocation. Its sum is at most $3r$. To prove this, compare $q_i$ to $3D/e_i$. A one-visit job can exceed this fractional quantity by at most $2r/D$, a two-visit job by at most $2B/D$, and a three-visit job by at most $3(\tau+B)/D$. For $\tau>0$, there are at least $r$ one-visit jobs with deadline at most $M$, since $\lceil k/2\rceil-(u+v)\ge r$. Each saves at least $\tau/(3D)$ compared to the fractional quantity. This pays the full term $3u\tau/D$, since $u\le4P/5<r/9$. When $\tau=0$ that term vanishes. The other excesses total at most $k(3B+2r)/D\le78r^2/D<1$. Thus $\sum_i q_i<3r+1$ and the claim follows by integrality.

## Placing the visits

Draw three rows of $D$ dates. Choose the free columns in three groups.

* The first $3u$ columns start at day 1. Each three-visit job takes three consecutive slots in row one. Even the smallest deadline is at least $D/r\ge3u$.
* Use $v$ consecutive columns ending at $D-\tau$. Each two-visit job occupies its own column $p$ in rows one and two. Its first visit and first return fit since its deadline exceeds $D$. Any return by day $3D+2k$ also fits since $2D+2k-p\le D+\tau+7r$.
* The remaining $r-3u-v$ columns start at $\lfloor D/2\rfloor+1$. These three column groups are disjoint since $D\ge1000r^2$ and $\tau\le D/4$. Every other column hosts a distinct common task in all three rows.

The first two groups have $6u+v<r/2$ slots still open. Give them to that many of the longest jobs, all with deadline at least $M\ge11D/4$. In the left group these first visits are between $D$ and $2D+r$. In the right group they are in row three, at most $3D-\tau\le M$. In both cases a return by $3D+2k$ meets the deadline.

Among the one-visit jobs with deadline below $5D/2+B$, give each a middle-group slot in row two. At most $6P<r/2$ such slots are needed, while $3u+v=2u+(u+v)<r/5$. Both the first date and the gap to any first tail visit are at most $3D/2+B$. All remaining one-visit jobs can occupy arbitrary unused middle-group slots: their first dates and their gaps to the tail are at most $5D/2+B$. There are enough slots by $\sum_i q_i\le3r$.

After day $3D$, visit every unfinished task once, then do the same for the tasks still unfinished. All these visits fit by $3D+2k$, and a gap within the tail is at most $2k\le D/r$. The [constructor](../scripts/check_many_slow_exceptions.py) returns the pinned columns as ranges and checks all exceptional dates without expanding the common multiplicity.
