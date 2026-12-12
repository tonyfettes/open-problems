# Any fixed number of slower tasks with an infinite summable fast profile

**Theorem.** Let $N\to\infty$ along 3-Visits instances of density at most one. The ordinary deadlines are uniformly $N+o(N)$. The $o(N)$ designated fast deadlines, in increasing order, have fixed-rank limits $0<\alpha_0\le\alpha_1\le\cdots<1$ after division by $N$, with $\alpha_i\to1$ and $\sum_{i\ge0}(1-\alpha_i)<\infty$. In addition there are $q$ slow tasks with limiting deadline ratios $\beta_i\in(1,\infty]$. For every fixed $q$, all sufficiently late instances admit three visits. The slow limits may repeat. The [two-task calendars](two_slow_carry.md) are an alternative construction for $q=2$.

Remove any slow tasks of infinite limiting ratio and append their visits after the compacted schedule. Their first dates are at most $3N$ and the change in task count is bounded. Fast deadlines above the new count can join the ordinary band. The [fast-only result](single_band_carries.md) covers an empty remaining slow list. Below $q\ge1$ and all slow ratios are finite.

## An insertion schedule on three rows

The rows have normalized time intervals $[0,1),[1,2),[2,3)$. Let $R=\sum_i1/\beta_i$. Use trial periods $1<b_i<\beta_i$, in nondecreasing order, with
$$
 p_i=1/b_i,\qquad \sigma=\sum_i p_i,\qquad k=\lfloor\sigma\rfloor=\lfloor R\rfloor,\qquad v=1-(\sigma-k).
$$
One can make $\sigma-R$ arbitrarily small and positive, and take $\sigma$ nonintegral, by multiplying every $1/\beta_i$ by the same factor just above one. This also applies when $R$ is an integer. Thus $0<v<1$ and $1>p_1\ge\cdots\ge p_q>0$.

Set $a_0=p_1v$ and $a_i=\{a_{i-1}+p_i\}$, with braces denoting fractional part. Task $i$ uses the first three **strictly positive** points of the lattice
$$
 \left\{(n+a_i)/p_i:n\in\mathbb Z\right\}.
$$
Clip each date at 3, placing all visits clipped to 3 on consecutive days after the rows, in order within each task. Before rounding, the first wait and both gaps are at most $b_i$, since clipping preserves order and shortens distances. Multiple labels at one interior date use consecutive inserted days.

Let $M(s)$ count points of all the full lattices in $(s,s+1]$, with multiplicity. For $0\le t<1$,
$$
 M(t)\le k+\mathbf1_{t\ge v},\qquad
 M(1+t)\le k+1+\mathbf1_{t\ge v}. \tag{1}
$$
To prove this, write $c_i=\lfloor a_{i-1}+p_i\rfloor$. Since $a_0<v$, we have $\sum c_i=k$ and
$$
 a_q=1-(1-p_1)v>p_1\ge p_q.
$$
For $s\ge0$, floor differences count the lattice points exactly:
$$
\begin{aligned}
M(s)
&=\sum_{i=1}^q\bigl(\lfloor(s+1)p_i-a_i\rfloor-\lfloor sp_i-a_i\rfloor\bigr)\\
&=k+\sum_{i=1}^q\bigl(\lfloor sp_i-a_{i-1}\rfloor-\lfloor sp_i-a_i\rfloor\bigr)\\
&\le k+\lfloor sp_1-a_0\rfloor-\lfloor sp_q-a_q\rfloor .
\end{aligned}
$$
Each intervening difference is nonpositive because $p_{i+1}\le p_i$. For $s=t$, the two surviving floors are $-1+\mathbf1_{t\ge v}$ and $-1$. Moving from $s=t$ to $s=t+1$ increases the first floor by at most one and does not decrease the second. This proves (1). Keeping the first three positive visits only decreases counts in these windows, and the clipped visits occur after every ordinary date. In particular there are at most $k$ insertions before the end of the first row, by (1) at $t=0$.

For example, three trial periods $(3/2,2,2)$ give $k=1$, $v=1/3$, and $(a_1,a_2,a_3)=(8/9,7/18,8/9)$. The three visit lists, with the tail indicated by 3, are $(4/3,17/6,3)$, $(7/9,25/9,3)$ and $(16/9,3,3)$. Only the second task starts in the first row.

## Placing the ordinary tasks

Use the [fast-chain reference rows](single_band_carries.md#ordinary-dates-and-available-displacement) with $m$ fast labels in the chain and a separate fastest task. The $m$ labels reserve $m+C_m$ columns. The $q$ slow tasks require no reserved columns. There are $N-m-1-q$ ordinary labels after the fast cutoff, so the reference rows have $H-1$ positions with $H=N+C_m-q=N+O(1)$. Let $P<X$ be the phases of the penultimate and last fast columns. Before the slow insertions the two fixed-rank return gaps at phase $t$, relative to $H$, are bounded by $1-E_X(t)$ and $-E_P(t)$, where $E_x(t)=\mathbf1_{t\ge x}$. These bounds hold in both cases of the fast construction.

The new days between the two same-rank visits in consecutive rows are counted by the corresponding window in (1). With $P<X$, both new gaps are therefore at most $H+g(t)$, where
$$
 g(t)=k+1-E_X(t)+E_v(t),\qquad
 \int_0^1 g(t)\,dt=k+1+X-v=X+\sigma. \tag{2}
$$
The difference of the two indicators is zero outside the interval between the cuts and has constant sign inside. Thus $g$ takes two adjacent integer values.

For clarity, the density budget comes from the actual integer deadlines. Write $G_m=\sum_{i=0}^m(1/\alpha_i-1)-C_m$ and $z=d-H$ for an ordinary deadline. The tangent inequality $1/d\ge1/H-z/H^2$ gives
$$
 \frac1H\sum_{\rm ordinary}z
 \ge \sum_{i=0}^m H/e_i+\sum_{j=1}^q H/d_{s_j}-(m+1+C_m)
 =G_m+R+o(1).
$$
Here $e_i$ are the selected fast deadlines and $d_{s_j}$ are the actual slow deadlines. The [fast-chain phase estimate](single_slow_carry.md#preparing-the-fast-chain) gives $G_m\ge X+a$ in the split case $\alpha_0>1/2$, and $G_m\ge1+X+a$ in the early case, for fixed $a>0$. On a putative failing subsequence the [locally finite bound](single_band_sparse_reduction.md#the-locally-finite-alternative) still applies: adding finitely many slow ratios keeps all ratios comparable and leaves only boundedly many outside each fixed neighborhood of one. The fast proof supplies $m\to\infty$, $m^2=o(N)$, ordinary width $W=o(H/m)$, and $m\max_{i\le m}|e_i/N-\alpha_i|=o(1)$. Capping positive offsets at a sufficiently large fixed integer, at least $k+2$, costs $O(W)$. Choose $\sigma-R<a/4$. The resulting budget exceeds (2) by a fixed positive amount in units of $H$.

Include $v$ and all interior slow phases as cuts in the [fast-column separation and rounding](single_band_carries.md#separation-and-integer-margins). A shared phase in different rows maps to the same reference rank, and simultaneous events within a row are consecutive before the next ordinary position. Place events on an interior row boundary between its two rows. Keeping this common order preserves (1) on the corresponding intervals, with the indicator cut moved along with $v$. The periods may be chosen so that $v$ differs from the limiting fast terminal phase. Make the perturbations small compared with the positive budget margin, this separation and $\min_i(\beta_i-b_i)$. The average in (2) changes by less than the budget margin. Rounding and the $3q$ insertions change dates by $O_q(1)$ days after phase perturbation. The fast links retain margins of order $H/m$, and the new slow labels have margins of order $H$. These estimates use fixed $q$.

The latest ordinary first visit is at most $H+k+1$ in the split case and $H+k+2$ in the early case. The average capped offset is strictly greater than $k$ or $k+1$, respectively, by the density budget and $k=\lfloor R\rfloor$. Thus linearly many ordinary labels reach the required integer offset. Fix $W+3q+8$ of them at the end. They cover their own first dates and the final surcharge $g=k+1$, leave every other ordinary first date at most $H-W$, and use $O_q(W)$ capped allowance.

Subtract $\min g$ from the remaining capped offsets. The [ordinary allocation for two charge levels](single_band_carries.md#ordinary-dates-and-available-displacement) now applies with charges zero and one and positive linear net allowance. Both charge levels occupy positive limiting lengths. Exact-size allocation gives each interval requiring movement net allowance $\Omega(H/m)$ up to $O(W)$ error. The three row permutations keep each task in the same interval of cuts with each rank increase at most its offset minus $g$. Equation (2) then guarantees both physical return deadlines. Removing idle days produces the required schedule. $\square$

## Consequence for the general conjecture

If density-one counterexamples exist with arbitrarily large minimum deadline, the [single-band reduction](single_band_sparse_reduction.md#the-locally-finite-alternative) supplies a sequence with only finitely many fixed-rank limits above one. If infinitely many limits lie below one, their deficits are summable and the theorem just proved applies. The remaining possibility has only finitely many limits different from one. Along that subsequence, after removing a bounded number of tasks, **all** remaining deadlines are uniformly $N+o(N)$. The number removed can depend on the subsequence. The [bounded-exception theorem](bounded_arbitrary_exceptions.md) resolves that last alternative. The cases with fixed minimum deadline remain open in general.

The [exact arithmetic checker](../../scripts/calendars/check_fixed_slow_carry.py) verifies (1) on the event cuts and between them, and replays finite density-one calendars day by day before and after compaction.
