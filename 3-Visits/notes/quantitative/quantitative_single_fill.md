# Filling a one-band calendar with two adjacent return charges

This gives a numerical form of the [ordinary-rank construction](../single_band/single_band_carries.md#ordinary-dates-and-available-displacement). Write $N$ for the total task count. An exceptional head $E$ is to be scheduled on specified dates. The remaining labels are called ordinary, including any ordinary labels that contribute a bounded number of special visits. For ordinary offsets $z_i=d_i-N$, suppose that $|z_i|\le W$, with $W\ge1$ integral, and at most $K$ ordinary offsets exceed the integer $K\ge2$. Define
$$
             P=\sum_{i\in E}(N/d_i-1).
$$
All deadlines are positive integers, with total reciprocal density at most one.

## What the certificate specifies

There are three rows of ordinary ranks. Each row visits the same list of consecutive free intervals in order. Use normalized endpoints $0=x_0<x_1<\cdots<x_h=1$. In the gaps between these intervals, including the two ends, place finite words consisting of head visits, borrowed ordinary visits, or idle dates. Allow an initial word, words between rows, and a final word. These words prescribe exactly three visits for each designated label. Repeated events at one phase have their own order. A prescribed cell erased by a construction contributes zero dates. A retained idle cell contributes one. Auxiliary cuts without visits are allowed.

Let $b$ be the number of borrowed ordinary labels and $M=N-|E|-b$ the remaining number of ordinary labels. On each row use exactly
$$
  L_j=\lfloor M x_j\rfloor-\lfloor M x_{j-1}\rfloor
$$
free ranks in interval $j$. More generally use $L_j=u_j-u_{j-1}$, where $u_0=0$, $u_h=M$, and $|u_j-\lfloor Mx_j\rfloor|\le 2(J+1)$. Use the same ranks on all three rows. This permits pinning an interior date exactly. For example, at a midpoint put the first-row visit on a prescribed day by subtracting the number of preceding fixed slots and one from that day. All other cuts can keep their standard ranks. Write $J\ge1$ for an integer upper bound on the number of intervals, the number of slots in **all** the finite words combined, and $|E|+b$. Take $0<\lambda,\eta\le1/10$, and assume $x_j-x_{j-1}\ge\lambda/(J+1)$ for each $j$. Within any interval the gap between the same local rank in successive rows is $M$ plus the number of intervening fixed slots. Its excess over $N$ is therefore an explicitly computable integer independent of $N$. A change in local rank adds exactly that change to the gap. Assign each interval an integer upper bound $g_j$ on both excesses. Assume the $g_j$ take at most two adjacent values and $|g_j|\le K$.

Choose an integer $\ell$ with $|\ell|\le K$ and $g_h\le\ell$. The last free first-row rank must start by $N+\ell$, as checked by counting its preceding fixed slots. Head labels must meet their actual deadlines in the specified words. A sufficient test is a strict normalized margin $\lambda/(J+1)$ for the first wait and both gaps, relative to their actual $d_i/N$. In units of $N$, a fixed slot at the cut $x$ of row $r$ has reference time $r-1+x$, with $0,1,2,3$ used for boundary words. From the floor rule and $N-M\le J$, every actual date is within $6J+4$ days of $N$ times its reference time. A pinned visit can instead be checked by its physical integer date.

Each borrowed ordinary label must be schedulable in its words with deadline $N+\ell$. An exact upper bound for a wait with normalized length one can be checked from the number of fixed slots, since its two cuts have the same fractional phase and it crosses exactly $M$ free ranks. This also applies to a first wait of normalized length one. For a wait of normalized length at most $1-\lambda/(J+1)$, the size conditions below imply the bound $N+\ell$. Thus an ordinary label used as a strictly legal ratio-one link needs no separate positive displacement. One may also prescribe finitely many borrowed labels already known to satisfy their own fixed-slot waits, regardless of their offsets. Reserve them first. They are included in $b$ and the estimates on the capped mass removed below. In particular, a known label that can start one day later than the other suffix labels may occupy the **last rank of all three rows**. Represent its three occurrences as fixed slots at the right endpoints, after the free intervals and in their original order relative to other fixed slots. This reduces $M$ by one and can move an interior rounding by one. The intervening-day count for an ordinary same-rank return stays unchanged: the lost free rank is a fixed slot in the same window. The last remaining free first visit is at least one day earlier. Check both returns of the designated label at its own deadline.

Finally assume
$$
 P\ge \sum_j(x_j-x_{j-1})g_j+\eta,\qquad
 P\ge\ell-1+\eta .                                                    \tag{1}
$$
A sufficient width and size condition is
$$
 F=\frac{10^9(K+1)^4}{\eta^2\lambda},\qquad
             (J+1)W\le N/F,\qquad N\ge F(J+1)^3.                    \tag{2}
$$
Then a schedule exists. Conditions using (1) in a real-algebraic cover can use additional strict slack for replacing normalized profile values by the actual head ratios. Only $(J+1)W/N$ must be small uniformly along the growing heads of an infinite profile.

## Suffix and displacement budget

The reciprocal tangent gives $\sum_{\rm ordinary} z_i\ge NP$. Indeed sum $1/d_i\ge1/N-z_i/N^2$ over the $N-|E|$ ordinary labels. Capping $z_i$ above by $K$ gives $\bar z_i$ and loses at most $KW$ in total. If $t$ ordinary labels have $\bar z_i\ge\ell$, integrality gives
$$
 NP-KW\le(\ell-1)(N-|E|)+(K-\ell+1)t .
$$
Consequently $t\ge \eta N/[5(K+1)]$ by (1),(2), even if $\ell$ is negative. Use eligible labels for all borrowed positions requiring $N+\ell$ and for the last $s=W+K+2$ free ranks of the final interval, avoiding any already reserved labels. Both supplies suffice since $s+2b<\eta N/[5(K+1)]$. Use the suffix in unchanged order across all three rows. Its first and return deadlines hold by the tests for $\ell$. Every other free first visit is at least $s$ days earlier than the last one and therefore by $N-W$.

For the remaining moving symbols the capped offsets have net, after all prescribed charges,
$$
        \sum_{\rm moving}\bar z_i-\sum_{\rm moving\ ranks}g_j
                    \ \ge\ \eta N-K(W+b+2s+6(J+1)^2)\ >\ \eta N/2.         \tag{3}
$$
Each fixed ordinary label removes at most $K$ capped days. The rounded charge summed over all free positions differs from $N\sum_j(x_j-x_{j-1})g_j$ by at most $K(|E|+b+h+4h(J+1))\le 6K(J+1)^2$ (each rank adjustment changes at most two interval lengths), and deletion of the suffix can increase the moving charge by at most $Ks$. These bounds imply (3). After reserving the suffix each interval contains at least $\lambda N/[4(J+1)]$ moving positions by (2).

## Exact-size assignment for the two charges

Write $a$ for the least charge and put $y_i=\bar z_i-a$. The charge to subtract is now 0 or 1, and the number of positions of charge 1 is $n_1$. Write $n_0$ for the remaining count. From (3) the uncharged total $Y=\sum y_i$ satisfies $Y-n_1\ge\eta N/2$. All $y_i$ are integral, have positive parts at most $D=2(K+1)$, and lie in an interval of length at most $W+K$. Put
$$
           \theta=\eta/(32D),\qquad \omega=\eta\theta/8.
$$
Assign the exact cardinalities $n_0,n_1$ so that each group either has all its adjusted allowances nonnegative, or retains adjusted net at least $\omega N$.

If either group has at most $\theta N$ positions, fill it with positive $y_i$. At least $\eta N/(2D)$ such labels exist, and a positive integer covers either charge. The other group retains net at least $\eta N/2-D\theta N$. Otherwise first give the $n_1$ largest $y_i$ to charge 1. If any has negative adjusted allowance, its $y_i$ is at most zero and every uncharged $y_i$ is nonpositive. Thus if the uncharged group already has sum at least $\omega N$, the charged group is individually feasible. If not, exchange labels until the uncharged group first reaches $\omega N$, exchanging toward its $n_0$ largest possible offsets. Its target total is at least $n_0Y/(n_0+n_1)\ge\theta\eta N/2$. Each exchange increases its sum by at most $W+K<\omega N$. At this crossing the adjusted net in the charged group is at least $(\eta/2-2\omega)N$ by (3).

In an individually feasible group keep labels stationary at arbitrary positions of that group. In a group with positive net, allocate the required number of labels to each of its intervals by [proportional matching in sorted order](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals). The sum error on **each** interval is at most the range $W+K$, independently of the number of intervals. Its adjusted net is therefore at least
$$
  \omega\,\lambda N/[4(J+1)]-(W+K)>6D(W+K+1)
$$
by (2). No positive allowance exceeds $D$, and no negative demand exceeds $W+K+1$. The [three-permutation rank bound](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) gives two successive rank increases within the allowance $\bar z_i-g_j$ in the interval. Each actual return is then at most $N+g_j+\bar z_i-g_j\le d_i$. All fixed appointments, both returns of the suffix, and all first dates have already been accounted for. Removing idle dates gives the required three visits.
