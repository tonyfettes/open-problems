# Additive tightening at a high source in two populated binary bands

Let there be $m$ short tasks and $2r+\epsilon$ long ones, with $\epsilon\in\{0,1\}$, $h=m+r$ and $H=2h+\epsilon$. Give them positive real ideal deadlines of total reciprocal density at most one. For $B\ge0$ the actual deadline of a task is its ideal deadline minus $B$, rounded down. Write $s_i,z_i$ for the actual short and long deadlines minus $h,H$ respectively. Suppose
$$
 0<d\le1/4,\qquad m,r\ge dh,\qquad
 W\ge10,\quad |s_i|,|z_i|\le W,\qquad W/h\le\tau(d)=d^4/10^{18}.
$$
Suppose one native type contains at least $20k_*$ tasks whose **ideal** offsets from its count center are at least $40k_*$, for an integer
$$
                       k_*\ge 10^8(B+1)/d^2 .                        \tag{1}
$$
Then all actual deadlines admit a three-visit schedule. The width tolerance depends only on the population lower bound $d$. This quantifies the [two-band additive tightening construction](../binary_bands/binary_sublinear_width.md#additive-tightening-when-many-tasks-have-long-deadlines).

## Capped offsets and endpoint supplies

Let $k$ be the largest positive integer for which at least $20k$ actual offsets of one type reach $20k$. Shortening costs at most $B+1$ days, so $k\ge k_*$ and $20k\le W$. The reciprocal tangent at $H/2,H$, followed by shortening and capping positive offsets of both types at $40k$, gives
$$
 T=2\sum\hat s_i+\tfrac12\sum\hat z_i\ge \epsilon m-E,
 \qquad E=4h(B+1)+100kW <10^{-6}d^2kh .                         \tag{2}
$$
For the ideal periods the right side is $\epsilon m$, since the short count center $h$ is $H/2-\epsilon/2$. The first loss covers the weight $2m+r+\epsilon/2$. In each type fewer than $20(k+1)$ offsets can exceed $40k$, which gives the second loss. The weighted positive sum is at most $120kh$, hence the weighted negative sum at most $121kh$. In particular at least half of the $m$ shorts have $s_i\ge-ck$, where $c=\lceil1000/d\rceil$.

Use the [short or long source word](../binary_bands/binary_sublinear_width.md#selecting-the-exceptional-visits) at size $k$, choosing a qualifying type for the source. In the short word two lists of $k$ high shorts occupy the special dates. In the long word reserve $2k-\epsilon$ high longs and $k$ arbitrary shorts. The other slots are real short positions and virtual pairs with $X$ in rows one and three and $Y$ in row two. A real before the possible odd insertion can increase its rank by $s_i$ at either step, and a virtual can increase its outer-row rank by $z_i+k_0$ with $k_0=k$ (short source) or $2k$ (long source). In the short word the odd extra $Y$, when present, has its own row-two slot.

Put $L=\lceil W+4k+8\rceil\le3W$ and $u=d/10^5$. Select the high labels needed at both ends before choosing the other guards. The following three cases give the fixed endpoints.

* If at least $uh$ shorts have $s_i\ge1$, put $L$ such shorts at each end. For a short source insert the odd $Y$ just before the real suffix. In the long word append $k+\epsilon$ virtual slots to the real suffix, using high longs for both members. Fewer than $5k+4$ high longs including the special list are needed, available from the original $20k$. Fixed reals tolerate the possible one-day parity insertion.
* Otherwise, if at least $uh$ longs have $z_i\ge0$, make a suffix of $L$ qualifying virtual pairs. Build a prefix with $L$ shorts of $s_i\ge-ck$. Divide them into batches $N$ of at most $\lfloor k/2\rfloor$ labels, using two private lists of $ck$ qualifying virtual pairs for every batch. Their three orders are $D_1D_2N,D_1ND_2,ND_1D_2$. Each short moves left by $ck$ twice, and each $X$ moves right overall by at most $\lfloor k/2\rfloor$. The odd $Y$ goes just before the suffix, also chosen qualifying.
* If both counts are below $uh$, the capped weighted positive sum is at most $100ukh$. By (2) the number of genuine labels of either type with offset below $-k/8$ is at most $16(100ukh+E)/k<dh/40$. Use the same virtual suffix and prefix batches, choosing all their real and long labels with offset at least $-k/8$. The same $ck$-sized lists suffice, and every virtual has overall allowance at least $7k/8$. In the short word append $k$ high shorts beyond the virtual suffix and place the odd mild $Y$ immediately before these last $k$ shorts. In the long word the suffix needs no extra shorts.

Here are uniform size bounds for all three choices. There are at most $1+3L/k$ batches. The two donor lists use at most $2c(k+3L)$ virtual positions. Counting both long partners in every position, both guards, the odd slot and the special tasks, fewer than $10^5 W/d$ genuine labels are fixed in total. This is less than $uh/10$ by the width condition. The real supply in the second case still exceeds $L$ after removing the special list. The third case retains more than $dh/2$ eligible members of each type after reserving its high labels. In every case choose both members of each fixed virtual pair before splitting the remaining longs. As the possible odd $Y$ in the short word was reserved separately, equally many genuine $X$ and $Y$ positions remain.

## Remaining permutations and dates

Give the larger capped offsets of the remaining longs to $X$, the smaller ones to $Y$. Then $\sum_X\hat z_i$ is at least half the capped sum on those remaining long tasks. Removing a fixed label from $T$ costs at most $80k$ on the positive side, irrespective of its original value. At least $r-10^5W/d-1$ moving $X$ positions remain. Their scalar net together with the moving shorts satisfies
$$
 2\sum_{\rm moving}\hat s_i+\sum_{X\ {\rm moving}}(\hat z_i+k_0)
 \ge -E-80k(10^5W/d)+k(r-10^5W/d-1)>dkh/2 .
$$
Removing whole fixed pairs before the sorted split avoids an estimate on exchanges between halves. The greatest positive displacement allowance per step for a real or overall for a virtual is at most $42k$, and the greatest demand is at most $W$. The [anisotropic three-permutation sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) needs $80(42k)W<dkh/2$. It fills the one remaining central interval with the required two real returns and the $X$ return from the first to the third row.

For clarity, the endpoint checks use the [physical dates in the two words](../binary_bands/binary_sublinear_width.md#selecting-the-exceptional-visits). A $Y$ with row-two slot $x$ and rank $j$ among the $Y$'s has first return gap $H-2k+j-x$. The fixed prefix includes $L$ real positions ahead of every unguarded $Y$. The suffix also leaves at least $L$ positions after every unguarded $Y$, so both its first day and its first return fit $H-W$. In the first case the odd $Y$ has the real suffix after it, and all terminal long-source guards have nonnegative offset. In the second case every guard $Y$ has nonnegative offset, starts by $H$, and its first return gap is at most $H-2k$. In the third case these gaps still fit $H-k/8$. Every $Y$ first day is by $H-k$ in the short word with the appended high shorts, and by $H-k+\epsilon\le H-k/8$ in the long word. In cases two and three every real outside the appended high shorts has the virtual suffix after it and starts by $h-W$. In the first case the short-source real suffix starts by $h$, and the long-source virtual appendage puts the real suffix by $h$. The fixed real prefix is away from the end and the central reals have at least $L$ subsequent positions. Each $X$ starts by $h+k+1<H-W$. The special source visits are those of the displayed words. In particular the special long first dates are by $H+k$, and the later special-long gaps and the final $X,Y$ gaps are bounded by $h+r+6k+3\le H-W$, using $m\ge dh$. Thus every first and return constraint holds at the actual deadlines.

## A bounded arbitrary list gives a finite cap

Suppose at most $l$ other labels remain, with their deadlines at least $3l$. For the native bands use $m,r,H,h,d$ as above, with $m,r\ge dh$. If $W$ also bounds the native offsets after subtracting $3l$ days and $W/h\le\tau(d)$, take
$$
 k_* = \left\lceil10^8(3l+1)/d^2\right\rceil ,\qquad
 L_0=100k_*+2l+4 .
$$
Assign each other label an arbitrary native type $t_i\in\{1,2\}$, keep the native types, and set $g_0=\sum_i 1/t_i$ over all tasks. In a failing instance at most $L_0$ tasks have deadline greater than $t_i g_0+L_0$. Otherwise, after deleting the $l$ additional tasks, one native type has at least $20k_*$ qualifying labels. The native centers $h,H$ never exceed their respective all-task centers $g_0,2g_0$. The native ideal deadlines have density at most one. The lemma schedules them after the first $3l$ days, where all extra tasks can finish.

If $c_0\le d_i/g_0\le M_0$ throughout with $c_0\le1$ and $M_0\ge2$, write $w_i=d_i/g_0-t_i$. The count of all tasks is at most $2g_0$. The cap yields $\sum(w_i)_+\le(2+M_0)L_0$. Since $\sum_i g_0/d_i\le g_0=\sum_i1/t_i$, and $1/t_i-g_0/d_i=w_i/[t_i(d_i/g_0)]$, it follows that
$$
                 \sum_i |w_i|\le (1+2M_0/c_0)(2+M_0)L_0 .
$$
This is the normalized cap-and-sum input of the [finite coverage test for two populated bands](../large_minimum/ratio_independent_exception_bound.md#a-uniform-bound-at-the-original-entry).

For a supplied short center $g$ and native widths $w$ about $g,2g$, the width hypothesis can be checked before assigning any additional label to a type. Put $j=m+\lceil(2r+\epsilon)/2\rceil=h+\epsilon$. If $j+3l\le g-w$, the $l$ triples fit first and the native tasks fit in residues of periods $j,2j$. Otherwise $h>g-w-3l-1$, while native density gives $H/2\le g+w$ by $d_i\le t_i(g+w)$. Hence the absolute offsets about $h,H$ after subtracting $3l$ are bounded by $W=\lceil 3w+9l+12\rceil$. This estimate uses the supplied width and the given bound on $l$ only.
