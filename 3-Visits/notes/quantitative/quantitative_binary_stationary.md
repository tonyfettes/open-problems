# Stationary binary templates with both ordinary populations bounded below

Let there be $m$ genuine short tasks, $b$ genuine long tasks and $n$ exceptions, with total density at most one. A stationary placement charges $J\le3n$ virtual long labels, each an $X$ or a $Y$. Put
$$
 H=2m+b+J=2h+\pi,\quad r=h-m,\quad s_i=d_i-h,\quad z_i=f_i-H,
 \qquad \Delta=\sum_{i=1}^n H/e_i-J .
$$
Here $\pi$ is zero or one. The three row types and common tail are those of the [binary rows](../binary_bands/binary_sublinear_width.md#selecting-the-exceptional-visits). An $X$ has dates at phases $x,2+x$, a $Y$ at phase $1+y$, where phases are multiples of $h$. At most $3n$ extra dates may be prescribed at phase three. Each virtual label has one column. Distinct prescribed columns are at distance at least $\lambda$ from each other and the row ends, and the prescribed first dates and gaps have at least $\lambda$ slack in the actual ratios $e_i/h$. Unused visits of placeholders may be suppressed. The initial stationary calendar has no row-three insertion or cancellation.

Fix $0<d,\lambda\le1/10$, integer $K\ge1$, and assume that
$$
 m,r\ge dh,\qquad |s_i|,|z_i|\le W,\qquad
 \#\{s_i>K\}+\#\{z_i>K\}\le K .
$$
Enlarge $W$ to an integer at least $\max(K,10)$. Define
$$
 \mu=\left(\frac{d\lambda}{10^8(K+n+10)}\right)^8.
 \tag{1}
$$
Assume $(W+K+n+20)/h\le\mu$ and $\Delta\ge-\mu$. Any one of these three conditions suffices for schedulability.

* The placement is empty, with $n=J=0$.
* $n\ge1$, $J=3n$, and all exceptions use three early row-one positions. This includes sufficiently small perturbations of any finite all-$2/3$ list.
* In addition to the stationary placement there is a placement using $J-1$ placeholders, inserting and possibly cancelling third-row visits, starting at depth zero and with depth always in $\{0,1,2\}$. All distinct positions in this placement satisfy the same separation and all three exceptional dates have the same strict deadline margins. An insertion acts just before its column, and a cancellation deletes a placeholder visit. Coincident occurrences intentionally using the same cell or boundary count as a single position. This condition applies to the [equal fast chains](../binary_bands/binary_fast_chains.md#equal-ratios-at-total-gain-one-without-a-genuine-source) and [closed intermediate chains](../binary_bands/binary_mid_slow_chains.md#zero-gain-and-the-ordinary-source). The finite exceptional placements in the [combined construction](../binary_bands/binary_bounded_outliers.md) allow one common $\lambda>0$ after taking its minimum over the two placements.

The proof also shows that the original stationary placement alone suffices whenever there is a genuine source. The tolerance (1) is only needed for the finite stationary cases. In particular it need not be compared to a width on an infinite list of deviations.

## A size-one source with a nearly zero tangent gain

The reciprocal tangent inequalities for the actual ordinary deadlines give
$$
 T=2\sum s_i+\tfrac12\sum z_i\ge\pi m+(H/2)\Delta
 \ge \pi m-2\mu h.                                             \tag{2}
$$
Clip positive ordinary offsets to $K$ for capacity estimates. This loses at most $2KW$ from (2). Their capped positive contribution to $T$ is at most $4Kh$. Since negative terms have coefficient at least $1/2$, the total absolute negative offset is at most $10Kh$.

Choose the short source of size one whenever there are distinct $s_A\ge0,s_C\ge1$. Otherwise use a long source of size one if there is $z_D\ge1$ and, in even parity, a different $z\ge0$. Its one short task can be arbitrary. All sources use genuine tasks. The [two row words](../binary_bands/binary_sublinear_width.md#selecting-the-exceptional-visits) give real displacement bounds $s_i$ at each step before any optional parity insertion, and virtual displacement bounds $z_i+k_0$ overall, with $k_0=1$ for the short source and $2$ for the long source. We use these words first in the presence of a source.

Let $u=d/[100(K+1)]$. Either at least $uh$ shorts have $s_i\ge1$ or at least $uh$ genuine longs have $z_i\ge0$. Otherwise capped positive contributions are at most $(5K/2)uh$, whereas at least $b-uh\ge 2dh-3n-uh$ long offsets are negative integers. This contradicts (2) even after the clipping loss. If the short alternative holds, the choice of source is short.

Put
$$
 B=W+3n+20,\qquad M=\lceil40(K+1)/d\rceil,\qquad
 P=100(n+M+2)(B+1).
$$
By (1), $P+3n+10<\lambda h/100$, $10(K+2)P<dh/100$, $4P<uh$, and $1000(K+2)(W+2)<\lambda d h/20$. All follow by substituting $B+1\le4(W+K+n+20)$ and $M\le42(K+1)/d$.

In the short alternative, use $B$ positive shorts at each end. An odd extra true $Y$ goes immediately before the suffix. Pair each prescribed stationary $X$ with an arbitrary true $Y$. For each prescribed $Y$ use its own true $X$ and a list $D$ of $W$ positive shorts, in the three orders $DX,DX,XD$; the $X$ moves earlier by $W$ and its donors move later by one. Locate the row-two $Y$ at its prescribed column.

In the long alternative choose qualifying true longs of $z\ge0$ for all the following guard pairs and for all genuine partners of prescribed cells. Fill the suffix with $B$ stationary virtual pairs. In the short source choose the odd extra true $Y$, if needed, from the qualifying longs and put it just before the suffix. At least $m/2$ shorts have $s_i\ge-M$ by the bound on the absolute negative offsets. Take $B$ of them as individual $N$ for left-end packets $D_1D_2N,D_1ND_2,ND_1D_2$, where each list $D_j$ has $M$ private virtual pairs. The short advances $M$ on each step and each $X$ moves right by one overall. All guard $Y$ have $z\ge0$. Every prescribed $Y$ has a stationary qualifying $X$ holder. In both alternatives the individual sources, endpoints, holders and genuine partners together use fewer than $P$ labels of either type. Distinct prescribed blocks fit at their target phases by the bound on $P$. Between consecutive phases, including the ends, each free interval has length at least $\lambda h/2$.

After reserving these labels, the remaining genuine longs have equal numbers of $X,Y$ places: the long source has equal halves from the start, and in the short source its odd extra $Y$ was set aside. Every other reservation of a virtual column accounts for both places, including the placeholder itself when one member is prescribed. Give the larger sorted half of the remaining true long offsets to $X$. Its sum is at least half of the total remaining. The remaining number of $X$ is at least $r-P-2$. Deleting the selected ordinary labels from the capped tangent costs at most $3KP$ since negative terms only improve the remaining sum. Consequently the unconstrained scalar net $2\sum s_i+\sum_X(z_i+k_0)$ exceeds $dh/2$ by (1),(2). The [simultaneous allocation by exact lengths](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) gives every free interval a share proportional to its length with error at most $3(W+2)$. The mean is at least $d/2$, since the ordinary rows have at most $h$ free positions. Each interval therefore has net exceeding $80(W+2)(K+2)$, sufficient for the [anisotropic rank sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations).

The fixed suffix protects every short first visit of negative offset. In the short real-guard alternative its fixed positive shorts tolerate the parity insertion. Genuine guarded $Y$ in the virtual-guard alternative have first date at most $H$ and first return gap before the tail insertions at most $H-2$. Any unguarded $Y$ has $B$ positions after it in row two and $B$ preceding reals. Insert the exceptional tail visits immediately after the $Y$ returns of the left guard. An unguarded $Y$'s first return gap, originally $H-2+j-x$ for its rank $j$ in the list and physical middle-row slot $x$, remains at most $H-2-B+3n\le H-W$. A genuine guarded $Y$ later in that list has the same bound by its preceding reals. The final gaps of $X,Y$ and later long-source returns are bounded by $h+r+6+3n<H-W$ from the row formulas. The individual early source dates satisfy the original size-one word. Physical exceptional dates differ from the target dates times $h$ by at most $P+3n+10$, including the possible preliminary $Y$ tail segment. Rounding therefore preserves all strict exceptional first and return bounds.

## Absence of a source

Before clipping there are at most two positive offsets if neither source exists. Any positive short is the unique nonnegative short; any positive long is the unique nonnegative long in even parity, while in odd parity there is no positive long. Either possibility makes the negative weighted contribution in (2) at least $(dh-3n-2)/2$, against at most $5W/2$ of positive contribution. Thus every ordinary offset is nonpositive. Equation (2) excludes odd parity and gives
$$
 \sum |s_i|+\sum |z_i|\le 4\mu h.                              \tag{3}
$$
The same bound counts the nonexact ordinary labels by integrality. An empty placement has $\Delta=0$ exactly. Equation (2) with its exact tangent then makes every offset zero. Give each short a residue modulo $h$ and fill the remaining phases modulo $2h$ with the longs.

For the all-early placement, put all $3n$ exceptional visits in the first $3n$ days. Their initial and return bounds hold since each $e_i\ge\lambda h$. Write $b=2r_0+\delta$, $h_0=m+r_0$, $R_0=2h_0+\delta=H-3n$. Use three ordinary rows of lengths $h_0,h_0+\delta,h_0$ and then $YXY$, as in the [all-early construction](../binary_bands/resonant_bounded_outliers.md#when-neither-pattern-is-available-from-genuine-tasks). Put all nonexact longs in $X$, giving exact labels to all $r_0+\delta$ members of $Y$ and to $B$ fixed $X$ suffix columns. Insert the odd $Y$, when present, immediately before the suffix. The real per-step bound is $s_i+(3n-\delta)/2$ and the $X$ overall bound $z_i+3n$. The unconstrained net after the suffix is at least
$$
 (3n-\delta)m+3n(r_0-B)-8\mu h\ge ndh .
$$
Indeed $3n-\delta\ge2n$, $r_0\ge r-2n$ and (1) bounds $B+2n$ and $8\mu h$. The positive caps are at most $3n$ and the negative demands at most $W$, so this exceeds $80W(3n)$ by (1). Every short starts by $h-W$ because its latest first date is $3n+h_0-B$. Every $X$ starts by $3n+h_0<H-W$. Every $Y$ starts by $3n+R_0=H$ and its first return gap is at most $R_0$. The last long gaps are at most $h_0+r_0+\delta<H-W$. This checks this alternative.

## Opening one placeholder

In the third alternative write $H'=H-1=2h'+1$, $h'=h-1$. The old exact short and long offsets relative to these centers are now one. Choose the size-one short source from two exact shorts and choose every genuine $Y$ exact, placing every nonexact long in $X$. Reserve $B$ exact reals at both ends of the ordinary columns and put the odd true $Y$ immediately before the suffix. Reserve genuine exact $X$ holders at prescribed $Y$ and genuine exact $Y$ at prescribed $X$. These assignments are possible since even after (3), removal of all exceptional cells and the source, both genuine populations have at least $dh/2$ exact labels, and $X$ and $Y$ each have at least $dh-3n-3$ slots. When filling the $Y$ half first at least $dh-3n-4\mu h-5$ exact genuine $X$ candidates remain.

There is a free interval of $\lfloor\lambda h/4\rfloor$ ordinary positions after the left guard and before the first prescribed phase. Place every nonexact real and every nonexact $X$ there. Fill its remaining positions with arbitrary unreserved exact symbols, first setting aside one exact $X$ pivot for every subsequent depth-two interval. There are at most $10(n+1)$ such intervals after splitting at every prescribed column, since each exception needs only three visits and $J\le3n$. By (3) the interval's scalar net is at least $2\lfloor\lambda h/4\rfloor-8\mu h$, with positive caps two and demands at most $W+1$. This exceeds $160(W+1)$, so its three permutations exist. All other ordinary symbols in the interior are exact.

Before the odd insertion, both real base gaps of the size-one short word are $h'$, and the $X$ overall base gap is $H'-1$. At depths zero and one leave all remaining ranks fixed. In each free interval at depth two put its reserved $X$ last in rows one and three and first in row two. Every real then has two gaps of $h'+1$, while each $X$ has overall gap $H'-1+2=H'+1$. A prescribed virtual cell stays fixed as a singleton, with its genuine partner exact. At an independent row-three insertion, split the ranks at its boundary so no moving real straddles two depths. A cancellation removes a placeholder visit; no true $X$ requires that date. The fixed real suffix following the odd $Y$ has first gap $h'+1$ and second base gap $h'-1$, hence absorbs the full delay of two. The special short $C$ also has final base gap $h'-1$.

All genuine $Y$ start by $H'$ and have at least $B$ preceding real symbols. Their first returns, with the exceptional tail dates immediately before the first $Y$ list, have gaps at most $H'-2-B+2+3n\le H'$. The other long gaps are at most $h'+r+6+3n<H-W$, and the suffix protects all real first visits. Moving from $h$ to $h'$, rounding phases, and the bounded row shifts and tail dates change each prescribed physical date by at most $3n+12$ from its target times $h$. This fits the given margins by (1). Suppressing unused positions completes the schedule.
