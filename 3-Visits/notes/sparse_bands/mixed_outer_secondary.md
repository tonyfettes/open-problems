# Arbitrary additional tasks with two sparse outer bands

**Theorem.** Suppose $g\to\infty$. There are $m$ ordinary tasks of deadlines $(1+o(1))g$, $a$ fast tasks of deadlines $(2/3+o(1))g$, and $c$ slow tasks of deadlines $(2+o(1))g$, with all errors uniform. Assume $a,c\to\infty$, $q=a+c=o(g)$, and allow $s=o(\min(a,c))$ additional tasks of arbitrary individual deadlines $e\ge c_0g$ for a fixed $c_0>0$. At reciprocal density at most one, all sufficiently late instances have a three-visit schedule. The widths can exceed either sparse count, and either outer group can be a vanishing fraction of their union.

The construction uses at most one fast task and five slow tasks as helpers for each additional task. Their first two rows have an exact number of occupied dates, and the helpers leave the required third-row positions vacant. This avoids an additive loss on both returns of all the ordinary tasks.

If $m\ge\beta g$ for fixed $\beta>0$ and the global minimum tends to infinity, the linear lower bound on the additional deadlines can be dropped. Apply the [short-deadline removal](../single_band/single_band_sparse_reduction.md#reducing-the-range-of-exceptional-deadlines) to the $l$ additional labels below $g/4$. Their density is bounded away from one by the populated ordinary band, so their three visits fit in an initial $3l$ days. The retained bands and additional labels satisfy $g\sum 1/d_i^2\le1+o(1)$ since only $o(g)$ are outside the ordinary band and all are at least $g/4$. Hence shortening each remaining deadline by $3l$ raises their density by at most $(3+o(1))l/g$, covered by the removed density of at least $4l/g$. The resulting additional deadlines are at least $g/5$, and the band widths are still sublinear.

## Choosing the count horizon

Let $w=o(g)$ bound the three original widths. By density $m\le g+w$. If $m+3(q+s)\le g-w$, place all sparse triples first and follow them by three ordinary rounds. Hence assume $m>g-w-3(q+s)$. Set
$$
 D=\lceil 10(w+q+s+10)\rceil,\qquad L=1000D,\qquad P=10^8 D.
$$
Starting at $2m+3a+c$, iterate the nondecreasing integer map
$$
 t\longmapsto 2m+3a+c+\sum_{e}\min(3,\lfloor(t+P)/e\rfloor).
$$
Its values are in $[2m+3a+c,2m+3a+c+3s]$, so the iteration stabilizes at $T$. Give each additional task its final weight $j\in\{0,1,2,3\}$. If $j>0$ and $je\ge T$, transfer it to the slow, ordinary or fast band for $j=1,2,3$, respectively. Its scaled deadline $je$ lies in $[T,T+P]$, including for the capped value $j=3$. Use $m,a,c$ henceforth for the updated counts. If $J$ is the total weight among the remaining additional tasks, put
$$
 3a+c+J=2r+\epsilon,\qquad h=m+r,\qquad T=2h+\epsilon,
 \qquad \epsilon\in\{0,1\}.
$$
Every remaining additional task satisfies $je\le2h$ (for $j=0$ this is automatic), and $(j+1)e>T+P$ if $j<3$. We have $|h-g|\le D$. On the three updated bands use scalars $u=d-h$, $v=3d-2h$ and $z=d-2h$ in ordinary, fast and slow order. All negative parts are at most $5D$. Their positive parts are $O(P)$, and are at most $5D$ except for at most the original $s$ transferred tasks.

Write $\rho_X=\sum_X1/e$ for the additional tasks remaining after transfer. The tangent inequality for native reciprocals at $h,2h/3,2h$, combined with total density at most one, gives
$$
 2\sum u+\tfrac32\sum v+\tfrac12\sum z
 \ \ge\ \epsilon h+h(2h\rho_X-J)\ \ge\ \epsilon h. \tag{1}
$$
Select the largest positive $k$ for which $200k$ labels in one updated band all have scalar at least $200k$. If none qualifies put $k=1$ and call this the fallback. We have $k\le D$ because the original scalar maxima are at most $5D$ and at most $s$ labels were transferred. Capping all positive scalars at $400k$ loses $O(kP)=o(kh)$ in (1). Both sparse bands together have positive capped total $o(kh)$. As in the [one-band endpoint estimate](../single_band/single_sparse_double_period.md#a-source-of-large-offsets), a positive fraction of true ordinary tasks have $u\ge-k+1$: otherwise integrality puts all but $o(h)$ at $u\le-k$, contradicting (1) after capping. In the fallback there are a positive fraction at $u\ge0$, and if $\epsilon=1$ a positive fraction at $u\ge1$.

## The three rows

Retire $k$ ordinary labels in the first $3k$ days. In each subsequent row use $m-k$ genuine ordinary symbols and $r$ virtual symbols, in a permutation of length $h-k$. If $\epsilon=1$, insert one further true slow first visit in the middle of row two. The actual row ends are $h+2k,2h+k+\epsilon,3h+\epsilon$. Remaining true slow visits go immediately after row three in a tail of length at most $2c$. A virtual column has two principal slots, one in each of the first two rows. Its third-row slot can have a different owner or stay idle. Exactly $3a+c+J$ principal slots are required, including the extra middle-row day.

Reserve the prefix and suffix of $L$ ranks in each row. Except for the special endpoint ranks described below use ordinary guards of $u\ge-k+1$, or $u\ge\epsilon$ in the fallback. Central moving ordinary labels then start by $h+2k-L\le h-5D$. Central moving $X$ slow labels use their own virtual symbol in rows one and three and the tail. Each can tolerate overall rank increase $z+2k-\epsilon$, and its last gap fits $2h-5D$ since it is at most $h+O(q+s+k)$. An independent $Y$ slow label starts on each such middle-row symbol. Its first day is between $h+L$ and $2h+k+\epsilon-L$, so it starts before $2h-5D$ and its tail wait is at most $2h-5D$. The odd extra slow label similarly has linear margins.

## Four packets for the additional tasks

An early column is a stationary virtual symbol in a block directly after the prefix guard. A column denoted $U$ or $V$ is stationary near ranks $h/3$ and $2h/3$, respectively. All columns below are private. There are $O(q+s)$ prescribed columns in total. Their locations near any specified interior phase can be grouped into blocks of that size. The endpoints below choose their particular labels first; the packets then use disjoint helpers from the plentiful remaining fast and slow labels.

| $j$ | Principal dates of the additional task | Helpers and their principal dates | Remaining visits of the additional task |
|---:|---|---|---|
| 0 | None | Three early columns. One fast task takes all their row-one slots, three slow tasks take their row-two slots. | All three early third-row slots. |
| 1 | One early row-two slot | Three early columns. One fast takes all their row-one slots. Two slow tasks take the other row-two slots. | Two early third-row slots. |
| 2 | $V$ in row one and $U$ in row two | Three early columns house one fast and three slow tasks as for weight zero. A fourth slow starts on $U$ in row one, a fifth on $V$ in row two. | One early third-row slot. The fourth slow uses a second early third-row slot for its first return. |
| 3 | All three row-one slots of three early columns | Three slow tasks take their row-two slots. | None. |

All early row-one slots are at $L+O(D)$ days. Early row-two and third-row slots are at $h+L+O(D)$ and $2h+L+O(D)$, respectively. A weight-zero first deadline exceeds $T+P$. A weight-one deadline exceeds $(T+P)/2$, which permits its first date in row two and its return to row three. For weight two the three actual dates are $2h/3+O(D),4h/3+O(D),2h+L+O(D)$, and $e>(T+P)/3$. Weight-three first and return waits are $o(g)<c_0g$. An early slow starter in row two waits at most $2h-L+O(q+s+k)$ for the tail. The weight-two slow starting on $U$ in row one returns after $(5/3+o(1))h$, and the one starting on $V$ in row two waits $(4/3+o(1))h$ to the tail. Early fast helpers finish in $o(g)$ time. For explicit placement, avoid the single exact fallback ranks below by placing the additional $U,V$ columns consecutively starting at $\lfloor h/3\rfloor+100D$, $\lfloor2h/3\rfloor+100D$. Relative to these phases all physical timing errors in the table have magnitude at most $200D$ apart from the displayed $L$, far below $P/3$.

Each packet uses exactly twice its column count in principal slots when its additional weight and actual helper weights are counted. A weight-zero packet uses $3+3=6$ slots, a weight-one packet $1+3+2=6$, a weight-two packet $2+3+5=10$, and a weight-three packet $3+3=6$. Thus none changes the parity or needs an uncounted slot. The helpers are available since at most $s$ fast and $5s$ slow labels are needed.

## First and last positions

For a high ordinary source take $3k$ qualifying ordinary labels in the last $3k$ stationary ranks of all rows. For a high slow source fill those ranks by $6k$ qualifying slow labels in standard $X,Y$ pairs. The last genuine guard in row one is then by $h-k$, and its returns take at most $h-k+\epsilon$. The high ordinary deadlines tolerate all first waits. The high $Y$ starts by $2h+k+\epsilon$ and the high $X$ first return takes at most $2h-2k+\epsilon$.

For a high fast source use $3k$ pairs of qualifying fast labels, consuming $6k$ of at least $200k$. In each pair use one column each in $U',V',E$, consecutive blocks of $3k$ starting at $\lfloor h/3\rfloor,\lfloor2h/3\rfloor$ and the last $3k$ row ranks. One label takes $U'_1,E_1,V'_2$ and the other $V'_1,U'_2,E_2$, where subscripts indicate physical rows. All initial waits and gaps are at most $2h/3+10k+3$, within the qualifying deadline $(2h+200k)/3$. These pairs occupy all six principal slots per three columns. The last genuine guard again starts by $h-k$. All three high branches leave a fixed positive fraction of the available fast and slow labels for the sparse packets, since only the chosen qualifying band can lose $O(k)$ of its labels and it supplied at least $200k$.

In the fallback, first use the [ordinary-positive or slow-positive endpoint arrangement](../single_band/single_sparse_double_period.md#the-fallback-at-scale-one) whenever $u_R\ge1$ for some ordinary label or $\epsilon=0$ and $z_Y\ge1$ for some slow label. These need one or two genuine slow pairs and the guards already counted above. Their left shifts may be calculated using $5D$ as a bound on negative slow offsets. In particular the ordinary-positive arrangement covers odd parity. If both fail, all ordinary and slow scalars are nonpositive and $\epsilon=0$. If a fast scalar is positive, use the [single positive fast endpoint](sparse_outer_tiers.md#endpoints-with-no-high-source): the last day $T'=2h+1$ of row two goes to it, with earlier dates $T'-2B,T'-B$ for $B=\lceil T'/3\rceil$. Five slow helpers supply the complementary principal slots and ordinary guards with $u\ge0$ absorb the one-position shifts. The shifted interval at phase $1/3$ has length $15D+5$ if one takes $5D$ for the required width, and is disjoint from the packets at phase offset $+100D$. If all three types of scalar are nonpositive, (1) forces them all to vanish and $2h\rho_X=J$. A remaining additional label would have $je<T=2h$, giving a strictly positive term in $2h\rho_X-J$. Thus none remains. In this exact branch use $k=0$ and stationary ordinary labels, the fast groups described next, and the remaining true slow pairs in interior virtual columns. All their deadlines are met at their nominal periods.

## Remaining sparse labels and ordinary permutations

After the endpoint and additional packets, put the remaining fast labels into groups of four. For each group use three stationary columns near $h/12$ and three near $h/2$. One task takes all three earlier row-one slots. Each of the other three takes a later row-one slot, an earlier row-two slot and a later row-two slot. Their largest wait is $(7/12+o(1))h$, below any of their fast deadlines. Each group uses all twelve principal slots. If $u_0\le3$ fast labels remain, use three early columns for each: it takes their first-row slots and three further true slow labels take their middle-row slots. There are enough remaining slow labels since $c\to\infty$ and all the non-source packets use $O(s+1)=o(c)$ helpers. Their waits meet the same bounds as the other early starters. Every remaining regular virtual symbol now has one true $X$ and one true $Y$, with equal counts after setting aside the extra odd slow. Indeed every listed packet used exactly its principal weight and the initial number of principal dates counted all those weights.

Use the larger half of the remaining capped slow offsets for moving $X$. In (1) the omitted positive fast and slow caps are $O(k(q+s))=o(kh)$; the omitted ordinary caps cost $o(kh)$ since we use only $o(h)$ guards and early labels. Consequently for the moving rank allowances
$$
 2\sum_{\rm ordinary}(u+k-\epsilon)+
       \sum_X(z+2k-\epsilon)
 \ \ge\ (2k-\epsilon)h-o(kh)
$$
as in the [two sparse bands calculation](sparse_outer_tiers.md#filling-all-remaining-positions). Positive terms in the actual rank bounds use the capped scalars. For $k\ge1$ this is $\Omega(kh)$ weighted net. In the union of the assigned blocks at each of $h/12,h/3,h/2,2h/3$, fill any gaps between the first and last prescribed rank by stationary genuine guards. The resulting four neighborhoods have widths $O(D)=o(h)$ and these extra guards cost only $O(kD)=o(kh)$ net; their first dates are safely interior. The single-positive fallback shifts its local guards just as in its own proof. After the endpoint neighborhoods and the early block, each undecided interval has length $\Omega(h)$. Allocate the moving labels by [exact-size sampling of the sorted weighted capacities](../binary_bands/binary_one_arbitrary_outlier.md#choosing-the-middle-row-holder-and-allocating-the-intervals), so every interval has a proportional share of net up to $O(D+k)$. In each interval the [rank sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) costs only $O(k(D+k))=o(kh)$ and realizes all the rank bounds. Empty third-row cells can be deleted after all visits are placed. This proves the theorem.
