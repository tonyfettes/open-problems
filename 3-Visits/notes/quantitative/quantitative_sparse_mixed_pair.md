# An explicit exceptional-count bound for both sparse outer centers

Consider any instance with total reciprocal density at most one. Let $G>0$ be a scale such that every deadline is at least $G/21$. Put $\epsilon=10^{-42}$ and designate $m_0,A_0,C_0$ genuine labels within $\epsilon G$ days of $G,2G/3,2G$, respectively. Write $q=A_0+C_0$ and let $s$ count the other labels. Assume
$$
 q+s+2\le\epsilon G,\qquad s<42\cdot10^{102},\qquad
 A_0,C_0\ge q/10 .
$$
If $q\ge10^{125}$ the instance has a three-visit schedule. Thus any failure at these parameters has fewer than $10^{126}$ labels outside the ordinary group. This supplies the balanced mixed branch of the [single-band count reduction](../large_minimum/sampling_template_bound.md#a-single-band-bound-in-three-near-resonant-branches).

We verify the [mixed outer-pair calendar](../single_band/single_sparse_mixed_two_thirds_double.md) at these finite constants. Suppose there were an infeasible instance with $q\ge10^{125}$. Put $V=q+s+1$. We have $s+1<5\cdot10^{-22}q$ and every deadline is at least $G/21$. If $m_0+3(q+s)\le(1-\epsilon)G$, give every nonordinary label a consecutive triple in the first $3(q+s)<G/21$ days and use three ordinary rounds. Otherwise
$$
 (1-4\epsilon)G<m_0\le(1+\epsilon)G .
$$
The upper bound follows from ordinary density.

## Ordinary offsets and terminal eligibility

Take $L=1000V$. As in the [count horizon](../single_band/single_sparse_mixed_two_thirds_double.md#counts-through-the-second-row), start at $2m_0+3A_0+C_0$ and add the sum of the $s$ terms $\min(3,\lfloor(T+L)/e\rfloor)$ iteratively until the map stabilizes. For a summand $j>0$ with $je\ge T$, transfer its label to the band of weight $j$, with ordinary weight two, fast weight three and slow weight one. Every transferred label satisfies $T\le je\le T+L$. Write $m,A,C$ for updated counts and $X$ for the untransferred residuals. Then
$$
 2H=T=2m+3A+C+\sum_Xj,\qquad |H-G|\le4\epsilon G .
$$
Indeed $T$ lies between its initial value and that value plus $3s$. The initial bounds on $m_0$ and $V$ give the claimed estimate. The integer $W=\lceil2000\epsilon G\rceil$ bounds each of $|d-H|,|3e-2H|,|f-2H|$ on the three updated bands. Set $U=\lceil100(W+V)\rceil$. We have $U<10^{-35}m$, $0\le H-m\le3V/2$, and $m\ge m_0$.

Let $p$ be the density of everything outside the updated ordinary group, and let $e_{\min}$ be its minimum deadline. For $r=p+1/e_{\min}$ we have $0<r\le21V/G<1$. Mark day $t$ when $\lfloor rt\rfloor>\lfloor r(t-1)\rfloor$. On the marked calendar each outside label may use $\lfloor re\rfloor\ge pe$. The total of the resulting reciprocals is at most one. The marked instance has an explicit schedule. Each of the $q$ original outer labels is still outside the ordinary group and has deadline at most $(2+\epsilon)G<3G$. Thus $r\ge p\ge q/(3G)$. Choose the integer $g'$ nearest to $rH/3$. From $H\ge(1-4\epsilon)G$ we obtain $g'\ge q/10$. The updated fast and slow scaled deadlines lie within $w'=\lceil rW+4\rceil$ of $2g'$ and $6g'$ respectively. Indeed rounding the calendar deadline down costs less than one, and replacing $rH/3$ by $g'$ moves either center by at most three. Let $u'=w'+|X|+1$. We have $V<2q$, $W\le2001\epsilon G$ and $r\le21V/G$, so
$$
 u'\le 84042\epsilon q+s+6<10^{-20}q .
$$
Both outer counts are at least $q/10$, and each remaining scaled deadline is at least $\lfloor q/63\rfloor\ge q/64$ by the original $G/21$ lower bound. Consequently the scale and both counts exceed $2000u'$ and the exceptional deadlines exceed $100u'$. The [three-band theorem with an empty middle band](../harmonic/three_bands_with_outliers.md) schedules all marked labels.

Any interval of $d$ days contains at least $\lfloor rd\rfloor$ marked and at least $\lfloor(1-r)d\rfloor$ unmarked dates, including initial windows. Thus it suffices for the ordinary group to meet the latter integer deadlines.

Put $y_i=(1-p)d_i-m$ and $z_i=\lfloor(1-r)d_i\rfloor-m$. The ideal periods $(1-p)d_i$ have density at most one, hence $\sum y_i\ge0$ by the reciprocal tangent. Since $d_i\le2G$ and $e_{\min}\ge G/21$, we have $0\le y_i-z_i\le50$. Both offset magnitudes are at most $W'=\lceil3000\epsilon G\rceil$, by the preceding bounds on $H-m$, $p$, and $W$.

If at least 600 ordinary labels have $y_i\ge450$, the $z_i$ calendar exists. For details let $k'$ be the largest integer for which $3k'$ offsets $z_i$ reach $2k'$. Then $k'\ge200$, $\sum z_i\ge-50m\ge-k'm/4$ and $m\ge200W'$. In the [positive-source calendar](../large_minimum/finite_exception_cap.md#proof-of-the-scheduling-alternative), truncation at $2k'+1$ costs at most $5k'W'$, at least $m/6$ labels reach $-k'$, and the moving net is at least $3mk'/4-15k'W'>6(3k'+1)W'$. The same rank and endpoint bounds therefore give the three permutations. Combining the ordinary and marked schedules would contradict failure. So at most 599 labels reach $450$. In particular
$$
 \sum(y_i)_-\le\sum(y_i)_+\le450m+600W'\le451m .
$$
The sum of the $y_i$ on any $U$ labels is at most $450U+600W'<m/1000$.

Use the $U$ largest deadlines in the enlarged ordinary group as a stationary suffix, let $d_*$ be the smallest among them and put $k=(\lceil H\rceil-d_*)_+$. With $\mu=pH-(H-m)$,
$$
 y_i=(1-p)(d_i-H)-\mu,\qquad
 -\mu=\sum_{\rm outside}(j/2-H/e).
$$
Each updated outer summand has magnitude at most $21W/(2G)$ and each residual summand has magnitude at most $24$. Hence $|\mu|<10^{-18}q$ and
$$
 \sum(H-d_i)_+\le(451+|\mu|)m/(1-p)<3\cdot10^{-16}mq,\qquad
 k<4\cdot10^{-16}q .
$$
The second bound uses the $m-U$ deadlines at most $d_*$ and $\lceil H\rceil-H\le1/2$. If $k\ge1$, these $m-U$ labels each have $y_i\le-(1-p)(k-1/2)-\mu$. The suffix sum bound and $\sum y_i\ge0$ now give $-\mu\ge(1-p)(k-1/2)-m/[1000(m-U)]>k/4$. Every positive summand in $-\mu$ is an eligible outer label with $je\ge T$ since a residual has $je<T$ or $j=0$. Each positive summand is below $1/16$. Thus there are at least $4k$ eligible labels and at least $2k$ in one outer group. Choose $2k$ of this type and match them to $2k$ different labels from the other group. For $k=0$ use no such pairs.

## Actual dates and row counts

Use the [reservation table and terminal pairs](../single_band/single_sparse_mixed_two_thirds_double.md#the-reservations). The following bounds give explicit margins for implementing that table. The first two rows end at $\lfloor H\rfloor$ and $T$. They have $m$ ordinary slots each. If $R=T-2m$, their nonordinary counts must be $R_1=\lfloor R/2\rfloor$ and $R_2=\lceil R/2\rceil$. Reserve the $2k$ terminal dates $T-2k+1,\ldots,T$ for the eligible labels, and the last $k$ dates of row one for their designated pairs.

* An eligible fast label at $t$ uses $t-2D,t-D,t$ with $D=\lceil T/3\rceil\le e$. The three sets of exact dates are disjoint and separated from the row-one terminal block by at least $H/4$ since $k<4\cdot10^{-16}q$ and $V\le\epsilon G$. Its slow partner starts at its assigned row-one end date or at $.70H$, then uses $2.45H$ and the tail. An eligible slow label starts at $t\le T\le f$ and returns twice in the tail. Its fast partner uses $.40H$, an assigned row-one end date or $.88H$, and $1.45H$. The largest perturbed fast wait in this last prescription is at most $.61H$.
* Let $b=\lfloor\min(A,C)/8\rfloor\ge q/81$. For each of $b$ blocks use two fast and two slow labels. The first fast finishes in the row-one starting block. The first slow starts in the row-two starting block, uses $2.60H$, then the tail. The second fast uses $.55H,1.15H,1.72H$. The second slow starts near $T-W-20V$ and returns twice in the tail. Its actual first day is at most $T-W$ and is strictly greater than $T-U$. The other slow waits are below $1.61H$, and the second fast waits are below $.61H$.
* The $X$ table uses the original $L=1000V$. Weight three finishes in the row-one starting block. Weight one starts in the row-two starting block and returns twice immediately after $T$, allowed by $2e>T+L$. Weight zero takes three visits immediately after $T$, allowed by $e>T+L$. For weight two, put $P=\lfloor\min(e,3H/4)\rfloor-10V$. Use $P,2P$ and a day among the first $3s$ after $T$. Here $3e>T+L$, $e<H$. The first two targets tolerate collision errors up to $3V+1$. The last gap is at most $T+3s-2P<e$ when $e\le3H/4$ and at most $H/2+25V<e$ otherwise.
* The $10(s+1)$ adjustable fast–slow pairs can use any of the three patterns in the source table with row counts $(2,2),(3,1),(1,3)$. They use the same strict margins as the two-pair blocks, or the normal pattern $.10H,.55H,1.15H$ for the fast label and $1.80H$ and two tail days for the slow. One odd label of each type can use its normal pattern. All the remaining same-type pairs have equal reservation counts in the first two rows. Before adjustment the count discrepancy is at most $3s+2$, since only the $X$ labels and the two possible odd labels have unequal counts. All required helpers exist since $2k+2b+10(s+1)+2\le\min(A,C)$.

Use $\tau=10^{-9}$ for the remaining same-type pairs. In each family of $n>0$ pairs put the reference phases at $x=1/9+j/[9(n+1)]$ for $1\le j\le n$. In a fast pair start at $x$ and $x+1/3$ and repeat twice at increments $2/3-\tau$, in units of $H$. Each fast return has physical length at most $(2/3-\tau)H+3V+2<(2H-W)/3$. A slow pair uses $x,2+x-\tau,\mathrm{tail}$ and $1+x,\mathrm{tail},\mathrm{tail}$. Its first long return is at most $(2-\tau)H+3V+2<2H-W$ and the wait from $1+x$ to the tail is at most $(2-x)H+10V<2H-W$.

For these estimates, first reserve the exact endpoints, the consecutive initial blocks of rows one and two and the immediate post-$T$ block of the $X$ labels. Use the first still free day at or after each other rounded target. There are at most $3V$ nonordinary visits in the whole word, so each such day differs from its target by at most $3V+1$, and the difference of two rounding delays is at most $3V+2$. All interior phases stay inside their rows with this tolerance. The late target $T-W-20V$ also stays in its row and avoids both terminal and central slots as required. All visits of a given task retain their order. The third row contains its prescribed visits and $m$ ordinary ones, so its end differs from $3H$ by at most $5V$. The last tail visit is by $3H+8V$. The row-one and row-two starting blocks have length at most $3V$. These bounds also cover last waits from the strictly interior block dates above and all initial consecutive triples since $3V<G/21$.

## The two returns at moving and stationary ranks

Write $P_j(i)$ for the number of nonordinary dates in row $j$ before its $i$-th ordinary rank, counting the immediate post-$T$ dates in row three. For $i,l\le m-U$ with $|i-l|\le q$, every two-pair block gives at least one to both $P_1(i)-P_2(l)$ and $P_2(i)-P_3(l)$. For the first comparison the row-one starting count three suffices until row two has passed phase $.72$, by which point row one has passed $.55$ and has four. The late slow is beyond all central slots, since the last central row-two day is at most $T-U$. For the second comparison the row-two starting visit is already counted and at least two visits are counted by phase $.15$, well before row three can pass $.60$. This second estimate holds also at stationary suffix ranks. The difference of the relative slot positions in such comparisons is at most $(q+6V+2)/H<.01$.

For a same-type pair, compare events with the same reference phase. There are the three fast families $x,x+1/3,x+2/3$ in the first comparison and one slow family $x$ in either comparison. All actual phases differ from their references by at most $2\tau+(3V+2)/H$. A reference that can contribute negatively must thus be within $4\tau$ of $i/H$, allowing for $|l-i|\le q$, all earlier reservations and the possible half-day row difference. Each family has at most $1+72(n+1)\tau$ points in that interval of length $8\tau$. Fast pairs make all their visits in rows one and two, so their contribution to the second difference is nonnegative. The total adverse same-type count is below $10^{-5}q$ in either comparison. The terminal, adjustable, residual and odd labels cost at most $3[4k+20(s+1)+s+2]<10^{-12}q$ more. For $l<i-q$ use $P_{j+1}(l)\le P_{j+1}(i)$ to obtain the same lower bound by comparison at $i$. Consequently both base gaps before adding a central rank change $l-i\le q$ are at most $\lceil H\rceil-b+10^{-4}q$.

On the fixed suffix $P_1(i)=R_1-k$, since the other first-row reservations lie at least $.05H$ from the end, and $P_2(i)\le R_2-2k$. Each suffix first occurs by $\lfloor H\rfloor-k$, and its first return is at most $m+R_2-k=\lceil H\rceil-k$. Its second return is at most $\lceil H\rceil-b+10^{-4}q\le\lceil H\rceil-k$. All meet $d_*$. All nonsuffix first visits occur by $\lfloor H\rfloor-U\le H-W$.

For a central label allow per-step rank increase
$$
 v_i=\min\bigl(\lfloor b/4\rfloor,\ d_i-\lceil H\rceil+\lfloor b/2\rfloor\bigr).
$$
It is at most $q$ and respects the physical base bound. Each $v_i$ is at least $\lfloor b/4\rfloor-(\lceil H\rceil-d_i)_+$. Thus the central net is at least
$$
 (m-U)\lfloor b/4\rfloor-m-3\cdot10^{-16}mq>mb/5 .
$$
The positive cap is $\lfloor b/4\rfloor$, and negative requirements have magnitude at most $W+1$. The [three-permutation displacement bound](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) requires only $6\lfloor b/4\rfloor(W+1)<mb/5$. Its central permutations finish the schedule, contradicting the assumed failure.
