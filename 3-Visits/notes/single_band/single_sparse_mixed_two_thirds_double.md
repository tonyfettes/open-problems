# A populated middle band with two sparse outer bands at ratios 2/3 and 2

**Theorem.** Let $g\to\infty$. There are $m$ ordinary deadlines $g+o(g)$, $a$ fast deadlines $(2/3+o(1))g$, and $c$ slow deadlines $(2+o(1))g$, with uniform errors. Put $q=a+c$. Suppose $q\to\infty$, $q=o(g)$, and $\min(a,c)\ge\delta q$ for a fixed $\delta>0$. Allow a further $s=o(q)$ deadlines at least $c_0g$ for fixed $c_0>0$. If total density is at most one, all sufficiently large instances have three-visit schedules. There is no comparison between any band width and $q$. A [quantitative extension](#an-extension-when-the-two-counts-grow-at-different-rates) allows the smaller count to be $o(q)$.

The two sparse groups have enough tasks to reserve dates at both ends of the first two ordinary rows. In their interior, a block using two fast and two slow tasks advances both ordinary returns by one day. Using linearly many disjoint blocks gives enough total displacement to repair the independently perturbed ordinary deadlines.

**Corollary for three bands.** With no further tasks, the same conclusion holds whenever $q=a+c\to\infty$, $q=o(g)$, for any split between $a$ and $c$. On a failing subsequence take a limit of $a/q$. An interior limit gives the theorem above. Limit zero gives the [slow-majority construction](../sparse_bands/sparse_outer_tiers.md), and limit one gives the [fast-majority construction](../sparse_bands/sparse_fast_dominant.md). This last case includes the pure sparse fast band. For the pure sparse slow band the [double-period theorem](single_sparse_double_period.md) also covers bounded counts.

## Counts through the second row

On a counterexample sequence $m/g\to1$. Density gives $m\le g+o(g)$, and any fixed relative shortfall allows all exceptional visits first in $3(q+s)$ days followed by three ordinary rounds. Set $L=1000(q+s+1)$ and $T_0=2m+3a+c$. Starting at $T_0$, iterate the nondecreasing integer map
$$
t\longmapsto T_0+\sum_{e}\min(3,\lfloor(t+L)/e\rfloor)
$$
over the $s$ additional deadlines. Its values stay in $[T_0,T_0+3s]$ and the iterates reach a fixed point $T$. Write $j$ for the resulting summand of each task. Transfer each task with $j>0$ and $je\ge T$ to the ordinary, fast or slow group according as $j=2,3,1$. These transfers preserve the uniform bands since $T\le je\le T+L$ and $T/g\to2$. Use $m,a,c$ for the updated counts and $X$ for the remaining additional tasks. With $J=\sum_X j$ set
$$
T=2m+3a+c+J,qquad H=T/2,qquad R=3a+c+J.
$$
Each original $q,a,c$ scale comparison is unaffected by the $O(s)$ transfers. We use $q$ as the original sparse count below. The first two rows are to contain $m$ ordinary visits each and $R_1=\lfloor R/2\rfloor$, $R_2=\lceil R/2\rceil$ reserved dates respectively. They end at $\lfloor H\rfloor$ and $T$.

## A bounded error on the ordinary calendar

Let $p$ be the total reciprocal density of all the tasks outside the updated ordinary group. On a counterexample subsequence there is a fixed $C$ such that all but $C$ ordinary labels satisfy
$$
y_i=(1-p)d_i-m\le C. \tag{1}
$$
Here a constant suffices even if every exceptional deadline is distinct. To prove this choose $r=p+1/e_{\min}$, where $e_{\min}$ is the smallest deadline outside the ordinary group. Mark day $t$ when $\lfloor rt\rfloor>\lfloor r(t-1)\rfloor$. We have $r=\Theta(q/g)<1$. Each window of $d$ days contains at least $\lfloor rd\rfloor$ marked dates and at least $\lfloor(1-r)d\rfloor$ unmarked dates. The integer deadlines $\lfloor re\rfloor$ on the marked calendar are at least $pe$, so their density is at most one. There are two outer bands with scale $rg/3=\Theta(q)$, relative periods $2,6$ and width $o(q)$; the middle band is empty. Both counts are $\Omega(q)$. The $|X|=o(q)$ further deadlines are at least a fixed multiple of $q$ on this calendar. Thus the [three-band theorem allowing additional tasks](../harmonic/three_bands_with_outliers.md) schedules all marked tasks. Its count and width requirements apply on the marked calendar even when the original widths are much larger than $q$.

On the complement, $\lfloor(1-r)d_i\rfloor$ differs from the real ideal period $(1-p)d_i$ by at most a fixed constant since $d_i/e_{\min}=O(1)$. The ideal periods have density at most one and uniform width $o(g)$. If the largest integer $k$ with $3k$ ideal offsets $y_i\ge4k$ were unbounded, the [one-band additive construction](../sparse_bands/sparse_calendar_reservations.md#one-populated-band) on a subsequence would schedule these tasks after the bounded shortening. In its proof the loss in the tangent sum is $O(m)$ and the available displacement is $\Omega(mk)$; its logarithm was only the error of the former reservation method. Both schedules lift on complementary dates. Hence $k$ is bounded on a failing sequence, which gives (1).

Enlarge an integer $W=o(g)$ to bound $|d_i-H|,|3e_i-T|,|f_i-T|$ for ordinary, fast and slow labels respectively, and take $U=\lceil 100(W+q+s+1)\rceil=o(m)$. The exceptional $y_i$ in (1) have absolute value $O(W+q)=o(m)$. The reciprocal tangent on the ideal periods gives $\sum y_i\ge0$. By (1) both their positive and negative totals are $O(m)$. Also
$$
\mu=pH-(H-m)=o(q),\qquad y_i=(1-p)(d_i-H)-\mu.
$$
Indeed $H/e$ tends to $3/2$ and $1/2$ in the two outer bands, with only $o(q)$ bounded summands from $X$. Consequently $\sum_i(H-d_i)_+=o(mq)$.

Reserve the $U$ largest ordinary deadlines as a fixed suffix in all three rows. Let $d_*$ be their smallest deadline and set $k=(\lceil H\rceil-d_*)_+$. Then $k=o(q)$ by the last negative-total bound, since at least $m-U$ deadlines are at most $d_*$. If $k\ge1$, their $y_i$ are at most $-(1-p)(k-1/2)-\mu$. The remaining $U$ labels contribute at most $CU+O(W+q)=o(m)$ to the signed sum by (1). As $\sum y_i\ge0$ this implies $-\mu\ge k/4$ eventually. For each outer or additional task let $j$ be its count weight, respectively $3,1$ or its weight in $X$. Then
$$
 -\mu=\sum_{\rm outside}(j/2-H/e).
$$
Every positive summand comes from a fast task with $3e\ge T$ or a slow task with $e\ge T$, and each positive summand is $o(1)$ uniformly. Hence the number of such eligible tasks divided by $k$ tends to infinity whenever $k\ge1$. We can choose $2k$ eligible tasks all of one type, and pair each with a distinct label from the other outer band. For $k=0$ choose no terminal pairs.

## The reservations

Interior dates below are expressed in units of $H$. Apart from prescribed integer dates, round each target to a day and place it on a distinct free date within $O(q+s+1)$ days. This can be done by taking the first unused day at or after the target, after fixing the specified prefix blocks and terminal dates: fewer than $3(a+c+|X|)$ dates in total are in use. All targets are in the indicated rows with room for this error, unless an exact block is explicitly specified. The tail begins after the third ordinary row, at time $3H+O(q+s+1)$; tail visits are placed in order within each task. Slow tasks with just one prior visit use two tail dates; those with two use one.

**Terminal pairs.** Assign their eligible labels distinct dates $t=T-2k+1,\ldots,T$. Choose $k$ of these pairs and give each its own date in the last $k$ days of row one. If the eligible label is fast, schedule it exactly on $t-2D,t-D,t$ with $D=\lceil T/3\rceil$. These first waits and gaps are at most $D\le e$. Its slow partner starts on the assigned row-one terminal date, or near $.70$ for an unselected pair, then uses $2.45$ and the tail. If instead the slow label is eligible, it starts on $t$ and returns twice in the tail. Its fast partner uses $.40$, the assigned row-one terminal date or $.88$, and $1.45$. All its waits and gaps are at most $(.60+o(1))H$. Each pair contributes two visits in each of the first two rows. The exact translated sets $t-2D,t-D,t$ and the row-one terminal block are disjoint, since the four locations are separated by a fixed multiple of $H$.

**Two pairs giving a day of slack.** Take $b=\lfloor\min(a,c)/8\rfloor=\Omega(q)$ disjoint blocks of two fast and two slow tasks after choosing the terminal pairs. In each block arrange these visits:

| Label | Dates |
|---|---|
| First fast | Three dates in the initial block before any ordinary first visit |
| First slow | One date at the start of row two before any ordinary second visit, then $2.60$, then the tail |
| Second fast | $.55,1.15,1.72$ |
| Second slow | Just before the end of row two, then twice in the tail |

For the second slow first dates use targets $T-W-20(q+s+1)$, so the actual dates are at most $T-W$ and lie within $U$ days of $T$. Its deadline is at least $T-W$. The second fast task has waits $.55,.60,.57$ up to $o(1)$. Each row uses four reserved dates per block. The early fast and row-two starting blocks have length $O(q+s)$ and consecutive dates can be used within them.

**The additional labels.** Those in $X$ of weight three finish all visits in the initial block. Those of weight one take their first date in the starting block of row two. Their deadline satisfies $2e>T+L$, so they start on time and can return immediately after $T$. Weight-zero labels start immediately after $T$, permitted by $e>T+L$. For weight two put $P=\lfloor\min(e,3H/4)\rfloor-10(q+s+1)$ and target days $P,2P$. Here $3e>T+L$ and $e<H$. The two dates are in rows one and two, away from the ends; the rounding and collision delay is less than $10(q+s+1)$ for large instances. The first wait and first gap are at most $e$. If $e\le3H/4$, the last gap to just after $T$ is at most $T+3s-2P<e$ by $3e>T+L$; otherwise it is at most $(1/2+o(1))H<e$. Put all remaining visits of $X$ in the first $3s$ days after $T$, before any ordinary third visit, using only as many days as needed.

**Balancing the two row counts.** Reserve another $t_0=10(s+1)$ fast-slow pairs as adjustable pairs; the supply is sufficient eventually. Each normally contributes $(2,2)$ visits: the fast uses $.10,.55,1.15$ and the slow $1.80$ and the tail. Either change to $(3,1)$ by using the first fast and first slow pattern in the table or to $(1,3)$ by using the second fast and second slow pattern. All ordinary interior estimates below may lose $O(t_0+k+s)=o(q)$ dates from these choices. For each remaining odd class count use one individual label: a fast can use $.10,.55,1.15$ and a slow $1.80$ followed by the tail. This leaves even counts in each class.

Pair the remaining tasks within their own classes. Each fast pair contributes $(3,3)$ to the first two rows, and each slow pair $(1,1)$. Including the additional labels and the at most two odd labels, the provisional first-row count with all adjustable pairs at $(2,2)$ differs from $R_1$ by at most $3s+2$. Each adjustment changes it by one in the required direction, with opposite change in row two. This gives exactly $R_1,R_2$. Only the designated $k$ visits occupy the row-one terminal block and only the $2k$ eligible visits occupy the row-two terminal block.

For each set of same-class pairs choose the phases $x$ evenly spaced in $[1/9,2/9]$, using an interior point for just one pair. Take $\tau\downarrow0$ with $\tau H/(W+q+s+1)\to\infty$. Start the two fast tasks at $x$ and $x+1/3$ and repeat each after intervals $2/3-\tau$ twice. Their first and return bounds hold. Their three row-one phases and three row-two phases each differ by $O(\tau)$ from $x,x+1/3,x+2/3$. In a slow pair start one task at $x$, returning at $2+x-\tau$ and the tail, and the other at $1+x$, returning twice in the tail. These meet all slow deadlines. Each of the first three rows has one phase $x+O(\tau)$ per slow pair. All the nominal interior phases in these pairs stay a fixed distance from the ends.

## Filling the ordinary rows

Give row three $m$ ordinary slots in addition to the reserved third-row visits described above. For each row $j$, let $P_j(i)$ count its reserved dates strictly before its $i$th ordinary slot. The physical day of that slot is the previous row end plus $i+P_j(i)$. In row one the previous end is day zero. Thus a rank change from $i$ to $l$ has first return gap
$$
 m+R_1+l-i+P_2(l)-P_1(i),
$$
and a change from $i$ to $l$ on the second return has the analogous formula with $R_2,P_3(l)-P_2(i)$.

For central ranks $i,l\le m-U$ with $|i-l|\le q$, each two-pair block in the table contributes at least one to both $P_1(i)-P_2(l)$ and $P_2(i)-P_3(l)$. Indeed row one's initial three precede all ranks, and row two contributes at most two until the $.72$ phase of the second fast task. Well before that phase row one has already contributed its fourth visit at $.55$. The late slow first visit is after every central row-two rank: rank $m-U$ is by $T-U$. Row two has its starting visit before all ranks and adds a visit at phase $.15$, well before the single row-three visit at $.60$. The differences in physical phase caused by $|i-l|\le q$ and by all reservations are $O((q+s+1)/H)=o(1)$; the stated phase separations are fixed. The same proof gives the second difference on the suffix for $i=l$, since the additional late row-two visit only increases it.

The same-class pairs together contribute at worst $-o(q)$ to either difference. In a comparison of two rows, an event associated with a reference phase can be counted on the unfavorable side alone only if that phase lies within $O(\tau+(q+s+1)/H)$ of $i/H$. For a set of $n$ equally spaced phases in a fixed interval the number in any such neighborhood is $O(1+n(\tau+(q+s+1)/H))$. Apply this separately to the three fast-pair phases and the slow-pair phase. For the second comparison the fast pairs have no third-row visits and give a nonnegative contribution. The terminal, adjustable, odd and additional labels cost at most $O(k+s+1)=o(q)$ in either estimate. For $l<i-q$ in a central rank decrease simply bound $P_{j+1}(l)\le P_{j+1}(i)$ by monotonicity. Therefore for all central comparisons with $l-i\le q$ both physical base gaps, before adding the signed rank change, are at most $\lceil H\rceil-b+o(q)$.

Keep the chosen $U$ ordinary suffix labels in the same order at the end of all three rows. In row one every reservation except the last $k$ occurs before this suffix, as the other phases are bounded away from one. Thus these labels first appear by $\lfloor H\rfloor-k\le d_*$. For each suffix rank $i$, $P_1(i)=R_1-k$ and $P_2(i)\le R_2-2k$, giving a first return gap at most $m+R_2-k=\lceil H\rceil-k$. On their last return the second-difference estimate just proved gives at most $\lceil H\rceil-b+o(q)\le d_*$ since $k=o(q)$. This also covers $k=0$ with either parity.

Every other first visit is by $\lfloor H\rfloor-U$, within the ordinary deadlines. Give each central label the integer per-step rank bound
$$
v_i=\min\bigl(\lfloor b/4\rfloor,\ d_i-\lceil H\rceil+\lfloor b/2\rfloor\bigr).
$$
The physical gap estimates ensure these rank bounds suffice. Because $\sum(H-d_i)_+=o(mq)$ and $b=\Omega(q)$, all but $o(m)$ labels have $v_i=\lfloor b/4\rfloor$ and the total negative demand is $o(mq)$. Removing $U=o(m)$ suffix labels leaves net $\Omega(mq)$, with positive caps $O(q)$ and absolute negative demands $O(W+q)$. The [three-permutation rank sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) requires only $O(q(W+q))=o(mq)$ net. It gives all three ordinary permutations. Compaction preserves every first wait and gap and completes the proof.

In the [single-band reduction](single_band_sparse_reduction.md#reclassifying-at-a-fixed-positive-distance), consider the candidate pair $\{2/3,2\}$. If both limiting populations have positive fractions of the sparse count, this theorem applies even in the presence of the residual $o(q)$ unrelated deadlines. A surviving sequence for this pair must pass to a subsequence with $q-o(q)$ deadlines near just one of its two ratios. The extension below gives a quantitative construction for some such splits. The [general result](../sparse_bands/sparse_outer_secondary.md) now rules out the remaining splits as well.

## An extension when the two counts grow at different rates

Let $w$ bound the maximum absolute error about the three original centers $2g/3,g,2g$. The proof still works under
$$
 B=\min(a,c)\to\infty,\qquad
 s+1+\frac{q(w+q)}{g}=o(B), \qquad q=o(g),\quad w=o(g).
 \tag{1a}
$$
In particular the smaller count can be $o(q)$. To check the estimates, if $m+3(q+s)\le g-w$, scheduling every exceptional triple first suffices. Otherwise density gives $m\le g+w$, hence $H=g+O(w+q+s+1)$ and the transferred tasks permit $W=O(w+q+s+1)$. On the marked calendar the two widths are $O(1+q(w+q)/g)$ and the additional count is at most $s$. The three-band theorem therefore still applies, giving (1) with a constant cap on all but boundedly many ordinary offsets. The identity for $\mu$ now gives $|\mu|=O(s+qW/g)=o(B)$, so $\sum(H-d_i)_+=o(mB)$ and $k=o(B)$. The proof of terminal eligibility is unchanged.

There are $b=\Theta(B)$ four-task blocks, even after reserving $2k$ terminal pairs and $O(s+1)$ adjustable pairs. In the same-class pairs take $\tau$ so that $(W+q+s+1)/H=o(\tau)$ and $q\tau=o(B)$; (1a) permits both. The unfavorable phase-count error in the central comparisons is $O(1+q\tau+q(q+s+1)/H)=o(B)$. Thus the gain on each ordinary return is at least $b-o(B)$, and the fixed suffix also meets the bound since $k=o(B)$. In the central permutations the positive cap is $O(B)$ and the negative total is $o(mB)$, so the net $\Omega(mB)$ pays the rank-sweep cost $O(B(W+B))$. This verifies the extension in both directions of imbalance.

## An explicit family at density one with widths larger than the sparse count

For an integer $t\ge2$ take $N=6t^4$ tasks. Use $a=c=2t$ outer tasks in each band and $m=N-4t$ in the middle. In each band of nominal deadline $D\in\{2N/3,N,2N\}$, put $t-1$ tasks at $D(1-1/t)$ and $t+1$ at $D(1+1/t)$ per group of $2t$ labels. Every band count is divisible by $2t$, and all deadlines are integral. Each such group has reciprocal density exactly $2t/D$, so the total density is
$$
 \frac{2t}{2N/3}+\frac{N-4t}{N}+\frac{2t}{2N}=1.
$$
All three perturbation widths are of order $t^3$ while the total outer count is $4t$. The theorem schedules all sufficiently large members, including both signs of the perturbation in every band.
