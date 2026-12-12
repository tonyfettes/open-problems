# An additive bound for sparse half-period sources and a smaller third-period group

## Shortening two bands at a high source

There are $q$ short tasks and $m$ long tasks. Write $m=2r+\epsilon$, $\epsilon\in\{0,1\}$, $h=q+r$ and $H=m+2q=2h+\epsilon$. Give them positive real ideal deadlines $e_i^*,d_i^*$ of total reciprocal density at most one. Fix $B\ge0$, put $b=B+1$, and set $e_i=\lfloor e_i^*-B\rfloor$, $d_i=\lfloor d_i^*-B\rfloor$. Let $W\ge1$ be an integer bounding both the ideal and the actual absolute offsets from $h,H$. Define $k_S^*$ as the largest integer $j>0$ with at least $3j$ ideal short offsets at least $2j$, and $k_L^*$ as the largest integer $j>0$ with at least $20j$ ideal long offsets at least $j$, taking zero for an empty maximum.

**Additive source bound.** The actual deadlines are schedulable if
$$
 q\ge10^{10},\qquad q+W+1\le10^{-12}H,\qquad
 K_*=\max(k_S^*,k_L^*)\ge10^6 b.                                    \tag{1}
$$
The comparison between the width and $H$ allows either width to exceed $q$.

Let $k_S,k_L$ be the same maxima for the actual integer offsets $s_i=e_i-h$, $z_i=d_i-H$. Taking $j=\lfloor K_*/2\rfloor$ shows $\max(k_S,k_L)\ge K_*/3$. Use the long source at $k=k_L$ if $k_S\le4k_L$, or the short source at $k=k_S$ otherwise. Thus $k\ge K_*/12$, $k_S\le4k$, $k_L\le k$, and $k\le W$. Put $D=\sum(s_i)_-$, $P=\sum(s_i)_+$, where $u_-=\max(0,-u)$. The reciprocal tangents at $H,H/2$, followed by shortening, give
$$
 \sum z_i\ge4D-4P+2\epsilon q-(m+4q)b .
$$
Indeed the nominal density at $H,H/2$ is one and the short ideal offsets from $H/2$ are their offsets from $h$ minus $\epsilon/2$. Maximality at $k_S+1$ gives
$$
 P\le2(k_S+1)q+3(k_S+1)W\le10kq+15kW .
$$
Cap all long offsets at $k_L$ and denote the results by $\hat z_i$. Fewer than $20(k_L+1)$ offsets exceed this cap. Consequently
$$
 \sum\hat z_i\ge4D-E,\qquad
 E=40kq+100kW+2Hb< Hk/1000 .                                        \tag{2}
$$

**A long source with $k\ge q/4$.** Let $p,p'$ be the ideal and actual short densities. For $t=p'+1/\min e_i$ mark each day $j$ at which $\lfloor tj\rfloor$ increases. Here $\min e_i\ge .49H$ and $t<1$. Short deadlines $\lfloor te_i\rfloor\ge p'e_i$ have density at most one on marked dates. Since $|e_i-e_j|\le2W$, their width about $q$ is at most $5qW/H+3$. Under (1) the [single-band width bound](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) schedules them. Any interval of $d$ days has at least $\lfloor td\rfloor$ marked and at least $\lfloor(1-t)d\rfloor$ unmarked dates, including initial intervals.

The remaining ideal periods $(1-p)d_i^*$ have density at most one. Replacing them by $\lfloor(1-t)d_i\rfloor$ costs at most $6b$ per label: $p'-p\le qb/(.49H)^2$ and $d_i/\min e_i<3$. Let $z_i'=\lfloor(1-t)d_i\rfloor-m$. The bound $|d_i-2e_j|\le3W+1$ gives $|z_i'-z_i|\le8q(W+1)/H+4<k/2$. Thus $20k$ offsets $z_i'$ reach $k/2$. They all have absolute value at most $2W+5$, and their sum is at least $-6bm$ by the tangent on the remaining ideal periods. Let $k'$ be the largest integer with $3k'$ such offsets at least $2k'$. Then $k'\ge\lfloor k/4\rfloor\ge24b$ and $2W+5<m/200$. The [one-band source construction](../large_minimum/finite_exception_cap.md#proof-of-the-scheduling-alternative) applies: its proof uses the lower bound $-k'm/4$ on the signed sum, clips above $2k'+1$ at loss at most $5k'(2W+5)$, and gives moving net at least $3mk'/4-15k'(2W+5)>6(3k'+1)(2W+5)$. This schedules the longs on unmarked dates.

**All other sources.** Use the [four-row words](../single_band/single_sparse_half_period.md#the-fourth-row-and-the-dates-of-the-long-tasks). A long source has $q>4k$ and puts $2k-\epsilon$ high longs in the special list and retires $k$ arbitrary shorts. A short source has $q\ge3k$ and uses $3k$ short offsets at least $2k$ for the two special lists and the fixed suffix. Split the other longs into the lower half $X$ and upper half $Y$ as in those words. Both sizes lie between $.49H$ and $.51H$; they agree for a long source and differ by at most one for a short source. Put $k_0=2k$ for a long source and $k_0=k$ for a short source. Give each $X$ the capacity $v_i=\hat z_i+k_0$. In the long case, subtracting the capped $Y$ and special contributions in (2) leaves
$$
 \sum_X v_i\ge4D+|X|k-E-2k^2 .
$$
In the short case $k_L<k/4$, giving $\sum_X v_i\ge4D+|X|k-|Y|k/4-E$. In either case the net is at least $4D+Hk/3$ and each capacity is at most $3k$.

If the smallest $Y$ offset is $-u<0$, every $X$ contributes at most $-u$ to (2). Thus $u\le k+(E+2k^2)/|X|<1.01k$ in the long case and $u\le(|Y|k/4+E)/|X|<.3k$ in the short case. In the long case at least $2k+3$ members of $Y$ have $z_i\ge-k+\epsilon$: otherwise all $X$ and all but $2k+3$ members of $Y$ have $z_i\le-k$ by integrality. Even allowing the $2k$ special longs the whole clipped sum would then be at most $-km+2k(4k+3)<-E$. Assign qualifying $Y$ to the last $2k+3$ middle slots when these are virtual. Their latest first day is $H-k+\epsilon$; the other $Y$ first dates are at most $H-2k$. The short source's fixed suffix puts every $Y$ first date by $H-k$. In both words the $Y$ first return gap is at most $H-2k$; their final gaps are $H-q+k-\epsilon$ in the long word and $H-q-2k$ in the short word. These meet the bounds just obtained. The base gaps for $X$ are at most $H-k_0$ on both returns, using $q>4k$ in the long word. The special lists and fixed short suffix meet their first and return bounds by the [source row formulas](../binary_bands/binary_sublinear_width.md#selecting-the-exceptional-visits).

Use [donor blocks](../single_band/single_sparse_half_period.md#sharing-positive-long-capacities-among-the-short-tasks) for the remaining negative shorts. For demand $d$ take two blocks of $d$ positive $X$ donors, in descending order of capacity, and group the next shorts up to the donor minimum. The three orders $UVN,UNV,NUV$ move each short left by $d$ twice; donors move right by $|N|$ between their first two visits and stay at the same rank for the last. The consumed capacity is at most $2D+18kW$. Indeed the donor capacity ranges of disjoint sorted blocks sum to at most $3k$ and each uses at most $2W$ donors. The short demand ranges sum to at most $W$ and each block serves at most $3k$ shorts; an incomplete final block costs at most $6kW$ more. If a requested donor group were unavailable, the positive capacity remaining would be less than $6kW$, contradicting the preceding consumption and the initial net. After all blocks the net exceeds $Hk/4$. At least $H/12$ positive $X$ remain, so the short prefix ends before its first deadline $h-W$, even allowing $3k+2$ excess days over $h$ at the end of row one. Nonnegative shorts in that prefix stay stationary, before any parity insertion. The pure $X$ intervals in rows one, three and four now need three permutations on the same net. The [all-real rank sweep](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) uses at most $6(3k)W<Hk/4$. Every $X$ first occurs in row one before $H-W$. These assignments complete the actual calendar and prove (1).

## Pure half-period bands, including vanishing offsets

For integer deadlines with no additional tasks and total density at most one, retain $m,q,H,h,W$ as above. If
$$q\ge10^{10},\qquad q+W+1\le10^{-12}H,$$
the instance is schedulable for **every** source size. This gives a neighborhood with a numerical entry scale at the pure two-center profile.

When $\max(k_S,k_L)>0$, choose the type and $k$ by the preceding rule. The tangent is now exact before clipping, so the term $2Hb$ in (2) is zero. All four-row net and median estimates in that proof hold for $k\ge1$. The only other use of large $k$ was when $k\ge q/4$ in the marked-date construction, where the displayed bound on $q$ already gives $k\ge2.5\cdot10^9$. The marked proof works there with ideal deadlines equal to the actual ones and with $b=1$.

It remains to consider $k_S=k_L=0$. At most two short offsets reach two, so $P\le q+2W$. Fewer than twenty long offsets are positive. If there is a positive long and, in even parity, a second long with nonnegative offset, use the long word at $k=1$, placing those longs in the special list. In even parity put their offsets in increasing order, requiring zero and one; in odd parity the single special needs one. Cap long offsets at one, losing at most $19W$, so (2) still holds at $k=1$ with $E=40q+100W$. The long-word net, median and donor proof just given applies.

If that choice fails, all long offsets are nonpositive. Indeed odd parity directly excludes positives, and a unique nonnegative long with positive offset in even parity would give $\sum z_i\le W-(m-1)<-4P$, violating the tangent. Thus $\sum(-z_i)+4D\le4P$ and at least $m-4P$ longs are exact. If every short offset is also nonpositive, all deadlines must equal their nominal $H,H/2$ and the parity must be even, since the nominal reciprocal sum is one. Assign the $q$ shorts distinct residues modulo $h$ and the longs the remaining residues modulo $2h$.

Otherwise choose a short $C$ with offset at least one and any other short $A$. Use the [size-one short word](../single_band/single_sparse_half_period.md#when-neither-source-is-available), placing an extra parity slot at the end of row two. Give $C$ the dates $h+1,H+1,H+h$. Put all $r+\epsilon$ upper longs in $Y$ using exact labels. The remaining $r$ lower longs form $X$ with per-step capacities $z_i+1$ and total at least $r-4P$. For every remaining negative short of demand $d$, use the same three donor blocks with two private lists of $d$ exact longs each. For $u=(h-e_A)_+$, place another $u$ exact $X$ at the beginning of the word; move their first dates $3,\ldots,u+2$ one day earlier and give $A$ the dates $1,u+2,h+2$. Its first return $u+1\le h-W$ and its last return $h-u\le e_A$ are legal. The displaced $X$ now have first gap $H$. These uses require at most $2D+u\le2P+W$ exact donors in $X$, available after choosing $Y$. The short first-date prefix uses at most $q+2P+W+3<h-W$ days. The remaining $X$ net is at least $r-4P-2P-W>H/3$, which covers the sweep cost $6W$. Their base gaps are $H-1,H-q-1$; the exact $Y$ start by $H$ with return gaps at most $H-2,H-q-2$. This verifies both parities.

## A finite cap on the entire profile at two centers

Add $s$ other tasks with deadlines at least $3s$. Let $W_0$ bound the original integer offsets $x=e-h,z=d-H$ of the designated short and long groups, where $H=m+2q$ and $h=\lfloor H/2\rfloor$ still ignore the additional tasks. Suppose $q\ge10^{10}$ and $q+W_0+3s+2\le10^{-12}H$. In a failing density-at-most-one instance put
$$K=10^6(3s+1).$$
Then at most $23(K+1)$ designated labels have positive offset above $2(K+1)$ and
$$
 \sum_{\rm long}|d-H|+4\sum_{\rm short}|e-h|\le4(K+1)H.
$$
Indeed the designated groups alone have density at most one. A source of size $K$ in them would absorb the shortening $B=3s$ by (1), allowing the additional tasks to finish in the first $3s$ days. Hence both source sizes are smaller. At levels $K+1$ for longs and $2(K+1)$ for shorts at most $20(K+1)$ and $3(K+1)$ labels, respectively, exceed the levels. The weighted positive part is at most $(K+1)(m+8q+32W_0)\le2(K+1)H$. The reciprocal tangent on the groups bounds the weighted negative part by the weighted positive part, proving the total estimate.

If every additional deadline is at most $C_0H$, assign it to the nearer center $H/2,H$. For all tasks let $u_i$ denote the absolute distance of $d_i/H$ from its assigned center in units of $H$, in nonincreasing order and padded by zeros. The designated short center moves by at most half a day due to parity, so
$$
 \sum_i u_i\le C=4(K+1)+1+s(C_0+1).
$$
In particular $u_j\le C/j$. For every $z>0$ and integer $L\ge1$, one of the cuts $n=2^jL$, $1\le j\le\lfloor2C/z\rfloor+1$, satisfies $n u_{n+1}<z$. Otherwise the disjoint blocks $(n/2,n]$ would each contribute at least $z/2$ to the sum. This bounds the tail width at some finite cut once a required tolerance $z$ is specified.

## An arbitrarily small proportion of third-period tasks

Put $\xi=10^{-42}$. Let $m_0,b_0,f_0$ count tasks within $\xi G$ days of $G,G/2,G/3$, respectively, and let $s$ count all additional tasks. Assume total reciprocal density at most one, every deadline at least $G/21$, and
$$
 b_0+f_0+s+2\le\xi G,\qquad b_0\ge10^{10},\qquad f_0\ge10^{20}(s+1).       \tag{3}
$$
Then the instance is schedulable. In particular $f_0/b_0$ may be arbitrarily small.

If $m_0+3(b_0+f_0+s)\le(1-\xi)G$, a prefix of all the other triples followed by ordinary rounds works. Otherwise $(1-4\xi)G<m_0\le(1+\xi)G$ by ordinary density. Start the [fixed-point construction](../single_band/single_sparse_thirds_and_halves.md#selecting-the-horizon-and-the-terminal-tasks) at $m_0+2b_0+3f_0$ with $v=f_0+s+1$ and charges $j=\min(3,\lfloor(H+1000v)/e\rfloor)$ for each additional label. Transfer all with $j>0$ and $je\ge H$. Write $m,b_2,f$ for the updated band counts, $Z$ for the residual list and $J$ for its total charge. Then
$$
 H=m+2b_2+3f+J,\quad |H-G|\le4\xi G,\quad
 W=\lceil1100\xi G\rceil
$$
bounds $|d-H|,|2e-H|,|3e-H|$ in their respective bands. Here $f+|Z|\le f_0+s$, $f\ge f_0$, $J\le3s$, and each nonzero residual charge satisfies $je<H$.

**Controlling the effective sources.** Let $R$ consist of the $f$ third-period labels and $Z$, put $p=\sum_R1/e$, and let $e_{\min}$ be their least deadline. Set $t=p+100(s+1)/e_{\min}<1$ and mark days by this rate. The marked calendar schedules all of $R$: reserve $3|Z|$ initial days for its residual triples, which fit because $\lfloor te\rfloor\ge100(s+1)$. For each of the $f$ thirds, $\lfloor te\rfloor-3|Z|\ge pe$ and these integer deadlines have density at most one. Their absolute width about $f$ is at most $3fW/H+2300(s+1)$. Indeed $|e_i/e_j-1|\le3W/H$ for any two thirds and $e_i/e_{\min}<22$. By (3) the [numerical one-band theorem](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) schedules them after the prefix.

The unmarked deadlines of the other two groups are at least their ideal $(1-p)d$ shortened by $B=3000(s+1)$ and rounded down, since $(t-p)d\le 2200(s+1)$. Those ideal deadlines have total density at most one. Their count centers are $H_1=m+2b_2$ and $h_1=\lfloor H_1/2\rfloor$. For $\mu=pH-(H-H_1)$ we have
$$
 |\mu|\le25(fW/H+s),\qquad p\le22(f+s)/H .
$$
This follows by summing $H/e-j$ in $R$, using $j=3$ for thirds. The ideal offsets are $(1-p)(d-H)-\mu$ for longs and $(1-p)(e-H/2)-\mu/2+(H_1\bmod2)/2$ for halves. Both before and after shortening, the absolute offsets are bounded by $W_1=\lceil W+|\mu|+B+3\rceil$, and $b_2+W_1+1\le10^{-12}H_1$ by (3). Thus (1) would schedule the complement if either ideal source reached $10^6(B+1)$.

Suppose there is no schedule. Put $K=4\cdot10^9(s+1)$. Both ideal sources have size less than $K$. With $y$ denoting the ideal offsets in each group, their weighted positive sum satisfies
$$
 P_y=\sum_{\rm long}y_++4\sum_{\rm half} y_+
 \le(K+1)(m+8b_2+32W_1)\le2(K+1)H.
$$
Indeed all but at most $20(K+1)$ longs have $y<K+1$ and all but at most $3(K+1)$ shorts have $y<2(K+1)$. The reciprocal tangents imply the weighted negative sum is at most $P_y$. Converting back using the displayed offsets gives
$$
 A=\sum_{\rm long}(H-d)_+ +\sum_{\rm half}(H/2-e)_+
 \le2[P_y+H(|\mu|+1)]<10^{-8}Hf.                                 \tag{4}
$$

**Terminal reservations.** For the sorted long deadlines $d_i$ put $K_t=\max(0,\max_i(H-m+i-d_i))$. A positive maximizer has $i\ge m-W$ members of deficit at least $K_t$, so $K_t<2\cdot10^{-8}f$. The [terminal eligibility calculation](quantitative_sparse_fast_pair.md#terminal-dates-and-the-half-period-reservations) gives $K_t$ half- or third-period labels with weighted deadline at least $H$. Its virtual entries have maximum $M\le H+W$ and $i/(M-H+1)\ge6$ by (3). Assign each selected third a terminal day and its two shifts by $\lceil H/3\rceil$, and each selected half a terminal day and its shifts by $\pm\lceil H/2\rceil$. Finish all other thirds in an early consecutive block. For $e\in Z$ place the first $j$ visits in the respective intervals $[r(e-40v),r(e-40v)+20v-1]$, $1\le r\le j$, and the remaining visits immediately after $H$, inside its next $3s$ days. These early intervals start after the prefix since $e\ge G/21$, end before $H$ since $je<H$, and have room to avoid every reserved date. For $j<3$ the last gap crossing $H$ is legal by $(j+1)e>H+1000v$. Beyond the early block there are at most $D_0=3K_t+3s<10^{-7}f$ reserved dates in all.

**Filling the free dates.** Let $C$ be the number of selected halves, $Q'=b_2-C$, $\epsilon=m\bmod2$, $r=\lfloor m/2\rfloor$ and $h'=Q'+r$. There are exactly $H'=2h'+\epsilon=H-3f-2C-J$ free days by $H$. Use the [padded word for the smaller third-period group](../single_band/single_sparse_thirds_and_halves.md#when-the-one-third-group-is-smaller-than-the-half-period-group): $I_1I'_2I_3\,Y\,I_4\,Y$ on the free dates. Each half uses all of the first three rows; the $r$ lower longs $X$ use virtual slots in rows one, three and four; the $r+\epsilon$ upper longs $Y$ use the virtual slots of row two (with the extra parity slot at its end) and both tail lists in their row-two order. The row-four half slots are idle. For $X$ the two base gaps are at most $H'$; for a half they are at most $h'+1$. Hence after restoring reservations a half has per-step rank capacity $e-h'-1-D_0$ and an $X$ has capacity $d-H'-D_0$. All these returns follow the prefix.

The total negative half capacity is at most $A$, its maximum magnitude at most $W$, because $H/2-h'\ge3f/2>1+D_0$. Each long allows at least $f$ positions except for at most $A/f<10^{-8}H$ labels, and the total negative capacity is at most $A$. Group the negative halves in decreasing demand into batches of up to $f$ and use two blocks of $X$ donors of size equal to each batch maximum, with orders $UVN,UNV,NUV$. The sum of batch maxima is at most $W+A/f$, by charging each later maximum to the preceding full batch. Thus at most $2(W+10^{-8}H)$ donors are needed among more than $.48H$ qualifying lower longs. All half labels and their donors go in the initial ranks. Their first dates are below $H/4$ even after $3f+D_0$ reservations. Cap the capacities of the remaining $X$ at $4f$. Their net exceeds $.45Hf$ by (4), enough for the all-real sweep cost $6(4f)W$. Their first dates lie below $H-W$ because row one has $h'\le H/2$ free days.

Give the $Y$ their first dates in sorted order. The first two rows end by $H$ and contain all $m$ long first visits. For sorted rank $i$ with $d_i<H$, at least $\min(K_t,H-d_i)$ of the $H-m$ other visits through $H$ are after $d_i$ by the terminal segment. Hence at least $d_i-(H-m)+\min(K_t,H-d_i)\ge i$ long first visits occur by $d_i$. The lower longs precede all upper longs, proving every $Y$ first bound. By (4) the least $Y$ has deadline at least $H-3\cdot10^{-8}f$. Both $Y$ return gaps are at most $H'+D_0$ by the padded word formulas, which is below this deadline. This completes the proof of (3).

For the sampling bound $s<42\cdot10^{102}$, a failing half-dominant branch with $b_0\ge10^{10}$ consequently has $f_0<10^{20}(s+1)$. Together the remaining thirds and arbitrary outliers are a bounded secondary list of size less than $(10^{20}+1)(42\cdot10^{102}+1)$. The additive source bound also applies after reserving that list consecutively, with $B$ three times its length, provided its deadlines cover the prefix. Bounded residual lists with low source sizes still require their return templates.
