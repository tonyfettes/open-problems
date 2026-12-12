# A quantitative four-row test for a sparse half-period group

Let $Q,M$ count genuine short and long tasks, and let $n\ge1$ additional tasks have deadlines $f_i$. This test takes a finite set of exceptional placements as input. It also gives a finite real-algebraic search for the placements. All task deadlines are positive integers, with total reciprocal density at most one.

## The calendar test

A placement in row units uses $J\le3n$ placeholder long labels. Each $X$ placeholder gives a cell at $x$ and $2+x$, each $Y$ a cell at $1+x$, with $0<x<1$. An unused $X$ third cell may be canceled. Each extra visit inserted at $2+x$ increases the third-row delay by one; canceling an $X$ cell reduces it by one. Require the cumulative delay at all surviving cells and at the end to be between zero and $\sigma\in\{0,1,2\}$, also counting all intervals between changes. There are at most $3n$ insertions. Further visits can use a common tail at time 3, with the visits ordered within each task. Every exceptional task gets exactly three visits, with at most one visit per prescribed cell. Distinct column phases and insertion cuts are separated from each other and from 0 and 1 by at least $\lambda>0$; repeated uses of the same $X$ column in different rows share one phase. An insertion cut is between columns. Unused cells may remain idle.

Put
$$
H=2Q+M+J=2h+\varepsilon,\quad \varepsilon\in\{0,1\},\quad
x_i=e_i-h,\quad z_i=d_i-H,\quad
\Delta=\sum_{i=1}^n H/f_i-J .
$$
Here $e_i,d_i$ are genuine short and long deadlines. All exceptional first waits and return gaps measured at the prescribed real dates must be at most $f_i/h-\lambda$, including zero gaps between repeated tail visits. Fix $0<\lambda,\beta\le1/100$, and require any one of these alternatives.

* $\sigma\le1$ and $\Delta\ge\beta$.
* $\sigma\le2$ and $\Delta\ge3/4$.
* $J=3n$, all three visits of each exception occupy early first-row $X$ cells, $\sigma=0$, and $\Delta\ge-1/100$.

Let $k_L$ be the largest positive $j$ such that at least $20j$ long offsets are at least $j$, or zero if none exists, and put $k=\max(1,k_L)$. Let $W\ge10$ be an integer bounding $|x_i|,|z_i|$, put $D=\sum(-x_i)_+$ and $P_+=\sum(x_i)_+$. Assume an integer $K\ge1$ satisfies
$$ k\le K,\qquad D\le Kh,\qquad P_+\le K(Q+W+1). \tag{1}$$
With $V=10(n+1)$ sufficient finite size conditions are
$$
 \frac{Q+W+K+V+10}{h}\le\frac{\beta\lambda}{10^7(K+1)^2},
 \qquad Q\ge\frac{10^7(K+1)^2(V+1)}{\beta\lambda}. \tag{2}
$$
Then the instance is schedulable. In (2) the admissible width is proportional to the distance between cuts. This feature allows the same test to use placements whose separation scales as $1/n$.

### Capacity and the median long deadline

Tangency at $H/2,H$ gives
$$ \sum z_i\ge4D-4P_++H\Delta+2\varepsilon Q. $$
Clipping the long offsets at $k$ costs at most $C_z=20(k+1)W$, by maximality at $k+1$. Use the [four-row word and its fixed-rank dates](../sparse_bands/sparse_half_secondary.md#four-rows-with-exceptional-cells). A long source takes $u=2k-\varepsilon$ special longs; when $k_L=0$ the fallback uses an offset at least one and in even parity a second offset at least zero. If $\Delta\ge\beta$ the tangent and (1)–(2) give $\sum z_i>W$, ensuring that fallback whenever needed. The exceptional early-only alternative without a fallback is handled below.

Remove the $u$ special longs and allocate the smallest remaining genuine long deadlines to the true $X$ positions, the others to $Y$. With $N_X,N_Y$ their counts, each is between $h-Q-k-J$ and $h$, since either type has $r'=h-Q-k+\varepsilon$ positions before charging the placeholders. Use the active short demand $d_a=(h+\sigma-e_a)_+$, and true $X$ capacities $v_i=\min(z_i,k)+2k-\sigma$. The total short demand is at most $D+\sigma Q$. Deducting the capped $Y$ and special offsets, and using (1), gives
$$
 \begin{aligned}
 \sum_Xv_i-2\sum_a d_a
 &\ge 2D+H\Delta+(k-\sigma)h-E,\\
 (z_{Y,\min}+k)N_X&\ge H\Delta-E,\qquad
 E=100(K+1)(Q+W+K+V+10).
 \end{aligned}                                                   \tag{3}
$$
For the first line the exact error terms beyond $4P_++C_z$ are bounded by $2\sigma Q+(2k-\sigma)(h-N_X)+k(N_Y+u-h)$. For the second use $\sum_X\min(z_i,k)\le N_X z_{Y,\min}$ and $k(N_Y+u-N_X)\le k(J+u)$. In each case the stated $E$ dominates. Condition (2) gives $E<\beta h/100$. In the first alternative $2\Delta+k-\sigma\ge2\beta$; in the second it is at least $1/2$; in the third it is at least $0.98$. Thus the net is at least $\beta h$, and at least $\beta h/(3K)$ true $X$ have capacity at least one.

By (3) and integrality, the $Y$ minimum is at least $1-k$, $2-k$ and $-k$ in the respective alternatives (in the last use $N_X>0.9h$). These bounds imply $z_{Y,\min}\ge-2k+\sigma$. In odd parity the last $Y$ needs $1-k$ for its first visit. In the third alternative choose one such true $Y$ for the last slot. If none existed, every ordinary nonspecial long would have $z_i\le-k$ by sorting. Then $\sum z_i\le-k(M-u)+ku+C_z<-h/2$, in contradiction to the tangent lower bound. Earlier $Y$ slots satisfy their individual first waits by the fixed-rank table.

### Integer columns and the two returns

Realize the prescribed phases at the nearest interior ranks to $hx$ (insert just before that rank for a cut). Work in rows of length $h-2k+\varepsilon$. Reserve the initial segment and suffix as follows. Each prescribed $X$ has a free true $Y$ partner and each prescribed $Y$ has a stationary true $X$ holder of capacity at least one. Reserve a stationary suffix of $W+3k+5$ more such $X$ symbols, protecting every short first visit. A common placeholder used in different rows needs only its single column.

Let $F\le3n$ be the number of tail visits. Start the rows with $F+\sigma+1$ active shorts chosen with $d_a\le2(K+2)h/Q$; at least $Q/2-k$ qualify by averaging. For each choose two lists of $d_a$ positive-capacity $X$ donors and displace the short earlier by $d_a$ on both steps, with a donor moving right by at most one. This [private list construction](../sparse_bands/sparse_half_secondary.md#protecting-the-first-returns-at-the-tail) needs an initial segment of length at most $L=V(1+4(K+2)h/Q)$. Place the $F$ tail visits in the first $Y$ list immediately after the virtual cells of this segment. All integer exceptional dates differ from the prescribed dates multiplied by $h$ by at most $L+F+5k+6$. This follows from the row starts $3k,h+k+\varepsilon,2h+k+\varepsilon$, the third-row end $3h-k+2\varepsilon$ before insertions, cumulative delay at most two, and rounding by at most one. By (2) twice this error is less than $\lambda h$. All exceptional deadlines hold, including gaps ending in the tail.

Fixed cells, preliminary donors and suffix together occupy at most $L+2J+W+3k+10$ symbols besides the $k$ early shorts and $u$ special longs already excluded. This is below $\beta h/(12K)$ by (2), so enough positive donors and holders exist; the fixed positive capacity used is below $\beta h/4$. Distinct cuts, fixed slots and end segments leave intervals of at least $\lambda h/2$ free symbols between consecutive distinct phases. A sole cut immediately beside its own fixed slot would instead be one shared boundary; the construction here only needs independent insertions and cancellations at charged slots. Apply [proportional allocation](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) to the scalars $v_i$ on true $X$ and $-2d_a$ on shorts. Each exact interval receives its share of the remaining net, with error at most $3K+2(W+2)$. Its net therefore exceeds $100(K+1)(W+K+4)$ by (2).

In an interval, [shared donor blocks](../single_band/single_sparse_half_period.md#sharing-positive-long-capacities-among-the-short-tasks) consume at most twice the short demand plus $18K(W+2)$. In fact the overcharge from the donor capacity ranges costs at most $2(W+2)\cdot3K$, that from the short-demand ranges at most $2(3K)(W+2)$, and an incomplete final block at most $2(W+2)\cdot3K$. A shortage would leave at most $6K(W+2)$ positive capacity, which the net bound excludes. The remaining true $X$ therefore have enough net for the three-permutation sweep at cost at most $6(3K)(W+2)$. No remaining label crosses a fixed cut.

The [fixed-rank table](../sparse_bands/sparse_half_secondary.md#four-rows-with-exceptional-cells) now checks ordinary dates. The first $X$ return pays the third-row insertion delay. The second $X$ and last $Y$ gaps have at least $Q-3k$ days available for $F+\sigma$, by (2). Before tail insertion a $Y$ first return costs at most $H-2k+\sigma$; after it, the number of preceding shorts is at least $F+\sigma+1$, absorbing the additional days. All special and early tasks retain their listed dates or margins. This realizes the four rows.

### Early-only placements without a long fallback

Now $J=3n$, $\sigma=0$ and $\Delta\ge-1/100$. In odd parity failure of fallback gives every $z_i\le0$. In even parity a single positive offset with all others negative would give $\sum z_i\le W-M+1<-h/2$, again impossible. Therefore $z_i\le0$ and
$$ 4D+\sum|z_i|\le4P_++H/100<h/20. $$
Use the [stationary early-prefix word](../sparse_bands/sparse_half_secondary.md#the-stationary-one-third-list-when-no-suitable-long-exists) with $H'=M+2Q=H-3n$ and $h'=\lfloor H'/2\rfloor$, after the exceptional triples in the first $3n$ dates. The exceptional deadline minimum is at least $\lambda h>3n$, since every strict template wait is nonnegative. Every upper-half $Y$ may be chosen exact. Both its gaps are at most $H'$ and its first date by $H$. The short base is at most $h'+1\le h$, so its total demand is at most $D$. Put all shorts first, using at most $2D$ exact genuine $X$ as private donors. This segment ends before $h/4$, including the exceptional prefix. Remaining $X$ have capacity $3n+z_i$ and net at least $3n(\lfloor M/2\rfloor-2D)-\sum|z_i|>nh$. Their sweep needs at most $18nW<nh$ by (2). This covers also ratios *close* to $2/3$ for which the early-only charge $3n$ has small negative gain.

## A computable uniform bound for profiles with a numerical offset cap

Here the pure two-band case uses the [quantitative pure half-period theorem](quantitative_half_sources.md#pure-half-period-bands-including-vanishing-offsets). Fix an integer $C\ge1$ and rational $0<c\le1$, $R\ge2$. Assign every task a type $t_i=1,2$. Let $Q_0$ be the number of type one and $M_0$ the number of type two, and set $g=(2Q_0+M_0)/2$. The assignment need not use a nearest center. We assume actual finite bounds
$$
 c\le d_i/g\le R,\qquad
 \sum_i|d_i/g-t_i|\le C,\qquad
 \#\{i:d_i>t_i g+C\}\le C .                                  \tag{4}
$$
The following finite procedure defines a total integer-valued function $A(C,c,R)$. If the density is at most one, $Q_0\ge A$ and $Q_0/g\le1/A$, then the tasks admit a schedule. Both thresholds are functions of (4); the required sparsity may be stronger than any previously chosen decimal tolerance. The procedure does not give a decimal value without running its coverage tests.

Put $D_0=100(C+1)$ and $K=100(D_0+C+1)$. We use $D_0$ as an upper bound on the change of the count horizon when exceptional tasks replace charged slots. Convert the input to a list by replacing $d_i/g$ by $t_i$ whenever $0<d_i/g-t_i\le C/g$, and otherwise keeping its ratio. Denote the resulting ratios by $\alpha_i$. Each differs from the actual ratio by at most $C/g$. Sort by nonincreasing $b_i=|\alpha_i-t_i|$, and pad with $t_i=\alpha_i=2$. Now $\sum b_i\le C$ and at most $C$ of the coordinates are above their assigned center. Removing small positive offsets before sorting is needed for this latter statement.

For $T=100,101,\ldots$ in order test the following universal finite assertion by quantifier elimination over the reals. Its domain consists of all $T+1$ pairs $(t_i,\alpha_i)$ with $t_i\in\{1,2\}$, $c\le\alpha_i\le R$, nonincreasing $b_i$, $\sum b_i\le C$ and at most $C$ indices with $\alpha_i>t_i$. Select an initial segment of length $n\le T$. Normally these are the exceptional labels, but some of them may be reassigned to the opposite genuine band $t'_i=3-t_i$ if $b_i>2/5$. Write $E$ for the exceptional indices and $D$ for the reassigned set. Require
$$
 Z=\max\bigl(\{b_{n+1}\}\cup\{|\alpha_i-t'_i|:i\in D\}\bigr),\qquad
 |J-\sum_{i\in E}2/t_i+\sum_{i\in D}(2/t'_i-2/t_i)|\le D_0.      \tag{5}
$$
Here $Z$ denotes the displayed maximum, which is tested against bounds below. Accept this list if at least one choice meets either of the following tests.

1. $E$ is empty, $J=0$ and $Z<10^{-14}$.
2. $E$ is nonempty. Enumerate the calendar-test slots and visit assignments with at most $3|E|$ placeholders, $3|E|$ extra third-row visits, and three visits to each exceptional task. The phases, $1/T\le\lambda,\beta\le1/100$, and available placement alternatives are existential. Require phase separation strictly greater than $2\lambda$, every wait and return strictly below $\alpha_i-2\lambda$, and $Z<\beta\lambda/[10^9(K+1)^2]$. Put $P=\sum_{i\in E}2/\alpha_i-J$. For the first delay alternative require $P>2\beta$, for the second require $P>7/8$, and for the third require $P>-1/200$ and the early-only placement. The delay conditions on the word are unchanged.

For fixed $T$ only finitely many discrete choices occur. One may order all cuts and slots when enumerating the word, count the active delay on each interval, and assign visits to the permitted cells or common tail; time and gap tests are then linear in the phases. Taking the reciprocal of a ratio in the gain test is semialgebraic since $\alpha_i\ge c>0$. No oracle for scheduling or for an infinite sequence is used in the test. Let $T$ be the first successful test and define
$$
 A=\left\lceil 10^{25}(K+R+C+10)^3(T+2)^4/c^2\right\rceil .       \tag{6}
$$

### Why the search terminates

The domain of infinite padded or unpadded lists satisfying these inequalities on all prefixes is compact in the topology of coordinatewise convergence. For each prefix the conditions are closed, including the condition that at most $C$ coordinates are strictly above their assigned centers. Every admissible finite prefix can be extended by zero deviations. If a nonzero deviation is actually at the opposite center, reassign that task. There are at most $C$ such indices, all with $b_i=1$. Each reassignment satisfies the strict $2/5$ test.

For a list with finitely many nonzero deviations choose the prefix through the last one. Then $Z=0$. For remaining noncenter ratios the [finite return placements and equality replacements](../sparse_bands/sparse_half_secondary.md#exceptional-dates-their-charge-and-the-density-bound) provide three possibilities. The positive-gain placement has delay at most one and a strictly positive gain. A nontrivial equality chain admits a replacement with gain one and delay at most two. A list consisting entirely of $2/3$ uses three early slots per label with zero gain. All prescribed non-tail times can be separated and their return inequalities made strict, including in the equality replacement. Thus one of the two tests above succeeds with some positive $\lambda,\beta$. An empty remaining list uses the pure test.

For an infinite list of nonzero deviations the positive deviations occur at only finitely many indices, and $n b_{n+1}\to0$ by summability. Reassign the finitely many opposite centers as above. The [uniform spacing for summable return chains](../binary_bands/binary_growing_return_chains.md#spacing-all-prescribed-columns-at-once) gives, on all sufficiently long finite prefixes, a placement of delay at most one, gain at least $b>0$, and endpoint, interphase and exceptional date margins at least $b'/n$ for some $b'>0$. Sorting after the finitely many reassignments gives the same prefixes of exceptional labels up to removing those finitely many positions. Consequently the second test works at a finite $n$ with $\beta=\min(b/3,1/100)$, $\lambda=\min(b'/(3n),1/100)$ and $Z=b_{n+1}$. The product $nZ\to0$ is precisely enough for the width test.

For clarity, (5) bounds the charge of these particular finite or infinite constructions uniformly. Most labels use the initial allotment of two slots for $2/3<\alpha<1$ or one for $3/2<\alpha<2$. For a nonstandard type in either interval $b_i\ge1/2$. A label outside these intervals and both centers either has $b_i\ge1/3$ or is above its assigned center (at $3/2$ its deviation is $1/2$). These two classes account for at most $4C$ labels; counting also nonstandard types, at most $6C$ labels can affect the charge in this way. Their constructions charge at most three slots per label in total. For tasks in $(2/3,1)$ the extra roots number at most $1+\sum(2/\alpha_i-2)\le1+3C$, since $2/\alpha_i-2\le3b_i$. Opening an equality chain saves one slot. Reassigning opposite centers changes the horizon by at most another $C$. Thus the left-hand side in (5) is below $D_0$, also for the growing-list cutoffs. These bounds use the [root and chain charges](../binary_bands/binary_bounded_outliers.md#the-two-sets-of-exceptional-visits).

Every accepted construction uses finitely many coordinates. All inequalities involving their continuous data in the acceptance test can be taken strict; the integer type and charge tests are locally constant. This gives a neighborhood of that list accepted with the same resources. If no finite $T$ worked, pad a failing prefix for each $T$ with zero deviations and take a coordinatewise convergent subsequence. Its limit has one such finite certificate, so all sufficiently late members would pass their tests, a contradiction. This proves termination without assuming an effective rate for $n b_{n+1}$ at every index.

### Transferring the certificate to the finite instance

Under the two size conditions following (4), $g\ge A^2$. There are more than $T+1$ actual tasks. Use their first $T+1$ normalized coordinates in the successful test. Delete the exceptional indices from the genuine groups and carry out the selected type changes. The integer horizon of the calendar satisfies $|H-2g|\le D_0$ by (5), so $|h-g|\le D_0+1$. The genuine short count $Q$ is between $Q_0-T$ and $Q_0+T$. Their bands have integer width
$$ W\le gZ+C+D_0+12 $$
(including the minimum choice ten). Reassigned labels have $b_i>2/5$; there are at most $3C$ of them, and their new deviation from their new center before rescaling is at most $Z+C/g$. For the sum of absolute *raw* deviations this type change can only decrease it, since the old deviation was at least $2/5-C/g$.

Apart from at most $4C$ labels all genuine offsets are at most $C+D_0+2$, by the strict count in (4) and the number of reassignments. It follows that $k\le K$ and $P_+\le(C+D_0+2)Q+4CW$. Also $D\le Cg+(D_0+1)Q\le Kh$. This proves (1). For selected exceptional tasks the changes in both ratio and charge satisfy
$$
 |f_i/h-\alpha_i|\le 2[C+R(D_0+1)]/g,\qquad
 \left|\sum_{i\in E}H/f_i-\sum_{i\in E}2/\alpha_i\right|
 \le T(D_0/c+2C/c^2)/g .
$$
The first follows from $f_i/g\le R$ and $h\ge g/2$. For the second compare $H/f_i$ first with $2g/f_i$ and then with $2/\alpha_i$, using $f_i/g,\alpha_i\ge c$. Both errors are below $1/(2T)$ and the latter is also below $1/400$ by (6). Thus the finite deadlines give the margins and one of the three actual gain bounds of the calendar test. Since $\beta\lambda\ge T^{-2}$, (6), $Q_0/g\le1/A$ and $Z<\beta\lambda/[10^9(K+1)^2]$ give (2). For instance $W/h\le2Z+2(C+D_0+12)/g$ and $(Q+K+V+10)/h\le 2/A+2(11T+K+20)/g$, with $V=10(|E|+1)$. If $E$ is empty instead, all deadlines remain genuine, have total density at most one, and $Z<10^{-14}$ gives $Q+W+1\le10^{-12}H$ and $Q\ge10^{10}$. The pure two-band theorem applies in that case. This proves the uniform cutoff (6).
