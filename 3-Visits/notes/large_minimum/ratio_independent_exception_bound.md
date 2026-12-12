# Removing the population ratio from the single-band exception bound

Let $a$ be the shortest deadline, $G$ the selected main center, and $v$ the number of tasks outside the open main band $|d_i/G-1|<\xi$, where $\xi=10^{-42}$. We use the [single-populated-band entry and sampling bound](sampling_template_bound.md#a-single-band-bound-in-three-near-resonant-branches). In particular $v+2\le\xi G$, $a/2\le G\le21a$, all deadlines are between $G/21$ and $42G$, and fewer than $S=42\cdot10^{102}$ labels are outside one of the three harmonic templates. The upper deadline bound follows from the globally least span, or from the span of the reduced instance in the sampling theorem. Membership at each non-main center also uses a strict inequality with radius $\xi G$. The results concern failure at density at most one. Extra labels outside the template can have unrelated deadlines throughout its permitted span.

**Uniform bound.** At this entry, every infeasible instance of density at most one has $v<B$, with $B$ defined by (3) below. Both the entry width and the integer $B$ are independent of the minimum deadline and all population ratios. The formula uses the stopping depths of three specified finite-dimensional coverage searches. It gives a computable integer whose numerical value has not been evaluated.

A [computable threshold for entering this regime from a general counterexample](general_to_single_band.md) preserves at least $0.99$ of the input minimum.

## Decimal thresholds for the small group

Write $s<S$ for the number outside the template, and $q=v-s$ for the number at its non-main centers.

* For $G/3,G/2$, let $f,b$ be the corresponding counts. The [half-period source and minority-third calendar](../quantitative/quantitative_half_sources.md#an-arbitrarily-small-proportion-of-third-period-tasks) works when $b\ge10^{10}$ and $f\ge10^{20}(s+1)$, independently of $f/b$. The [positive-proportion fast calendar](../quantitative/quantitative_sparse_fast_pair.md) handles $f\ge q/10$ at the previous numerical cutoff. In a remaining failure with $v\ge10^{142}$, the entire list outside $G/2,G$ therefore has at most $s+10^{20}(s+1)$ labels.
* For $2G/3,2G$, let the corresponding counts be $f,b$. If $f\ge q/10$, the [balanced](../quantitative/quantitative_sparse_mixed_pair.md) and [fast-majority](../quantitative/quantitative_fast_majority.md) calendars together give $v<10^{126}$, even with $b=0$. Independently the [helper calendar](../quantitative/quantitative_mixed_helpers.md) works for $f\ge2s$ and $b\ge100(s+1)$. A remaining failure with $v\ge10^{142}$ has fewer than $3S$ tasks outside $G,2G$.
* For $3G/2,3G$, the [slow-pair construction](../quantitative/quantitative_sparse_slow_pair.md) already gives $v<10^{142}$ for every split.

Thus one can take $R_0=10^{21}(S+1)$ for the arbitrary list in either remaining binary problem. The numerical reduction above applies at the original entry. It bounds the *smaller* group together with the off-template tasks; the rest of the proof must bound the larger group too.

## A computable bound at the sparse binary entry

Take $C=10^{16}(R_0+1)$, $c_*=1/50$ and $R_*=100$. Use the integer functions $A_h=A(C,c_*,R_*)$ in the [four-row coverage test](../quantitative/quantitative_half_templates.md#a-computable-uniform-bound-for-profiles-with-a-numerical-offset-cap) and $A_d$ in the [double-period coverage test](../quantitative/quantitative_double_templates.md#a-terminating-cutoff-for-the-double-period-population). Put
$$
                   A_*=\max(10^{142},10^6R_0,A_h,A_d).
$$
Under the additional fixed entry condition $v/G\le1/(10A_*)$, a failure has $v<2A_*$. The integer $A_*$ is defined by terminating real-algebraic tests on finite lists; none tests the 3-Visits conjecture or needs any bound on $a$. The size of this integer has not been evaluated. The entry condition bounds total sparsity relative to the main scale, with no condition on the ratio between the two non-main groups.

Here are the parameter changes. Once the smaller group is set aside, assign each of the at most $R_0$ extra labels one of the two native types $t=1,2$. Use $g_0=\sum_i1/t_i$ as the short period, and let $Q_0$ count the sparse native type including reassigned labels. The $G/2$ branch has sparse type one; the $2G$ branch has sparse type two. We have $v-R_0\le Q_0\le v$. In a failing instance the $m$ original main labels satisfy $(1-4\xi)G<m\le(1+\xi)G$ by the simple prefix schedule. In particular $G/3\le g_0\le2G$. The [half](../quantitative/quantitative_half_sources.md) and [double](../quantitative/quantitative_double_templates.md#a-positive-offset-cap-before-choosing-a-template) source arguments give the uniform finite cap and normalized sum
$$
  c_*\le d_i/g_0\le R_*,\qquad
  \#\{i:d_i>t_i g_0+C\}\le C,\qquad
  \sum_i|d_i/g_0-t_i|\le C.
$$
For the ratio bounds use $g_0/G=1/2+O(\xi)$ or $1+O(\xi)$, directly from $m$ and $v$ above: in the half branch $m/2\le g_0\le m/2+v$, and in the double branch $m\le g_0\le m+v$. All numerical preconditions on the original native counts in the source arguments follow if $v\ge2A_*$. Then $Q_0\ge A_*$ and $Q_0/g_0\le 3v/G\le1/A_*$. The appropriate binary calendar gives a contradiction.

Each coverage test sorts the actual deviations from their count centers. It retains the most deviant $n$ labels for explicit visits and tests the width of the rest using the $(n+1)$st entry. Bounded positive offsets are discarded only for forming this ordered profile. The actual deadlines and the integer density calculation are retained when lifting the calendar. Do not choose a new band width and recursively reapply the template count $S(\xi)$: that would change the size of the exceptional list after choosing the phase margin.

The [bounded-depth binary note](explicit_binary_cutoff.md) gives an alternative explicit bound on all three coverage depths. The [interface audit](explicit_cutoff_audit.md) checks the reduction conditional on the existing finite-profile and quantitative lifting theorems. The original stopping-depth definitions remain the reference result.

## A uniform bound at the original entry

Use the same $A_*,C,c_*,R_*$ and set
$$
 d=1/(10A_*),\qquad D_0=100(C+1),\qquad K=100(D_0+C+1).
$$
Work with $v\ge2A_*$. The preceding count and cap arguments hold throughout the original entry $v+2\le10^{-42}G$. If $Q_0/g_0\le1/A_*$, use the sparse binary calendar directly. Suppose henceforth $Q_0/g_0>1/A_*$. Both native populations now supply a fixed fraction of the ranks. The width left by the exceptional head must still be chosen small enough to respect the individual return dates. The following third coverage test does this with the same $d$ for all inputs.

Use the clipped, sorted, type-tagged prefix domain of the [four-row search](../quantitative/quantitative_half_templates.md#a-computable-uniform-bound-for-profiles-with-a-numerical-offset-cap). At depth $T=100,101,\ldots$ use $T+1$ coordinates. Select a prefix of length $j\le T$, its exceptional set $E$, and its opposite-type reassignments as in that search. Write $Z$ for the largest remaining deviation, including the new deviations of reassigned labels. Require its charge-shift test (5) there. Set $u=10(j+1)$: the number of marked phases and cuts, the number of tail additions, and the number of placeholders in each placement are all at most $u$. The count center for the first placement is $H=2h+\pi$. Write
$$
 P_0=\sum_{i\in E}2/\alpha_i-J.
$$
Choose real $1/T\le\lambda,\eta\le1/100$. In every placement require strictly more than $2\lambda/u$ separation between distinct marked locations and the ends, and every exceptional first wait or gap strictly below $\alpha_i-2\lambda/u$. The endpoints themselves are a full row apart in the empty placement. Use either of the following tests.

1. **Positive gain.** Use a placement with delay zero or one. Let $L$ be the sum of the lengths of its disjoint delayed intervals in row units. Require
   $$
     P_0-L>2\eta,\qquad Z< [100u P^{30}]^{-1},
       \qquad P=\max(100,K,1/d,1/\eta,1/\lambda).                 \tag{1}
   $$
   A fixed order of marked phases makes $L$ a linear function of those phases. The [two-populated-group calendar](../quantitative/quantitative_binary_cuts.md) accounts for the extra day on those intervals.
2. **Stationary equality.** Use a stationary placement and set
   $$
      \rho=\left(\frac{d\lambda}{10^8 u(K+|E|+10)}\right)^8.
   $$
   Require $|P_0|<\rho/4$ and $Z<\rho/100$. The placement must be empty, put all visits in three early first-row positions per label with $J=3|E|$, or admit another placement on the same exceptional labels with $J-1$ placeholders and delay at most two. In the last option also check separation and deadlines for the replacement. These are the alternatives of the [finite stationary calendar](../quantitative/quantitative_binary_stationary.md), with physical tolerance $\lambda/u$.

Let $T_m$ be the first depth where every admissible prefix passes. All tests are first-order formulas over a real closed field, with finite enumeration of types, orders, visits and charges. Hence each depth is decidable. [Quantifier elimination over real closed fields](https://arxiv.org/abs/1201.3731)

**Termination.** Reassign any ratios exactly at the opposite center. For a profile of finite support take the whole residual support as the head, so $Z=0$. The [bounded return chains](../binary_bands/binary_bounded_outliers.md) give either a positive gap between gain and delayed length, or a stationary placement of gain zero. For a nontrivial equality chain, the [fast replacement](../binary_bands/binary_fast_chains.md#equal-ratios-at-total-gain-one-without-a-genuine-source) or the [opened middle and slow chain](../binary_bands/binary_mid_slow_chains.md#zero-gain-and-the-ordinary-source) saves one placeholder on the same labels. Independent labels at $2/3$ can still use their early positions. A list consisting solely of those labels, and the empty list, have the corresponding stationary options. The phases and date margins can be chosen strictly positive for each finite profile. Both tests therefore hold on neighborhoods of the respective profiles.

For infinite support there are at most $C$ positive deviations. Write $b_i$ for the decreasing absolute deviations in the sorted profile. Their sum is at most $C$, so $j b_{j+1}\to0$. The [spaced growing chains](../binary_bands/binary_growing_return_chains.md#spacing-all-prescribed-columns-at-once) give constants $\eta,\lambda>0$ for this profile, with gain minus the entire delayed length greater than $2\eta$ and all the required phase and date margins greater than $2\lambda/u$, simultaneously on sufficiently long heads. A finite number of opposite-center reassignments leave these estimates valid. Both $P$ and the charge-shift bound $D_0$ are independent of the head length (the charge count is proved in the four-row search). Thus $uZ\to0$ supplies (1) for some finite head. This is where a width test proportional to $1/u$ matters.

These strict inequalities define open finite-prefix neighborhoods in the compact space of all admissible infinite lists. Type and charge choices are discrete. The integers $T$ only increase the available choices. Every admissible finite prefix can be padded with zero deviations. A finite subcover therefore proves that the universal test halts. This argument permits different margins for different limiting profiles.

**Lifting the accepted head.** Put
$$
 U=10(T_m+1),\quad P_m=\max(100,K,1/d,T_m),\quad
 \rho_m=\left(\frac{d}{10^8 U T_m(K+T_m+10)}\right)^8 .           \tag{2}
$$
A convenient uniform integer is
$$
 B=\left\lceil 10^{16}
 (1+A_*+C+D_0+K+R_*+c_*^{-1}+U+P_m^{30}+\rho_m^{-1})^6
 \right\rceil .                                                     \tag{3}
$$
Suppose $v\ge B$. Then $g_0\ge G/3>v$. We have enough genuine coordinates to supply the prefix. The charge shift gives $|H-2g_0|\le D_0$, with at most one extra day of shift in the opened placement. Write $m',b'$ for the actual genuine short and long counts, $r=\lfloor(b'+J)/2\rfloor$. Each native count changes by at most $T_m$. Before this change the sparse count exceeds $g_0/A_*$ and the other count is at least the original main count $m>(1-4\xi)G$. Thus $m',r\ge d h$, including the loss of one seat to parity. The integer offsets from $h,H$ satisfy
$$
 W\le g_0 Z+C+D_0+K+12,\qquad
 \#\{\text{genuine offsets above } K\}\le K,\qquad
 \sum_{\rm genuine}|\text{offset}|\le Kh.                           \tag{4}
$$
Here we enlarge $W$ to at least $K$. At most $3C$ heads can be reassigned at distance greater than $2/5$. Each changes the sum of absolute offsets by at most $g_0$ before shifting centers, and the center shift costs at most $(2g_0)(D_0+2)$ in total. The cap at the old centers then gives (4).

Actual ratios $e_i/h$ differ from $\alpha_i$ by at most $2[C+R_*(D_0+2)]/g_0$. Actual gain $\sum H/e_i-J$ differs from $P_0$ by at most $T_m[(D_0+2)/c_*+2C/c_*^2]/g_0$. These bounds hold after changing the charge by one as well, comparing with the gain for that charge. Formula (3) makes the ratio error smaller than $1/(2UT_m)$ and the gain error smaller than $\min(1/(2T_m),\rho_m/4)$. Thus the positive placement retains at least $\eta$ gain after paying for its delayed intervals. By (1), (4), and $h\ge g_0/2$, we have $P^{30}[u(W+1)+u^2+1]\le h$: the width term $u g_0 Z$ uses less than $g_0/(100P^{30})$, and (3) covers the fixed-day terms. The positive calendar applies. In the stationary case the true gain is at least $-\rho$, the true phase and date tolerances are at least $\lambda/u$, and $(W+K+|E|+20)/h\le\rho$ by (2)–(4) and $Z<\rho/100$. The stationary calendar applies, including when the exceptional set is empty. This contradicts failure in both cases. The construction of $B$ first computes $A_*$, then fixes $d$, then computes $T_m$; no step uses $B$ as an input.

A simpler expression for a larger upper bound uses just the three stopping depths. Write $T=\max(T_h,T_d,T_m)$, where $T_h$ is the successful depth in the four-row test. Then
$$
                      B\le 10^{100000}(T+2)^{720}.
$$
Indeed $R_0<10^{125}$, $C<10^{141}$, $D_0<10^{144}$ and $K<10^{146}$. The two sparse formulas give $A_*<10^{501}(T+2)^4$ and hence $P_m\le10^{502}(T+2)^4$. Formula (2) gives $\rho_m^{-1}\le10^{5264}(T+2)^{56}$. Substitution into (3) gives the displayed bound.

## Returning to the task-count scale

For any valid bound $B$ on $v$, $N=m+v$ gives $|d_i/N-1|<6\xi$ on the original main group, so at most $B$ labels lie outside $|d_i/N-1|\le10^{-3}$. The [finite cap and deficit cutoff](sampling_template_bound.md#feeding-the-count-into-the-ordinary-offset-bound) give $\sum_i(1-d_i/N)_+<63B$ in a failing instance. The single-band coverage search uses $B$ and this deficit bound to compute a uniform scheduling threshold $U(B)$. Together with the entry reduction it gives $a_0\le\max\{A_{\rm ent},\lceil100U(B)/99\rceil\}$. The numerical value remains unevaluated. [Single-band scheduling and global cutoff](computable_large_minimum.md)
