# Bounded-depth binary return-chain coverage

Conditional bounded-depth reduction; see the [independent interface audit](explicit_cutoff_audit.md). This develops the binary analogue of the [single-band bounded-depth reduction](explicit_single_band_cutoff.md). Conditional on the existing finite-profile templates and the quantitative lifting lemmas, it bounds the stopping depths of the half-period, double-period, and populated-binary coverage tests. It does not evaluate the bound or establish that it is numerically smaller than the existing cutoff. The existing proofs remain the reference results.

## 1. The three finite tests and a uniform radius

Fix the parameters of one of the three coverage tests: the integer cap C>=1, the rational span 0<c<=1<=2<=R, D_0=100(C+1), K=100(D_0+C+1), and, for the populated-binary test, the positive rational population fraction d_*>0. See the [half-period test](../quantitative/quantitative_half_templates.md#a-computable-uniform-bound-for-profiles-with-a-numerical-offset-cap), [double-period test](../quantitative/quantitative_double_templates.md#a-terminating-cutoff-for-the-double-period-population), and [populated-binary test](ratio_independent_exception_bound.md#a-uniform-bound-at-the-original-entry).

Write the clipped type-tagged ratios as (t_i,alpha_i), t_i in {1,2}, with deviations b_i=|alpha_i-t_i| in decreasing order, sum b_i<=C, and at most C coordinates with alpha_i>t_i. We use the existing tests, including their charge-shift and retagging conditions. All ratios are in [c,R].

For a fixed positive integer p, define a real first-order formula Q_p(r) for 0<r<=1 as follows. For every admissible p-coordinate prefix, there must be a choice of head j<=p, exceptional labels and retaggings, and placements accepted by the chosen existing coverage test, with two modifications:

* Replace the lower bounds 1/T on the positive continuous margin parameters by r, leaving their upper bounds unchanged.
* Replace the test's tail width Z by the maximum of r, the next deviation (use zero when j=p), and the deviations of all retagged labels from their new centers.

Pure-layout tests without margin variables simply use the modified width. All discrete choices are finite: the original tests enumerate at most 3j placeholders, 3j insertions, and three visits per exceptional label. The formulas are semialgebraic (all reciprocals have positive denominators). The same finite-prefix domain and charge-shift formula are used in all three tests.

Every p-coordinate prefix padded by zeros has finite support. The existing finite-profile termination arguments provide a certificate with positive margins and strict width inequalities, including the stationary/opened alternatives and the opposite-center reassignment. Such a certificate works in a relative neighborhood of the prefix for all sufficiently small r. Finite-dimensional compactness of the p-coordinate domain (with finitely many discrete type tags) therefore gives Q_p(r) for all sufficiently small r>0. No infinite-profile compactness is used here.

Apply a fixed complete real quantifier elimination procedure to Q_p. Let H_p be the maximum of 1 and the sums of absolute coefficients of the nonzero univariate polynomials in its output, after clearing denominators. Each output polynomial has constant sign on 0<r<=1/(2+2H_p): factor out the power of r, then the nonconstant terms have absolute sum less than 1/2 and the remaining integer constant coefficient has magnitude at least one. Hence

    r(p) = 1/(2+2H_p)

satisfies Q_p. In particular a real prefix whose next deviation is at most r(p) passes the original test at every depth T>=max(p,ceil(1/r(p))). The radius calculation uses a single QE in fixed dimension, not an unbounded enumeration of depths. It can also use a conjunction of the two sparse tests to obtain one common radius.

## 2. Scale witnesses

Let L=6C+20. Define scales and prefix lengths

    e_0 = 1/8,
    p_i = ceil(C/e_i),
    e_(i+1) = min(e_i,r(p_i))/4,   0<=i<L,
    delta = e_L, p_* = p_L, tau = delta^2/100.

If any b_(p_i+1)<=r(p_i), section 1 applies. Otherwise, the coordinate at p_i+1 has deviation in (r(p_i),e_i]. These witnesses are distinct and consecutive scales differ by a factor of at least four. All occur in the first p_* coordinates, have deviation at least delta, and any two have deviations differing by at least delta. At most C of the L witnesses have positive signed deviation. Every other witness is either a short label with 7/8<=alpha<1 or a long label with 15/8<=alpha<2. Thus every head through p_* has one of two properties:

* M-rich: there is a long witness below two with deficit at least delta.
* A-rich: there are at least 5C+20 distinct short witnesses, each with deficit at least delta, and with pairwise-separated deficits.

These properties persist in any longer head. In the M-rich case there is no requirement on the fast list's heterogeneity.

## 3. Round only a bounded list

We construct a positive-gain placement for any head of length n>=p_* with the witnesses above. If the head ends in zero deviations, omit those zero coordinates and use the resulting shorter head; it still contains every witness and the omitted tail width is zero. In sections 3–6, n always denotes the **retained** head length: after trimming, rename that shorter length to n and recompute u=10(n+1) before spacing. Section 7 uses j for this retained length and n for the dyadic index. Thus in this construction every selected coordinate has nonzero tagged deviation. All selected labels are exceptional; no retagging is necessary.

Leave unchanged the ratios in (2/3,1) and [7/4,2). Round every other selected ratio down to a rational mesh with denominator

    l = 12 ceil(max(100,4/c,10^5(C+1)/(tau*c^2))),  h=1/l.

If its rounded value equals 1 or 2, subtract one more mesh step. Call the surrogate ratio a_i. It is in [c/2,R], differs from the true clipped ratio alpha_i by at most 2h, and never exceeds it. Both witness types are unchanged.

There are at most 8C rounded labels. Indeed alpha<=2/3 costs at least 1/3 of tagged deviation; 1<=alpha<7/4 for a long tag costs at least 1/4; the remaining rounded nonzero coordinates are above their assigned centers. These three classes have sizes at most 3C,4C,C. In particular all noncanonical slow chains have bounded size. The total loss on replacing surrogate reciprocal gain by true clipped reciprocal gain is at most

    sum (2/a_i-2/alpha_i) <= 64 C h/c^2 < tau/100.

Classify the surrogate ratios:

* F: a<=2/3, use three early X slots.
* A: 2/3<a<1, use fast intervals or rooted chains.
* B_s: 1<a<=3/2, use the decreasing-ratio intermediate chain.
* M: 3/2<a<2, use one middle Y slot and two tail visits.
* C_s: 2<a<=3, use the decreasing-ratio slow chain.
* E_l: a>3, use three tail visits.

The two native center values have been avoided by rounding. Every B_s,C_s label comes from the bounded rounded list and lies on the mesh. Each M label either has a>=7/4 or exceeds 3/2 by at least h. Every E_l label exceeds 3 by at least h. All early/middle/tail gains at their baseline charges 3,1,0 are nonnegative.

Write gamma_i=2/a_i-2 and ell_i=2(1-a_i)=a_i gamma_i for A. Let S=sum_A gamma_i and b=sum_A ell_i. Since 0<gamma_i<1, and the total true fast deficit is at most C with at most 8C labels each tightened by 2h,

    S <= 3(C+16 C h) <= 4C.

For a root count r_0<=4C, the total placeholder charge of the placements below satisfies the original charge-shift test without reassignments: an unrounded A label pays its baseline 2, an unrounded M label pays 1, and each root adds one. At most C unrounded A labels have the wrong long tag (deviation>1), and at most C unrounded M labels have the wrong short tag (positive deviation). Each rounded label can differ by at most two in charge from its tagged baseline 2/t_i, including the chain's omitted starting X or cheap Y cells. Consequently

    |J-sum_(head) 2/t_i| <= 16C+2C+4C+1 < D_0.

Counting roots among the rounded labels twice only weakens this estimate. The total number of placeholders is at most 3n, and the number of marked phases and cuts is at most 6n (use the same phase for a stationary X in rows one and three, and for its canceled visit). In the sparse and populated tests the larger bound u=10(n+1) suffices.

## 4. A uniform margin for the bounded slow chains

Apply the [decreasing-ratio chain construction](../binary_bands/binary_mid_slow_chains.md) to the mesh list B_s,C_s. Its gain u_s is nonnegative for closed chains, or strictly greater than 1-t for an open terminal at 2+t, 0<t<1. Use t=1 for the closed case. Thus u_s>=1-t.

All prescribed interior phases and all three normalized waits admit strict margins for each finite mesh list, as proved in that construction. We can quantify these margins without a second unbounded search. For any such list of at most 8C mesh labels, choose the finite word, its open or closed terminal, and the phase order supplied by the finite chain proof. Let zeta be a slack variable. Fix that word and require all interior phases to be between zeta and 1-zeta, all distinct phases to be separated by at least zeta, and all three waits to be at most their surrogate ratio minus zeta. Intentional reuse of a single X column is one variable; repeated tail visits have normalized time three. In the open case also require u_s>=1-t+zeta. The existing strict finite construction makes zeta>0 feasible. All these inequalities are linear; the word has at most 3(8C)+2 variables for phases and slack, with integer coefficient magnitudes at most two. Bound their number by m_0=100(C+1).

The right-hand sides have a common denominator dividing some integer at most

    D_l = l (ceil(R*l)+1)^(8C).

In fact the mesh periods have denominator l and the reciprocals 2/a_i have denominators at most ceil(R*l). The feasible phase/slack polytope is bounded after requiring 0<=zeta<=1. Maximizing zeta at a vertex and using Cramer's rule and Hadamard's bound gives a positive value at least 1/[D_l(4m_0)^m_0]. This argument only concerns the chosen finite word; it does not assume a uniform convergence rate for a growing chain. We may use the common lower bound

    zeta_0 = min(1/1000, c/100, h/100, 1/[D_l(4m_0)^m_0]).

The mesh chain can therefore be chosen with every strictly checked wait and endpoint separated by this margin, and u_s>=1-t. If there are no such tasks, put u_s=0,t=1. The M tasks can use middle phase 1/2 and two tail visits with margin at least h (or 1/4 if unchanged), regardless of how many such tasks there are. The other early and tail tasks similarly have fixed margins. Let u_M denote the sum of M gains; if the head is M-rich, u_M>=delta/2, since (2-a)/a>=delta/2 for its witness. Other baseline gains can only help.

## 5. Uniform fast-chain allocation

The following is the main replacement for the limiting-sum case analysis in [binary_growing_return_chains.md](../binary_bands/binary_growing_return_chains.md#positive-limiting-margin).

A rooted list of total weight B<1, in increasing order of a_i, uses a starting X return at phase y_0>0 and consecutive increments ell_i. Its right end for item i is at most y_0+a_i B, so a uniform upper bound on list weight below one gives a uniform first-wait margin. For disjoint intervals in increasing order of a_i, the right end is y_0 plus the corresponding prefix of ell_i. In either placement the midpoint gives the middle Y, and both normalized return gaps initially equal a_i.

For r_0 roots chosen as the r_0 largest weights, distribute the remaining items into L_0 lists by always choosing a lightest list. If D is the largest remaining weight and S is the original sum, every final load is at most

    (S+(L_0-1-r_0)D)/L_0.

Proof: just before assigning the last item of a list its load is at most the current average; the sum of weights of all roots is at least r_0 D. This argument includes empty lists (if no items remain, the load is zero). Each root gives three spare X returns. The possible slow suffix may be left in place with any rooted placement: rooted chains introduce no row-three delay. If necessary one spare root return strictly earlier than t can instead supply its terminal visit. The earlier visit only shortens its preceding first wait or gap; its next tail gap is at most one in normalized units, strictly below its B_s or C_s period. This is exactly the terminal replacement of the existing bounded binary construction.

### M-rich

If A is empty, use only the slower/early/middle/tail placement. Its gain minus delayed length is at least delta/2.

Otherwise let r_0=floor(S+tau).

* If r_0>=1, choose r_0 roots and r_0+1 lists. This uses at most 3r_0 spare returns, r_0<=|A|, and list load at most S/(r_0+1)<1-tau/(r_0+1). Keep the slower suffix if open. Gain minus delayed length is at least S-r_0+u_M>=delta/2-tau.
* If r_0=0 and b+tau/2<=t, use disjoint fast intervals before the slower suffix. Every prefix length is at most a_i S<a_i(1-tau); hence first-wait slack before choosing the small start phase is at least 2tau/3. The gain minus delayed length is at least S-b+u_M>=delta/2.
* If r_0=0 and b+tau/2>t, the slower suffix is open (otherwise t=1 and b<S<1-tau). Choose one root, distribute the remainder into two lists (load <=S/2), and use its third spare return for the slow terminal. The delay is now zero and the gain is at least S-t+u_M>=delta/2-tau/2.

No condition on the separation of A weights is required in these cases.

### A-rich

Here the witnesses ensure

    S-b = sum gamma_i^2/(2+gamma_i) >= 2 delta^2.

For S<=1+tau, every prefix in increasing ratio order has length at most a_i-delta^2. To see this, select two witnesses with difference in ratio at least delta and each weight at least 2delta. If the prefix has not included both, it is missing at least 2delta of weight, so its length is at most a_i(S-2delta). If it has included both, their weighted spread subtracts at least 2delta^2 from a_i S. Either estimate gives the claimed uniform margin.

* For S<=1+tau and b+tau/2<=t, use disjoint intervals before the slower suffix. The gain minus delayed length is at least S-b>=2delta^2.
* For S<=1+tau and b+tau/2>t, the suffix must be open since b<=S-2delta^2<1-tau/2. Use one root, two lists of load at most S/2, and the spare return to remove the suffix. Gain is at least S-t>=2delta^2-tau/2.
* For S>1+tau, take r_0=floor(S-tau)>=1. Then tau<=S-r_0<1+tau. There are more than r_0+1 separated witnesses, since r_0<=4C. Apart from the r_0 roots and a largest remaining weight D there is another witness of weight at least 2delta. Therefore S>=(r_0+1)D+2delta, so D<=1-(2delta-tau)/(r_0+1). Use all 3r_0 spare returns as possible list starts, keeping the slower suffix if open. The load bound is
      [S+(2r_0-1)D]/(3r_0)
      <= 1-[ (2r_0-1)(2delta-tau)/(r_0+1)-tau ]/(3r_0)
      <= 1-delta/(6r_0).
  Here (2r_0-1)/(r_0+1)>=1/2 and tau<=delta/4. The gain minus the slow delayed length is at least S-r_0>=tau.

These cases avoid all near-integer thresholds by spending an extra root when M contributes a definite gain, or using the extra A witness to leave a definite amount of room in each list. In every case the gain minus the union length bearing a one-day delay is at least tau, before correcting the reciprocal weights and separating the phases. All rooted list weights are at most 1-tau/(4C+5). All disjoint prefix inequalities and the separation from an open suffix have fixed positive slack.

## 6. Uniform spacing and true gain

Set

    y_0 = min(zeta_0/100, c/100, tau/[100(4C+5)]),
    s = y_0/10.

Use y_0 as the unperturbed starting phase for all rooted lists, root first-row slots, early slots and the first disjoint interval (these distinct columns can initially coincide if they do not belong to the same shared X). Place the M visits at phase 1/2, the mesh chains at their chosen phases, and use a spare root return at y_0<t to replace an open slow terminal when selected. The uniform load and prefix estimates ensure every fast first wait has slack exceeding y_0; all these interior coordinates stay at least y_0 from the endpoints. In the disjoint case the entire interval group ends before t with positive slack. The root and other nonfast waits have slack exceeding y_0; for the replaced terminal, the previous wait only decreases and the next gap to the tail is at most one, while its mesh ratio exceeds one by at least h.

There are at most u=10(n+1) marked points. Order them by phase, treating intended reuse of one stationary X as one point. At coincident disjoint interval endpoints, put the preceding cancellation before the next insertion; preserve the order of each label's distinct early cells. Other ties can be broken arbitrarily. Replace the phase of rank j by its old phase plus s*j/u. The displacement is at most s and distinct marked points are separated by at least s/u. Both fast return gaps shorten by at least s/u, since the consecutive endpoint/midpoint pairs are strictly ordered in phase. All fixed nonfast waits and endpoint constraints retain their strict margins. Tail visits remain at normalized time three.

There is at most one unit of delay: disjoint fast intervals remain disjoint and precede the slow suffix, while the rooted fast placement has no additional delay. The increase of the total length of the disjoint intervals is at most s by summing their disjoint rank intervals. Moving the slow cut right only decreases its delayed length. Thus after correcting from surrogate to actual clipped ratios and separating,

    P_0 - L_delay > tau - tau/100 - s > tau/2,

where P_0=sum_head 2/alpha_i-J uses the true clipped head. The charge-shift and slot counts from section 3 are unchanged.

For the populated test use lambda=s/4, eta=tau/8. For either sparse test use lambda_sp=s/(4u), beta=tau/8. These satisfy the upper bounds on the margins and all strict wait/phase and gain inequalities of the respective positive alternatives. In particular the sparse double-period constraint lambda_sp<=1/[100(n+1)] holds. No stationary test is needed in this separated-witness branch. The physical lifting remains the existing one; this note constructs the finite phase certificate, not an independent new lifting proof.

## 7. Explicit depth bound for the original tests

Define beta=tau/8, lambda=s/4 and

    P=max(100,K,1/d_*,1/beta,1/lambda),
    eps=min(beta*s/[200*10^12*(K+1)^2], 1/[4000*P^30]).

For a sparse-only test put d_*=1 in this formula; the extra P term is harmless. If the selected head j<=n ends before trailing zero deviations, its tail width is zero. Otherwise Z=b_(n+1). In either case n*b_(n+1)<eps implies the original test's required strict width bound: u=10(j+1)<=20n, lambda_sp=s/(4u), and the populated test asks Z<1/(100uP^30). No retagging increases Z in this branch.

For any decreasing nonnegative sequence with sum<=C, among n=2^k p_* for 1<=k<=floor(2C/eps)+1 there is one satisfying n*b_(n+1)<eps. Otherwise the disjoint blocks (n/2,n] each have mass at least eps/2, contradicting the total bound. Set

    D = p_* 2^(floor(2C/eps)+1),
    T_bd = ceil(max(100, D, max_(0<=i<L) 1/r(p_i),
                    4*10*(D+1)/s, 1/beta)).

For any admissible prefix of length T_bd+1, either an early radius test passes at a head of length at most p_*, or the scale witnesses occur and a head of length at most D passes the positive alternative. The chosen margin variables are all at least 1/T_bd, including lambda_sp. Therefore the original universal finite coverage assertion holds at T_bd for the chosen test. In particular its original stopping depth is at most T_bd. There are exactly 6C+20 fixed-dimensional radius QE calls per test in this definition (the two sparse tests can instead share radii), and all other bounds above are explicit rational/integer arithmetic. No search of increasing dimension until success and no infinite-profile compactness argument is needed. This does retain the finite-dimensional compactness used to show that Q_p holds near zero. An explicit coefficient-height estimate for a fixed QE algorithm would turn that part into a pure arithmetic bound as well.

The sparse stopping depths can first be bounded for their parameters, then used in the existing definitions of the sparse cutoffs and A_*. One may use the accepted depth directly, or search only within its proven bound for the original first successful depth. Next apply the populated bound with d_*=1/(10A_*) in the exception-count proof, and separately with the fixed population fraction and cap in [general_to_single_band.md](general_to_single_band.md). Thus the same reduction addresses all three binary coverage tests, including the separate populated instance used in the entry bound. Combined with the [single-band research proof](explicit_single_band_cutoff.md), this would remove all increasing-depth searches from the current global cutoff proof, conditional on the existing finite-profile and physical lifting theorems; see the linked interface audit. The numerical values and the comparative sizes of these bounds are unknown.

## Adaptive refinement

The [anchored-spacing and adaptive sparse-depth research extension](adaptive_binary_cutoff.md) gives a sharper separated-witness construction. It leaves the finite slow mesh phases fixed, moving the mesh-chain slack out of the exponential tail-depth factor for all three tests. For the sparse half/double tests it also amortizes actual gain across dyadic heads, replacing the inverse-gain factor in that exponent by a logarithm. The original proof below its stated hypotheses remains an alternative; the numerical global cutoff is still unevaluated.

## Reproduction and limitations

Run the following exact rational regression of the allocation and gain inequalities:

~~~sh
python3 -B 3-Visits/scripts/large_minimum/check_binary_depth.py
~~~

The test exercises both witness branches, disjoint and spare-root layouts, and rooted lists at and near integral S. It checks the scalar inequalities and greedy load bound only; it is not an exhaustive profile cover, a calendar checker, a QE implementation, or an independent proof of the finite slow-chain and physical lifting theorems. The [interface audit](explicit_cutoff_audit.md) supplies details of the finite-radius argument, mesh-chain slack inventory, and word/cut conventions. An additional exact-rational typed-word regression is available via `python3 -B 3-Visits/scripts/large_minimum/check_binary_phase_certificate.py`; it checks the three positive acceptance predicates and rejects six invalid word mutations. Neither regression independently proves the physical lifting theorems.
