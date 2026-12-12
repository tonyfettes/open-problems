# Adaptive binary coverage: anchored spacing and amortized sparse depth

Research extension of [the explicit binary cutoff](explicit_binary_cutoff.md). Conditional on the same finite-profile and quantitative lifting theorems, this improves the separated-witness depth bound for **all three binary tests** by removing the mesh-chain slack from the exponential factor. For the two sparse tests it also replaces an inverse-gain factor in the dyadic exponent by a logarithm. It does not evaluate QE, prove a smaller numerical global cutoff, or change the single-band reference proof.

## 1. Read the actual certificate margins

For a valid positive word on a retained head of length j, put u=10(j+1). Let m be the minimum of the distances of distinct marked points and endpoints and of the first-wait/return slack against the true clipped ratios. Let G=sum 2/alpha_i-J be the gain and L the total delayed length. If delays are zero or one, m>0 and G-L>0, choose

    lambda_sp=min(1/[100(j+1)],m/4)
    beta=min(1/100,G/4)
    lambda_pop=min(1/100,u*m/4)
    eta=min(1/100,(G-L)/4)
    P=max(100,K,1/d_*,1/eta,1/lambda_pop).

These choices satisfy the strict phase, wait, gain and upper-margin constraints of the original tests. Their admissible widths are beta*lambda_sp/[10^9(K+1)^2] (half), beta*lambda_sp/[10^12(K+1)^2] (double), and 1/(100u P^30) (populated). Test the appropriate one rather than the minimum of all three. This is a simple adaptive selector for actual words, not by itself an improved worst-case bound. The improvement below supplies such a bound.

## 2. A spacing lemma with fixed anchors

Suppose q fixed points in (0,1) are mutually and endpoint-separated by at least rho. There are m movable points x_1<=...<=x_m in [y,1-y], including separate IDs for ties; order ties as required. Let m+q<=u, let 0<s<=y/10, and take

    d=min(s/u,rho/2).

Keep the fixed points unchanged. Process movable points in order, with an initially zero accumulated correction B. Tentatively set x'_i=x_i+i*d+B. If this lies in an open collar (a-d,a+d) of a fixed point a, increase B just enough that x'_i=a+d. Repeat for subsequent collars as needed. The collars have disjoint interiors. The tentative sequence increases by at least d plus the original consecutive phase difference, so a collar can cause an additional correction at most once. Each correction is at most 2d. Consequently

    0<=x'_i-x_i <= (m+2q)d <= 2s,
    x'_j-x'_i >= x_j-x_i+(j-i)d   (i<j).

All points and endpoints are separated by at least d. In particular the right endpoint is at distance at least y-2s>=d. All movable displacements are nondecreasing in their phase order. For any ordered family of disjoint intervals whose endpoints are movable, the total increase in interval length is at most 2s, by summing disjoint differences of that displacement sequence.

The lemma does **not** preserve the relative order between an anchor and a movable point in general. The application below checks the order constraints that actually matter. Reuse of a column is one point, not several coincident movable points.

## 3. Application to the separated-witness word

Keep sections 1–5 of the explicit binary note unchanged, including the scale recursion, tau=delta^2/100, the surrogate mesh step h, the uniform slow-chain margin zeta_0 and all root/list decisions. Fix the choice M-rich or A-rich once the witnesses are obtained. For each unchanged ordered mesh list choose the same slow word and phases. Use the constants

    q0=100(C+1),
    rho=zeta_0/(100 q0),
    y=min(c/100,tau/[100(4C+5)]),
    s_a=y/10.

In contrast to the original y_0 and s, y and s_a do not depend on zeta_0. On the retained head of length j, use u=10(j+1) and d_j=min(s_a/u,rho/2).

The following marked locations are anchors:

* Every point of the finite B_s,C_s word, including its open suffix cut t if any. These are already separated by zeta_0 and their waits have slack at least zeta_0.
* For every **rounded** M label choose its middle Y phase in [1/2-zeta_0,1/2+zeta_0] separated by at least rho from all earlier anchors. There are at most 8C such labels, and at most q0 anchors in total (the B_s,C_s list has at most 8C labels and at most three phases per label plus the terminal). The forbidden union at each choice has length at most 2q0*rho<2 zeta_0; a rational choice exists, for example on a rho-grid. The margin of the M label is at least h-zeta_0 because its surrogate ratio is at least 3/2+h.
* In a spare-root case remove the open terminal insertion and put its replacement X column at phase zeta_0/10. It is separated from every remaining slow point, which is at least zeta_0 from zero, and from the middle anchors. It is not a start of a rooted list. The slow task's previous wait only decreases and any next tail gap is at most one; its surrogate period exceeds one by at least h. The root uses three early first-row cells, which can be ordered chronologically after this replacement. All its early waits have ample slack.

There are at most q0 fixed points, separated from each other and the ends by rho. Fixed waits retain their margins (including tail-only E_l tasks whose surrogate ratio exceeds three by h). All remaining marked points are movable. Start rooted lists, disjoint intervals, root early slots and early F visits at y; use middle phase 1/2 for unrounded M. The uniform load and prefix inequalities of section 5 give every fast first wait slack exceeding y, even with this larger start: the rooted deficit is at least (2/3)tau/(4C+5) before subtracting y, and disjoint-prefix slack is at least 2tau/3 in M-rich or delta^2 in A-rich. The movable locations are in [y,1-y]. Their nonfast waits are safe (F first dates below c/2, roots above 2/3, and unrounded M ratios at least 7/4). The only mixed fixed/movable task is the root providing the replacement; all its first-row dates are at most max(zeta_0/10,y+2s_a), far below its deadline.

Apply the lemma with s=s_a and d=d_j. All movable first-wait margins and nonfast waits survive the maximum displacement 2s_a. Fixed waits exceed d_j. A fast link uses phases y_i<m_i<x_i, all movable, with dates x_i,1+m_i,2+y_i. Both return gaps decrease by at least d_j. At coincident disjoint endpoints place the preceding cancellation before the following insertion. Their relative order is preserved. The disjoint group initially ends at y+b with b+tau/2<=t, so after perturbation it still precedes the fixed slow suffix (since y+2s_a<tau/2). Rooted lists use no insertion or cancellation; the replacement X's third-row visit serves the slow terminal, and the unused root returns remain idle. These are all the delay order constraints, and no swap of a fast point past an unrelated anchor affects an exceptional wait. Retain idle cells and shared X IDs as in the original word. Delay is everywhere zero or one, with its total affected length increased by at most 2s_a (a remaining slow suffix is fixed).

The charge, label and slot inventories are unchanged. The reciprocal correction is less than tau/100, so the true gain satisfies

    G-L > tau-tau/100-2s_a > tau/2.

All phase separations and wait slacks are at least d_j. Thus the sparse parameters lambda_sp=d_j/4, beta_0=tau/8 and the populated parameters lambda_pop=u*d_j/4, eta_0=tau/8 satisfy the original strict inequalities. The actual-margin choices in section 1 can only improve them. This proves the interface to the existing lifting tests; no new integer lifting theorem is assumed.

## 4. Uniform depth without mesh slack in the exponential factor

Let p_* and r(p_i) be the output of the original finite-radius and witness recursion, and put

    p_a=max(p_*,ceil(2s_a/rho)),
    chi=s_a/[200*10^12*(K+1)^2],
    P_a=max(100,K,1/d_*,8/tau,4/s_a),
    eps_s=chi*tau/8,
    eps_p=1/(4000*P_a^30).

If n>=p_a and b_(n+1)>0 then the head is untrimmed, j=n, and d_j=s_a/u. For sparse tests n*b_(n+1)<eps_s implies the width condition with beta_0. For the populated test n*b_(n+1)<eps_p suffices: u<=20n, lambda_pop=s_a/4 and eta=eta_0. If b_(n+1)=0, trim trailing zero deviations to length j>=p_* and use d_j with the rho cap; width is zero. For any selected j<=D all margins are at least the reciprocal of

    T(D)=ceil(max(100,D,max_i 1/r(p_i),
                   40(D+1)/s_a,8/rho,8/tau)).

The early-radius branch is unchanged. Applying the dyadic mass argument to n=2^k p_a for 1<=k<=floor(2C/eps)+1 gives an accepted depth T(D) with

    D=p_a*2^(floor(2C/eps)+1),

where eps=eps_s or eps_p according to the test. This does not introduce any new QE call. Crucially, zeta_0 only occurs through the factor p_a and the separate term 8/rho; it no longer appears in eps. The original rank-shift construction used s<=zeta_0/1000, hence its dyadic exponent included at least an inverse power of that possibly tiny finite-mesh slack. The new exponent depends on tau, c, C, K and (for populated tests) d_*, but not on the slow-chain LP determinant bound. It is sensible to take the minimum of the old and new accepted-depth bounds; no numerical comparison of the actual global cutoff is claimed.

## 5. Sparse coverage: amortize the actual gain

The half and double positive tests require G>2 beta, not G-L>2 beta. Use beta(n)=min(1/100,G(n)/4), which is at least tau/8, and the anchored spacing above. On n>=p_a a nonzero-width head passes whenever

    x(n)=n*b_(n+1) < chi*beta(n).                         (A)

Here the slow mesh rounding is fixed label-by-label, with deterministic choices for each unchanged rounded list. The old allocation rules remain unchanged; do not recompute the root decision using beta(n). Let R(n) be the number of rounded labels and r(n) the number of roots, including a spare root when used. The true gain is independent of the precise phases.

**Fixed-charge increment.** If R(2n)=R(n) and r(2n)=r(n), the slow word and all rounded ratios are unchanged. All appended labels are unrounded A or M, with their correct native tags because b_(n+1)<=C/(n+1)<=delta<=1/8. An A label pays two baseline placeholders and an M label pays one; the extra root charge is unchanged even if the identities of roots change. In particular replacing the slow terminal with a spare return changes no slow placeholder count. Thus

    G(2n)-G(n)
      = sum_added_A (2/alpha_i-2) + sum_added_M (2/alpha_i-1)
      >= (1/2) sum_(n<i<=2n) b_i.                       (B)

The lower bound follows from 2/(1-b)-2>=2b and 2/(2-b)-1>=b/2. Do not use surrogate reciprocal gain in (B).

**Number of charge changes.** Along any growing prefix, R can change at most 8C times, and S=sum_A gamma_i and b=sum_A ell_i are nondecreasing. In the M-rich low-S regime (S+tau<1), and the A-rich low-S regime (S<=1+tau), r is zero for disjoint/empty and one for spare. With a fixed rounded list the suffix cut t is fixed, so the test b+tau/2<=t can switch at most once, from disjoint to spare. Thus there are at most 8C+1 such low-regime changes without new rounding. Each profile enters its high-S regime at most once, where r is floor(S+tau) or floor(S-tau), respectively, nondecreasing and bounded by 4C. Allowing for the transition and for rounded changes gives at most

    E=32(C+1)

dyadic edges with a change of R or r. This bound allows a jump over any number of intermediate indices and uses only the original allocation rules.

**Proportional growth at failed heads.** Consider successive n,2n both failing (A), with no charge change. Monotonicity of the deviations gives sum_(n<i<=2n)b_i >= n*b_(2n+1)=x(2n)/2. From (A),(B),

    G(2n)-G(n) >= x(2n)/4 >= chi*beta(2n)/4.

If beta(2n)<1/100, then beta(2n)=G(2n)/4 and hence

    G(2n) >= (1+chi/16) G(n).

In each run without charge changes, gain is monotone and starts above tau/2. While unsaturated it is less than 1/25. Every ceil(16/chi) such edges at least double the gain, by Bernoulli's inequality. With L_tau=ceil(log_2(1/tau))+1 (equivalently find the bit length of a rational inverse), there can be at most ceil(16/chi)*L_tau unsaturated failing edges per run. There are at most E+1 runs. A saturated failing edge, even if a charge changes, consumes disjoint block mass at least chi/200, so there are at most floor(200C/chi) such edges in total.

Consequently take the integer

    m_a=E+(E+1)*ceil(16/chi)*L_tau+floor(200C/chi)+1,
    D_s=p_a*2^m_a.

Among the m_a+1 heads n=2^k p_a, 0<=k<=m_a, at least one passes the sparse predicate. Otherwise their m_a edges contradict the preceding three bounds. Zero tail and early-radius cases are as in section 4, and T(D_s) is an accepted depth for either sparse test. We may use min(D_s,p_a*2^(floor(2C/eps_s)+1)) before applying T.

The original fixed-gain dyadic exponent with the *same* geometric scale chi is O(C/(chi*tau)). The adaptive exponent is O((C+1)(1+log(1/tau))/chi). This is a logarithmic rather than inverse-linear dependence on the initial gain, at fixed chi. It does not remove the inverse-tau dependence already present in the geometric scale s_a, the initial witness recursion, or the exponential in m_a itself.

## 6. Why the same gain argument is not yet a populated/single-band bound

The populated lifting requires G-L, not G. In a disjoint A interval a new canonical fast label with deficit b contributes 2b/(1-b) to G but 2b to the affected length. Its net increase is only 2b^2/(1-b), apart from perturbation. The ratio of this net increase to appended mass tends to zero with b. A truncated harmonic tail can have significant linear mass and very small quadratic mass. Thus (B) is false for the disjoint populated surplus, and the sparse amortization must not be substituted in that test. Rooted and M-heavy fixed-charge regimes do have linear increments before packing, but a universal populated bound also has to handle disjoint A-heavy regimes. Furthermore, in the present populated size lemma 1/lambda often dominates 1/eta, so increasing eta alone need not improve P^30. Section 4 is the proven populated improvement here.

The single-band carry construction has a similar issue: subtracting the terminal phase from the gain in a carry-free run cancels the linear deficit contribution, leaving a quadratic one. Its existing packing already has small per-link displacement. A useful next target is a lifting bound exploiting the distribution of ordinary offsets and charged lengths, rather than merely summability or larger gain parameters. No new single-band universal depth is asserted here.

## Reproduction and scope

    python3 -B 3-Visits/scripts/large_minimum/check_binary_phase_certificate.py
    python3 -B 3-Visits/scripts/large_minimum/check_adaptive_binary_depth.py

The second command replays 89 complete typed words using the anchored construction and checks their original coverage predicates again with actual margins. It separately checks 41 packing fixtures (including ties, collars, endpoint anchors and up to 250 movable points) and 14 successive dyadic full-word edges, including four charge changes. A synthetic proportional-growth run with deliberately enlarged chi=1/4 reaches the cap after 1323 steps. The small real-word dyadic fixtures exercise the increment and saturated cases, not a long unsaturated failure run. The larger exact-rational dyadic experiment was stopped because of runtime; no result is claimed for it. The regression is not an exhaustive profile cover, a QE implementation, or a physical integer calendar. The stopping bound follows from the preceding proof, not empirical exhaustion. Both explicit cutoff notes and their original references remain valid alternatives under their stated hypotheses.
