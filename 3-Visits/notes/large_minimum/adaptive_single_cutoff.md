# Adaptive single-band coverage: linear filling and a direct small-deficit branch

Research refinement of [quantitative_single_fill.md](../quantitative/quantitative_single_fill.md) and [explicit_single_band_cutoff.md](explicit_single_band_cutoff.md). Conditional on the same sorted matching and three-permutation displacement theorems, the general strict-word filler needs only one inverse power of the budget margin. For a restricted all-fast profile we also give a direct word with a fixed geometric scale and amortize the actual head deficit. Neither refinement evaluates QE or proves the 3-Visits conjecture.

## 1. A proportional two-charge allocation lemma

Let M<=N integer symbols have integral uncharged allowances y_i, with range R=max(y_i)-min(y_i). Two charge groups have exact sizes n_0,n_1, n_0+n_1=M. The second group pays one per symbol. Suppose

    S=sum y_i-n_1 >= eta*N/2,
    R <= eta*N/8.

There exists an exact assignment such that each group either has individually nonnegative adjusted allowances, or has adjusted net at least eta*n_i/4.

If a group is empty, put every symbol in the other group; its adjusted net is S. Otherwise start by assigning the largest n_1 allowances to charge one. If the uncharged sum B is already at least eta*n_0/4>0, all charged allowances are nonnegative: any y_i-1<0 in that group implies y_i<=0 by integrality, and then every uncharged y_i<=0, a contradiction.

If B is smaller, exchange toward the n_0 largest uncharged allowances. This target group has sum at least n_0 sum(y_i)/M >= eta*n_0/2, so the exchanges must cross eta*n_0/4. They can be made one at a time by swapping a smallest current uncharged allowance for a largest charged allowance until reaching the target assignment; each step increases B by at most R. At the first crossing the uncharged group has mean at least eta/4. The adjusted charged sum is

    S-B >= eta*N/2-eta*n_0/4-R
        >= eta*n_1/4+eta*N/8.

This proves the claim. Unlike the earlier small-group/large-group argument, no cutoff on the relative sizes n_i and no quadratic loss in eta are needed. Integrality and the adjacent charge levels are essential to the initial stationary case.

## 2. Linear-margin quantitative filling

Keep all hypotheses of the original [single-band filler](../quantitative/quantitative_single_fill.md), including the actual integer density, the two adjacent charge levels, the head/borrowed appointment checks, the offset bounds, and both budget inequalities with margin eta. Put A=J+1. Replace its F by

    F_lin = 10^7 (K+1)^2/(eta*lambda).

The same conclusions hold under

    A W <= N/F_lin,     N >= F_lin A^3.                  (1)

Here and below 0<eta,lambda<=1/10 and K>=2. We use the original suffix and fixed-slot argument, but verify its numerical estimates with the new scale.

Tangency gives sum ordinary z_i >= NP. Capping above K loses at most KW. For the number t of eligible labels with capped offset at least ell, the integer bound gives

    (2K+1)t >= eta N-KW-(K+1)|E|.

Indeed P>=ell-1+eta, and the number of ordinary labels is N-|E|; the final term safely covers negative ell. The right side exceeds eta N/2 by (1), so t>=eta N/[4(K+1)]. This suffices for the prescribed ordinary labels and a stationary suffix of s=W+K+2 free ranks: s+2b<t. Labels known separately to meet their appointments may be reserved first. The suffix first/return deadlines and protection of all other first dates are unchanged.

The reference rounded charge sum differs from its normalized value by at most 6K A^2, also when bounded rank adjustments are used. Removing the capped offsets of the borrowed labels and suffix and adjusting the charge accordingly therefore gives

    sum moving (capped z_i) - sum moving charges
      >= eta N-K(W+b+2s+6A^2) > eta N/2.              (2)

For the last inequality use N/F_lin>=max(AW,A^3), b<=J, and s=W+K+2. For example W+b+2s+6A^2 <= (2K+14) N/F_lin, and K(2K+14)/F_lin<eta/2. The same bounds give KW+(K+1)|E|<eta N/2 and s+2b<eta N/[4(K+1)].

Every free interval retains at least lambda N/(4A) positions after taking the suffix: its original length is at least (N-J)lambda/A-1-4A, allowing rounding and the two rank adjustments. Subtract s in the final interval. The claimed lower bound follows from lambda N/A >= 10^7(K+1)^2 max(W,A^2)/eta. This estimate also gives N lambda/A>12J+8+K, so strict head and subunit borrowed waits absorb the original fixed-date rounding bounds, even at negative ell. Explicit integer appointment checks are unchanged.

Now subtract the smaller charge from each capped ordinary offset. The resulting uncharged integer allowances y_i have range R<=W+K and positive part at most 2(K+1). By (1), R<eta N/8. Equation (2) is exactly the net hypothesis of section 1. Thus each of the two groups is either stationary or has mean adjusted allowance at least eta/4, *independently of its size*.

Apply the [sorted proportional matching](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) inside each nonstationary group. Each interval gets its exact number of symbols and loses at most W+K from its proportional share. Its net is at least

    eta lambda N/(16A) - (W+K)
       > 12(K+1)(W+K+1).

For the strict inequality use eta lambda N/(16A)>=10^7(K+1)^2 W/16 and W>=1. The positive cap is at most 2(K+1), and the absolute negative bound at most W+K+1. The [all-real rank-sweep bound](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) needs only six times the product of these two caps. The original slot-count check then gives both actual returns; the suffix gives the first waits. Compact idle dates.

This proves the alternative filler at (1), conditional on the cited matching and rank-sweep results. In particular its reciprocal-margin dependence is linear rather than quadratic. No positive lower bound on either charge group's relative size is necessary.

## 3. Consequence for the full explicit single-band cutoff

Keep the finite-radius QE calls, witness recursion, carry construction, packing, and all definitions in sections 1--6 of [explicit_single_band_cutoff.md](explicit_single_band_cutoff.md) unchanged, except replace F in sections 6--7 by F_lin above. In particular use eta=Delta/10, lambda=e/(1000Q), and the same J(n), K and J_factor there. There is no need to recompute the finite-radius QE with the new filler: the old certificates are still valid. The strict gain and suffix margins and all head restoration requirements are unchanged.

With eps_lin=1/(4 F_lin J_factor) the same dyadic mass argument yields

    D_lin = p_* 2^(floor(2C/eps_lin)+1).

Replace F and D_* by F_lin and D_lin in the expression for V(C). Keep every other term. This gives a valid alternative V_lin(C)<=V(C) conditional on the same finite-profile and carry proofs. Every replaced term is nondecreasing in F and D, and the unchanged radius terms are the same. At fixed C,c (and hence fixed K and the other geometric constants apart from Delta), e is proportional to Delta. The dependence of the dyadic exponent on the separated witness surplus Delta improves from O(Delta^-3) to O(Delta^-2). In terms of delta=sqrt(Delta), this is delta^-6 to delta^-4. This is a comparison of explicit symbolic upper bounds for fixed input constants, not of actual least stopping depths or of evaluated global numerical cutoffs.

An actual strict word can also use its measured margins. With q=min(P_clipped-mean(g), P_clipped-(ell-1))>0 and m the least positive cut separation, head slack and required strictly-subunit borrowed slack, take eta=min(1/10,q/4) and lambda=min(1/10,(J+1)m/2). Retain separate exact-slot tests for borrowed waits at unit length and any pinned appointments. Use N>=nC/(eta c^2) to cover reciprocal restoration from clipped ratios (the actual waits only improve). This selects the linear filler scale for that word without the universal witness constants. It is not by itself a new uniform amortization theorem for mixed carry profiles: the carry gain minus terminal phase can still increase only quadratically in the added fast deficit.

## 4. A direct all-fast word, without separated witnesses

Here is a genuine ordinary-source branch in the single-band case. Assume a nonempty head of n strictly fast ratios 1-b_i in [c,1), in nonincreasing deficit order, with

    B_n=sum b_i <= 1-kappa,      0<kappa<1.

No assumption about the separation, multiplicities or relative sizes of the b_i is made. The selected head ratios are unchanged by the positive-offset clipping, so the head excess P=sum b_i/(1-b_i) is the true one.

If all actual deadlines are <=N+1, use the [maximum-deadline theorem](../fixed_count/upper_deadline.md), which covers arbitrary integer instances of density at most one. Otherwise select an ordinary label P_* of deadline >=N+2 (it cannot belong to the strictly fast head). Borrow two further ordinary labels C_1,C_2 of deadline >=N+1 from the filler's eligible pool, avoiding P_*. Use the [one-day gain frame](../single_band/single_band_accumulating_fast.md#shortening-both-ordinary-return-gaps), retiring the fastest head task instead of its ordinary root. The following explicit cuts avoid the original qualitative seed choice.

Write zeta=kappa/64. If n>=2, set

    x_0=zeta, a=1-b_2-zeta,
    x_i=x_(i-1)+b_(i+1)+zeta/(n+1), 1<=i<=n-1.

Retire label 1 on the first three physical days (all at reference time zero). For residual label i+1 give its three reference dates

    x_i, 1+x_(i-1), 2+x_(i-2)       (i>=2),
    x_1, 1+x_0,     1+a             (i=1).

These are exactly the chain appointments with the virtual phase x_-1=-(b_2+zeta). Its first two residual visits are in successive rows; the first residual label's last visit is late in row two. Because b_2<=b_1, the terminal phase satisfies

    x_(n-1) <= B_n-b_1+2 zeta,
    x_(n-1)+b_i <= B_n+2 zeta       (i>=2),
    a-x_(n-1) >= kappa-3 zeta.

Thus every first wait is strict, all cuts are interior, the fast phase increments and every gap between distinct cuts (including endpoints) are at least zeta/(n+1). The first and second residual returns have margins at least zeta/(n+1), since the deficits decrease; the first residual label has final gap a-x_0=1-b_2-2 zeta. In particular the late insertion at a and the chain's charged interval do not overlap. The construction does not require a positive minimum deficit.

For an independent slot-count description, use M=N-n-3 true free ranks per row, divided by the common cuts x_0,...,x_(n-1),a. At the right boundary of row one put the fixed word C_1,C_2,P_*; at the right boundary of each of rows two and three put P_*,C_1,C_2. The only other fixed slots are the listed head visits (the three early root visits are at the left boundary of row one). There are no extra idle slots. For n=1 omit the chain and use the same boundary words.

For n>=2 the two physical source labels have dates (N,2N+1,3N-1) and (N+1,2N+2,3N); P_* has (N+2,2N,3N-2). To verify the free return bounds, on an open run let r_j(t) count the interior head visits preceding t on row j (excluding the retired root). The first-row fixed prefix is three; the total numbers of fixed slots on rows one, two, three are n+5,n+3,n+1, respectively. At equal free rank the two gap excesses over N are

    -1+r_2(t)-r_1(t),
     0+r_3(t)-r_2(t).

The first difference is at most zero since r_2-r_1<=1 (the extra late visit at a follows the entire chain). The second is at most zero since every interior row-three visit belongs to a subset of the row-two cut list. These identities also follow by summing the fixed slots; all free-rank counts cancel. The last free first date is N-1. For n=1 the two gaps are N-1 and the last free first date is again N-1; the boundary words meet the same borrowed deadline bounds. Thus g=0 works on every free interval, ell=1 works for the suffix and the two ordinary C labels, and P_* is checked at its known larger deadline. No positive gain above a delayed length is needed.

Use

    J(n)=10(n+5), K=max(C,2), lambda=min(c,kappa)/1000,
    eta(n)=min(1/100,B_n/4).

The fixed slot, cut and label inventories fit J(n); the head reference slack and separation exceed lambda/(J+1). The true P>=B_n proves both filler budget inequalities (the mean charge and ell-1 are zero). The known high label is the only exceptional ordinary appointment requiring ell+1. The linear filler supplies the two other positive labels and the suffix. With W<=N b_(n+1)+C+2, a sufficient width condition is

    n b_(n+1) < chi*eta(n),
    chi = lambda/[256*10^7 (K+1)^2],                    (3)

since J(n)+1<=64 n and then (J+1)b_(n+1)<1/(4F_lin). Require N>=max(J(n)+1,F_lin(J(n)+1)^3,2F_lin(J(n)+1)(C+2)), and the remaining physical conditions follow as in the filler. Trim trailing zero deviations before using the word; a zero tail then satisfies its width condition. The all-zero head can instead use the pure-band theorem.

This is a quantitative branch for native negative profiles with total deficit below one by a specified amount. It uses actual ordinary deadlines only for the disjunction maximum<=N+1 versus a genuine P_* with deadline >=N+2. It is not a universal source-credit assertion for arbitrary mixed profiles.

## 5. Amortized depth for the restricted all-fast profile

Suppose the whole clipped profile has no positive deviations and total deficit at most 1-kappa. Fix b_min=10^-8. If b_1<=b_min, the actual offsets have width at most N b_min+C+2, and N>=10^8(C+2) implies the [linear pure-band theorem](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) applies. This avoids a tiny initial gain. Otherwise B_1>b_min.

For dyadic heads n=1,2,4,..., suppose (3) fails at 2n. Monotonicity gives

    B_(2n)-B_n >= n b_(2n+1)
                >= chi eta(2n)/2.

If unsaturated, eta(2n)=B_(2n)/4, hence

    B_(2n) >= (1+chi/8) B_n.

Every ceil(8/chi) such edges at least doubles the deficit by Bernoulli's inequality. At most L=ceil(log_2(1/b_min))+1 doublings are possible because B_n<=1. Once eta saturates at 1/100, each failed edge consumes at least chi/200 disjoint block mass; there are at most floor(200C/chi) such edges. Therefore a passing dyadic head exists by depth

    m = ceil(8/chi)*L + floor(200C/chi)+1,
    D_nat = 2^m.

Take eta_min=b_min/4, F_min=10^7(K+1)^2/(eta_min lambda). A sufficient physical task-count cutoff for this restricted profile class is

    V_nat=ceil(max(10^8(C+2),D_nat+4,
                   F_min(J(D_nat)+1)^3,
                   2 F_min(J(D_nat)+1)(C+2))).

Every chosen head has eta>=eta_min, and the maximum over its possible physical scales is covered by this expression. There is no finite-radius QE, mesh rounding or separated-witness recursion in this branch. At fixed kappa,c, the dyadic exponent depends polynomially on K and on C. A finite prefix with the same sign and mass constraints admits the same head argument; physical use additionally requires enough labels and the original positive-offset cap. The all-zero and max-deadline alternatives retain their integer hypotheses.

## Regression and remaining work

Run:

    python3 -B 3-Visits/scripts/large_minimum/check_adaptive_single_fill.py

The regression checks 5,194 exact two-charge allocations (including 476 exchange cases), 200 sets of size inequalities, and 125 full fixed-slot native-fast words by compressed integer free-rank counts. It checks all head and designated ordinary dates, same-rank return bounds, and the last free first date. It does not allocate the huge ordinary populations, implement QE or replay a complete physical rank sweep.

The original reference results remain unchanged. The linear filler applies to the full strict single-band word family; the radius-free amortization requires the restricted all-fast condition. A general mixed-profile improvement eliminating the witness scale recursion or exploiting ordinary sources at near-resonant total deficits is still open.
