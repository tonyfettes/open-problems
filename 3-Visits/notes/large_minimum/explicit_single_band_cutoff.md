# A bounded-depth reduction for the single-band cutoff in 3-Visits

Conditional bounded-depth reduction; see the [independent interface audit](explicit_cutoff_audit.md). The original cutoff theorem and its existing proof remain the reference result. This note is intended to replace the infinite-profile coverage argument of `3-Visits/notes/large_minimum/computable_large_minimum.md`, conditional on its existing finite-profile and filling theorems. It gives a uniform cutoff via a fixed number of finite-dimensional real quantifier eliminations and explicit arithmetic. It does not evaluate those eliminations, replace the two-band cutoffs, or claim a numerical improvement over the old first successful enumeration stage.

The [adaptive single-band refinement](adaptive_single_cutoff.md) proves an alternative linear-margin filler and hence a smaller symbolic bound with the same finite-radius recursion. It also derives a direct amortized bound for a restricted all-fast class. The reference constants and arguments below are retained unchanged.

## 1. Domain and finite-profile radius

Use the notation of `computable_large_minimum.md`: `N` is the number of tasks, `c=1/50`, `R=100`, `C=5000(B+1)`. The clipped normalized ratios `alpha_i` lie in `[c,R]`, sorted by nonincreasing deviations `b_i=|alpha_i-1|`, satisfy `sum b_i <= C`, and have at most `C` coordinates above one. Pad by ones for profile arguments. Actual normalized deadlines differ from clipped ratios by at most `C/N`, only upward. At most `C` actual offsets exceed `C` days. The actual density is at most one.

For each positive integer `p`, let `X_p` be the closed semialgebraic domain of the first `p` coordinates satisfying the same bounds. Define the finite first-order real sentence with free variable `r`:

> For every `x` in `X_p` there is a validated finite-profile candidate of one of the four types in `computable_large_minimum.md`, of head length `j <= p`, with real interval endpoints, real physical threshold `L`, and tail tolerance `Z`, such that `x_i` belongs to its open interval for `i <= j`, `b_(j+1)(x) < Z` when `j < p`, `Z > r`, and `L <= 1/r`.

Require `0 < r <= 1`. Use the same validation inequalities as in the original note, including the expansion by `C/L`. `L` can be a real number: an integer physical size `N >= L` satisfies all the stated lifting inequalities. For the two-period and resonant endpoint alternatives use exactly the published finite integer branch checks, not a quantification over an unbounded calendar. For type 1, all wait/charge tests are linear in the cut positions or integer slot counts; reciprocal tests are polynomial after multiplying by positive denominators. The other types have the same semialgebraic validation, with the finitely many discrete alternatives expanded as disjunctions.

The discrete data are bounded at fixed `p`. The cited finite-profile proofs use the fast chain with at most two appended unit links, at most `ceil(2(p+3)/c)` extra columns, and the slow-lattice, slow-chain, and resonant-grid words with a number of slots and cuts linear in the head size. A complete rational slow group has reduced denominator at most its multiplicity, and a resonant fast group with size `m` has grid denominator at most `2m`. There are at most three genuine ordinary boundary/suffix donor labels in the finite words, besides the two unit links. For definiteness one can enumerate words and cut orders with bound

    J_p = 1000 (p + ceil(2(p+3)/c) + 10)^2,
    K_p = C + 2 J_p + 10.

These deliberately loose bounds cover the listed constructions; the size of a finite word counts all idle slots and auxiliary cut boundaries, not only visits. Enlarging J and K only strengthens the required lifting size, which is still finite at a finite-support center. The proof of the finite-radius reduction only needs such a computable discrete bound, so it is also possible to derive it separately for every word family from the inventory.

Apply real quantifier elimination once to this formula, denoted Q_p(r). The existing finite-profile construction supplies a validated open candidate at every x (take the whole nonunit support of its padded profile). Its Z is positive and L is finite. These candidates are open neighborhoods in X_p. Finite-dimensional compactness gives a finite subcover and hence Q_p(r) for all sufficiently small positive r. This is only compactness of a fixed finite cube, not of infinite profiles.

To extract a rational value without searching for a successful depth, fix any complete real quantifier-elimination algorithm. Clear denominators in the univariate polynomials of its output. Let H_p be the maximum of 1 and the sums of absolute coefficients of the nonzero output polynomials. Every such polynomial has constant sign for 0 < r <= 1/(2+2H_p): factor off its power of r and bound the remaining nonconstant terms in absolute value by H_p r < 1/2, whereas the integer constant coefficient has magnitude at least 1. Consequently

    r(p) = 1/(2+2H_p)

satisfies Q_p. In particular, if b_(p+1) <= r(p) and N >= ceil(1/r(p)), the physical instance is schedulable. Indeed the certificate chosen for its p-coordinate prefix has Z > r(p), and if j < p the required next deviation is already checked in that prefix. This computation requires one fixed-dimensional elimination per p, rather than a search through larger and larger profile depths. The bound is expressed via the coefficient height of a specified finite QE output, not via an unknown stopping stage. A general explicit coefficient-height bound for the chosen QE implementation could replace H_p if a purely arithmetic expression is desired.

## 2. Forcing separated fast ratios

Put M = ceil(2(C+3)/c) and L_s = C+M+3. Define rational scales and integer prefix lengths recursively:

    epsilon_0 = 1,
    p_j = ceil(C/epsilon_j),
    epsilon_(j+1) = min(epsilon_j/4, r(p_j)/4),
                  for 0 <= j < L_s.

If any b_(p_j+1) <= r(p_j), the preceding finite-profile radius applies. Otherwise each failed test produces a witness at index p_j+1 with deviation in (r(p_j), epsilon_j]. Witnesses at successive scales are distinct; each earlier witness exceeds four times the upper bound for every later witness. Put delta = epsilon_(L_s), and p_* = p_(L_s). All witnesses occur in the first p_* coordinates. At most C witnesses are slow (above one). Thus at least M+3 witnesses are fast. Discard the root (the fastest actual fast ratio), if it is one of these witnesses, and choose M+2 of the remaining fast witnesses. Their deficits are at least delta and pairwise separated by at least delta. The same witnesses persist in every larger prefix. For the carry branch set Delta = delta^2.

## 3. Uniformly strict trial periods

Fix any head of length n >= p_*; the positive surplus witnesses remain in it. Use the constants

    omega = Delta*c/1000,
    kappa = Delta/[1000(C+1)],
    e = min(omega/100, Delta*c^2/1000, kappa/100),
    h0 = n+3.

The fastest ratio a_0<1 is the root. Treat each remaining head ratio <=1 as a fast link. Treat each head ratio in (1,1+kappa] as a fast link with surrogate ratio one. Treat the other slow ratios as slow insertions. Sort the fast links in increasing surrogate ratio and append two unit-surrogate links borrowed from ordinary labels. Subtract e/h0 from every link surrogate to form nondecreasing trial periods a_i. The root is not tightened. All trial periods are in [c/2,1), and their total deficit is at most C+e. Each actual head fast-link ratio is at least a_i+e/h0. Each borrowed link has ideal ratio one and also has this margin.

If a_0 >= 1/2+4 omega use the split root, with seed s in [1-a_0+omega,1-a_0+2 omega]. Otherwise retire the root on the first three dates (the early root), with seed s in [omega,2 omega]. Each seed interval has length omega and lies strictly in (0,a_1). In the split case the root's normalized dates 0,s,1 have positive margin at least omega, and its inherited seed gap 1-s is smaller than the first trial period. In the early case the root's normalized dates are zero and the two translated seed cells at the same phase have zero normalized gap.

For the links define

    x_0=s, t_i=floor((1+x_(i-1))/a_i),
    x_i=1+x_(i-1)-t_i*a_i,
    C_m=sum_(i=1)^m (t_i-1).

The exact carry identity is

    G_trial := (1/a_0-1) + sum_(i=1)^m(1/a_i-1) - C_m
      = (1/a_0-1) - s/a_1 + x_m/a_m
        + sum_(i=1)^(m-1) x_i(1/a_i-1/a_(i+1)).

As in the existing chain proof, C_m <= sum_(i>=1)(1/a_i-1)+s/a_1 <= M. In particular at most M steps have t_i>1. Let the M+2 selected witnesses have link indices l_0<...<l_(M+1). Among the M+1 disjoint step intervals [l_j,l_(j+1)-1], at least one is carry-free. On that interval x_i=x_(i-1)+1-a_i >= delta. Since the endpoints' trial periods differ by at least delta, the sum in the identity is at least

    delta (1/a_(l_j) - 1/a_(l_(j+1))) >= Delta.

This holds for every admissible seed. Let e0 be zero in the split case and one in the early case. The split root term is at least -2e/c^2-4omega/c; the early root term is at least 1-16omega-4omega/c. Hence G_trial-x_m >= e0+0.97 Delta (using c<=1 and the constants above). Passing to G_true, the gain using the clipped true head ratios and counting the two borrowed links at ratio one, loses at most 2e/c^2+C*kappa. Thus, with room to spare,

    G_true >= e0+x_m+0.9 Delta.                 (A)

This uniform estimate does not depend on the number or sizes of later carries.

## 4. Seed choice and the last two regular links

For each step the map x -> (1+x) mod a_i is an injective, measure-preserving piecewise translation on [0,a_(i-1)) when a_(i-1)<=a_i. For the first step use the seed interval inside [0,a_1). Thus its composition sends the seed interval to a measurable subset of equal length at every step, and the preimage of an interval of length l has measure at most l. This is where the increasing order of the trial periods is essential.

For either appended unit link the trial period is a=1-e/h0>1/2. A carry requires the preceding remainder to belong to [2a-1,a), whose length is e/h0. The two forbidden seed sets therefore have combined measure at most 2e/h0<omega. Remove also the finitely many seed values yielding a zero remainder. A seed remains for which the two final steps have t_i=1. Consequently the penultimate and terminal phases satisfy P<X. Unlike the infinite-profile argument, this need not be true for every long actual prefix: the two appended links give it directly. The inequalities (A) still hold for this seed.

Use the existing translated predecessor appointments and the three seed cells of `single_band_carries.md`, treating the trial periods as their periods. Before separation, every link first wait and return gap is at most its trial period (monotonicity handles inherited gaps). The two final regular links permit the same one middle and two third-row deletions. The root also has the margins just checked. All these waits are therefore strictly below their original or ideal deadlines by at least e/h0, except for zero-normalized-length boundary visits, which already have positive slack.

## 5. Slow insertions and a new phase-packing lemma

For the q remaining slow head labels beta_i>1+kappa use the slow lattice of `fixed_slow_carry.md`. Choose a multiplier u in [1+kappa/4,1+kappa/2] with nonintegral sigma=u R_s, where R_s=sum 1/beta_i. Every trial rate u/beta_i is strictly below one, and the strict deadline margin is at least kappa/5. With k=floor sigma and v=1-(sigma-k), the lattice bounds are

    M(t)<=k+E_v(t), M(1+t)<=k+1+E_v(t).

There are at most k slow insertions before the end of the first row. It is unnecessary to force floor sigma=floor R_s: sigma-R_s<=C*kappa/2, and the positive fast surplus absorbs this difference. If q=0 omit the lattice, set k=R_s=0. Interior slow points at the same fractional phase, including a coincident v, must share one cut for this order-preserving perturbation; any visits on an exact integer row boundary stay there. All counts on open rank intervals are unchanged when these cuts move in their original order.

**Packing lemma.** Suppose a finite ordered multiset of points in (0,1) is the union of at most Q sets, each internally separated by at least s0, with 0<s0<=1. Points from different sets may coincide, with a prescribed order for such ties. Put d=s0/(100Q). There exist ordered perturbed points at distances at least d from each other and from 0 and 1, moving each original point by at most Qd.

Proof: sort the points x_1<=...<=x_p in the prescribed order. Let z_0=0, z_i=max(x_i,z_(i-1)+d), and y_i=min(z_i,1-(p+1-i)d). In any closed interval of length l there are at most Q(1+l/s0) points. Unrolling the forward recurrence gives 0<=z_i-x_i<=Qd, including the contribution from z_0. The same count on [x_i,1] gives 1-(p+1-i)d>=x_i-Qd. Both sequences defining the minimum increase by at least d; so does their minimum. Finally p d<=Q(1+1/s0)d<=1/50, which ensures y_1>=d and y_p<=1-d. This proves the assertion.

Apply this with s0=e/h0 and Q=2M+3C+10. The primary phases x_0,...,x_m split into at most M+1 internally s0-separated increasing runs: split before each carry, and each remaining increment equals 1-a_i>=s0. The extra columns x_i+j*a_i for j>=1 are at most M singleton sets. All slow interior event phases and the cut v are at most 3C+1 additional singleton sets. Keep deliberate uses of one fast column together, keep shared slow cuts together, and order ties between distinct columns arbitrarily. The packing lemma moves every phase by at most e/(100h0) while achieving separation e/(100 Q h0). The root, seed and every return margin survive: at most two endpoint displacements occur in a wait or gap, so all strict head and ideal borrowed margins are at least e/(2h0). The last two fast phases retain P<X. This perturbation is small in both absolute terms and per-link margin, even if the number of links is enormous. There is no need for a uniform convergence rate of terminal phases or of n*b_(n+1).

## 6. Budget and physical lifting

The fixed-slot row formulas in `single_band_carries.md` and `fixed_slow_carry.md` apply unchanged. The two borrowed links are genuine ordinary labels used in the prescribed word (their ideal reciprocal contribution minus one is zero); the row count is H-1 where H=N+C_m-q. Put D=C_m-q. If q>0 use charges

    g(t)=D+k+1-E_X(t)+E_(v')(t),

where X and v' are the perturbed terminal fast and slow cut. If q=0 use g(t)=D+1-E_X(t). These take at most two adjacent integer values. A suffix threshold is ell=D+k+1+e0, sufficient for the last ordinary first and both suffix returns. The normalized head budget, excluding borrowed ordinary labels, is P_head=D+G_true+R_s. Its gap above the mean charge is at least 0.9 Delta minus the total phase shifts and sigma-R_s. Its gap above ell-1 is at least 0.9 Delta minus sigma-R_s. Both exceed 0.8 Delta with the constants above. The case q=0 is obtained by dropping the slow terms. In particular no positive lower bound on both charge-region lengths is necessary: the general filler already handles small or empty charge groups.

Choose

    J(n)=10(n+M+C+10),
    K=M+3C+10,
    eta=Delta/10,
    lambda=e/(1000Q),
    F=10^9(K+1)^4/(eta^2*lambda).

J covers all slots, cuts, head and borrowed labels; the fast columns use at most 3(m+C_m) slots, plus the root and seed slots and slow visits. K covers all charge/guard magnitudes and the cap of actual positive offsets. The phase separation and strict waits exceed lambda/(J+1), with room for restoring clipped days. The borrowed unit links can be selected from the ordinary ell-pool in the filling lemma. The free-rank count is N-n-2, and the reference row has N-n-2+m+C_m=H-1 ranks, where m includes both borrowed links. The retained fixed slots number at most 3(n+C_m+2). At the required physical scale N lambda/(J+1)>12J+8+K, so even the rounding errors at two endpoints and a negative ell are absorbed by the strictly subunit borrowed waits. The [interface audit](explicit_cutoff_audit.md#single-band-packing-event-order-and-integer-lifting) details the slot counts and budget. If clipped head ratios have been increased by at most C/N, the reciprocal head budget changes by at most n C/(N c^2). This is covered by the positive margins by requiring N>=100 C(n+1)/(c^2 Delta). (Increasing the actual ratios never decreases wait slack.)

The sufficient conditions of `quantitative_single_fill.md` now apply whenever

    b_(n+1) <= 1/[4F(J(n)+1)],
    N >= max(n+3, F(J(n)+1)^3,
             2F(J(n)+1)(C+2),
             100 C(n+1)/(c^2 Delta),
             2C(J(n)+1)/lambda).

Indeed the physical ordinary width is bounded by N*b_(n+1)+C+2. The size conditions imply (J+1)W<=N/F, preserve all head and borrowed waits, supply the suffix, and meet the filler size inequality. This constructs an actual compacted schedule at density at most one. It is important to use the true deadlines in the reciprocal budget; the trial periods and clipping are only for selecting the word.

## 7. Explicit head depth and physical cutoff

Set J_factor=20(M+C+20), so J(n)+1<=J_factor*n for n>=1. Let eps=1/(4F J_factor). For any decreasing nonnegative sequence with sum<=C, among the indices n=2^j p_* for 1<=j<=floor(2C/eps)+1 there is one with n*b_(n+1)<eps. Otherwise each disjoint block (n/2,n] contributes at least eps/2 to the sum, exceeding C in total. Therefore a sufficient head-depth bound is

    D_* = 2^(floor(2C/eps)+1) * p_*.

Every admissible prefix of length D_*+1 has either a finite-profile certificate from section 2 or a separated-fast certificate with a head of length at most D_*. No infinite extension or infinite-profile compactness is needed. For physical feasibility take

    V(C) = ceil(max({1/r(p_j): 0<=j<L_s},
                   D_*+3, F(J(D_*)+1)^3,
                   2F(J(D_*)+1)(C+2),
                   100 C(D_*+1)/(c^2 Delta),
                   2C(J(D_*)+1)/lambda)).

There are exactly L_s finite-dimensional QE calls in this definition, all specified by the recursion; no increasing-dimension search stops on an unknown success condition. D_* bounds the selected head depth for the new real-certificate test, not necessarily the first enumeration stage of the old rational certificate algorithm (that stage also bounds rational numerators, denominators and description lengths).

Combining with the existing entry and exception-count theorems gives the alternative global bound

    a_0 <= max(A_ent, ceil(100 V(5000(B+1))/99)).

The [binary companion](explicit_binary_cutoff.md) develops a common bounded-depth replacement for the remaining binary coverage searches, also covered by the [interface audit](explicit_cutoff_audit.md).

The bounds A_ent and B are unchanged and still depend on their other coverage searches. Nor is V evaluated numerically. This is a replacement for the last infinite-dimensional compactness step, using finite-dimensional QE and explicit arithmetic; the finite-dimensional existence step in section 1 still uses ordinary compactness. A further optimization would obtain a uniform coefficient-height estimate for a fixed QE algorithm, and optimize the very conservative separation and filling constants. The audit checks the finite word inventory and integer lifting interface conditional on the published endpoint and filling theorems. Run `python3 -B 3-Visits/scripts/large_minimum/check_explicit_single_band.py` for the exact-rational fixed-slot and compressed integer-date regression. It is not an ordinary-rank sweep, an exhaustive coverage check, or a QE implementation.
