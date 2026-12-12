# Shorter scale-witness recursion for the global 3-Visits cutoff

This is a refinement of [explicit_binary_cutoff.md](explicit_binary_cutoff.md) and [explicit_single_band_cutoff.md](explicit_single_band_cutoff.md), conditional on the same finite-profile and integer lifting/filling theorems. It changes neither finite-radius QE formula, nor the physical calendar construction. The number of recursively increasing-dimensional radius calls can be reduced from 6C+20 to C+2 in each binary test, and from 101C+303 to 2C+4+ceil(log_4(16(C+2))) at the single-band entry (c=1/50). Here C is the integer deviation cap of the particular test, not a common numerical cap for every stage.

## 1. Keep the radius interface unchanged

In each reference proof keep its initial scale (1/8 for binary, 1 for single), p_i=ceil(C/epsilon_i), and epsilon_(i+1)=min(epsilon_i,r(p_i))/4. The QE radius r(p) is computed by the same formula and fixed algorithm as before. A passing radius test is still sufficient. If it fails, the witness at p_i+1 has deviation in (r(p_i),epsilon_i]. Its deviation is greater than 4 epsilon_(i+1), and every subsequent witness has deviation at most epsilon_(i+1). Thus all witnesses are distinct and their deviations are pairwise separated by at least delta=epsilon_L, where L is the number of calls used. They occur in the head of length p_*=ceil(C/delta). Keep this head length and the reference tail-width conditions; in particular do not replace the width test by the witness count.

## 2. Binary: two near-unit A witnesses suffice

Take L=C+2. At most C witnesses have positive signed deviation. Every remaining witness is either a native short ratio in [7/8,1) (A), or a native long ratio in [15/8,2) (M). Both survive the reference mesh unchanged. If there is any M witness, the M-rich proof in section 5 of the explicit binary note is unchanged. Otherwise there are at least two separated A witnesses, each of deficit at least delta. Put tau=delta^2/100 as before.

Write gamma_i=2/a_i-2 for the A weights, ell_i=a_i gamma_i=2(1-a_i), S=sum gamma_i and b=sum ell_i. Both witnesses have gamma_i>=2 delta and gamma_i<=2/7. We retain the reference global bound S<=4C, the mesh and slow chain, and all slot/charge estimates.

For S<=1+tau, the original A-rich argument only needs two witnesses: S-b>=2 delta^2. In increasing ratio order each prefix length is at most a_i-delta^2: a prefix missing one witness loses at least 2 delta of weight, and a prefix containing both loses at least 2 delta^2 from their weighted spread. Thus the original disjoint and spare-root branches, including the slow-suffix order and first-wait margins, apply without modification.

For S>1+tau, choose r=floor(S-tau)>=1 largest weights as roots, and distribute the remaining weights into 3r lists by the lightest-list rule. If nothing remains all loads are zero. Otherwise let D be the largest remaining weight. The reference greedy estimate bounds every list load by

    (S+(2r-1)D)/(3r).

There are two cases.

* D<=1/2: since S<r+1+tau, this bound is less than (2r+1/2+tau)/(3r), which is at most 1-delta/(6r) (r>=1, delta<=1/8).
* D>1/2: each witness has weight at most 2/7< D, so neither is among the roots or a largest remaining weight. In particular S >= (r+1)D+2 delta. It follows that D <= 1-(2 delta-tau)/(r+1). Substitution into the greedy bound gives at most 1-delta/(6r), just as in the reference proof, using (2r-1)/(r+1)>=1/2 and tau<=delta/4.

This replaces the only use of the original requirement for more than r+1 witnesses. The gain above the retained slow suffix is still at least S-r>=tau. The same rooted load bound, disjoint prefix margin, true reciprocal correction, charge/slot inventories, and spacing hypotheses are available. Therefore sections 6–7 of the reference binary note apply, as do the anchored-spacing, sparse amortization and source-credit refinements using those same margins. No new source or stationary word is required, and the positive/net-gain distinction for the three tests is unchanged.

This argument applies to all three binary tests for their own C, c, R and population parameter, not just to all-fast or positive-density subcases. The earlier assumption of many separated witnesses was sufficient but unnecessary: roots with large weights cannot consume the near-unit witnesses.

## 3. Single band: count carries only between near-unit witnesses

Retain the original inventory bound M=ceil(2(C+3)/c) on the total number of extra columns; do NOT reduce M in J, K, Q or any other slot/charge estimates. Its use in selecting a carry-free witness interval can be replaced separately.

Let j0 be the least nonnegative integer with 4^j0>=16(C+2). Set

    L_s'=j0+2C+4.

Keep the original epsilon_0=1 and its radius recursion. If no radius passes, select witnesses only from the final 2C+4 scales (indices j0,...,L_s'-1). Their deviations are at most 1/[16(C+2)]. At most C are slow, so at least C+4 are fast. Discard the fastest root if present and keep C+3 fast witnesses. They have pairwise separation at least delta=epsilon_(L_s') and deficit at least delta. This choice is possible for every head n>=p_*.

Use all trial-period definitions of section 3 of the explicit single-band note, including Delta=delta^2, the tightening e/h0, the seed interval, surrogate slow retagging, and the two appended links. In particular e<=Delta/[100000(C+1)]<=1/[16(C+2)], and the full trial-link deficit sum is at most C+e.

Let l_0<...<l_(C+2) be the witness indices in increasing trial-period order (not the original deviation order). Each trial period between l_0 and l_(C+2) is at least

    a_min = 1-1/[8(C+2)].

This follows from monotonicity and the witness upper deficit bound plus the common tightening. For the recurrence x_i=1+x_(i-1)-t_i a_i, rewrite it as

    (t_i-1)a_i = x_(i-1)-x_i+(1-a_i).

Summing over the entire step interval from l_0 to l_(C+2)-1 telescopes. Since 0<=x_i<1, and the trial deficit on this interval is at most C+e,

    a_min sum(t_i-1) <= sum((t_i-1)a_i) < C+1+e
                       < (C+2)a_min.

Here (C+2)a_min=C+2-1/8. Every t_i is at least one, so the integer number of extra columns on this interval is at most C+1. This holds for every admissible seed, including seeds at carry boundaries. Among its C+2 disjoint witness intervals at least one contains no carry. In that interval x_i=x_(i-1)+1-a_i>=delta and the reciprocal difference of the endpoints is at least delta. Hence its contribution to the original reciprocal carry identity is at least

    delta (1/a_(l_j)-1/a_(l_(j+1))) >= Delta.

This is exactly the estimate used to establish (A) in section 3. All subsequent seed selection, phase packing, strict waits, charge/suffix margins, and restoration requirements remain unchanged. In particular this proof does not require the fast tail to be nonresonant, to have small total deficit, or to contain no slow insertions. The C+1 local carry bound is not an estimate of the entire carry inventory.

For the actual single-band parameters c=1/50, the original number of calls is C+M+3=101C+303. The new L_s' is smaller for every integer C>=1. If using other parameters one can retain the old branch whenever its call count is smaller. Section 7 of the explicit single-band note, or its linear-filler alternative in adaptive_single_cutoff.md, now uses delta=epsilon_(L_s') and the shortened list of radius terms. All other constants retain their definitions.

## 4. Composed cutoff and adaptive use

Use the unchanged radius algorithms to obtain binary depths with L=C+2. The ordinary nonanchored formulas of the explicit binary note are nonincreasing under this change at fixed input parameters: the scale recursion is an identical initial segment of the old recursion, delta and tau are no smaller, the mesh denominator is no larger, zeta_0 and s are no smaller, and p_* and the maximum radius-inverse term are no larger. The same fixed-parameter comparison holds for the original or linear single-band formula with the shortened recursion; its full M, J and K stay fixed.

The anchored/adaptive variants also admit the shorter witness construction. Their derived constants should be recomputed, rather than assuming that every ratio of two improved quantities is monotone. In particular retain the original alternatives or compare complete expressions if seeking the smaller certified bound. The original binary tests accept the original (non-source-credit) certificates; this suffices for composition with the unchanged entry and exception-count proof.

As in [explicit_cutoff_audit.md](explicit_cutoff_audit.md), first obtain the two sparse depths, feed them into the sparse thresholds and A_*, use d_*=1/(10 A_*) for the populated exception-count test, and compute B from the existing formula. Independently compute the populated entry depth with its fixed parameters and derive A_ent. Use C=5000(B+1) in the shortened single-band radius recursion and V_lin(C) (or the original filler). Then

    a_0 <= max(A_ent, ceil(100 V_lin(C)/99)).

All changes are in the finite-profile coverage bounds; the dependency graph stays acyclic. For a particular prefix the binary witness search can stop as soon as it has one M witness or two separated A witnesses, and the single-band search can stop as soon as it has C+3 eligible nonroot near-unit fast witnesses (or C+4 before excluding the root). At an early stop use its current delta and retain the same p_* and tail-width conditions. The stated worst-case call counts give uniform termination without relying on such early stops.

This substantially shortens the nested radius recursion: later QE input dimensions depend on earlier output radii. It is NOT a numerical evaluation of A, a proof that the least stopping depth has decreased, or a claim of monotonicity across changed C or d_* inputs in the composed formula. In particular B may change; comparing the old and new global expressions requires evaluating them, or taking the minimum of independently valid expressions. The radius coefficient heights and the huge physical scales remain unevaluated. No independent reproof of the finite-profile or physical lifting theorems is supplied here.

## Regression

Run from the repository root:

    python3 -B 3-Visits/scripts/large_minimum/check_short_witness_recursion.py

The exact-rational checks exercise both rooted cases, the low-S disjoint prefix bound, and the telescoping local carry count. The local count is attained in equal-period examples; separated witness fixtures check the actual carry-free interval and its contribution. This is not QE, exhaustive profile coverage, or physical calendar replay.
