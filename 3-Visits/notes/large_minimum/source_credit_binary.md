# Source-credit populated binary lifting

Research refinement of [quantitative_binary_cuts.md](../quantitative/quantitative_binary_cuts.md) and [adaptive_binary_cutoff.md](adaptive_binary_cutoff.md). This reuses the integer word, guard, holder, matching and rank-sweep arguments of the former. Conditional on those constructions, a population-sized source credit replaces the uniform surplus assumption and separates the inverse phase margin from the thirtieth power. It gives a new *alternative* populated coverage predicate; it does not assert that the original predicate terminates sooner, or evaluate a global numerical cutoff.

## 1. Lifting with source credit

Use the notation and all hypotheses of the quantitative binary cuts lemma concerning the integer deadlines, density, offset bounds, genuine populations, and legal word, except for its gain and size conditions. In particular $H=2h+\epsilon$, $m,r\ge d h$ with $d=\beta>0$, the true gain is $G=\sum H/e_i-J$, the delays are zero or one, their total length is $L_*$, and the phase separation and first-wait/return margins are at least $\lambda/n$ in row units. The resource counts (including $J$ and tail additions) are bounded by $n\ge1$. Assume

$$
 Q=\max(10,K,1/d),\qquad D=n(W+1)+n^2+1,\qquad
 h\ge Q^{30}D/\lambda. \tag{1}
$$

Assume also

$$
 G\ge-d/100,\qquad G-L_*\ge-d/8. \tag{2}
$$

Then the word has an integer completion if there is a genuine endpoint source, as defined in the cuts lemma. If $G>0$, this source exists automatically.

**Source selection.** The tangent inequality is
$$
 2\sum s_i+\tfrac12\sum z_i\ge\epsilon m+(H/2)G.
$$
Suppose $G>0$ and neither source exists. If a short has positive offset then every other short has negative integer offset; the long sum is at most $W$ in the absence of a long source. The tangent left side is at most $(5/2)W-2(m-1)<0$. If a long has positive offset, parity must be even, all other longs have negative integer offset, and the short sum is at most $W$. Since $b\ge2dh-n$, the left side is at most $(5/2)W-(b-1)/2<0$. Both contradictions follow from (1). With no positive offset the left side is nonpositive, also impossible. Thus use the short source at $k=1$ whenever available. Otherwise use the largest $k$ with $20k$ longs reaching offset $k$, or the genuine long fallback at $k=1$. As before $k\le K$.

In the long-source case absence of a short source implies $\sum s_i\le W$. Cap long offsets at $k$; fewer than $20(k+1)$ of them exceed $k$, including the fallback case. The capped long sum is at most $(2r+\epsilon)k$. The tangent inequality therefore gives
$$
 rk\ge\epsilon m+Gh-Q^3(W+1). \tag{3}
$$
Indeed the loss before this bound is at most $2W+10(k+1)W+k/2+1$. The last unit covers a negative parity correction $\epsilon G/2$ under (2).

**Guard supply and geometry.** Take $\delta=d/(32K)$ instead of the old $\min(\mu,d)/(32K)$. Capping positive offsets at $K$ loses at most $2KW$ in the tangent. If fewer than $\delta h$ genuine shorts are positive and fewer than $\delta h$ genuine longs are nonnegative, the capped tangent sum is at most
$$
 (5/2)K\delta h-(2dh-n-\delta h)/2.
$$
Even after adding back $2KW$ this contradicts the lower bound $-d(h+1)/100$ from (2). The positive short supply implies a short source when that guard pattern is selected. In the other pattern use $c=\lceil4K/d\rceil+1$ private donors as before.

All exchange, holder, guard and clipping bounds of the cuts construction now use $Q$, not $P$: they depend on $K,d^{-1},k,W,n$, and on the lower guard supply $\delta\ge1/(32Q^2)$, but not on $\lambda$ or on a positive lower bound for $G-L_*$. In particular:

* Each end block uses at most $Q^5(W+n+1)$ positions, each interior block at most $W+2$, and all fixed positions together at most $Q^5D$.
* The losses in the scalar inventory are bounded by $Q^{10}D$ as in the cuts lemma. Both genuine guard pools and the $X,Y$ exchanges are supplied by $h\ge Q^{30}D$.
* The rounded dates, including tail appointments, differ from their reference dates by at most $Q^6(W+n+1)$ days. The number of delayed free positions is at most $L_*h+4n+4k+4$.
* All free intervals between blocks retain at least $\lambda h/(2n)$ positions, since $\lambda h/n\ge Q^{30}(W+n+1)$. This also absorbs twice the rounding error. The original ordinary endpoint and tail inequalities need only $m\ge dh$, the guard blocks, and the zero-or-one delay constraint.

These are precisely the block estimates in the reference proof, with its displayed guard supply replaced as above. No claim is made here to independently reconstruct those integer words.

**Residual budget.** Use the original real scalar $w_i=2s_i$ and virtual scalar $w_i=z_i+k_0$, with $k_0=1$ for short source and $2k$ for long source, and their original delayed charges $c_i$. The same inventory gives
$$
 T\ge\epsilon m+Gh+k_0r-2Q^{10}D.
$$
For any set $A$ of the required delayed size, the short-source charge is at most $|A|+\epsilon m$, and the long-source charge is at most $2|A|$. The short-source residual is thus at least
$$
 (G-L_*)h+r-4Q^{10}D\ge(7d/8)h-4Q^{10}D.
$$
For the long source use (3) on one of its two copies of $rk$. The residual is at least
$$
 2(G-L_*)h+rk-4Q^{10}D\ge(3d/4)h-4Q^{10}D.
$$
The enlarged error includes both (3) and the delayed-rank rounding errors. By (1), $4Q^{10}D\le4h/Q^{20}<dh/16$. In either case the residual exceeds $ah$ with $a=d/4$. The source credit is the remaining copy of $r$ or $rk$; it does not need to be paid for out of the exceptional surplus.

Use the reference allocation between delayed and undelayed groups with $\theta=a/(32K)$ and $\omega=a\theta/16$. The caps and the implication $w_i>0\Rightarrow w_i-c_i\ge0$ are unchanged. Its exchange error $3W+3K+4$ is less than $\omega h$, and its sorted matching allocation gives each nonstationary free interval net at least
$$
 \omega\lambda h/(4n)-(3W+3K+4)>80(3K+2)(2W+2).
$$
For these comparisons use $\omega=d^2/(8192K)\ge1/(8192Q^3)$ and $\lambda h/n\ge Q^{30}(W+n+1)$. They pay for the same anisotropic rank sweep. This completes the refinement. It is essential that the source be a genuine one; (2) alone at $G=0$ is not a substitute for the source-free stationary theorem.

## 2. An enlarged populated coverage test

Use the original normalized profile, head length $j$, $u=10(j+1)$, charge $J$, clipped gain $P_0$ and delayed length $L$. Write $d=d_*$ and enlarge $Q$ to $\max(100,K,1/d)$. Keep every original branch of the populated test. Add the following branch, using the original charge inventory, retagging rules, strict separation and wait margins $2\lambda/u$, and the original margin range $1/T\le\lambda,\eta\le1/100$:

$$
 P_0>2\eta,\qquad P_0-L>-d/16,\qquad Z<\lambda/(100uQ^{30}). \tag{4}
$$

There is no $\eta$ in the width bound. This is again a finite semialgebraic test. Keep the physical-size formulas and offset restoration estimates from [ratio_independent_exception_bound.md](ratio_independent_exception_bound.md) (or the corresponding populated entry). These give $|G-P_0|<\min(1/(2T),d/16)$, actual phase and date margins $\lambda/u$, genuine populations $m,r\ge dh$, and $W\le g_0Z+C+D_0+K+12$, with $h\ge g_0/2$. Thus $G>0$, $G-L_*>-d/8$, and no additional source predicate on the normalized profile is necessary. Here $L_*=L$ is the reference delayed length, not the rounded count of affected ranks.

The width part of $Q^{30}[u(W+1)+u^2+1]/\lambda$ is below $g_0/100$ by (4). The fixed-day part is bounded by
$$
 (Q^{30}/\lambda)\{u(C+D_0+K+13)+u^2+1\}.
$$
To see that the original physical scale covers this additional inverse factor, let $S$ denote the sum inside the original bound $10^{16}S^6$; it includes $P_m^{30}$, $U=10(T+1)$ and the offset constants. Then $Q^{30}\le P_m^{30}\le S$, $1/\lambda\le T\le U\le S$, and the fixed-day part is at most $4S^4$. In particular (1) holds under the original scale. The rest of the entry reduction and finite-profile arguments are untouched.

For a head of strictly negative native deviations, with no retagging and exact native charge $J=\sum_{i\le j}2/t_i$, one can additionally replace $P_0>2\eta$ in (4) by $P_0>0$. Indeed $H=2g_0$ exactly and the negative clipped ratios are the actual normalized deadlines, hence $G=P_0$ exactly. The physical waits only improve when using $h=\lfloor g_0\rfloor$. This is a useful special branch, not a relaxation of gain restoration for arbitrary charges.

## 3. Consequence for separated-witness depth

Use the anchored word and notation from sections 3–4 of [adaptive_binary_cutoff.md](adaptive_binary_cutoff.md). It gives $P_0-L>\tau/2$, $\eta=\tau/8$, and $\lambda=s_a/4$ on untrimmed heads of length $n\ge p_a$ with nonzero tail. By $u\le20n$, the new predicate accepts whenever
$$
 n b_{n+1}<\varepsilon_{\rm lin},\qquad
 \varepsilon_{\rm lin}=\frac{s_a}{8000Q^{30}}.
$$
Since the enlarged test also retains the old branch, set
$$
 \varepsilon_{\rm pop}'=\max\left(\frac1{4000P_a^{30}},\frac{s_a}{8000Q^{30}}\right),
 \qquad
 D_{\rm pop}'=p_a\,2^{\lfloor2C/\varepsilon_{\rm pop}'\rfloor+1}.
$$
The same dyadic mass argument and the same depth conversion $T(D_{\rm pop}')$ prove acceptance of every prefix at that depth for the **enlarged** test. Early-radius and zero-tail cases still use the original branches; no extra QE is needed to define the bound. The sparse tests are unchanged.

When the inverse geometric scale dominates $P_a$, and the other constants are held fixed, the dependence of this dyadic exponent on $1/s_a$ is linear rather than a thirtieth power. The gain margin still controls restoration and the construction of $s_a$; this does not eliminate its effect entirely. If $Q$ dominates, the old branch can be better, hence the maximum above. Neither the actual old stopping depth nor the numerical global cutoff is compared here.

## 4. Direct native-deficit subcase without radius recursion

Here is a case in which the width is independent even of the total positive gain. Suppose every retained nonzero deviation is native negative, with short ratios $7/8\le\alpha<1$ (group A) and long ratios $7/4\le\alpha<2$ (group M), and $\sum_A(2/\alpha-2)\le1/2$. Put $y=1/32$, $s=d/32$, $\lambda=s/4$. Use disjoint A intervals of lengths $\ell_i=2(1-\alpha_i)$ beginning at $y$; give each A dates $x_i,1+(x_i+y_i)/2,2+y_i$ for its endpoints $y_i,x_i$. Each interval inserts at its left endpoint and cancels the reserved third-row X at its right endpoint. Each M uses middle phase $1/2$ and two tail visits. The A intervals end at most $y+1/2$; the initial return gaps equal $\alpha_i$, and all first waits have ample slack.

Separate the marked points by increasing rank shifts $s i/u$, breaking endpoint ties with cancellation before insertion. A return gap decreases by at least $s/u$, and the sum of disjoint interval lengths increases by at most $s$. All first waits and M waits retain their margins; distinct marks and endpoints have separation greater than $2\lambda/u$. Charge is exactly $2|A|+|M|$; thus for nonempty head $P_0>0$, and $P_0-L\ge-s>-d/16$, even if the unperturbed net gain is arbitrarily small. The exact-native branch of section 2 applies.

In particular if the *whole* profile is of this form (allowing zero deviations), with total A weight at most $1/2$, then no finite-radius or separated-witness recursion is needed: dyadic mass gives a passing head of length at most
$$
 D_{\rm nat}=2^{\lfloor 2C/\varepsilon_{\rm nat}\rfloor+1},
 \qquad \varepsilon_{\rm nat}=\lambda/(2000Q^{30}).
$$
Trim trailing zero deviations. The all-zero case is the original pure branch. If the usual populated count and physical-scale assumptions hold at a depth containing this head and the margin $\lambda$, the integer lift follows. This is a restricted subcase, not a bound for all native-deficit profiles; in particular it does not settle the fast near-integral-weight regime.

## Regression and limits

Run:

    python3 -B 3-Visits/scripts/large_minimum/check_source_credit.py

It tests exact rational budget inequalities for both source types (including nearly zero and negative net surplus), and constructs and checks native phase words including an instance with negative post-separation net gain, which fails the old positive-net-gain predicate. The regression is not an exhaustive profile cover, a physical ordinary-rank-sweep implementation, or a proof of the linked integer word constructions. The original tests and their cutoff statements remain available. The single-band adaptive depth question is still open; the next target is an analogous improvement of the single-band filler or more adaptive construction of the phase scale itself.
