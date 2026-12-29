# A joint inverse-polynomial radius for the single-band test

Reviewed research proof, 30 December 2026. The nonintegral slow argument below is new. The full conclusion is conditional on the repository's fast and mixed certificate theorem, integral slow theorem, endpoint clauses and ordinary filling lemma. Dependencies checked at the [reviewed baseline](https://github.com/tonyfettes/pinwheel-scheduling/tree/857753ecd5d4d9df785d76951454b93f5f0b13c0/3-Visits/notes). This is a mathematical proof with finite regressions, without a formal verification.

## 1. Statement and scope

Use the [finite-prefix test](explicit_single_band_cutoff.md) with clipped ratios in $[1/50,100]$, sorted by nonincreasing absolute deviation from one, integral cap $C\ge1$ on total deviation and number of ratios above one, and prefix length $p\ge1$. A candidate at radius $r$ uses a head of length at most $p$, an open box on this head, ordinary tolerance $Z>r$, and physical threshold $L\le1/r$. The first omitted deviation, if present, must be below $Z$. The [validation rules](computable_large_minimum.md) check the whole expanded box even when the actual ratios have different signs of deviation from the central profile.

**Full prefix theorem.** Put $A=10^6(2p+C+1)$. A sufficient radius is
$$
                    r(p,C)=A^{-1920}.
$$
The exponent has no dependence on dimension, denominators or the mass. Section 5 also gives a more conservative $A^{-5760}$ proof that does not use transfer across one.

**Slow theorem.** For a slow head of $2\le n\le C$ ratios $1<\beta_i\le100$, put $B=10^6(n+C+1)$, $z=B^{-1}$ and $R=\sum_i 1/\beta_i$. The sufficient radius is $z^{510}$, with any omitted tail of next deviation less than $z^{500}$. This includes both sides of each integer. For at most one label use the deletion clause with no deletions. Trailing exact units may be omitted.

The [shared integral proof](slow_shared_radius.md) covers $\operatorname{dist}(R,\mathbb Z)\le z^{70}$ with radius $z^{240}$. A smaller requested radius preserves a passing candidate. It remains to cover
$$
 k=\lfloor R\rfloor,\qquad v=k+1-R,\qquad z^{70}\le v\le1-z^{70}.
 \tag{1}
$$
Both inequalities are inclusive. If a common bound for all lengths up to $C$ is desired, use $[10^6(2C+1)]^{-510}$ after applying the appropriate branch at the actual length. The old [movable-origin proof](../single_band/bounded_arbitrary_exceptions.md) gains roughly $v(1-w_1)$ when the largest rate $w_1$ approaches one. That gain alone has no uniform lower bound. We delay a near-unit block in **phase**, and use one ordinary donor. The proof allows a tightened rate above one, so it does not invoke any lattice result requiring every tightened rate to be below one.

## 2. A translated lattice with a prescribed charging cut

Sort rates in decreasing order $1\ge w_1\ge\cdots\ge w_n\ge1/100$ for construction and undo the permutation on output. Exact units are allowed in this section. Set
$$
 p_i=(1+z^{154})w_i,\quad \sigma=\sum_i p_i,\quad
 o=v-(\sigma-R)-\epsilon,\qquad z^{154}<\epsilon<2z^{154}.
$$
Here $0<o<1$, $\lfloor\sigma\rfloor=k$, and $v-o<z^{153}$. Write $a_0=o$, $a_i=\{o+\sum_{j\le i}p_j\}$. Then $a_n=1-\epsilon$ and the sum of the carries $\lfloor a_{i-1}+p_i\rfloor$ is $k$. Avoid zero phases by trying $n+1$ equally spaced interior choices of $\epsilon$. Each phase excludes at most one. A carry of two would also be valid in the telescoping identity.

Use the common charging cut
$$
                         y=v+z^{152}<1.
$$

* If $1-w_1\ge z^{74}$ leave every phase unchanged, $q_i=0$.
* Otherwise form the longest initial block $1,\ldots,b$ with successive gaps at most $z^{75}$. Set $q_i=z^{150}$ in this block and zero elsewhere.

In the second case, $1-w_i\le z^{74}+nz^{75}$ throughout the block. For $i\le b$,
$$
 \left|o+\sum_{j\le i}(p_j-1)-v\right|
 \le z^{153}+n(z^{74}+nz^{75}+z^{154})<z^{70}/4.
$$
The quantity before subtracting $v$ is already in $(0,1)$ by (1), so it equals $a_i$. Hence $z^{70}/2<a_i<1-z^{70}/2$. In particular $b<n$ by the last phase formula. This separation keeps every shifted phase strictly inside the unit interval. The carries used below are always computed from the original phases. In both cases $q_n=0$ and $0<a_i+q_i<1$.

Use the first three dates $(a_i+q_i+j)/p_i$ for $j=0,1,2$, clipping each at 3 and placing all clipped visits after every free rank. The first wait and both gaps are at most $1/p_i$ and have slack at least $z^{154}/2$ relative to $1/w_i$. The first-row count is at most $k$: at zero the full untranslated lattice count in $(0,1]$ is the telescoping sum of the carries, and delaying positive dates cannot increase it.

### Window bound

For $0<s<2$ use the full lattices to bound the selected visits in $(s,s+1]$. Clipping at 3 never adds a point to such a window. In fact, putting $c_i=\lfloor a_{i-1}+p_i\rfloor$, lattice $i$ contributes exactly
$
 \lfloor (s+1)p_i-a_i-q_i\rfloor-\lfloor sp_i-a_i-q_i\rfloor
 =c_i+\lfloor sp_i-a_{i-1}-q_i\rfloor-\lfloor sp_i-a_i-q_i\rfloor .
$
The left-open, right-closed convention makes this valid even at a lattice point. Substituting $a_i=a_{i-1}+p_i-\lfloor a_{i-1}+p_i\rfloor$ yields the upper bound
$$
 k+\lfloor sp_1-o-q_1\rfloor-\lfloor sp_n-a_n\rfloor
 +\sum_{i<n}\big(\lfloor sp_{i+1}-a_i-q_{i+1}\rfloor
             -\lfloor sp_i-a_i-q_i\rfloor\big). \tag{2}
$$
Here (2) counts the full lattices exactly, including unselected dates. At $s=0$ with all shifts zero the difference terms vanish and both outer floors equal $-1$, proving the first-row count used above. The last floor outside the sum is at least $-1$. Within a constant-shift block all differences are nonpositive. At the only possible boundary $i=b$:

* For $s<z^{70}/2$, both floors are $-1$. Indeed $a_b>3z^{70}/4$ by the stronger estimate above and $a_b+q_b<1$.
* For $s\ge z^{70}/2$, $s(p_b-p_{b+1})>z^{145}/2>z^{150}$. The rate gap pays for the entire phase jump.

For the first floor we have the strict margin
$$
                        o+q_1-yp_1>z^{151}. \tag{3}
$$
The exact difference is $v(1-w_1)+q_1-(v-o)-z^{152}w_1-yz^{154}w_1$. In the untranslated case the gain $v(1-w_1)\ge z^{144}$ pays for $z^{152}$, the origin loss below $z^{153}$ and the tightening cost at most $z^{154}$. In the translated case the phase increment $z^{150}$ pays for these losses even if $w_1=1$.

Let $M_1(t),M_2(t)$ count appointments in windows starting at $t,1+t$ on open runs $0<t<1$. Write $I_y=\mathbf1_{t>y}$. Then
$$
           M_1(t)\le k+I_y,\qquad M_2(t)\le k+1+I_y. \tag{4}
$$
For $t<y$, (3) bounds the first floor by $-1$ and, with $s=1+t$, by zero since $p_1\le1+z^{154}$. For $t>y$, use $o+q_1>z^{70}/2$ to bound it by zero and one respectively. The second assertion requires $2p_1-o-q_1<2$, which follows even for $p_1>1$. At a cut use the value on the following open run, equivalently the right limit with indicator $\mathbf1_{t\ge y}$. No free rank is placed at the cut itself. Thus (4) does not assume that an extra unit step always changes a floor by at most one.

## 3. Donor, charges and physical lifting

Let $M=N-n$ be the ordinary population. Reserve one label for days 1 and 2 and the first position after the free part of row one, before head visits exactly at time one. Each row contains $M-1$ free ranks. The donor's last gap is at most $M+k$ since at most $k$ head visits precede it. The last free first occurs by $M+k+1$. Same-rank base gaps are $M,M-1$, so (4) bounds both returns by $M+k+I_y$ before changes in local rank. No second donor is needed: the guard can be one above the low charge.

Relative to $N$ choose charges $k-n+I_y$ and guard $\ell=k+1-n$. These are adjacent, the final charge is $\ell$, and the borrowed donor satisfies the exact integer slot rule. The head budget $P=R-n$ has margins
$$
 P-\int_0^1(k-n+I_y)\,dt=y-v=z^{152},
 \qquad P-(\ell-1)=1-v\ge z^{70}.
$$
Include the charging cut and all fractional event phases, sharing equal cuts and fixing row boundaries. Map the $d$ distinct interior cuts in order to $(1-(d+1)z^{159})x_i+i z^{159}$. Since $d+1\le3n+2<B$, each moves by less than $z^{158}$, separation is at least $z^{159}$ and the combinatorial comparisons persist. Wait slack after packing exceeds $z^{155}$ and the mean margin exceeds $z^{153}$.

Apply the [quantitative filling lemma](../quantitative/quantitative_single_fill.md) with
$$
 J=20(n+2),\quad K_{cap}=C+2J+10,\quad
 \lambda=\eta=z^{161},\quad h=z^{156},\quad Z=z^{500},\quad L=B^{505}.
$$
Here $h$ is the open head box half-width in ratio coordinates. The inventory includes all $3n+3$ fixed visits, at most $3n+2$ runs, and the donor. Both $J$ and $K_{cap}$ are below $B$. Expansion by $C/L$ costs less than $h$. On the expanded box each wait loses at most $2h$ and the budget loses at most $2nh/(1/50)^2<z^{154}$. The stated margins survive. The filling factor $F=10^9(K_{cap}+1)^4/(\eta^2\lambda)$ is below $B^{490}$, whence
$$
 F(J+1)(Z+(C+2)/L)<1,\qquad F(J+1)^3<L.
$$
More explicitly, $2F(J+1)Z<2B^{-9}<1$ and $2F(J+1)(C+2)<2B^{492}<L$, so both separate width tests in (5) of the reference validation hold. These cover $W\le NZ+C+2$ and the physical size test. Free cuts admit rational approximation respecting shared phases and all strict margins. Finally $Z>z^{510}$ and $L<z^{-510}$. This proves the nonintegral branch.

## 4. The full prefix by reflecting tiny fast deviations

Write $z=1/A$ for this section. For $p=1$ use type 2 directly. For $p\ge2$ use the [fast and mixed prefix theorem](polynomial_fast_radius.md), Sections 1–4, with its enlarged scale $B_f=A^8$. That theorem explicitly allows increasing its scale. If any ratio is at most $1-B_f^{-20}$ it provides the desired $B_f^{-240}=A^{-1920}$ candidate. We do not invoke its Section 5 compactness search.

Otherwise all deficits below one are less than $z^{160}$. For the actual sorted ratios $\alpha_i$ form the auxiliary list
$$
       \beta_i=1+\max(|\alpha_i-1|,z^{161}).
$$
Its deviations are still nonincreasing (keep the original indices when the floor creates ties), its ratios lie in $(1,100]$, and $|\alpha_i-\beta_i|\le 2z^{160}+z^{161}$. Use slow length $n=p$ with auxiliary cap $C'=C+p$. This covers both the total deviation ($\le C+pz^{161}$) and the positive count. The slow parameter $10^6(n+C'+1)$ is exactly $A$.

Transfer the **certificate**, without assuming a feasible physical schedule for the auxiliary data. In particular, the carry or integer-mass test need not still hold at $\alpha$. These tests select words. The validation inequalities then cover the whole box. For a strict head interval of half-width $h$ about $\beta_i$, choose rational endpoints between distances $h/2$ and $h$ on the two respective sides, intersecting the expanded closure with $[1/50,100]$ as in the reference. This narrower box still contains $\alpha_i$ since $2z^{160}+z^{161}<h/2$ for either width below. The expanded box with cap $C$ is contained in the one checked with $C'$. There are three possibilities.

1. In the nonintegral branch the full head box has half-width $z^{156}$, strictly larger than every movement. The actual input lies in it. The same box and cut order apply, with no second perturbation charge. The actual expansion $C/L$ is bounded by $C'/L$.
2. In the integral branch, a strict full-head construction in the shared proof uses half-width $z^{77}$, also sufficient. Its $Z=z^{230}$ and $L=A^{235}$ satisfy the desired inequalities.
3. If the integral construction uses an endpoint clause, take the actual retained length $j$ from that construction. Type 2 has $j=0$. Type 3 has even $0<j\le p$, including $j=p$ when there is no omitted tail. The retained ratios, if any, are near two and all omitted ratios are near one. A near-two ratio cannot have arisen from a tiny fast deficit or the floor, so it is unchanged. For $j<p$, the actual next deviation is bounded by the auxiliary one. For $j=p$, the next-deviation test is vacuous. The exact type-2 or type-3 test therefore still passes. More explicitly, type 3 allows head deviation from two below $1/[4\cdot10^{11}(C'+2p+15)^2]$ and tail below twice that width. The actual near-half error is at most $5z^{12}$ and the tail is below $2z^{40}$. Type 2 on an empty head uses tolerance $1/1000$. Use the endpoint thresholds of the [reference clauses](single_band_radius_without_qe.md), reducing the cap to $C$ if needed.

The auxiliary cap does not change the original discrete inventory. A strict slow word uses $J=20(p+2)$ and $K_{cap}=C+p+2J+10$, within $J_p,K_p$ of the original test. The endpoint alternatives use the original indices in their original order. This proves the joint bound without requiring that a black-box radius in the tail parameter also control head box widths.

## 5. A second composition using a literal prefix

For a transfer-free fallback, set $B_f=A^{24}$. The fast theorem gives radius $A^{-5760}$ if a deficit reaches $B_f^{-20}=A^{-480}$. To ensure a tail below $A^{-500}$ we use its **stronger residual conclusion** in Section 2: after a failure of the constructive cases every fast deficit is below $B_f^{-21}=A^{-504}$. Retain exactly the initial segment with deviations greater than $A^{-502}$. It contains only slow entries and has length $n\le C$. If empty use type 2. Otherwise the slow theorem at $B=10^6(n+C+1)\le A$ gives a tolerance of at least $B^{-500}$ for an external tail, and the new omitted deviation is at most $A^{-502}$. A shorter internal head keeps its already checked next deviation. This proves the alternate bound using only the residual statement and the slow tail tolerance.

## 6. What the radius changes

In the finite-prefix recursion in [Section 2 of the cutoff note](explicit_single_band_cutoff.md), take $p_i=\lceil C/\epsilon_i\rceil$, $\epsilon_0=1$. Since $p_i\ge C/\epsilon_i$, the new radius is below $\epsilon_i$. The next step can be written directly as
$$
 \epsilon_{i+1}=\frac{1}{4[10^6(2p_i+C+1)]^{1920}}.
$$
This eliminates the single-band finite-dimensional radius search from that recursion, conditional on the cited theorems. Iteration still gives very large scales. The result gives neither a polynomial global minimum-deadline cutoff nor a proof that the unrestricted density threshold is one.

## Checks

From the repository root run `python3 -B 3-Visits/scripts/large_minimum/check_single_band_radius.py` without optimization. The checker imports the sibling integral regression for endpoint and strict transfer cases. It compares (2) with direct enumeration of full lattice dates on every run and counts both selected windows directly at all open runs before packing, then reconstructs compressed integer rows after packing. It checks every label's waits at the smaller expanded-box endpoints and both margins at the larger ones. The 609 exact cases check 12,220 full windows and include 280 translated blocks, 266 with a tightened rate above one and 18 reflected mixed prefixes. These counts overlap. A further 20 integral transfer cases cover both strict donor calendars, empty heads and partial or full twice-period heads. Endpoint tests check the branch conditions without reproducing the endpoint scheduling algorithms. The maximum translated block length is 19. The previous shared-radius regression (1,497 profiles), fast-prefix regression and explicit single-band slot tests were also rerun at the linked baseline. The script checks the new slow branch and sample transfer inequalities. The earlier endpoint, fast, integral and allocation proofs remain mathematical dependencies.
