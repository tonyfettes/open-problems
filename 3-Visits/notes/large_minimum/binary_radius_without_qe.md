# A finite obstruction to mixed folding and a binary radius without real QE

Research note, 28 December 2026. The folding obstruction is unconditional. The radius result takes the existing finite-support calendar lemmas as hypotheses. It gives an alternative to Section 1 of [explicit_binary_cutoff.md](explicit_binary_cutoff.md), including when used in [short_witness_recursion.md](short_witness_recursion.md). It does not certify the physical lifting arguments or give a practical global cutoff.

## 1. An obstruction even with real parent periods

Use the slowest-two or slowest-three rule of [Linear periods for real pinwheel schedules, Sections 3–4](https://github.com/dIHlHIb/linear-pinwheel-periods/blob/44e4c22ed74df4afe5d004a94d11da750208811c/paper.tex). To give the finite adaptation enough visits, assign a parent of arity k quota 3k and period D/k, where D is the smallest child deadline. Use the real-window rule until completion. In particular, for parent times s with s_0=0 one has

$$s_{i+h}-s_i\le \lceil hD/k\rceil,\qquad 0\le i<i+h\le 3k.$$

These constraints suffice for cyclic unfolding by taking h=k and using s_k≤D. The obstruction uses only h=k, even if the parent is allowed to burst. One can even allow the other tasks to finish without further obligations.

For every integer m≥2 take m−1 tasks of deadline m and two more with deadlines 2m−1 and 2m+2. The density is

$$1-\frac{m-2}{m(2m-1)(2m+2)}.$$

Let X be one native and U the ordered list of the other m−2 natives. With A and B in increasing deadline order, the following word is feasible (bars separate rows of m slots and the suffix).

$$ X X U \mid A X U \mid B A U \mid A B B .$$

X has gaps 1,m. U repeats at distance m. A occurs at m+1, 2m+2, 3m+1. B occurs at 2m+1, 3m+2, 3m+3.

**Pair, even with only two-step bounds.** Suppose s_2≤2m−1 and s_3≤s_1+2m−1. We first force s_1≤m. Otherwise the first m days contain only natives (delete idle slots first). Their m−1 first visits are compulsory, so one task has an extra visit and completes by 2m. Every other native has two visits by 2m. This requires 2(m−1)+1 native slots through 2m, leaving only one slot for the two parent visits, a contradiction.

Consequently s_3≤3m−1. By jm for j=1,2,3 at least j parent visits and j(m−1) native visits are due. Equality in capacity forces every native and the parent to occur exactly once in each row of m days. Native columns are nonincreasing. By summing columns, the missing column is nondecreasing. Hence s_3−s_1≥2m, a contradiction. This also rules out simply tightening both slow deadlines to 2m−1, since two tasks with that deadline have their first two combined visits by 2m−1 and their third by s_1+2m−1.

**Triple.** One native is folded with A,B. The parent needs three visits by m, while m−2 remaining natives each need one. This requires m+1 slots.

Thus neither choice is a total reduction at density one, even in a near-binary profile with deviations −1,+2 about 2m. The family falls in the already solvable tight-horizon case N(m)=m−1. It does not refute a reduction restricted to residual profiles, or one with changed child selection. Even the weaker parent keeping only k-step bounds fails here. A successful variant must retain more information, for example separate first deadlines for the children, or avoid this fold. Another independent issue is that the original parent of quota three alone would be short of visits.

## 2. A finite strict cover for each fixed prefix size p

Use exactly the three reference predicates, [half](../quantitative/quantitative_half_templates.md), [double](../quantitative/quantitative_double_templates.md) and [populated](ratio_independent_exception_bound.md). Assume their finite-support conclusions with strictly separated phases, strict deadlines, and equality alternatives, as in the termination arguments. For every finite prefix take the entire nonzero support and retag exact opposite centers. Thus the required width at r=0 is zero. This last property is essential.

Fix types and signs of deviations. Work on the full cube x in [0,1]^p, with ratios c+(R−c)x_i. For positive signs choose at most C indices and allow equality on both signs. Skip sign choices with too many positives. Admissibility within this cell is a conjunction of weak rational linear inequalities (signs, order, sum). Include each strict violation as a separate accepting alternative outside the domain. Zero deviations can always be assigned the negative sign. The components of Z are r, the next signed absolute deviation if present and both signs of each retagged displacement. Test every component against every required upper bound, never against an approximate maximum.

Enumerate the finite combinatorial data of the original tests, including the head, retaggings, legal words, alternatives and ordered cuts. Check the charge condition discretely. Identify shared phases and remove fixed coordinates. For each non-pure alternative make the following **sufficient** restriction.

1. Use one common positive number s for all margin parameters (lambda and beta, or lambda and eta, as applicable). Impose the original upper caps. For phase and deadline tests use the closed versions at s of the required inequalities, including the factor 1/u where prescribed. Include 0≤s and closed phase bounds. In positive branches involving a margin-dependent gain impose P≥2s or P−L≥2s. L is affine in the phases for the chosen order. Keep fixed gain thresholds and stationary tolerances for the final check. If any additional strict linear order is needed, give it slack s as well. Use both placements together when required.
2. Enumerate every nonsingular active basis of this bounded polytope, without yet testing feasibility. The coefficient matrix is constant rational. Each resulting phase and s is a rational function of x with positive common denominator after clearing constant signs, since the only nonconstant denominators are positive ratios. At the finite-support witness, a positive s is possible by shrinking margins, because stationary branches at that witness have exact zero gain. For a half-test equality replacement use the fixed 7/8 branch, or the early-only branch as specified. A vertex maximizing s therefore has s>0.
3. Substitute each basis candidate into the **original strict tests** with all margin parameters set to s/2. Require s/2>r and strict upper caps. The fixed gain thresholds are checked directly. Check stationary tolerances at s/2, including both sides of the absolute value. A maximum in the populated positive width bound becomes a conjunction of bounds for each term, e.g. Z<(s/2)^30/(100u) and the constant bounds. For the stationary width use its eighth-power expression. Pure alternatives only use their original open tests with the augmented Z. Retagging always requires the strict 2/5 test. Keep structural equalities by parameterization, not as open inequalities.

The auxiliary basis need not remain feasible off the witness. Only the substituted final tests matter. At the chosen witness the halving makes phase and gain constraints strict, all width upper bounds are positive, and stationary gain zero remains accepted. This explains why identifying the two margins here loses no *pointwise* coverage. It need not preserve arbitrary certificates at positive width.

After clearing positive denominators and rational constants we have a finite disjunction of conjunctions

$$\bigvee_a\bigwedge_j g_{aj}(x,r)>0,\qquad g_{aj}\in\mathbb Z[x,r].$$

It covers the whole cube at zero. On admissible points every accepted alternative at positive r implies the original Q_p(r) predicate. No test for exact equivalence at a given r is needed.

### Interface audit against main at 1b9330f

The transfer from the finite-support lemmas uses the following specific facts. Write $a=s/2$, $G=\sum_{i\in E}2/\alpha_i-J$. All listed tests are strict after substitution. Retain the original cap on $s$ (including the head-dependent cap in the double test), the discrete charge shift and both words when an opening is required.

| Calendar | Positive or fixed-gain branch | Equality and pure cases |
|---|---|---|
| Half | $G>2a$ or $G>7/8$ or the early-only $G>-1/200$, with the corresponding delay inventories | Empty layout has $Z<10^{-14}$. The gain-one replacement and the early-only layout use fixed thresholds. |
| Double | $G>2a$ | Stationary requires both $G$ and $-G$ below $a/(2\cdot10^5)$ and a second word of charge $J-1$. The pure test retains the open $10^{-45}$ neighborhoods of $2/3$ and width cutoff. |
| Populated | $G-L>2a$, with $L$ computed on the ordered delayed intervals | Stationary requires both signs of $G$ below $\rho(a)/4$, $Z<\rho(a)/100$ and the empty, early-only or opened alternative. |

Both non-pure sparse widths are tested against $a^2/[10^b(K+1)^2]$ with $b=9,12$ respectively. In populated placements the phase and wait margins are $2a/u$. A shared column uses one variable. Repeated tail dates at 3 have zero gaps and are not distinct phase locations. The stationary tolerance can shrink because the input theorem supplies **exactly** $G=0$ at the point in that branch. A merely approximate stationary certificate need not survive halving.

Discard identically false strict comparisons by dropping their clauses. In particular zero polynomials need no degree convention. A pure branch needs no auxiliary basis. The cube expansion by strict domain violations is performed separately for every permitted closed sign cell. On its boundary those violations are false. When the head ends at $p$, include zero as the next deviation. For a longer prefix with $b_{p+1}\le r(p)$, the augmented width dominates the actual width for this head and all shorter heads. Taking $T\ge\max(p,\lceil 1/r(p)\rceil)$ restores both original margin floors. No later change in the support has to preserve the same retagging decision outside the chosen head.

## 3. Small implementation option using rational boxes

Bisect every cube coordinate at each level h. At a box center y accept if some alternative has, for all its polynomials,

$$g(y,0)> 2^{-h-1}\deg(g)\|g\|_1.$$

Here the norm sums absolute coefficients and the degree is total. The right side bounds the change on the box by the mean value inequality. Once every box passes, keep the minimum positive certified slack b (left side minus right side) over one passing clause per box and all its comparisons, and take r=min(1,b/(2M)) with M=max(1,max_g deg(g) ||g||_1). The same inequalities then hold on those boxes at r. Termination follows from the positive minimum of the finite maximum of the clause minima on the cube. This gives a terminating search for a sufficient radius at fixed p. The next section removes even the unknown number of subdivisions.

## 4. An arithmetic bound with no search for a mesh or radius

Write z_+=max(z,0) and form the continuously differentiable function

$$F(x,r)=\sum_a\prod_j (g_{aj}(x,r)_+)^2.$$

For each clause let H_a=product_j max(1,||g_aj||_1)^2 and d_a=2 sum_j deg(g_aj). Put H=max(1,sum H_a), d=max(1,max d_a). On any choice of active clauses F is a polynomial with integer coefficients, degree ≤d and norm ≤H. At a zero of a factor, the entire term and its first derivatives vanish. Thus the active polynomial gives the true gradient even on interfaces. In particular |∂F/∂r|≤dH on the unit cube. The minimum μ of F(x,0) is positive.

Here is an elementary height bound, provided to make the arithmetic construction explicit. Put

$$q=d+1,\quad N=q^p,\quad B=(q+1)+p(q-1),\quad
W=((q+1)H+p)\max(1,(q+1)dH)^B,$$
$$J=N! (1+W)^N,\qquad r(p)=1/[4(q+1)(1+J)dH].$$

**Proof.** Minimize (q+1)F(x,0)+t sum_i x_i^{q+1} on the cube as t decreases to zero through positive numbers. Along a subsequence, the minimal face containing the minimizer in its relative interior and the active clauses are fixed (finitely many possibilities). On that face substitute the fixed zeros and ones and call the active polynomial f in l free coordinates. Its norm is ≤H. Let G=(q+1)f+t(sum_i x_i^{q+1}+b) where the sum now ranges over free coordinates and b counts fixed ones. The minimizing value tends to (q+1)μ by uniform convergence. Each free derivative vanishes, so at the minimizing points

$$ x_i^q=-t^{-1}\partial_i f.$$

Use the q^l monomials with exponents below q in each variable. For each such monomial w, expand Gw and repeatedly apply this replacement to any offending power using a fixed order. Total degree in x starts at most B and falls at every replacement. At each replacement the derivative norm is at most dH. Group terms by depth in the expansion tree, carrying finished terms unchanged. Multiplication by a Laurent monomial does not increase the coefficient norm. The final coefficient vector is a Laurent polynomial in t with integer coefficients and total coefficient norm ≤W, by the product norm inequality at each of at most B levels. No uniqueness of reduction is needed.

Arrange these vectors as rows of a matrix M(t). The column of monomial evaluations is nonzero (it includes 1) and is an eigenvector with eigenvalue G at every minimizing point of the subsequence. This also covers a zero-dimensional face by the single monomial 1. The characteristic polynomial det(YI−M(t)) is monic in Y with Laurent coefficients of total norm ≤J by determinant expansion. Take the coefficient of the lowest occurring power of t, a nonzero integer polynomial A(Y). Dividing by that power and passing to the subsequence limit gives A((q+1)μ)=0. After removing any factor Y^k, the constant has magnitude at least one, so a positive root has size at least 1/(1+J) by the triangle inequality. Therefore μ≥1/((q+1)(1+J)). The derivative bound gives F(x,r(p))≥3μ/4>0. This proves the claimed sufficient radius. □

Take the minimum over sign/type cells and required tests, or use common upper bounds d,H. The resulting positive rational radius works in the existing C+2 recursion and with the original tail domination rule. Use the certified depth itself in subsequent sufficient thresholds, without computing the first successful depth. The construction avoids a general real quantifier-elimination routine. It still enumerates bases and uses polynomial algebra. Its bound can be extremely pessimistic. It neither removes the distinct single-band radius problem nor improves the density threshold by itself.


Run [check_mixed_fold.py](../../scripts/large_minimum/check_mixed_fold.py) for the finite folding regressions. These checks concern Section 1 only.
