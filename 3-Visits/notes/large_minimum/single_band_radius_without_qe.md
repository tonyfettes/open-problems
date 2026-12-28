# A single-band radius from finite linear programs and integer heights

Reviewed 29 December 2026. Baseline [f21a1bb](https://github.com/tonyfettes/open-problems/commit/f21a1bb7d902bcde913059fddc73a13c7533f166).

**Claim, conditional on the existing finite-profile, endpoint and lifting results.** The fixed-prefix radius in [Section 1 of the single-band reduction](explicit_single_band_cutoff.md) can be obtained without general real quantifier elimination or an unbounded search for a covering depth. Use the same four families as the [reference tests](computable_large_minimum.md). The only nonlinear height estimate needed is [the binary note, Section 4](binary_radius_without_qe.md). This gives a sufficient radius, not the largest one.

## 1. Target and an important distinction between two widths

Fix the prefix size $p$, $c=1/50$, $R=100$, $C=5000(B+1)$ and the discrete inventory bounds $J_p,K_p$ of the single-band reduction. For a head of length $n\le p$ let $b$ be the next deviation, set to zero if $n=p$. The tests below use open conditions in the ratios and in $r$. Each passing clause for $0<r\le1$ supplies a candidate with $Z>r$, $b<Z$ and $L<1/r$. At $r=0$ we only evaluate the polynomial comparisons. We never set a physical size to infinity.

Throughout, take $L_0$ to include $n+2$ and all listed lower bounds. Use the guard $2rL_0<1$. Then $L=\lceil L_0\rceil\le2L_0<1/r$ works. Any extra finite lower bound from a fixed word may be included in the maximum. The strict guards allow taking a real threshold strictly between $L_0$ and $1/r$ as well.

The head box half-width $v$ controls the reciprocal error. The ordinary tail tolerance $Z$ controls filling. **Keep $Z$ positive at $r=0$.** Setting $Z=2r$ destroys strict coverage there. Intersect the expanded closed head intervals with $[c,R]$ as in the reference. On the admissible domain an expansion by $C/L$ costs at most $v$ if $L_0\ge C/v$.

## 2. Type 1, strict three-row words

Fix the ordered word, integer guard $\ell$, charge bounds $g_j$, $J,K$ and all discrete checks of the [filling lemma](../quantitative/quantitative_single_fill.md). Identify common cuts. Retain exact borrowed waits of one only by the common-cut slot-count rule. Count same-rank returns, idle slots and last first dates as in the reference, independently of the cut values. The program below is only for ordinary strict words, not pinned endpoint branches.

At the input head $\alpha$ put $P=\sum_{i\le n}(1/\alpha_i-1)$. Maximize $s$ over cuts $0=x_0\le\dots\le x_h=1$, $0\le s\le1/10$, with

* $x_j-x_{j-1}\ge s/(J+1)$,
* each head wait $w\le\alpha_i-s/(J+1)$, and each strictly checked borrowed wait $w\le 1-s/(J+1)$,
* $P\ge\sum_j (x_j-x_{j-1})g_j+s$ and $P\ge\ell-1+s$.

After the word is fixed all waits are affine. A strict certificate at a finite-support point supplies a positive feasible $s$. The bounded polytope has a maximizing vertex. Enumerate nonsingular bases with constant rational matrices. A basis gives rational functions of the ratios, with positive denominators after constant sign normalization. No test of weak basis feasibility is used in the final open clauses.

For each candidate require $0<s<1/4$. Retest all three displayed groups strictly with $s/2$ in place of $s$ (the auxiliary cap $1/10$ is not retested on $s$). The final filling margins are $\eta=\lambda=s/4<1/10$. Put

$$v=\frac{s c^2}{32(n+1)(J+1)},\quad
F=\frac{10^9(K+1)^4}{(s/4)^3},\quad
Z=\frac{1}{4F(J+1)},$$

$$L_0=\max\{n+2,C/v,2F(J+1)(C+2),F(J+1)^3\}.$$

Use open intervals of radius $v$ around the input head. Test $b<Z$, $r<Z$, $2rL_0<1$. For each expanded head the movement is at most $2v$. The loss in any head slack is at most $2v<s/[4(J+1)]$ and the loss in either budget inequality is at most $2nv/c^2<s/4$, since reciprocal is $1/c^2$-Lipschitz on the clipped interval. Thus even after expansion the advertised margins hold. The width and size bounds imply (5) of the reference because $W\le NZ+C+2$. Taking a smaller box or approximating free cuts rationally with all shared coordinates identified is allowed by the strict slack.

For polynomial conversion, never divide by an unchecked symbolic $s$. Write $A=64\cdot10^9(K+1)^4$, so $F=A/s^3$ and $Z=s^3/[4A(J+1)]$. For example the $C/v$ test becomes $2rC<v$ and the last size guard becomes $2rA(J+1)^3<s^3$. Impose these alongside $s>0$ and clear only the positive input denominators. This defines polynomials on the entire ambient cube even where a candidate fails.

## 3. Types 2 and 3, elementary endpoint clauses

**Deletion.** Retain at most one head and enumerate deleted indices. Set $Z=1/1000$ and

$$L_0=\max\{n+2,(n+200(2C+6))/(1-400Z)\}.$$

Test $b<Z$, $r<Z$, $2rL_0<1$ and $\alpha_i>3+2Cr$ for every deleted index. Here use $L=1/(2r)$, allowed by the real-threshold formulation. Then $C/L=2Cr$, so all deleted indices admit small open intervals whose expanded lower endpoints exceed three. The remaining head has no restriction. The bound gives $L-n\ge200(2ZL+2C+6)$. At zero this clause covers every applicable center, including the empty head. If an integer is desired use $\lceil1/(2r)\rceil$, which still satisfies $L\le1/r$ under the size guard. This choice of L supersedes the default in Section 1.

**Twice-period.** For positive even $n$, put $Q=C+2n+15$, $a=1/(10^{11}Q^2)$. Test $|\alpha_i-2|<a/4$ for the head, $Z=a/2$, $b<Z$, $r<Z$, and the size guard with $L_0=\max(n+2,10^{12}Q^4,4C/a)$. Give every head index the interval $(2-a/2,2+a/2)$. Even its expanded closure stays within $3a/4$ of two. The integer alternatives are those of the [two-period proof](../quantitative/quantitative_single_finite.md).

## 4. Type 4, pure fast resonance

For $2\le n\le p$ enumerate partitions and assignments to distinct centers $a_i=m_j/k_j$ with $m_j<k_j\le2m_j$ and group sizes $m_j$. This is a finite list of rational vectors. Use only configurations supported by the [resonant-grid result](../quantitative/quantitative_single_resonant_fast.md). Its construction for several groups uses a nonactive boundary group above one half. For one group distinguish the half-period case, the one-extra-column case above one half and the remaining boundary case.

### 4.1 A finite list with explicit rational coordinates

We only need one valid neighborhood per required center, not all legal grid geometries. Group equal ratios together, keeping their full multiplicities (do not reduce the pair of integers). The zero-surplus classification in the reference gives $m_j/a_j=k_j$ integral, hence the displayed range. If a ratio occurs in several such groups, adding their numerators and denominators preserves it. Sort the distinct ratios increasingly. Enumerate their positive multiplicities summing to $n$, denominators in the stated ranges and assignments to the head. This includes all permutations of equal-deviation ties. The case $n=1$ belongs to type 2.

Write $g$ for the number of groups, $k=\sum k_j$, $q=k-n$, $h=N-n$ and $D=h+k$. Group one is active. For $g>1$ take the last group as boundary. It has ratio strictly above one half. For $g=1$ use the following exhaustive split:

* $k=2n$: use both half-period words below.
* $k=n+1$: use the frame in Section 4.3.
* $n+2\le k<2n$: the sole group is active and boundary.

For every grid word put

$$H=(g+1)\operatorname{lcm}_j k_j,\qquad
\epsilon=\frac1{1000(n+1)H}.$$

Use origin $1/k_j$ for a boundary group and $j/H$ (one-based) otherwise. The latter lies strictly between zero and $1/k_j$. Distinct groups have disjoint phases because the scaled phases modulo $g+1$ have distinct residues (zero for the boundary). The active origin plus its ratio is strictly below one, including the single boundary case where $k\ge n+2$. In the pinned half word this follows from $n\ge2$.

With group ratio $a=m_j/k_j$, take the original triples $f,f+a,f+2a$ for $f=o_j+i/k_j$, $0\le i<m_j$. Retire residue zero of the active group on days 1–3. The boundary index at time one is $k_j-1$, between $m_j$ and $2m_j-1$ inclusive. If active, its residue is nonzero. Use the boundary triple $(1-a+\epsilon,1,1+a-\epsilon)$ for $a>1/2$. Its first slack is $2a-1-\epsilon>0$. Use $(f-\epsilon,f+a-2\epsilon,f+2a-3\epsilon)$ on all other surviving triples except the pinned triple below. Since $f\le a$, these waits have strict slack. Unperturbed nonintegral dates are at least $1/H$ away from the row ends, so none crosses an end. An original date at two may move to just below two. Sort the **final** dates and merge equal cuts across rows. Reserve separate one-sided protection at zero and one.

Around every distinct original fractional phase and both ends take a closed interval of radius $4\epsilon$ clipped to the row. Distinct centers are separated by at least $1/H$ and there are at most $k+2\le2n+2$ centers. The intervals are disjoint and their total length is below $1/4$. They contain every moved phase, including those approaching one from below. Add their boundaries and all final phases to the cuts. For a free rank at a cut-free phase, its two intervening head counts are counts in successive unit windows. Off protection, each full grid contributes at most $k_j$ and the active grid at most $k_j-1$ by removal of a residue of spacing $a<1$ from its two-sided extension. The initial three visits precede all free ranks. Inside protection use the baseline immediately to its left, allowing at most one additional point at the upper end. At zero use the right baseline and allow one at the lower end. This is the two-window estimate in the reference, with phase disjointness verified above. The charges are $q-1,q$ since the ordinary row has $h$ ranks. Their mean is below $q-3/4$. The boundary appointment comes immediately after the final ordinary first, with $k$ head visits before that final rank (retirement adds one and the boundary defers one). Thus $\ell=q$ works.

### 4.2 Sole half group, three exhaustive physical branches

1. If an ordinary deadline is at least $D+1$, take no boundary. The interior origin gives $k+1$ head visits before the last ordinary first. Reserve the qualifying label in the last rank of all rows. Its first date is $D+1$, its returns are at most $D$, and the preceding free first is by $D$. Converting the reserved rank into fixed slots leaves free return counts unchanged.
2. Otherwise, if $2e_*\ge D+1$ for some head label, take the boundary origin and assign it residue $n-1$. Replace its dates by $(1/2,1,3/2-\epsilon)$ in row units. This label is distinct from the retired one. For $u$ preceding fixed slots set the common cumulative rank at the midpoint on **all three rows** to $s=\lfloor(D+1)/2\rfloor-u-1$. Since $0\le u\le3n$ and $D=h+2n$, the change from $\lfloor h/2\rfloor$ is at most $5(n+1)$. The filling lemma permits this for $J\ge10(n+1)$ and the size bound preserves adjacent cuts. The first two dates are $\lfloor(D+1)/2\rfloor,D+1$, so both waits fit $e_*$ for either parity. Only the last gap needs continuous slack. The date at one remains the first appointment after all ordinary first visits.
3. Otherwise $d\le D$ on ordinary labels and $2e_i\le D$ on the head. Density is at least $(h+2n)/D=1$. Feasibility of the density bound forces equality termwise, including even $D$. The periodic construction uses $n$ disjoint antipodal pairs and the remaining $h$ phases. Keep each task's first three visits.

### 4.3 Sole one-extra-column group

Use the reference frame with $\delta=1/(n+1)$, $e=\delta/100$, $x_i=\delta/2+e+i(\delta+e/n)$ for $0\le i\le n-1$, and $y=1-\delta/2-e$. Then $0<x_0<x_{n-1}<y<1$. Retire one head on days 1–3. The successive row lists of remaining head phases are

$$ (x_1,\ldots,x_{n-1}),\quad (x_0,\ldots,x_{n-2},y),\quad (x_0,\ldots,x_{n-3}). $$

The last list is empty for $n=2$. Task $i$ uses $x_i$, then $1+x_{i-1}$, then $2+x_{i-2}$ except task one finishes at $1+y$. Direct subtraction gives slack at least $e/n$ relative to $1-\delta$.

Invoke the reference maximum-deadline branch if all deadlines are at most $N+1$. Otherwise reserve an ordinary $P$ with deadline at least $N+2$ (all expanded head ratios stay below one). Take two more ordinary labels $C_1,C_2$ of deadline at least $N+1$ from the filling pool. With $M=N-n-3$ free slots per row, the first row ends at $3+M+n-1=N-1$. Insert $C_1,C_2,P$, then row two ends at $N+2+M+n=2N-1$. Insert $P,C_1,C_2$, then row three ends at $2N+2+M+n-2=3N-3$. Finish with $P,C_1,C_2$. These give exactly the reference dates. At any free phase the second head prefix count exceeds the first by at most one since $x_{n-1}<y$, and the third never exceeds the second. The two free gaps are thus at most $(N-1)+1$ and $N+0$. Use charge zero and $\ell=1$. Both budget margins at the center are one.

### 4.4 Uniform neighborhood

Each construction has at most $3n$ head appointments, nine borrowed slots and at most $2(k+2)$ protective boundaries in addition to the final phases and endpoints. The original $J_p,K_p$ accommodate these counts, the midpoint condition and $K\ge\max(C,q+2,2)$. This finite construction uses no search over rational origins or perturbations.

**One neighborhood per center.** Take common $J,K$ valid for the words as in the inventory audit. Fix $\eta=1/10$ and rational $0<\lambda\le1/100$ below one tenth of every positive cut separation and strictly checked head slack in these words (e.g. use one twentieth of their minimum, capped at $1/100$). With $a=(a_i)$ let

$$v=\min\left(\lambda/8,\min_i(1-a_i)/4, c^2/[100(n+1)]\right).$$

Set $F=10^9(K+1)^4/(\eta^2\lambda)$ and use the same $Z,L_0$ as in Section 2 with these $F,v$. Test $|\alpha_i-a_i|<v$ and the three tail and size guards. The expanded intervals stay below one. Wait slack loses at most $2v$, and the budget differs from the exact integer $\sum_j k_j-n$ by at most $2nv/c^2<1/10$. This keeps both positive center budget margins (at least $1/2$) above $\eta$. Use identical intervals in the half-period branch so the selected physical label may depend on the instance. No equality of the true head ratios is assumed. Integer branch decisions are made by the original algorithm at physical size, never by checking a polynomial equality on the input cube.

## 5. Composition

For each sign cell add the strict violations of its weak domain constraints as accepting alternatives. Scale the $p$ ratios affinely from the unit cube and clear positive denominators. All the preceding guards give finite strict polynomial clauses. A finite-support input chooses the full nonunit head. Then $b=0$ and the finite-profile theorem gives at least one of the four constructions, so coverage holds at $r=0$. At every positive passing radius the selected clause supplies a validated candidate. In particular if the head ends at $p$, the unseen next deviation may equal $r$ because $Z>r$. If it ends earlier, its next deviation was explicitly tested.

Apply the integer height estimate in Section 4 of the binary note to these polynomials and take the minimum radius over the finite cells. This gives a rational $r(p)$ for the exact interface of the single-band reduction. Its shorter witness recursion, the separated-witness construction and the physical threshold formula can now use this radius without changing their hypotheses. The estimate is potentially much larger than a search-based threshold. No comparison of numerical cutoffs follows.

This argument is conditional on the inventory and original existence and lifting lemmas. It does not establish them independently. In particular it does not turn a word with an unverified integer endpoint rule into a usable certificate. The accompanying exact arithmetic checks in `check_single_radius.py` exercise the scalar transfers only.

Run from the repository root:

~~~sh
python3 -B 3-Visits/scripts/large_minimum/check_single_radius.py
python3 -B 3-Visits/scripts/large_minimum/check_resonant_radius.py
python3 -B 3-Visits/scripts/large_minimum/check_finite_resonant_fast.py
~~~

The second script checks every distinct grouped ratio multiset through nine head labels, with both perturbed half words, and additional frames through 50. It checks phase geometry, charges and midpoint bounds. The third replays selected physical calendars. These finite checks do not prove the universal claims.
