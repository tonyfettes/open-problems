# A polynomial radius for single-band prefixes with fast tasks

Conditional research result, 30 December 2026. Baseline [9b86292](https://github.com/tonyfettes/open-problems/tree/9b86292cf64fd86b3e716a715d657f2c4796ba38/3-Visits/notes). The references below are relative to that notes directory. This is a sufficient calendar construction, conditional on the existing word and filling lemmas. It does not estimate the minimum of a generic polynomial or require quantifier elimination.

## Statement

Use the clipped, sorted single-band domain of large_minimum/explicit_single_band_cutoff.md with $c=1/50$, $R=100$, prefix length $p\ge1$ and deviation cap $C\ge1$. Put

$$B=10^6(p+C+1),\qquad r=B^{-240}.$$

The candidate required in Section 1 there exists at radius $r$ in each of the following cases:

* all ratios are at most one,
* some ratio is at most $1-B^{-20}$, with arbitrary other ratios,
* all deviations are at most $B^{-16}$.

This is a bound for the original **calendar interface**, not for every polynomial encoding of a certificate. Constants are deliberately loose. No bound for every binary or single-band input is claimed.

Here is a stronger description of what remains. Either the construction works or all fast deficits are below $B^{-21}$ and some slow excess exceeds $B^{-16}$. In that case the slow prefix through excess $B^{-16}$ has length at most $C$. This alone does not show its tail passes the test at a radius polynomial in $C$.

## 1. A polynomial grid for fast resonance

Use the type-4 proof in large_minimum/single_band_radius_without_qe.md. Retain the boundary origin $1/k_j$ and replace the other origins by $j/B^3$ (one-based group numbers). Distinct unshifted phases modulo one, including zero, have circular distance at least $1/(4p^2)$ by cross multiplication. Shifting by at most $p/B^3$ keeps such phases separated by more than $B^{-3}$. Equal phases from different groups have different shifts, including shift zero for the boundary. Interior origins stay below $1/k_j$. Thus $B^{-3}$ is a common separation from other distinct phases and from the ends for interior points. This avoids taking an LCM.

Take $\epsilon=B^{-4}$ and protection radius $4\epsilon$. Inside a cluster the perturbed phases differ by integral multiples of $\epsilon$, including the two protective boundaries. Merge identical cuts. The separation of distinct cuts and every strictly checked head slack are at least $\epsilon$ by the reference triples (the boundary slack uses $2a-1\ge1/(2p)$ when $a>1/2$). The total protected length is at most $8(2p+2)\epsilon<1/4$. The separate one-extra-column frame has gaps and strict slacks at least $1/[100n(n+1)]$ for head size $n\ge2$. The integer branches and shared midpoint are unchanged.

Consequently one may use $J,K\le B$ by the actual linear counts, $\lambda=B^{-5},\eta=1/10$. In Section 4.4 of that note the open radius $v$ is at least $B^{-6}$ since $1-a\ge1/(2p)$. The displayed formula there gives $F\le B^{11}$, $Z\ge B^{-14}$ and $L_0\le B^{16}$. Thus a full head within $B^{-21}$ of its fast resonant vector and omitted tail at most $B^{-16}$ is covered. For zero or one retained label use type 2 instead, with no deletions.

## 2. The inverse carry estimate

If there is no fast ratio, skip to the residual test below. Otherwise take the full head (trailing exact units may instead be dropped). Apply Sections 3–6 of large_minimum/explicit_single_band_cutoff.md with $\Delta=B^{-50}$ and the same formulas for $\omega,\kappa,e,h_0,M$. The separated-witness assumption there was used to get (A). We replace that step. Choose a seed avoiding the two final carries and zero remainders by Section 4. Let $u_0$ be the true fastest ratio, $u_i$ the ordered **untightened** link surrogates including the appended ones, $a_i=u_i-e/h_0$ for $i\ge1$. Set $x_0=s$ and

$$t_i=\lfloor(1+x_{i-1})/a_i\rfloor,\quad x_i=1+x_{i-1}-t_i a_i.$$

Write $T=G_{trial}-x_m-e_0$ as in that note. If $T\ge\Delta$, the same loss estimates give (A), since $2e/c^2+C\kappa<0.1\Delta$. Use the strict word of the reference. This works for the current head without any condition on its length beyond having a root and the two appended links.

Suppose $T<\Delta$. The carry identity is a sum of nonnegative terms $x_i(1/a_i-1/a_{i+1})$, the nonnegative terminal term $x_m(1/a_m-1)$, and the root term. For the split root put $a_0=u_0$. Its term is

$$s(1/a_0-1/a_1)-(s-(1-a_0))/a_0.$$

The first summand is bounded below by $-2e/c^2$, even if the first two original ratios coincide. For the early root the term is $1/u_0-2-s/a_1\ge-16\omega-4\omega/c$. Thus in the early case $|u_0-1/2|<4\Delta$. In both cases each nonnegative jump contribution is below $2\Delta$.

Partition the sorted $u_i$, including root and appended units, just at gaps greater than $B^{-24}$. A block has diameter below $B^{-23}$. At each block end before the last block, $x_i<4B^{-26}$ by dividing by the reciprocal jump (at the split root the jump is at least half the original gap, and at the early root use $s\le2\omega$). The last block is within $B^{-23}$ of one.

For each other block of length $l$ let $a$ be its first untightened ratio. For a noninitial block sum the recurrence across it to get

$$|l-ka|\le 8B^{-26}+k(B^{-23}+e),\qquad k=\sum t_i.$$

For the initial block include a virtual first step. In the split case take its count one and use $s=1-u_0+O(2\omega)$, where the error is at most $2\omega$. In the early case take count two and use $|s-(1-2u_0)|<10\Delta$. Add at most $10\Delta$ to the displayed error. These formulas also apply to singleton root blocks. Every count sum is below $B$ since $t_i\le 4/c$. Therefore all members are within $B^{-21}$ of $l/k$. Here $k\ge l$ by construction. To rule out $k=l$, use the last member $a_{max}$ instead: $\sum t_i a_i\le l a_{max}<l(1-B^{-24})$, whereas telescoping gives at least $l-8B^{-26}-10\Delta$ including the virtual first step. Also $k\le2l$ because every original ratio is at least $1/2-4\Delta$ and $l/(2l+1)$ is separated from $1/2$ by at least $1/(4p+2)$. These are genuine fast resonant groups. Merge equal rational centers. If there is no such group, every fast deficit is below $B^{-23}$.

When no slow excess exceeds $B^{-16}$, the nonunit resonant groups, if any, are a prefix in deviation order because their deficits exceed $1/(2p)-B^{-21}$. Apply Section 1. If there are no groups and no large slow excess, the empty type-2 head works. If groups are absent and a large slow excess exists, leave the case open. Otherwise continue.

## 3. Near resonance with slow tasks

The following details extend the fast result to mixed heads. Use the full head again. Keep as slow insertions every $\beta>1+B^{-17}$. There is at least one. Write $R_s$ for their total rate and $w$ for their largest rate. Thus $1/100\le w<1-B^{-17}/2$. Replace the remaining near-unit coordinates by links centered at one. The resulting fast center list consists of the resonant groups followed by unit links and two borrowed units. The real input differs from this list by at most $B^{-17}$ per coordinate. The reciprocal budget error is below $B^{-15}$ by the Lipschitz bound. The symbol $a$ now denotes the smallest fast **center**, so $1/2\le a\le1-1/(2p)$.

Use the ordinary seed below unless $w>1-B^{-1}$ or $\operatorname{dist}(R_s,\mathbb Z)\le B^{-3}$. In those two cases use the shifted seed and reserve the label of rate $w$ as a slow guard. These are applications of the words in single_band/bounded_arbitrary_exceptions.md, with quantitative tolerances.

### Fast part

Choose $d\in[B^{-9},2B^{-9}]$. For the ordinary split seed use $s=1-a+d$, and for $a=1/2$ use the early seed $s=d$ with $e_0=1$. Otherwise $e_0=0$. For the shifted seed use $s=1-a-d$, $z=1-2d$ and the split pattern even at one half. Use every nonroot link at its center minus $B^{-16}$. All initial seed conditions and inherited gaps hold with slack exceeding $B^{-17}$ against actual deadlines. In particular the shifted root has gap $z-s=a-d$ and the first translated pair has the same gap. Avoid zero remainders by excluding the finitely many exceptional seed values. Subsequent remainders are piecewise translations in the seed.

For clarity, even a change in an internal carry decision causes no problem. Sum the recurrence in a group of center $b$ and multiplicity $l$, with $l/b$ integral. In every group after the first the terminal remainder equals the incoming one plus $B^{-16}\sum t_i$ modulo $b$. In the first group it is $d+B^{-16}\sum t_i$ modulo $a$ for the ordinary seed and $a-d+B^{-16}\sum t_i$ modulo $a$ for the shifted seed, summing only over real nonroot links. All counts together are below $B$. The representatives just given stay strictly inside the trial interval because the total increase is below $B^{-15}$ and subsequent centers are no smaller. Thus they are the actual remainders. The unit block works identically and its steps all have count one. Telescoping at the centers gives $G=e_0$ for the ordinary word and $G=1$ for the shifted word, up to the true-budget error below $B^{-15}$. The final phase $X$ is at most $3B^{-9}$ or differs from $a-d$ by less than $B^{-15}$ respectively.

### Slow part and two margins

For the remaining lattice list of total rate $S$ ($R_s$ or $R_s-w$), multiply all its rates by a common factor in $[1+B^{-22},1+2B^{-22}]$ avoiding an integral total $\sigma$. Its largest trial rate $p_1$ satisfies $p_1\le w+2B^{-22}<1$. Write $k=\lfloor\sigma\rfloor$, $v=1-\{\sigma\}$. In the movable-origin lemma choose the origin in $[p_1v,v)$ so that $y=\min(1,\text{origin}/p_1)$ is within $B^{-10}$ of $\min(1,v/p_1)$. This is a nonempty open choice. Exact ties can be kept together. If the list is empty use $k=0,y=1,\sigma=0$ with no indicator and no insertions.

Budget and charges below are relative to the word horizon $H$, as in the cited construction. Shifting both to $N$ adds the same integer. The mean charge is $X+k+1-y$. The suffix needs $\ell=k+1+e_0$ for the ordinary word and $\ell=k+1$ for the shifted word. In the latter, placing the guard at the last rank increases the horizon by one and subtracts one from the budget. The shifted first-row extra cell costs at most one day. The guard absorbs the last rank, so the preceding genuine first visit is by $H+k+1$. The extra shifts in rows one and two cancel in the first gap and can only shorten the second. The guard has ideal waits one and strictly more than $B^{-17}$ excess. All these slot counts apply also to an empty remaining lattice.

* Ordinary word. The budget is $e_0+R_s$ up to $B^{-15}$. Both $v$ and $1-v$ exceed $B^{-3}/2$, while $1-p_1\ge1/(2B)$. Thus $y-v\ge\min(1-v,v(1-p_1))-B^{-10}>B^{-5}$. This pays for $X$, the rate increase and the budget error. The suffix margin over $\ell-1$ is at least $R_s-k-B^{-15}$.
* Shifted word with nonempty lattice. The budget is $R_s$ up to $B^{-15}$. Its suffix margin is at least $w-(\sigma-S)-B^{-15}$. The mean margin, up to errors below $B^{-8}$, is $w-v+\min(1,v/p_1)-a$. For $w>1-B^{-1}$ this is at least $w-a\ge1/(2p)-1/B$. Otherwise $R_s$ is within $B^{-3}$ of an integer $K$. Then $k=K-1$, $|v-w|<2B^{-3}$ by the bounds on $w$ and $\sigma-S$. Hence $\min(1,v/p_1)\ge1-300B^{-3}$ and the margin is at least $1-a-303B^{-3}-B^{-8}$.

Both margins exceed $B^{-6}$ before rounding. To space the fewer than $B$ ordered interior cuts use $x_i'=(1-(l+1)B^{-30})x_i+iB^{-30}$ for $l$ cuts. Merge mandatory shared cuts before ordering. Keep the slow indicator and its equal events together, and keep the row endpoints fixed. Distinct fast columns can be ordered at ties. This moves cuts by at most $B^{-29}$, preserves every order and leaves gaps at least $B^{-30}$. The slow waits had slack at least $B^{-22}/2$ from tightening. Charge changes in the mean are at most the sum of the movements of $X,y$. The fixed words therefore still have polynomial margins.

### Shifted-word slot audit

Let $m$ count links including the two borrowed units, $q$ count slow labels including the guard, and $A=\sum_i(t_i-1)$. The $N-(m+1+q)$ free ordinary ranks exclude both borrowed labels. Add one rank for the slow guard and $m+A$ fast columns. This gives $H-1$ ranks per row, with $H=N+A-q+1$. Thus subtracting $H-N$ from the normalized head budget gives $G+R_s-1$. Borrowed links count at one and the guard still contributes its actual rate. Neither should be charged twice.

Write $E_b$ for the indicator after cut $b$, and $P<X$ for the last two link phases. Relative to consecutive rows of length $H-1$, the fast shifts at an open rank are

$$D_1=1+E_s+E_z,\quad D_2=3+E_s-E_X+E_z,\quad
D_3=4+E_s-E_P-E_X.$$

Indeed the root occupies the start, $s,z$ in row one. The seed cells are $s,z$ in row two and $s$ in row three. The deletions are $X$ in row two and $P,X$ in row three. Unused cells count unless explicitly deleted. The gaps are $H+1-E_X$ and $H-E_P-E_z$. Adding the two slow windows gives the common upper charge $k+1-E_X+E_y$ relative to $H$, since $E_P\ge E_X$. It takes at most two adjacent values and its last value is at most $k+1$. At most $k$ slow appointments precede the end of row one. The guard occupies the last rank, so every free first visit is by $(H-2)+3+k=H+k+1$. The guard is a fixed head triple with limiting waits one, including when there are no other slow tasks.

If the remaining lattice is empty, omit the indicator at one. The mean is $X$, the suffix threshold is one and the budget is $w$ up to $B^{-15}$. Here $w>1-1/B$ necessarily, since the alternative $\operatorname{dist}(w,\mathbb Z)\le B^{-3}$ with $w\ge1/100$ also implies this. Hence the mean margin is at least $1/(2p)-1/B-B^{-15}$. This argument uses neither $v$ nor $p_1$. For a nonempty lattice choose the origin avoiding the finite set of zero phases. The bound $\min(1,v/p_1)$ is a supremum, so choose an interior origin strictly within the indicated error rather than requiring its attainment.

## 4. Common radius and limitations

In the strict branches the actual counts allow $J,K\le B$ (use the linear counts in Sections 5–6 of the explicit single-band note, allowing also the shifted seed and guard). One may take $\lambda=\eta=B^{-60}$. In Section 2's large-surplus case $\omega\ge B^{-51}$, $\kappa\ge B^{-52}$, $e\ge B^{-53}$ and the reference packing separation $e/(100Qh_0)$ exceeds $B^{-57}$. Use a head box of radius $B^{-65}$ and $Z=B^{-210}, L=B^{220}$. Expansion by $C/L$ leaves movement below $2B^{-65}$ and budget loss below $B^{-63}$. The filling factor $10^9(K+1)^4/(\eta^2\lambda)$ is below $B^{187}$. Both size bounds and the width test (5) in large_minimum/computable_large_minimum.md follow. All strict choices can be approximated rationally with the selected order and shared cuts fixed. In particular $Z>r$ and $L<1/r$.

All the estimates above still hold when $B$ is replaced throughout by any larger integer. The obstacle left by this argument is essentially slow-only input, possibly with much smaller fast perturbations. Its integer-rate coincidences have different endpoint mechanisms. The proof does not rely on nonexistence of small nonzero rational sums, and gives no lower bound on such sums. Nor does it claim a global polynomial stopping depth: even polynomial radii are iterated in the scale recursion.

## 5. Removing the growing dimension from the remaining search

Let $C$ be integral. Suppose $0<d(C)\le1$ is a common sufficient single-band radius for **slow-only** sorted prefixes of lengths 1 through $C$ (unit entries allowed), with the same cap and expansion constant. Include the empty case by shrinking $d$ if necessary. No monotonicity in length is assumed. Use

$$B=10^6(p+C+1)+\lceil1/d(C)\rceil.$$

Repeat the argument with this B. If it leaves a residual case, take exactly the initial segment of deviations greater than $B^{-16}$. It contains only slow tasks since every fast deficit is below $B^{-21}$. Its length $j$ is between one and $C$ by the cap on positive signs. Apply the restricted guarantee to these $j$ entries. If its chosen head is shorter than $j$, its next deviation was already checked. If its head has length $j$, the newly visible deviation is at most $B^{-16}<d(C)<Z$. Thus the identical certificate works unchanged at $B^{-240}$, including its physical threshold. The head is an actual prefix. Deleting small fast entries in the middle of a sorted list would not justify this inference.

A sufficient $d(C)$ is computable without the integer height lemma. Restrict the rational-box procedure in Section 3 of large_minimum/binary_radius_without_qe.md to the all-positive closed sign domain in each dimension at most $C$, using the single-band clauses of large_minimum/single_band_radius_without_qe.md. Alternatively enumerate the original validated rational certificates with their open boxes and use exact linear feasibility for coverage of the sorted slow domain. Each finite-support point is covered by the finite-profile theorem. A finite subcover exists on these compact domains, so the enumeration stops. Take half the minimum of 1, the selected tail tolerances and the reciprocals of their thresholds. This second version only needs the original finite-support existence and rational validation. The grid center analysis in Section 1 above concerns the direct fast branch.

Consequences for the **full single-band** test:

* A computable positive constant times $(p+1)^{-240}$ suffices, with an auxiliary search depending on $C$ alone. For example use $[10^6(C+1)+\lceil1/d(C)\rceil]^{-240}$ as the constant. This search is not a closed arithmetic bound in $C$. Compactness of the original infinite-profile space alone would even imply a constant in $p$ at fixed $C$. The gain here is the explicit restriction of the auxiliary problem to finite, purely slow profiles.
* A joint inverse-polynomial guarantee in $(p,C)$ is equivalent, up to powers, to an inverse-polynomial guarantee in $C$ on the slow-only domains of length at most $C$. Sufficiency follows from the displayed formula. Necessity is restriction to $p\le C$.
* If the latter input is $d(C)\ge c_0(C+1)^{-a}$, one obtains order at least $(p+C+1)^{-240\max(1,a)}$ with a constant depending on $c_0,a$. The [joint radius proof](single_band_polynomial_radius.md) supplies this hypothesis and gives a more direct composition. The auxiliary calls can be shared across every single-band scale at fixed $C$.

## Regression scope

Run `python3 -B 3-Visits/scripts/large_minimum/check_polynomial_fast.py` from the repository root. It adapts the repository's check_resonant_radius.py to the new origins and adds exact checks of the carry identity, small-surplus blocks, both seed choices and mixed budget inequalities on finite samples. It does not replay integer lifting or certify the universal proof. The shifted cases additionally count fixed slots between all consecutive cut pairs with one free rank per interval. The reference cutoff remains unchanged.
