# Pairing faster and slower exceptions beside one perturbed ordinary band

Let $m=\Omega(g)$ ordinary tasks have deadlines uniformly $g+o(g)$. Add $q$ pairs with deadlines $e_i,f_i$, where $1\le q=o(g)$ and for fixed $\eta>0$
$$
e_i\ge(1/2+\eta)g,\qquad f_i\ge(3/2+\eta)g .
$$
Assume total density at most one. Put $H=m+2q$ and $P=\sum_i(H/e_i+H/f_i)$. These statements give three visits for every sufficiently large instance in the indicated sequences.

* If $q$ is bounded, $\liminf(P-2q)\ge0$ suffices. This includes an arbitrary bounded number of pairs with independently perturbed deadlines $(2/3+o(1))g,(2+o(1))g$ on any putative counterexample sequence: if $H/g$ is bounded below one by a fixed margin, a direct schedule applies, and otherwise $P-2q=o(1)$.
* For arbitrary $q=o(g)$, a fixed positive margin $P\ge(2+\delta)q$ with $\delta>0$ suffices.
* An alternative sufficient condition for arbitrary $q=o(g)$ is the following ordinary offset bound. Write $s_j=d_j-H$ for the genuine ordinary labels. If for some fixed $L\ge1$ one has $\sum_j\min(s_j,L)\ge-o(g)$, the pairs fit even at equality of their nominal density contribution with two ordinary labels per pair. This includes exact ordinary deadlines $H$.

## The visits of each pair

Density gives $H\le g+o(g)$. On any subsequence with $H/g$ below one by a fixed amount, finish all $2q$ exceptional tasks in the first $6q$ days and follow with three ordinary rounds of period $m$. Thus we can take $H/g\to1$. Write $W=o(g)$ for a bound on the integer offsets $|s_j|$, enlarged to at least two.

Even two stationary ordinary columns would accommodate the exceptional dates with strict margins. At phases $x$ near zero and $y$ near $1/2$, their six positions are $x,y,1+x,1+y,2+x,2+y$ in units of $g$. Give the first three to the faster task and the last three to the slower one. The maximum wait of the first task is arbitrarily close to $1/2$ and that of the second to $3/2$. These placements alone need not leave any uniform allowance for perturbed ordinary deadlines at equality.

For the constructions below, use three permutations of the $m$ genuine labels. Choose four fixed phases
$$
x=\tau,\qquad z=2\tau,\qquad y=1/2-\tau,\qquad w=1/2+2\tau
$$
where $0<\tau<\min(\eta/10,1/12)$. Then $x<z<y<w$. Insert a block of $q$ first visits to the faster labels at phase $x$ in row one, and a second block of $q$ visits to them at phase $y$ in that row. In row two put their third visits at $z$ and the first visits to all slower labels at $w$. Row three has only genuine ordinary labels. Append two visits per slower task after row three, in any fixed order between tasks. To implement a phase $a$ put the corresponding block just after $\lfloor am\rfloor$ ordinary columns in its row. Thus the row lengths are $H,H,m$, and the tail dates are $(3+o(1))g$. The three faster visits are near $xg,yg,(1+z)g$; their waits divided by $g$ are $\tau,1/2-2\tau,1/2+3\tau$ up to $o(1)$. The slower labels first appear at $(1+w)g+o(g)$; their first return takes $(2-w)g+o(g)$ and their last $o(g)$. The fixed deadline margins absorb rounding, the difference between $m,H,g$, and all $O(q)$ days of each block.

For a normalized ordinary column index let $P_1,P_2$ count the inserted visits preceding that column in the respective rows. They satisfy $P_1\ge P_2\ge0$. When an ordinary label stays in the same component of the four cuts in its three permutations, its two physical gaps equal its respective rank increases plus
$$
 H-P_1+P_2,\qquad H-P_2.
$$
Both bases are at most $H$ everywhere. Between $y$ and $w$, $P_1=2q$, $P_2=q$, so **both** bases are $H-q$. This region has fixed positive limiting length. All ordinary first dates are at most $H$, and all but the last $W+2$ ordinary columns have first visits by $H-W$.

## Filling the ordinary ranks

First verify the third assertion. Use the capped offsets $s'_j=\min(s_j,L)$. Their sum is at least $-o(g)$, so a fixed positive fraction of all genuine labels have $s'_j\ge0$: if $B$ do, the sum is at most $LB-(m-B)$ by integrality. Fix $W+2$ such labels at the end in each permutation. They meet their own deadlines, all other genuine first visits are protected, and the removal costs $O(W)$ positive capacity.

Use only one of the $q$ available days of improvement on the component $(y,w)$, which we call $I$. The permitted rank increases on each step are $s'_j+1$ on $I$ and $s'_j$ on its complement. The sum of these bounds, regardless of how the labels are assigned in the exact required counts, is at least $|I|-o(g)=\Omega(g)$. A component consisting of nonnegative individual bounds can be kept stationary.

For the exact partition first assign the largest offsets to the complement. If its sum is already at least a small positive multiple $\varepsilon g$, but its complement $I$ has an insufficient adjusted sum, exchange toward the assignment giving $I$ the largest values of $s'_j+1$. This target adjusted sum is at least $|I|(1+\sum s'_j/m)-o(g)=\Omega(g)$; the bounded suffix removal changes the average only by $o(1)$. At the first crossing of $\varepsilon g$ the adjusted sum is at most $2\varepsilon g$, because a swap changes it by $O(W)=o(g)$. Thus the other group retains a positive linear amount as well. If the original outside sum was below $\varepsilon g$, its labels can stay stationary: otherwise one of its offsets would be at most $-1$, forcing every label placed in $I$ to have offset at most $-1$ also. That would give total adjusted sum below $\varepsilon g$, a contradiction for sufficiently small $\varepsilon$. In this case the initial adjusted sum on $I$ is already positive linear. This proves the needed assignment in all cases. Any group requiring rank movement can be divided among its finitely many cut components by [sorted exact-size sampling](../binary_bands/resonant_bounded_outliers.md#when-ordinary-tasks-can-supply-the-early-and-late-visits), with error $O(W)$ per component. Each such component has positive linear net capacity, sufficient for the [three-permutation rank sweep](single_outlier.md#early-retirements-and-positions-in-three-rows) with constant positive cap and absolute demands $O(W)$. This completes the third assertion.

For the first assertion the reciprocal tangent gives $\sum_{\rm ord}s_j\ge H(P-2q)\ge-o(g)$. On a putative counterexample with bounded $q$, the positive offsets may be capped at a constant with loss $O(W)$. Indeed if the largest $k$ for which at least $3k$ genuine offsets are at least $8k$ is unbounded, the [ordinary source criterion for sparse reservations](../sparse_bands/sparse_calendar_reservations.md#one-populated-band) provides a schedule: with $p=\sum_i(1/e_i+1/f_i)$ the effective offsets $(1-p)d_j-m$ differ from $s_j$ by $O(1)$ and $k/\log(q+2)$ diverges along a further subsequence. If the scale is bounded, only boundedly many positive offsets exceed a fixed constant. Thus the third assertion applies.

Finally, for the second assertion the same tangent gives $\sum_{\rm ord}s_j\ge\delta qH$. At a failing sequence the effective offsets can be capped at $O(\log(q+2))$ except for $O(\log(q+2))$ genuine labels, by the same reservation criterion. Since $p=O(q/g)$, the physical offsets differ from these by $O(q)$. Cap them at a suitable constant times $q+1$, losing only $O(W\log(q+2))=o(qg)$. The new net sum is a positive multiple of $qg$ and a linear number of genuine labels have positive offsets. Fix a nonnegative suffix as above, costing $O(qW)=o(qg)$. Use the unadjusted capped physical bounds everywhere, since both bases are at most $H$. Splitting these labels among the fixed number of cut components gives each $\Omega(qg)$ net up to $O(W+q)$, sufficient for the rank-sweep cost $O(q(W+q))=o(qg)$. This proves the positive-margin case.
