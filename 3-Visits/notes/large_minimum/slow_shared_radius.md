# A common polynomial radius for slow prefixes at integral mass

Reviewed research proof, 30 December 2026. Conditional on the [ordinary filling lemma](../quantitative/quantitative_single_fill.md) and the [endpoint clauses, Section 3](single_band_radius_without_qe.md). The certificate interface is the one in [the single-band reduction](explicit_single_band_cutoff.md). This proof uses the donor calendars and primitive residue ordering of [the integral slow note](slow_integer_radius.md).

## Statement

Take a slow head of length $2\le n\le C$, with rates $w_i=1/\beta_i\in[1/100,1)$ and
$$
 B=10^6(n+C+1),\quad z=B^{-1},\qquad
 \left|\sum_i w_i-K\right|\le z^{70},\qquad K\in\mathbb Z.
$$
Then $r=z^{240}$ suffices, uniformly in the number and denominators of resonant groups. For a head shorter than the input require the next deviation below $z^{230}$, in the original deviation order. For a bound depending on $C$ alone set $B_*=10^6(2C+1)$. Since $B\le B_*$, mass error at most $B_*^{-70}$ and next deviation below $B_*^{-230}$ suffice for radius $B_*^{-240}$ simultaneously over all allowed lengths. In particular a sup-norm perturbation of the ratios of size $B_*^{-71}$ around an integral slow center stays in the mass strip provided it stays in the slow domain, since reciprocal is 1-Lipschitz there and $n\le C$. Each perturbed point may choose its own certificate. The empty and singleton heads have the existing deletion clause. This addresses a neighborhood of the integer-mass locus only.

Two features avoid the scale search. Translate a block by the same **phase** increment, so an integer crossing controls the *new total error* exactly. Delay the guard's second visit a little further, providing a separate interval for extra second-window slots. The perturbations of restored groups may be much larger than the final interval saving one on both returns.

## Review of the earlier argument

[Separated scales](slow_separated_scales.md) proves a denominator-free bound by looking for an empty interval of distances to rational centers. The exponent there depends on the first empty interval. Here the only groups rounded to nontrivial centers are selected by an actual phase crossing.

An empty distance interval need not occur at a bounded index. For example take $s$ pairs of rates $1/2\pm B^{-20-60j}$, $0\le j<s$, with $n=2s$. Each pair has mass one and occupies distance interval $j$ of the old construction. This only obstructs the rule of waiting for the first empty interval.

## 1. Calendars and accounting

Keep $M=N-n$ ordinary labels throughout. Schedule one donor first on days 1,2 and again immediately after the first row of the other $M-1$ ranks, before boundary appointments. Its last wait is at most $M+K-1$ if there are at most $K-1$ head slots before the last free first. The last free first is then by $M+K$. The free same-rank base gaps are $M,M-1$. Alternatively retire the donor on days 1–3. This needs at most $K-2$ first-row head slots and gives base gaps $M-1,M-1$.

For an ordinary phase $0<t<1$ away from all cuts let $A_1,A_2$ count head appointments in the open unit windows starting at $t,1+t$, respectively. A date clipped to 3 follows all free ranks. For residual integer target $k$ the donor calendar needs $A_1\le k,A_2\le k+1$ and the retirement calendar needs $A_1,A_2\le k+1$. We need a simultaneous saving of one on some interval. Each restored group of integer mass $h$ raises the target by $h$. We check the counts on open runs, fixing all orders at each common cut.

Remove as units all labels with $1-w_i<z^{40}$ and subtract one per unit from $K$. On the sorted remaining list $x_1\ge\dots\ge x_l$ put $D=\sum x_i-k$. Initially $-z^{70}\le D\le nz^{40}+z^{70}$. We will maintain
$$
 -3z^{52}\le D<z^{39}. \tag{1}
$$
If a singleton remained before any further removal, $x_1\le1-z^{40}$ contradicts the initial lower bound for $k=1$, and $x_1\ge1/100$ excludes $k=0$. Later removals will leave a top at most $1-1/(4n)$, also excluding a singleton.

## 2. Lattice convention

For a nonempty decreasing residual lattice list $y_1,\ldots,y_d$ use $p_i=(1+z^{60})y_i$, $f=\lfloor\sum p_i\rfloor$ and
$$
 o=1-\{\sum p_i\}-\epsilon,\qquad z^{52}<\epsilon<2z^{52},
 \qquad a_i=\{o+\sum_{j\le i}p_j\}.
$$
In each use $0<o<1$ and $p_i<1$. Choose $a_i\ge z^{55}$ for all $i$, possible by trying the $d+1$ interior equally spaced choices, whose spacing exceeds $z^{55}$. Each phase excludes at most one choice. The last phase is $1-\epsilon$ and the number of carries is $f$.

For a phase increment $q_i\ge0$ with $a_i+q_i<1$, use dates $(a_i+q_i+j)/p_i$, $j=0,1,2$, clipped at 3. The first-row count cannot exceed $f$ by telescoping at zero before the delays. In an open unit window beginning at $s\in(0,2)$ the count is at most
$$
 f+\lfloor sp_1-o-q_1\rfloor-\lfloor sp_d-a_d-q_d\rfloor
 +\sum_{i<d}\left(\lfloor sp_{i+1}-a_i-q_{i+1}\rfloor-
                    \lfloor sp_i-a_i-q_i\rfloor\right). \tag{2}
$$
Indeed extend each lattice in both directions for an upper bound and subtract its two endpoint floors. Substituting $a_i=a_{i-1}+p_i-\mathrm{carry}_i$ gives (2). All terms within a constant-increment block are nonpositive, even for small $s$. Full lattice gaps save at least $z^{60}/2$ against $1/y_i$, as do first waits since $a_i+q_i<1$. Clipping cannot increase a wait.

## 3. High top and simultaneous resonance removal

If $w=x_1>1/2+z^{16}$, reserve it as guard. Use the lattice on $x_2,\ldots,x_l$. We have $f=k-1$ and
$$
 o=w-D-\epsilon-z^{60}\sum_{i=2}^l x_i .
$$
For $w>1-1/(4n)$ this uses $D\ge-z^{70}$ because no nonunit group has yet been removed. Otherwise the distance of $w$ from one dominates (1). Both imply the displayed floor and origin.

Include the guard in the longest initial block with consecutive differences at most $g$. Its length is $b$. Choose
$$
 (g,u)=
 \begin{cases}
 (z^4,z^{42})&w>1-1/(4n),\\
 (z^{30},z^4)&w\le1-1/(4n).
 \end{cases}
 \qquad q=D+z^{46}\in(0,2z^{39}).
$$
Test the first $b-1$ lattice phases for $a_{j-1}+q\ge1-z^{48}$, $2\le j\le b$.

**Partial sums.** For either choice of gap, with $S_j=\sum_{i\le j}x_i$ and $E_j=\epsilon+z^{60}\sum_{i>j}x_i$ we have
$$
 a_{j-1}=\{S_j-D-E_j\}. \tag{3}
$$
**Near-unit case.** No test can fire. Here $jz^{40}\le j-S_j\le n(1/(4n)+nz^4)<1/3$. Consequently $a_{j-1}>1/2$ and $a_{j-1}+q=1-(j-S_j)-E_j+z^{46}<1-z^{48}$.

**An actual hit.** In the other case take the first hit and put $h=\lfloor S_j-D-E_j\rfloor+1$. Remove the first $j$ labels and reduce $k$ by $h$. The new error satisfies the exact relation
$$
 D'=D+h-S_j=1-a_{j-1}-E_j,\qquad
 -3z^{52}<D'\le D+z^{46}+z^{48}. \tag{4}
$$
Indeed $0<1-a_{j-1}\le q+z^{48}$ and $z^{52}<E_j<3z^{52}$. Thus after at most $n$ removals the upper bound is at most $nz^{40}+z^{70}+2nz^{46}<z^{39}$. There is no multiplicative error loss. Also $|S_j-h|=|D-D'|<3z^{39}$. The rate spread is at most $nz^{30}$, hence every removed rate differs from $h/j$ by less than $z^{29}$. In particular $1/2<h/j<1$ by the guard bounds. Split this group into copies of its reduced primitive group, retaining original label assignments. Repeat on the suffix. All these tests use the same $g=z^{30}$ and the same rounding tolerance $z^{29}$, even for different rational centers.

**No hit.** Use $q_i=q$ for $i<b$ and zero otherwise. The last lattice phase cannot belong to the translated block since $1-\epsilon+q>1$. Thus $q_d=0$. The first floor in (2) is negative through $s=1+z^{56}$ and at most zero through $s=2$. For a translated first phase, $o+q=w+z^{46}-E_1$ dominates $(1+z^{56})p_1$. For an untranslated first phase, $w-x_2>g$ suffices instead. In either case $p_1<1$ gives the second assertion. The last floor is at least $-1$.

The only possible positive internal difference is at the end of the translated block. It is at most one, and vanishes or is negative for $s\ge u$ in the ordinary high case since $ug=z^{34}>q$. For $s<z^{56}$ both floors there are $-1$ by $a_i\ge z^{55}$ and $a_i+q_i<1$. In the near-unit case both are $-1$ for $s<z^4$ by $a_i>1/2$, and $s\ge z^4$ gives $sg\ge z^8>q$.

Give the guard dates $(1+u,2+2u,3)$. The guard's first two waits fit since $1-w\ge z^{40}$ in the near-unit case and $1-w\ge1/(4n)$ otherwise. With $I_x=\mathbf1_{t>x}$ its contributions are $I_u$ and $1-I_u+I_{2u}$. Explicitly, (2) bounds the first lattice count by $k-1$ except possibly for $t<u$, where it is at most $k$. For $t<z^{56}$ it is again at most $k-1$. The second lattice count is at most $k$, improving to $k-1$ before $z^{56}$. Adding the guard gives the donor bounds, saving one on both windows for $0<t<z^{56}$. Importantly, **the second window alone saves one throughout $(u,2u)$** since its guard contribution vanishes. No removed high group needs restoration in the near-unit case.

## 4. Low and terminal cases

If the list is nonempty, $w\le1/2+z^{16}$ and $S=x_l<1/2-z^{12}$, remove $w,S$ as guards. Their sum is below $1-z^{12}/2$ and at least $w+1/100$, so the remaining lattice is nonempty by (1). It has $f=k-1$, $o=w+S-D-\epsilon-z^{60}\sum_{i=2}^{l-1}x_i$. Use no translation. With $u=z^{14}$ and $y=z^{13}$ take dates $(1+u,3,3),(2+y,3,3)$. They fit since $1/w\ge2-4z^{16}$ and $1/S>2+4z^{12}$. We have $(1+y)p_1<o$ and $2p_1-o<1$. By (2) the lattice counts are at most $k-1,k$ with the latter at most $k-1$ before $y$. The guards add $I_u,1-I_u+I_y$. Hence the same donor bounds and both saving intervals hold.

Otherwise all remaining rates are within $z^{12}$ of half, or the list is empty. By (1), $l$ is even and $k=l/2$. If there are no removed high groups use type 3 on this near-half prefix in deviation order, or type 2 on the empty prefix. Near-unit deviations are below $2z^{40}$ and near-half ratios are within $5z^{12}$ of two, well inside the reference tests with $Q=C+2l+15$. Their size bounds fit $r$.

If high groups were removed, use one primitive group of rate $p=h/m>1/2$ as base and restore the other groups and the remaining half pairs later. Retire the donor. Give two guards dates $(1+u,2+2u,3)$ and $(1+3u,2+4u,3)$, $u=z^4$. On the other $m-2$ labels cycle a grid of total rate $R=(m-2)(p+z^8)$ with dates $(a+i)/R$, $i=0,\ldots,3(m-2)-1$, clipped to 3, where $a=(1+\{R\})/2$. Since $1/2+1/(2n)\le p\le1-1/n$, we have $h-2<R<h-1$. Since $\{R\}<a<1$, exactly $h-2$ nonnegative indices satisfy $i+a<R$. The first-row count is $h-2$ and every open unit window contains at most $h-1$ grid points. Each label waits at most $1/(p+z^8)$, strictly safe for its actual rate within $z^{29}$ of $p$. The two guards together add at most two in each window, at most one in both on $(u,2u)$. This gives retirement bounds with a common saving there.

## 5. Put back all removed groups

For a donor base let the common interval be $(0,z^{56})$. For retirement use $(u,2u)$. Write $l_0$ for its left endpoint. Restore successive units at dates $b,1+b-e,2+b-2e$ with $b=l_0+i z^{59}$, $e=z^{63}$, $i=1,2,\ldots$. Each adds one first-row slot, one per window except for a possible extra on $(b-e,b)$ for the first and $(b-2e,b-e)$ for the second. These neighborhoods are disjoint in the first quarter of the common interval.

Number the other primitive groups separately. Use $b=u+i z^{18},e=z^{22}$ for donor bases, and $b=u+i z^6,e=z^9$ for retirement. For each reduced $h/m\in[1/2,1)$ take $h$ slots per row with phases $b+j/h$, $0\le j<h$. Cycle the $m$ labels across all $3h$ slots, appending missing visits at 3. For $h>1$ put $a=m-h$ and shift residue $ja\bmod h$ earlier by $je$ for $0\le j<h$ on each row. On row three shift residue zero by $he$ instead. For $h=1,m=2$ shift only the third slot by $e$.

Every within-grid return jumps $m$ slots, advancing one step in this residue order. The wrap to residue zero can only land at index $2h$ (zero-based) since $m>h$. So every such return shortens by $e$. Before the shifts, the latest first wait is at most $m/h-1/h+b$ and clipped final waits are at most $m/h-b$ since a missing successor has slot index at least $3h$. Here $b<1/(2h)$ and $he<b/4$. The shifts preserve row order since $he<b/4<1/(8h)$. A clipped return can lengthen by at most $he$, leaving slack at least $3b/4$ before the reciprocal perturbation. Actual reciprocal changes are below $5z^{29}$ for high groups and $5z^{12}$ for half pairs, the latter only in retirement. These are smaller than $e/2$ in the respective cases.

The first two rows agree, and the only difference on row three is the earlier zero slot. Consequently each group contributes $h$ first-row slots, at most $h$ in the first window, and at most $h$ in the second except for one extra on $(b-he,b)$. All these intervals are disjoint inside the first quarter of $(u,2u)$, after any unit extras there. Thus every extra is paid for, and the middle half of the common interval retains both savings. The exact first-row and donor bounds increase by the restored integer mass. This is why individual errors of size $z^{29}$ need not be accommodated in a region of length $z^{56}$.

## 6. Lifting

Add the boundaries of the middle half, merge common cuts and pack the ordered interior cuts by $x_i\mapsto(1-(d+1)z^{69})x_i+i z^{69}$ for $d$ interior cuts. Keep integer boundaries fixed. There are fewer than $B$ cuts and each moves less than $z^{68}$. Strict head waits keep slack above $z^{64}$ by the preceding estimates. The marked width exceeds $z^{57}$. Count comparisons persist by order, including coincident events. Use charges $K-n-1,K-n$ on the marked runs and complement, and guard $K-n$. The actual center budget is $\sum w_i-n$, so the mean and suffix margins exceed $z^{58}$ and $1/2$, respectively.

Take $J=20(n+2)$, cap $C+2J+10$, $\lambda=\eta=z^{72}$, head half-width $z^{77}$, $Z=z^{230}$ and $L=B^{235}$. Both discrete bounds are below $B$, and the filling constant is below $B^{223}$. Thus $F(J+1)(Z+(C+2)/L)<1$ and $F(J+1)^3<L$. Expansion by $C/L$ costs less than another half-width. Wait loss is at most $2z^{77}$ and reciprocal budget loss at most $2nz^{77}/(1/50)^2$. All inequalities have room for rational approximation of the free cuts with coincidences fixed. We obtain $Z>r$, $L<1/r$ as claimed.

## Regression scope

Run `python3 -B 3-Visits/scripts/large_minimum/check_slow_shared.py` from the repository root without optimization. The standalone script checks the error identity (4) at every removal, counts both windows on every open run before packing (both before and after group restoration), then checks exact packed waits, compressed physical rows at $N=B^{235}$, integer donor waits, first dates and all same-rank returns. It includes 984 small grid cases plus random and targeted cases, 1,497 total, with up to twelve successive removals. It tests the endpoint regime only for calls to types 2 and 3. Neither finite tests nor this argument independently establish the underlying filling and endpoint lemmas. The [joint radius proof](single_band_polynomial_radius.md) covers the complementary nonintegral range and transfers the resulting certificates to the full prefix test.
