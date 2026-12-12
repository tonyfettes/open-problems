# Finite certificates for an infinite summable fast profile

The [three-row filling test](quantitative_single_fill.md) uses the task count $N$ as its time unit. Its continuous input is a finite exceptional list with ratios $\alpha_i$, a three-row word with prescribed appointments between free rank intervals, and integers bounding the two same-rank return gaps and the suffix deadlines. This note verifies the uniform margins needed to use that test when the length of the selected head grows. They are properties of the limiting list and are independent of the physical task count.

Fix $0<c\le1\le R_0$ and an integer $C\ge1$. Consider a list of ratios in $[c,R_0]$, ordered by nonincreasing $b_j=|\alpha_j-1|$, with
$$
                \sum_j b_j\le C,\qquad \#\{j:\alpha_j>1\}\le C .
$$
Suppose the nonzero support is infinite. On every sufficiently long finite prefix there is a filling word of the following kind. With $n$ its number of exceptional tasks, a size $J=O_C((n+1)/c)$ bounds the number of marked cells, the number of free runs, and $n$. There are constants $\eta,\lambda>0$ for this list, independent of $n$, such that distinct run boundaries are separated by more than $\lambda/J$, and all exceptional first and return inequalities have slack greater than $\lambda/J$ in row units. Two adjacent integer charges $g(t)$ suffice for all ordinary gaps. The terminal block of ordinary tasks can meet first visits and both returns at offset $l$, and
$$
 P=\sum_{\rm head}(1/\alpha_i-1)
       >\int_0^1 g(t)\,dt+\eta,\qquad
 P>l-1+\eta.                                                       \tag{1}
$$
Both $|l|$ and the absolute charges are at most $(C+1)/c+2C+4$. The interval length used for each charge level also has a positive lower bound on these heads. The physical lifting uses the true density and its positive-offset cap as in the filling test.

## The fast chain

Take a prefix containing all $q$ ratios above one, whose values are $\beta_1,\ldots,\beta_q$. Write the remaining ratios there as $\alpha_0\le\cdots\le\alpha_m<1$; hence $n=m+1+q$. Equal deficits on either side of one at the cutoff do not matter once the finite slow list is included. All sufficiently long prefixes extend the increasing list of fast ratios in this order. Let $\gamma_i=1/\alpha_i-1$. Use the seed $s$ and fast columns of the [carry construction](../single_band/single_band_carries.md#the-phases-and-their-cost):
$$
 x_0=s,\qquad t_i=\lfloor(1+x_{i-1})/\alpha_i\rfloor,\qquad
 x_i=1+x_{i-1}-t_i\alpha_i,\qquad C_m=\sum_{i=1}^m(t_i-1).
$$
The identity for the reciprocal weights is
$$
 G_m:=\sum_{i=0}^m\gamma_i-C_m
   =\gamma_0-s/\alpha_1+x_m/\alpha_m+
       \sum_{i=1}^{m-1} x_i(1/\alpha_i-1/\alpha_{i+1}).             \tag{2}
$$
It gives $0\le C_m\le\sum_{i\ge1}\gamma_i+s/\alpha_1\le(C+1)/c$. Thus after finitely many carries the phases increase by $1-\alpha_i$ and have a limit. Start with $s=1-\alpha_0$ when $\alpha_0>1/2$ (the split root) and $s=0$ otherwise (the early root). Beyond the last carry there is a strict increase $\alpha_{i+1}>\alpha_i$ with $x_i>0$, giving a fixed positive term in (2). A small increase of $s$ preserves the finite carry decisions through this term by right continuity. In the split case $\gamma_0-(1-\alpha_0)/\alpha_1\ge0$, and in the early case $\gamma_0\ge1$. Thus for some fixed $a>0$ and all sufficiently large $m$,
$$
 G_m>x_m+a\quad\hbox{(split)},\qquad
 G_m>1+x_m+a\quad\hbox{(early)} .                                  \tag{3}
$$
Among the admissible increases of $s$ avoid finite zero remainders and limiting phase $1$. Each event excludes a countable set of seeds by (2) and the recurrence for $x_i$, since the carry array has finite support. The tail phases now have a limit in $(0,1)$. Decrease the finitely many link periods through some index beyond the last carry, including at least two regular steps there, by a small common amount, preserving all floors. The later phases translate by a small constant and still stay below the next true period. The finitely many initial gaps and the tail first dates acquire fixed strict margins. The [translated predecessor visits](../single_band/single_band_carries.md#exceptional-visits-on-three-rows) give all the fast appointments. The columns count $m+C_m$ before the two terminal deletions in row three and the single terminal deletion in row two. All unused cells can be recorded as fixed idle slots.

## Slow insertions and separation

If $q>0$, write $R=\sum_{j=1}^q1/\beta_j$. Tighten the trial slow periods slightly so their reciprocal sum $\sigma$ has integer part $k=\lfloor R\rfloor$, is nonintegral, and $0<\sigma-R<a/8$. The [fixed slow lattice](../single_band/fixed_slow_carry.md#an-insertion-schedule-on-three-rows) with $v=1-(\sigma-k)$ gives three appointments per label. All true slow deadlines have a fixed strict margin. On open ordinary intervals its two consecutive-row insertion counts at phase $t$ are bounded by $k+E_v(t)$ and $k+1+E_v(t)$, where $E_y(t)=\mathbf1_{t\ge y}$. At most $k$ slow appointments lie in the first row. The trial multiplier can be varied in an open interval to avoid equality of $v$ and the limiting fast phase. One may also avoid a non-tail slow appointment on an integer boundary. Indeed if the trial weights are $p_j=u/\beta_j$, fixing $k$ fixes $v=k+1-uR$. With initial lattice phase $p_1v$, an appointment at an integer $r$ requires
$$
        r p_j-p_1v-\sum_{i\le j}p_i\in\mathbb Z .
$$
For each $j,r$ the left side is a nonconstant quadratic in $u$, since $R>0$. An appointment clipped to time three is placed in the tail regardless.

Include the interior slow event coordinates and $v$ in the ordered separation of the fast columns and seed. Bundle *all* slow cuts at the same coordinate into a single point, including $v$ if it coincides. Thus for any open run the order of slow events in every row and the two insertion-count inequalities above are preserved. Physically simultaneous appointments can occupy a fixed block of consecutive days. Different fast columns that coincide before perturbation are separate points, with deliberate uses and deletions of one column in different rows kept together. A tie between a slow point and a fast column may be resolved in either order. Move the point of rank $i$ right by $\lambda_0 i/m$. The number of points is at most $m+C_m+3q+3$. Hence the total displacement is at most a constant times $\lambda_0$ for all large $m$. Choose $\lambda_0>0$ sufficiently small for the initial margins, the slow period slack, (3), the endpoints, and the separation of the limiting terminal phase from $v$. In the fast tail, each pair of successive phases occurs in increasing rank order. Its difference grows by at least $\lambda_0/m$, providing that much slack on both inherited returns, since the preceding deficit is at least the current one. The two regular prefix steps cover the join. The revised terminal phases $P_m<X_m$ and $X_m$'s distance from the endpoints stay compatible with (3), reducing $a$ beforehand if necessary. All exceptional appointments now have strictly positive slack, uniformly at least a constant divided by $m$. Clipping several visits of a slow task to time three permits any order preserving that task's visit sequence in the fixed tail.

## Integer charges and admissible tail widths

In the old row units $H=N+C_m-q$, the [physical row formulas](../single_band/single_band_carries.md#ordinary-dates-and-available-displacement) bound the fixed-rank gaps before slow insertions by $H+1-E_{X_m}(t)$ and $H-E_{P_m}(t)$. Combining with the slow bounds and $P_m<X_m$ permits the following upper charges, with $D=C_m-q$:
$$
 g(t)=
 \begin{cases}
 D+k+1-E_{X_m}(t)+E_v(t) & q>0,\\
 D+1-E_{X_m}(t) & q=0 .
 \end{cases}                                                        \tag{4}
$$
These charge integers are measured relative to $N$. Using the $N$ reference in the filling test shifts the old gap and suffix offsets by exactly $D$. The fixed appointments rather than their nominal coordinates determine the integers: on each open run, count the fixed cells before it in its successive rows as in the row formulas. This count is unchanged by the ordered perturbation. Set $k=R=0$ when $q=0$. The last ordinary first visit needs offset at most $l=D+k+1$ in the split case or $D+k+2$ in the early case. These offsets suffice also for the two returns in the suffix. No borrowed ordinary label is required in these templates.

The normalized density budget on this prefix is $P=D+G_m+R$. Before perturbing the slow cuts, the mean of the first line of (4) is $D+X_m+\sigma$; sending the old $v$ to its new cut changes this estimate by at most the size of that cut displacement (using the new $X_m$). For $q=0$ the mean is $D+X_m$. Now (3) and the choice of $\sigma$ prove (1) with a fixed $\eta>0$. In particular the split suffix is supplied because $G_m+R>k+a'$, and the early suffix because $G_m+R>k+1+a'$ for some $a'>0$. The charges occupy positive limiting proportions bounded away from zero by the interior terminal phase and its separation from $v$ when present. Separating the points leaves intervals of length at least a constant divided by $m$, also at the ends. There are at most $3(m+C_m)+3q+12$ fixed cells across the three rows and tail. Consequently one can use $J=10(n+C_m+q+2)$; then $J=O(n)$ along the profile, and by reducing $\lambda$ the required $\lambda/J$ inequalities are strict. The positive margins in (1) are independent of $J$.

All data needed by a finite search are the ordered cuts, slot words, appointment assignments, and the integer bounds (4) and $l$. The recurrences and the lattice prove that these exist; the search can enumerate the resulting words without testing the seed choices or any infinite-sequence condition. By summability, $n b_{n+1}\to0$. Hence for any fixed positive lifting tolerance $1/M$ depending only on the cap and the margins just obtained, one can choose a finite head with $J b_{n+1}<1/(10M)$. This is a strict finite-prefix condition. In the truncated profile used by the search, the positive deviations that are at most the count cap in *days* are set to zero. Restoring those days increases the true tail width bound by at most that cap, and changes each selected ratio by at most the cap divided by $N$. The finite lifting estimates then apply to all sufficiently large $N$ with the accepted prefix; no bound on $n b_{n+1}$ is required for every prefix.

Here the spacing argument supplies certificates of arbitrarily large finite size on each individual infinite profile. Uniformity over *different* profiles comes from the finite-cover test, which also uses separate open certificates on the profiles of finite support.
