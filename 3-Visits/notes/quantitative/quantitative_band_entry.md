# From explicit concentration to one band or two populated binary bands

Consider a three-visit instance of reciprocal density at most one, minimum deadline at least $A$ and no schedule. Within that class choose an instance of minimum task count $n$. Write $a$ for its actual minimum, so $a\ge A$. This replacement is effective given a counterexample with $n_{\rm in}$ tasks. The [restricted-minimality bound](../density_bounds/three_date_span.md#keeping-a-prescribed-lower-bound-on-the-minimum-deadline) gives $d_{\max}\le3n-3$ for a true minimizer. Search in order of $n\le n_{\rm in}$ through sorted integer vectors in $[A,3n-3]^n$ of density at most one, deciding feasibility by testing words with three copies of each label. A minimizer belongs to this finite search.

## Recovering a span below twenty

Put $Q=\sum_i1/d_i^2$. The [concentration and prefix estimates](quantitative_concentration.md#a-shorter-span-under-a-prescribed-minimum) give $a<n<65a$, $d_{\max}<195a$, and either
$$
             n/a\le(e^3-1)/3<6.37\quad\text{or}\quad aQ>7/25 .
$$
In the latter case we can bound $n$ more tightly once the logarithmic concentration applies. Put
$$
 r=\sqrt{3\cdot10^{19}(1+\log a)/a}.
$$
All but $q\le195ar$ tasks lie at log distance at most $r$ from the two or three centers in the concentration theorem. Call the other $n'=n-q$ tasks ordinary. The centers are within a factor of three of each other, so the ratio between the largest and smallest ordinary deadlines is at most $3e^{2r}\le4$ for $r\le1/10$.

For $n'$ numbers $x_i=1/d_i$ in $[l,H]$ with $H/l\le4$, their mean $x$ satisfies
$$
 \frac1{n'}\sum_i x_i^2\le (H+l)x-Hl
       \le \frac{(H+l)^2}{4Hl}x^2\le\frac{25}{16}x^2.
$$
The first inequality follows from $(H-x_i)(x_i-l)\ge0$ and the second from a square. Write $Q'$ for the ordinary square sum. It follows that $n'Q'\le25/16$ since the ordinary density is at most one, and $Q'\le1/a$. Therefore
$$
 nQ\le n'Q'+qQ'+nq/a^2\le25/16+66q/a.
$$
If $q/a\le10^{-4}$, this is below $1.57$. The alternative $aQ>7/25$ then gives $n/a<1.57(25/7)<5.61$. Both alternatives yield
$$
                       n<6.37a,\qquad d_{\max}<19.11a .               \tag{1}
$$
This restores the span required by the [single-band sampling reduction](../large_minimum/sampling_template_bound.md#iterating-the-sample-reduction-while-preserving-a-large-minimum).

Round the centers to integers $h,2h$ or $2g,3g,6g$. The same ordinary tasks are within
$$
 w=\left\lceil195ar/(1-r)+3\right\rceil
$$
of their respective rounded centers. Use $u=w+q+1$, which satisfies $u/a\le 500r+5/a$ for $r\le1/10$. For example $a\ge10^{160}$ gives $u\le10^{-60}a$, and gives all conditions used in (1), since $(1+\log a)/a$ decreases. More generally, for any prescribed $0<z\le10^{-60}$ these bounds hold with $u\le za$ as soon as $a\ge10^{160}$ and $500r+5/a\le z$. Such a cutoff can be computed by doubling and upper-bounding the logarithm, or by using $1+\log a\le2\sqrt a$ and
$$
                  a\ge \max\bigl(10^{160},\,10/z,\,(10^{13}/z)^4\bigr).
                                                                    \tag{2}
$$
Rounding does not force any discarded label into the ordinary pool. Every population used below retains its designated labels.

## A linear cutoff for the two-to-three calendar

In the [nine-row construction for two populated bands](../two_three/two_three_sublinear_outliers.md), let $a_2,a_3$ count the ordinary tasks of deadlines $2g\pm w,3g\pm w$ and let $q$ count the others. With $u=w+q+1$ and $e_{\min}=+\infty$ if $q=0$, the following inequality suffices.
$$
                    \min(g,a_2,a_3,e_{\min})\ge10^7u.                 \tag{3}
$$
Here $e_{\min}$ refers only to the other tasks. The quantities in this section are local to this construction.

To verify it, put $T=3a_2+2a_3$. When the prefix-and-rotation case $T\le6g-6w-18q-12$ applies, $3q<e_{\min}$ and the remainder fits its two modular lists. Otherwise $6g-18u\le T\le6g+3w$. The upper bound uses density of the ordinary tasks. The fixed point in the construction gives $T\le V\le T+3q$, where $V$ is the sum of ordinary weights and exceptional charges. Original ordinary scaled deadlines $Y=jd$, $j=3,2$, satisfy $|Y-6g|\le3w$. Those transferred into the ordinary pool satisfy $V\le Y\le V+200u$. In particular all $Y\in[5g,7g]$ and $Y-V\le200u$.

A task is eligible for the outer table when $Y\ge V$. Each such task adds at most $3(200u+1)/(5g)<121u/g$ to the right hand side of the [eligibility inequality (3)](../two_three/two_three_sublinear_outliers.md#selecting-ordinary-tasks-for-the-two-outer-tables), whose total is at least one. Thus $E\ge g/(121u)$ tasks are eligible. Put $L=\min(8u,\lfloor E/15\rfloor)\ge2$. If $L=8u$, every original task has $V-Y\le 6u$, so none moves to an inner table. If $L<8u$, then $E<15(L+1)\le30L$. Each ordinary task with $V-Y>L$ contributes a negative term of magnitude at least $2L/(7g)$. Since their total magnitude is at most the positive sum, fewer than $13000u$ tasks move. The number $k$ of inner-table exceptions, counting these moves, is at most $13001u$. Per ordinary class, the moves, the helper assignments and the outer table use at most $13000u+4k+9L<66000u$ original labels. The eligible tasks can be reserved first. This establishes the supply required by the tables.

Their row size $G=(V-F)/6$ with $0\le F\le7$ satisfies $|G-g|\le5u$. For an ordinary task of weight $j$, write $p=6/j$. Both original bands meet the deadline bound $pg-9u$, and $jd\ge V$ gives the same bound on every transfer. The [nine-row visit bounds](../two_three/two_three_nine_rows.md#outer-and-inner-tables-and-their-date-bounds) for shorter spans are $45L+(p-1)(G+2)$ for the outer table and $(p-1)G+4+3L+3k$ for inner ordinary tasks. Both are less than $(p-1)g+40000u\le pg-9u$. For full spans an eligible outer task needs only $\lceil V/j\rceil$ days. The other retained ordinary tasks satisfy $jd\ge V-L$ and so allow $\lceil V/j\rceil-L+1$ days since $L\ge2$. The list first visits and the full-span outer, inner and list returns satisfy exactly these bounds by the tabulated cuts.

All original exceptions come before the moved tasks within the inner tables. A charge-three original finishes in $3L+3q$ days. A charge-one or charge-two original below $4T/5$ has the established strict inequality $(j+1)e>V+200u$ and incurs at most $V/(j+1)+3L+3q+6$, with $3L+3q+6\le33u$. For a charge-one original above the splitting point this last time is below $4T/5$ by $T\ge6g-18u$. The charge-zero tasks start at their sorted positions $V+s\le e_s$ (indexing this subgroup from one) and return in at most $G+2<4T/5$ days. Moved shorts finish in at most $3L+3k<40000u$ days, and moved longs require at most $V/3+3L+3k+6<2g+40000u\le3g-w$. This verifies (3) at both parities and all residues of the two counts.

## Dispatch to one band or a populated binary pair

Use $u$ from the original concentrated instance, with $u\le10^{-60}a$ as in (2). In the three-center case $g\ge(a-w)/6>a/7$ because at least one of the bands is populated. If both outer populations have at least $2000u$ tasks, the [three-band calendar](../harmonic/three_bands_with_outliers.md) applies since $g\ge2000u$ and every outlier deadline exceeds $100u$. Otherwise put an outer group with fewer than $2000u$ tasks into the exceptional list. Deleting the $2g$ group from the list of designated ordinary labels leaves a binary pair at $3g,6g$. Deleting the $6g$ group leaves $2g,3g$ with enlarged width-plus-count $u'<2001u$. In that case $g$ and every exceptional deadline exceed $10^7u'$. By (3), failure forces one of its two populations below $10^7u'$. Designating that whole population exceptional leaves one ordinary band, and the count $v_0$ of labels outside the designated population satisfies
$$
                  v_0<(10^7+1)2001u<3\cdot10^{10}u.                  \tag{4}
$$
For a designated population its center $G_0$ belongs to $[a-w,19.11a+w]\subset[a/2,20a]$ by (1) and a single surviving label.

The original two-center case and the three-center branch that kept $3g,6g$ both leave a binary pair $h,2h$, width $w$ and fewer than $2001u$ other labels (at most $q$ in the original two-center case). If the smaller genuine population has at most $10^{-50}a$ tasks, count it too among the exceptions. This yields one band with $v_0\le 10^{-50}a+2001u$. In both one-band branches, (1), (4), $a\ge 10^{160}$ and $u\le10^{-60}a$ give
$$
         w\le \nu G_0/4,\qquad v_0+2\le\nu G_0/10^4,\qquad
         m=n-v_0\ge v_0+S,
$$
where $\nu=10^{-44}$ and $S=42\cdot10^{102}$. At least one label survives in the main band since $n>a$ and the displayed bounds on $v_0$ apply. All deadlines are in $[a,20a]$. The [sample iteration](../large_minimum/sampling_template_bound.md#iterating-the-sample-reduction-while-preserving-a-large-minimum) now produces an infeasible instance with minimum at least $0.99a$ to which the [uniform $B$](../large_minimum/ratio_independent_exception_bound.md) applies. In particular this last implication uses the prescribed $S$ and $B$ unchanged.

The remaining binary alternative has $h\ge(a-w)/2>a/3$, $h\le20a$, both ordinary counts at least $10^{-52}h$, and fewer than $2001u$ other labels. Their smallest deadline is at least $a$ and their largest is below $19.11a$. For an arbitrarily small fixed tolerance on the width or on the ratio of this exceptional count to $h$, (2) supplies a computable entry scale.
