# Explicit concentration and deadline bands for three visits

The [later estimate](linear_concentration.md) improves the left side of (1) to a strict upper bound of $910000/a$, independently of these constants. The [logarithmic prefix comparison](../counterexamples/log_prefix.md#3-a-prescribed-lower-bound-on-the-minimum) improves the restricted task count below to $n<6.362a$.

Let $a$ be the shortest deadline and $\rho=\sum_i1/d_i\le1$. Write $D(I)$ for the minimum, over $L>0$ and $S=\{1,2\}$ or $\{1,3/2,3\}$, of
$$
 \sum_i\frac{\ell_{L,S}(d_i)}{d_i},\qquad
 \ell_{L,S}(d)=\min\left(1,\min_{s\in S}|\log(d/(Ls))|\right).
$$
All logarithms are natural. Every unschedulable instance with $a\ge2$ satisfies
$$
                  1-\rho+D(I)\le 3\cdot10^{19}\frac{1+\log a}{a}. \tag{1}
$$
Moreover, fix any minimum-deadline cutoff $A$. A counterexample with the fewest tasks among the instances whose deadlines are all at least $A$ has $n<65a$ and $d_{\max}<195a$. In such a counterexample with $a\ge10^{30}$, all but $a/100$ tasks lie within $a/100$ days of two centers $h,2h$ or three centers $2g,3g,6g$, with $h$ or $g$ a positive integer. This scale bounds the width and the exceptional count. A scheduling threshold requires the subsequent reductions for tasks outside the bands.

## Constants in the logarithmic estimate

Use the [price and grouping argument](../large_minimum/logarithmic_concentration.md). For an unschedulable rounded instance $J$ of density $\sigma$, let $H$ count the reciprocal of each distinct deadline once. The [daily quota inequality](../anchors/quota_rounding.md#price-error-with-few-deadline-classes) supplies deficits $b_d\ge0$ with
$$
 E=\sum_d (m_d/d)b_d<\sigma-1+4H/3 .
$$
Suppose $1/2\le\sigma\le2$, the minimum is at least 200, and $E<5\cdot10^{-9}$. Use the [harmonic ratio estimate and the common labels](../large_minimum/harmonic_concentration.md#ratios-between-two-deadlines-with-small-deficits) on the good classes $b_d\le10^{-8}$. The least deficit $b_*$ satisfies $\sigma b_*\le E$, so this class is good. The ratio error bound 600 and the labels $r_d\in[1,3]$ give a common $L=d_*/r_*$ with $|d/L-r_d|\le1800(b_d+b_*)$ on good classes. These prices are on actual dates. The relative error is at most $3.6\cdot10^{-5}$, so $|\log(d/(Lr_d))|\le1801(b_d+b_*)$ by the mean-value theorem. Bad classes have total density at most $10^8 E$. Thus
$$
               D(J)\le K E,\qquad K=100004000. \tag{2}
$$

Set $\varepsilon=10^{-9}$. Round each deadline down to the smallest deadline of its group in the logarithmic grouping proof. The six sides of the centers each use at most $3+2\log(a)/\varepsilon$ groups, since $\log(1+\varepsilon)\ge\varepsilon/2$. The weighted contribution of all far groups is at most $1/[a(1-e^{-\varepsilon})]\le2/(a\varepsilon)$. Writing $T=\sum_i\log(d_i/d_i')/d_i$ for the rounding error, we obtain
$$
 H\le16\cdot10^9(1+\log a)/a,\qquad T\le\varepsilon D(I)+1/a.
$$
For $a\ge10^{21}$, each log displacement is at most $\varepsilon+1/a$, hence $\sigma-\rho\le2T$ and $D(I)\le D(J)+T$ by the Lipschitz bound. The function $(1+\log a)/a$ decreases here, giving $H<8\cdot10^{-10}$ and $E<2T+4H/3<3.1\cdot10^{-9}$. Also $\sigma>1-4H/3>1/2$ and $\sigma\le1+2T<2$, as needed for (2). Combining the inequalities gives
$$
 \begin{aligned}
 D(I)&\le(2K+1)(\varepsilon D(I)+1/a)+4KH/3\\
 1-\rho&<2\varepsilon D(I)+2/a+4H/3 .
 \end{aligned}
$$
Since $(2K+1)\varepsilon<1/2$, the first line gives $D(I)\le2(2K+1)/a+8KH/3$. Together the two lines give (1) with $5\cdot10^{18}$ when $a\ge10^{21}$. At smaller $a$, $D(I)\le\rho$ and $a/(1+\log a)\le10^{21}/(1+21\log10)<3\cdot10^{19}$. This proves (1) on the full range.

## A shorter span under a prescribed minimum

Use the [restricted-minimality prefix and sum-of-squares bounds](../density_bounds/three_date_span.md#keeping-a-prescribed-lower-bound-on-the-minimum-deadline). Write $R_i=\sum_{j\le i}1/d_j$ and $Q=\sum_j1/d_j^2$ with deadlines in increasing order. Those bounds give
$$
                 aQ\le \frac98(a/n)^{1/3}-\frac{a}{8n},\qquad d_n\le3n-3. \tag{3}
$$
Take the first $i<n$ with $d_{i+1}\ge a+3i$. If no such $i$ exists, $d_j\le a+3(j-1)$ for all $j$ and integrating the decreasing reciprocal gives $\rho\ge\frac13\log(1+3n/a)$. Hence $n/a\le(e^3-1)/3<6.37$.

Otherwise write $x=i/a$. For $j\le i$ the same deadline bound gives
$$
 R_i\ge\tfrac13\log(1+3x),\qquad a\sum_{j\le i}1/d_j^2\ge\frac{x}{1+3x}
$$
by integrating on $[0,i]$. Tightening each suffix deadline by $3i$ preserves the minimum bound $A$ because $d_{i+1}-3i\ge a$. Its density must exceed 1, or the feasible prefix and tightened suffix could be concatenated. Subtracting the untightened suffix density gives
$$
 R_i<\sum_{j>i}\frac{3i/d_j^2}{1-3i/d_j}
        \le 3i(1+3x)\sum_{j>i}1/d_j^2.
$$
Adding the prefix contribution shows
$$
 aQ>\frac{x+\log(1+3x)/(9x)}{1+3x}>\frac7{25}. \tag{4}
$$
For the last inequality put $z=3x/(2+3x)$. Since $\log(1+3x)=2\operatorname{arctanh}z\ge2(z+z^3/3)$, it suffices that
$$
 P(z)=25z^4-50z^3+100z^2-63z+12>0.
$$
Here $P''(z)=300(z-1/2)^2+125\ge125$, $P(2/5)=6/25$ and $P'(2/5)=-3/5$. The quadratic tangent lower bound gives $P(z)\ge6/25-(3/5)^2/250>0$. Equations (3) and (4) now imply $n/a<(225/56)^3<65$ and $d_n<195a$. For a counterexample with the fewest tasks globally the [unrestricted span](../density_bounds/three_date_span.md) remains stronger.

## Width and number of exceptional tasks

Take a minimizing template from (1), put $C=3\cdot10^{19}$ and $r=\sqrt{C(1+\log a)/a}$, and suppose $0<r<1$. With $d_{\max}\le Ba$, the number of tasks whose log distance from every center exceeds $r$ is at most
$$
                Ba\,D(I)/r\le Ba r .
$$
Every other deadline is at most $Ba(e^r-1)\le Ba r/(1-r)$ days from a center. For $S=\{1,2\}$ round $L$ to the nearest $h$, changing each center by at most one day. For $S=\{1,3/2,3\}$ round $L/2$ to the nearest $g$, changing the centers by at most three days. Thus explicit bounds are $Ba r$ exceptions and radius $Ba r/(1-r)+3$.

Under restricted minimality use $B=195$. At $a\ge10^{30}$, $r<4.6\cdot10^{-5}$, and both bounds are below $a/100$. At least one task lies in a band since $n>a$; its deadline is at least $a$, which also makes the rounded scale positive. The stronger range $a\ge10^{40}$ gives $r<5.4\cdot10^{-10}$ and both bounds below $1.1\cdot10^{-7}a$. Neither estimate excludes the exceptional tasks.
