# A logarithmic bound on the spread of deadlines in a counterexample

A [later estimate](../quantitative/linear_concentration.md) replaces the logarithmic loss by an explicit bound $910000/a$ using constructive schedules and simultaneous prefix rounding.

Let the positive integer deadlines be $d_i$, let $a=\min_i d_i$, and let
$\rho=\sum_i 1/d_i\le1$. Write $S_2=\{1,2\}$ and
$S_3=\{1,3/2,3\}$. For either set $S$ and any scale $L>0$, put

$$
 \ell_{L,S}(d)=\min\bigl(1,\min_{s\in S}|\log(d/(Ls))|\bigr),
 \qquad D(I)=\inf_{L,S}\sum_i\frac{\ell_{L,S}(d_i)}{d_i}.
$$

**Theorem.** For some absolute constant $C$, every unschedulable
three-visit instance $I$ with $a\ge2$ satisfies

$$
 (1-\rho)+D(I)\le C\frac{1+\log a}{a}.
 \tag{1}
$$

There is no upper bound on the largest deadline or the number of distinct
deadlines in the hypotheses. The infimum is attained for a nonempty instance:
the objective is continuous in $\log L$, equals $\rho$ outside a bounded
interval, and is strictly smaller when a center coincides with an input
deadline. Using truncated logarithmic distance only changes absolute constants
relative to the [earlier harmonic concentration bound](harmonic_concentration.md).

## The price estimate on actual dates

We use the following consequence of the [daily rounding theorem](../anchors/quota_rounding.md#price-error-with-few-deadline-classes)
and the [harmonic ratio proof](harmonic_concentration.md#ratios-between-two-deadlines-with-small-deficits).
Let $J$ be an unschedulable instance of density $\sigma$, write $m_d$ for its
multiplicities and $H=\sum_{d:m_d>0}1/d$. The dual of daily rounding gives
prices of total mass one, cheapest weak-triple prices $c_d$, and
deficits $b_d=1-dc_d\ge0$ satisfying

$$
 0\le E:=\sum_d(m_d/d)b_d<\sigma-1+4H/3.
 \tag{2}
$$

Indeed $\sum_d(m_d+4/3)c_d>1$ and $c_d\le1/d$. In particular (2) also
applies if tightening deadlines has taken $\sigma$ slightly above one.

For $1/2\le\sigma\le2$, minimum deadline at least 200 and $E$ smaller
than an absolute constant, these same prices give

$$
 D(J)\le K E
 \tag{3}
$$

for an absolute $K$. To see precisely which part of the harmonic ratio
proof is used, take its good classes $b_d\le\delta=10^{-8}$. The
pairwise ratio bound and the exclusion of incompatible labels there concern
only the price distribution and the good deadlines. They assign all good
deadlines labels $r_d$ in a single $S_2$ or $S_3$. The class $d_*$
of least deficit has $b_*\le E/\sigma\le2E$, so it is good. Taking
$L=d_*/r_{d_*}$, the pairwise estimate gives
$|d/L-r_d|\le C_0(b_d+b_*)$ on the good classes. These are prices on
actual dates, so there is no block-rounding term. Since the labels lie
between 1 and 3, the same estimate up to an absolute factor bounds the log
distance. The bad classes have total density at most $E/\delta$.
Summation and $\sigma b_*\le E$ give (3).

## Grouping deadlines at a precision determined by their distance to the centers

Fix a minimizing template for $I$. Use coordinates $x=\log(d/a)\ge0$
and centers $z_s=\log(Ls/a)$. Fix a small absolute $0<\varepsilon<1/4$,
to be chosen after (3). If the distance to the nearest center is at most one,
assign the task to that center, breaking ties consistently, and to one side
of it. On each side group distances less than $1/a$ together. For distances
from $1/a$ to one, use intervals with endpoints
$(1+\varepsilon)^j/a$ for integers $j\ge0$, truncating the last
interval at one. For all tasks farther than one from every center, group by
the intervals $[j\varepsilon,(j+1)\varepsilon)$ in $x$.

Replace each occupied group's deadlines by its smallest actual deadline
$d'$. This preserves unschedulability and the global minimum $a$.
For each task the change $t_i=\log(d_i/d'_i)$ satisfies

$$
 0\le t_i\le\varepsilon\ell_{L,S}(d_i)+1/a.
$$

Each of the at most six sides contributes
$O_\varepsilon(1+\log a)$ groups, each of reciprocal weight at most
$1/a$ when counted once. In far interval $j$, that weight is at most
$e^{-j\varepsilon}/a$. Thus the rounded instance $J$ has

$$
 H\le C_\varepsilon(1+\log a)/a,
 \qquad A:=\sum_i t_i/d_i\le\varepsilon D(I)+1/a.
 \tag{4}
$$

For sufficiently large $a$, $e^{t_i}-1\le2t_i$, whence its density
satisfies $\sigma-\rho\le2A$. For any template, truncated distance to
its centers is 1-Lipschitz in log coordinates. Also $1/d_i\le1/d'_i$.
Applying this to a minimizing template of $J$ gives $D(I)\le D(J)+A$.
The two minimizing templates may differ.

## Absorbing the rounding error

Choose $\varepsilon$ so small that $(2K+1)\varepsilon<1/2$ and
$2\varepsilon$ is smaller than half the smallness cutoff for (3).
Since $D(I)\le1$, equations (2) and (4) give
$E<2A+4H/3$, which is small enough for all sufficiently large $a$.
Also (2) implies $\sigma>1-4H/3\ge1/2$, and $\sigma\le1+2A\le2$.
Consequently

$$
 D(I)\le KE+A\le(2K+1)A+4KH/3.
$$

Insert (4) and absorb the term $(2K+1)\varepsilon D(I)$ to obtain (1)
for $D(I)$. From (2), $1-\rho<2A+4H/3$, which proves the density
part as well. Enlarging $C$ covers the bounded initial range of $a$.

## Consequences

* For sufficiently large $a$, density below
  $1-C(1+\log a)/a$ suffices without restrictions on the deadlines.
* Every counterexample for sufficiently large $a$ repeats some integer
  deadline at least $c a/(1+\log a)$ times, for an absolute $c>0$.
  Indeed $\rho\ge3/4$ by (1). Put $r=4C(1+\log a)/a<1/2$.
  The deadlines within log distance $r$ of the centers carry density
  at least $1/2$. Some center $h$ therefore has density at least $1/6$
  in $[he^{-r},he^r]$, and $h\ge ae^{-r}$. This interval contains at
  most $1+3hr$ integers and at least $he^{-r}/6$ tasks. Dividing gives
  the claim even when $h/a$ is unbounded.
* If in addition $d_{\max}\le Ba$ for fixed $B$, at least half of the
  density lies within $O_B(1+\log a)$ **days** of at most three centers.
  The estimate controls average distance. At density one it allows
  individual exceptions far from all three centers.
