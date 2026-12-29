# Harmonic concentration with error proportional to $1/a$

[Quantitative results](README.md) · [Variation inside bands](../density_bounds/band_gain.md) · [Two classes](../few_classes/two_classes.md) · [Checker](../../scripts/density_bounds/check_linear_concentration.py)

For positive integer deadlines write $a=\min_i d_i$ and
$\rho=\sum_i 1/d_i$. Use the same distance as in the
[earlier estimate](quantitative_concentration.md), with natural logarithms:
$$
 D(I)=\min_{\substack{L>0\\S=\{1,2\}\ \text{or}\ \{1,3/2,3\}}}
   \sum_i\frac1{d_i}\min\left(1,\min_{s\in S}|\log(d_i/(Ls))|\right).
$$

**Analytic theorem.** Every infeasible instance of density at most one
satisfies
$$
                      1-\rho+D(I)<910000/a. \tag{1}
$$
This removes the logarithmic factor in the earlier explicit estimate.
No assumption of minimum task count or bounded span is needed. The
proof uses no search ledger or large-minimum cutoff. Its new ingredients
are an additive estimate inside narrow bands, a quantitative scheduling
gain for two populations, and a four-task calendar for three incompatible
populations. The bound is a necessary condition. It does not settle
density one.

## 1. Taking a group out of an infeasible instance

Fix such an instance. Let a nonempty subset of labels have density
$R>13/a$. It cannot have a schedule with deadlines
$\lfloor (R-13/a)d_i\rfloor$. Indeed put $p=R-13/a$. Give every
remaining label the deadline
$$
 \lfloor(1-p)d_i\rfloor>(1-R+12/a)d_i.
$$
If there are remaining labels, their density plus twelve over their
minimum is at most one. The [scaled-band theorem](../density_bounds/scaled_bands.md)
schedules them. The binary split at rate $p$ then gives a schedule
for the input. For a counterexample with globally fewest tasks the
same exclusion holds with 1 in place of 13, by minimality.

## 2. A quantitative two-class construction

Let $\Lambda=\{1,3/2,2,3\}$ and, for $r>1$, put
$$
 \delta(r)=\min_{s\in\Lambda}|r-s|/\max(r,s).
$$

**Lemma.** Take a real $J\ge14$, an integer $x$ with
$x\delta(r)\ge10J$, and $y=\lfloor rx\rfloor$. Put
$$
          U=\lfloor z\rfloor,\qquad V=\lfloor rz\rfloor,\qquad
          z\ge x+y/r-J+1 .
$$
Then $x$ tasks of deadline $U$ and $y$ of deadline $V$ admit three
visits.

**Proof.** We have $z\ge x$, $U\ge x+y/r-J$, $V\ge rx+y-rJ$,
and $y/r>x-1$. All ratios in $\Lambda$ are excluded. In particular
$(r-1)z\ge10J$ and $|r-2|z\ge20J$, so $V>U$ and $V-2U$ has
the sign of $r-2$. We apply the sufficient direction of the
[two-class test](../few_classes/two_classes.md#exact-test).

For $1<r<2$, put $Y=V-y$ and
$$
 P=\min\{x,\lfloor(V-x-y)/2\rfloor,\lfloor(U-x)/2\rfloor,2U-2x-y\}.
$$
In fact $P\ge4J$. The two numerators are at least
$(r-1)x-rJ\ge9rJ$ and $y/r-J>9J-1$.
The last term is at least $(2-r)y/r-2J>18J-2$.
If $x+y\le U$ we are done. Otherwise the required inequalities are
$$
 D_{\ell,m}+(\ell-3)P\ge0,\quad
 D_{\ell,m}=\max\{mY-\ell x,\ \ell(U-x)-my\}
         \qquad (\ell\ge1,\ m\ge0)
$$
on integer indices. These imply the test by minimizing over $m$.
For $m\ge\ell$ use $Y-x\ge2P$. For $\ell\ge2m$ the second
entry is at least
$(\ell-2m)(U-x)+m(2U-2x-y)$, which also suffices.
For all indices $D_{\ell,m}\ge-\ell J$. In fact the first entry is
at least $(mr-\ell)(x-J)-\ell J$ and the second is at least
$(\ell-mr)y/r-\ell J$. This handles $\ell\ge4$. At the remaining
pair $(3,2)$, use $|2r-3|x\ge30J$ in the appropriate entry to
obtain $D_{3,2}>0$.

For $r>2$ put $s=V-y-2x$ and $h=V-2U$. Then
$s\ge(r-2)x-rJ>0$. When $r>3$, $(r-3)x\ge10rJ$ implies
$s\ge x$ and we are done. For $2<r<3$,
$$
 \begin{aligned}
 3s-h &\ge (r-2)(2x-y/r)-(2r+2)J>0,\\
 U-h-x+s &=3U-3x-y\ge(3-r)y/r-3J>0 .
 \end{aligned}
$$
Here $(r-2)x\ge10rJ$ and $(3-r)x\ge30J$.
If $s<x$, then $0<h<U$ and the column capacity of the test is
$U-h\ge x-s$, as $3s\ge h$. This proves the lemma. $\square$

## 3. Representatives and their rounding costs

Since $1-\rho+D(I)\le1$, it suffices to treat $a\ge910000$.
Use the geometric grid and the at most 16 intervals meeting $[T,13T/4)$
in [the bounded-ratio argument](../density_bounds/band_gain.md#3-most-of-the-density-lies-in-a-bounded-ratio).
Keep these whole nonempty bands for now. The omitted density is less
than $247/a$. Use $w_i$ for the density of band $i$, $A_i$ for its
lower endpoint, $K=13/12$, and $b_i$ for a **median deadline weighted
by reciprocal deadline**. Each weak half has density at least $w_i/2$.
Since a weighted median minimizes absolute deviation, the numbers
$$
 c_i=\frac1{A_i}\sum_{d\text{ in }i}\frac{|d-b_i|}{d},
 \qquad E_i=\frac{14/a+c_i}{w_i}
$$
satisfy
$$
            \sum_i c_i\le\sum_i 2\mu_i/A_i<481/a,\qquad
            \sum_i w_iE_i<705/a . \tag{2}
$$
Indeed the harmonic mean gives deviation $2\mu_i$ in the notation
of [the band estimate](../density_bounds/band_gain.md), and
$2K\cdot222=481$. These costs bound the total log error in replacing
deadlines by their medians, by the mean-value theorem.

The upper half $d\ge b_i$ contains at least $b_i w_i/2$ tasks.
Rounding them all down to $b_i$ increases their density by at most
$c_i$. For $0<w\le w_i$ and any integer $k\le b_i w/2$, we can
select $k$ of them at total cost at most $wc_i/w_i$, by taking
the $k$ least expensive changes. This proportional cost is useful
even for widely different populations.

Suppose two of the bands have representatives $A=b_i<B=b_j$.
Set $r=B/A$, $w=\min(w_i,w_j)$. We claim
$$
         \delta(r)<22(E_i+E_j). \tag{3}
$$
Otherwise put $J=1+A(13/a+wc_i/w_i+wc_j/w_j)$.
Then $14\le J\le Aw(E_i+E_j)$.
Select $x=\lfloor Aw/2\rfloor$ tasks and $y=\lfloor rx\rfloor$
tasks from the respective upper halves. We have
$x\delta(r)\ge11J-1\ge10J$. Their true combined density $R$ satisfies
$$
          z=A(R-13/a)\ge x+y/r-J+1.
$$
The lemma gives a schedule even at the scaled **representative**
deadlines. This contradicts Section 1 since all selected deadlines
are at least their representatives. This proves (3).

## 4. Consistent ratios

Keep only bands with $E_i\le1/1232$. Discarded density in this step
is at most $1232\cdot705/a$ by (2). There is a retained band, since
$\rho>1-12/a$ by the scaled-band theorem and $a\ge910000$.

For every pair of retained representatives the larger divided by the
smaller is within a factor $28/27$ of an element of $\Lambda$, by
(3). Label the smallest representative 1 and the others by their
corresponding elements of $\Lambda$ relative to the smallest.
In increasing order the labels are nondecreasing. For any two labels
$s_i\le s_j$ their ratio $s_j/s_i$ is within a factor $(28/27)^3$
of the element assigned to this pair. The possible ratios are the
members of $\Lambda$ and $4/3$. The smallest factor between $4/3$ and
$\Lambda$ is $9/8>(28/27)^3$, and distinct elements of $\Lambda$ have
even larger separation. Thus $4/3$ cannot occur, and the assigned
pair ratio always equals $s_j/s_i$.

It remains to rule out the simultaneous labels $1,2,3$.
Take corresponding representatives $A,B,C$ and let $w$ be the
smallest of their densities. Select $t,t,2t$ tasks from their upper
halves with $t=\lfloor Aw/2\rfloor$. This is possible since
$C>2A$. The combined true density $R$ satisfies
$$
 A(R-13/a)\ \ge\
 t\left(1+\frac AB+\frac{2A}C\right)-Aw\sum_{i\text{ chosen}}E_i
 \ \ge\ \frac{17t}8-\frac{3Aw}{1232}
 \ >\ \frac{56t}{27}.
$$
The sum is over the three bands. The first inequality uses
$w\sum_i14/(aw_i)\ge14/a$. The last uses $Aw\ge1232\cdot14$ and
$17/8-56/27=11/216$.

The four-task word `AAABCDBBCDCD` has requirements at most
$(2,4,6,6)$. Replace each occurrence by its ordered list of $t$
copies, keeping four disjoint lists. First waits and gaps are then
at most $(2t,4t,6t,6t)$ on the corresponding copies.
Since $B/A\ge2\cdot27/28$ and $C/A\ge3\cdot27/28$, the displayed
density inequality covers these integer requirements at rate
$R-13/a$. Again Section 1 gives a contradiction.

Consequently all retained labels belong to one of the two sets in
(1). The exclusion of $1,2,3$ needs the three populations together.
Pairwise ratio compatibility alone would allow them.

## 5. Summing the errors

Choose a retained band $p$ of smallest $E_p$ and set $L=b_p/s_p$.
For any retained band $i$ we have
$$
 |\log(b_i/(Ls_i))|
 \le (28/27)\,22(E_i+E_p)\le(28/27)\,44E_i.
$$
Indeed (3) bounds the relative error of this pair, and
$-\log(1-v)\le(28/27)v$ for $v\le1/28$. Using (2) and the unit cap
on each discarded log cost gives
$$
 a(1-\rho+D(I))
 <12+247+1232\cdot705+481+(28/27)\cdot44\cdot705
 <910000.
$$
This proves (1). $\square$

## 6. Independent checks of the constructions

~~~sh
python3 -B 3-Visits/scripts/density_bounds/check_linear_concentration.py --limit 18
~~~

With assertions enabled the checker tests all distinct rational
ratios $1<r\le4$ with reduced denominator at most 18 outside
$\Lambda$, taking $J=14,29/2$ and the smallest $x$ meeting the
bound. It checks the two-class criterion at three values of $z$
(1,818 cases) and constructs and verifies an actual calendar at the
smallest $z$ (606 cases). It also checks the four-task word and the
final interleaving on inputs of 16,500 and 51,000 tasks. These
regression checks do not enter the proof.
