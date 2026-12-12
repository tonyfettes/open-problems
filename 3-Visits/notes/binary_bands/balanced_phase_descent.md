# Removing ordinary columns by choosing the phase of a smaller calendar

Let $m$ tasks have deadline $D$, let $b$ have deadline $2D$, and write $e_1,\ldots,e_q$ for arbitrary positive integer exceptional deadlines. The case $b=0$ gives one common deadline. The following reduction preserves a schedule from a smaller instance even when some exceptional deadlines have been rounded upwards.

## A finite reduction

Choose an integer $1\le k<D$, put $M=D-k$, and choose nonnegative $k_1,k_2$ with $k_1+k_2=k$, $k_1\le m$, $2k_2\le b$. In the smaller instance retain $m-k_1$ tasks of deadline $M$ and $b-2k_2$ of deadline $2M$. Give each exception an integer deadline $E_i\ge1$, and put
$$
\alpha_i=e_i/D,qquad \eta_i=E_i-M\alpha_i .
$$
Suppose that the smaller instance has a schedule and
$$
3\frac{D}{M}\sum_{i=1}^q\max(0,\eta_i)<1. \tag{1}
$$
Then the original instance has a schedule.

Indeed, for $0\le x<1$ send virtual day $t$ to
$$
F_x(t)=\lfloor Dt/M+x\rfloor .
$$
This map is strictly increasing, satisfies $F_x(0)=0$ and $F_x(t+M)=F_x(t)+D$. Its positive image omits exactly $k$ residues modulo $D$. Assign one removed short task to each of $k_1$ of these residues and two removed long tasks in alternation to each remaining residue. The retained ordinary tasks lift with their original first-visit and return bounds by periodicity and monotonicity.

For a virtual gap from $u$ to $u+l$, including $u=0$ for a first visit, its real length is one of $\lfloor Dl/M\rfloor,\lceil Dl/M\rceil$. For uniform $x$ its mean is $Dl/M$. Thus when $l\le E_i$, the measure of phases giving length greater than the integer $e_i$ is at most $(D/M)\max(0,\eta_i)$, with the bound trivial when it exceeds one. There are three gaps per exception. By (1) some phase satisfies all of them. It can also be found by testing the finitely many endpoints of the intervals of constant $F_x$ on the schedule dates.

If $\rho,\rho'$ are the original and reduced densities, the exact density identity is
$$
M(1-\rho')=D(1-\rho)+\sum_i\frac{\eta_i}{\alpha_i E_i}. \tag{2}
$$
This follows by comparing $D/e_i=1/\alpha_i$ with $M/E_i$ and subtracting the $k$ ordinary columns. Thus if $\rho\le1$, it suffices that the sum on the right is nonnegative for the reduced instance also to have density at most one. Both (1) and (2) can be checked in rational arithmetic. An infeasible instance satisfying the two tests yields a smaller infeasible instance of density at most one. This is a descent criterion, and a positive solution follows whenever the resulting instance has a schedule.

## A restriction on the limits of instances admitting no reduction

Consider a sequence with $D\to\infty$, fixed $q$, and $e_i/D\to a_i\in(0,\infty)$. Assume $m+\lfloor b/2\rfloor\to\infty$ so any fixed number of columns can eventually be removed. Suppose that density is at most one and that there is no choice satisfying (1) and $\rho'\le1$. In particular this last property is necessary for any counterexample minimal in task count among *all* counterexamples of density at most one. The following are restrictions on such sequences.

First, taking $k=1$ and $E_i=\lfloor (D-1)e_i/D\rfloor$ gives (1) automatically. We have $-1<\eta_i\le0$ and $\sum_i|\eta_i|/(\alpha_i E_i)=O(1/D)$, so (2) implies
$$
1-\rho=O(D^{-2}),\qquad
\sum_i1/a_i\in\tfrac12\mathbb Z .
$$
For the second assertion, $D-m-b/2$ is a half-integer and differs from $\sum_i D/e_i$ by $D(1-\rho)=O(1/D)$. With $b=0$ the limit is an integer.

There is also a restriction on the vector $a$. Define
$$
L=\{n\in\mathbb Z^q:n\cdot a\in\mathbb Q\},
\qquad V=\{v\in\mathbb R^q:n\cdot v=0\text{ for all }n\in L\}.
$$
Then
$$
(a_1^{-2},\ldots,a_q^{-2})\in V^\perp . \tag{3}
$$
To prove this, write $w_i=a_i^{-2}$ and suppose $w$ is nonzero on $V$. Take $v\in V$ with $w\cdot v>0$, scaled down until $\sum_i|v_i|<1/12$. The [inhomogeneous Kronecker approximation theorem](https://www.cs.ox.ac.uk/people/james.worrell/ultimate4.pdf#page=7) gives a fixed positive integer $k$ with the centered fractional parts of $ka_i$ arbitrarily close to $v_i$. Indeed every integral relation $n\cdot a\in\mathbb Z$ satisfies $n\cdot v=0$. We choose the approximation so that the resulting vector has positive scalar product with $w$ and sum of absolute values below $1/8$.

For each actual instance choose $E_i=e_i-\operatorname{round}(k e_i/D)$. Then $\eta_i$ is the centered fractional part of $k e_i/D$. Nearest integers are unique here for large $D$. These errors converge to the chosen vector, so (1) holds since $D/M\to1$. Multiplying the sum in (2) by $M$, its limit is the positive scalar product with $w$, since $E_i/M\to a_i$. Thus the smaller instance has density at most one, a contradiction.

Equivalently, $a$ is the unique positive minimizer of $\sum_i 1/x_i$ on its rational affine hull $a+V$. Equation (3) is the stationary condition there, and the Hessian on the positive orthant is positive definite. There are only countably many rational affine subspaces. In fact every coordinate of such an $a$ is algebraic because the rational affine equations, positivity and the stationarity equations in a rational basis of $V$ define a singleton by strict convexity, and a singleton defined by polynomial equalities and inequalities over the rationals has algebraic coordinates. In particular a transcendental limiting ratio or a failure of (3) yields a valid reduction along all sufficiently large terms of the chosen sequence.

The same stationary condition holds if the ordinary deadlines are $jD+s_i$ with $j\in\{1,2\}$, their total absolute deviation $\sum_i|s_i|=o(D)$, and arbitrarily many exact ordinary columns are removable. In the proof of (3) give the retained ordinary tasks virtual deadlines $jM+s_i$. Their errors relative to multiplication by $M/D$ are $ks_i/D$. The sum of the extra bad-phase bounds in (1) is $o(1)$, and their contribution to the density correction after multiplication by $M$ is also $o(1)$, since their normalized deadlines stay bounded away from zero. The same strict margins therefore suffice.

## Fixed rational slopes with integer-day perturbations

Fix rational $a_i>0$ and constants $c_i$ and consider integer inputs $e_i=a_iD+c_i$. Suppose $R=D-m-b/2$ is fixed, allowing all compatible ordinary counts. Choose a positive integer $k$ clearing the denominators of the $a_i$. For all sufficiently large density-at-most-one members of this family, the preceding reduction applies with
$$
E_i=e_i-ka_i=a_i(D-k)+c_i .
$$
The reduced instance has the same $R$ and belongs to the same family. Thus verification of all feasible-density members reduces to finitely many initial scales.

Here $\eta_i=kc_i/D$, so (1) holds for large $D$ even with mixed signs. To check the reduced density, write $A(x)=\sum_i1/(a_i+c_i x)$. The original density is at most one precisely when $A(1/D)\le R$. If $A(0)<R$, both scales meet the density bound eventually. If $A(0)>R$, the large-scale assertion is vacuous. In the remaining case $A(0)=R$, the first-order change is $A'(0)=-\sum_i c_i/a_i^2$. A positive derivative gives no large feasible-density members. If it is negative, both $A(1/D)$ and $A(1/(D-k))$ are below $R$ for sufficiently large $D$. If it vanishes and some $c_i\ne0$, strict convexity of $A$ near zero gives $A(x)>R$ for every sufficiently small $x>0$. If every $c_i=0$, density remains at the endpoint on both scales. Finally $m+\lfloor b/2\rfloor\ge D-R-1/2$ supplies enough columns to remove for large $D$. For rational $c_i$ a cutoff can be computed by clearing positive denominators in these one-variable inequalities. The reduction does not assume a bound on the number of distinct exceptional slopes other than its being fixed.
