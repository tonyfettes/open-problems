# How far can a counterexample lie from two sets of harmonic ratios?

**Theorem.** There are absolute constants $C,a_0$ with the following property. Consider any unschedulable 3-Visits instance of density $\rho=\sum_i1/d_i\le1$ and let $a=\min_i d_i\ge a_0$. There exist a real $L>0$ and a set
$$
 S=\{1,2\}\quad\text{or}\quad S=\{1,3/2,3\},
$$
such that
$$
 \sum_i\frac1{d_i}\min\bigl(1,\operatorname{dist}(d_i/L,S)\bigr)
 \le \frac C{\sqrt a}. \tag{1}
$$
and $1-\rho=O(a^{-1/2})$. The ratio of largest to smallest deadline is unrestricted. Truncating the distance ensures that an extremely long task with tiny density contributes at most its own density to the error. For any fixed $0<v\le1$, tasks whose normalized distance from $S$ exceeds $v$ have total density at most $C/(v\sqrt a)$.

## Ratios between two deadlines with small deficits

Use [rounding with six vacancies and the single-deadline stability lemma](../counterexamples/multiplicity_growth.md). Put $h=\lfloor\sqrt a\rfloor$ and let the block deadline be $j(d)=\lfloor d/h\rfloor-1$. There exist nonnegative block prices $p_t$ summing to one. If $c_j$ is the price of the cheapest legal triple of its class and $b_j=1-jc_j$ its deficit, then
$$
 0\le b_j\le1,\qquad \sum_i b_{j(d_i)}/d_i < E:=4h/a+6/h.
$$
These estimates also give $\rho>(1-2h/a)(1-6/h)$. For each $j$, projecting the prices modulo $j$ gives a uniform component of mass $1-b_j$. There is also a nonnegative sequence $q$ such that $\sum_t q_t=c_j$ and $q_1\ge c_j/3$, and
$$
 \bigl\|p-p^*\bigr\|_1\le9b_j,\qquad p_t^*=\sum_{v=0}^{j-1}q_{t-v}.
$$
Fix $\delta=10^{-8}$, and call a class good when $b_j\le\delta$. Take $a$ large enough that $\rho\ge1/2$ and $2E<\delta$ and all block deadlines are at least 200. There is at least one good class. Write $s$ for the smallest good deadline. Every good class $j$ lies in $[s,4s]$. Indeed, the first $3s$ blocks have total price at least $1-b_s$. When $j>3s$, counting the same interval modulo $j$ bounds its total price by $3s/j+b_j$. Thus $j\le3s/(1-2\delta)$.

For good classes $j,e$ put $r=j/e\in[1/4,4]$. Normalize the sequence for $j$, namely $q$, to a probability distribution $\gamma=q/c_j$. Its first block has mass at least $1/3$. Write $\widehat\gamma(x)=\sum_t\gamma_t\exp(-2\pi ixt)$. The kernel with its peak on this first block,
$$
 \Phi(t)=\tfrac14\left|\sum_{u=0}^{3}\exp(2\pi iu(t-1)/e)\right|^2
$$
is nonnegative and at $t=1$ equals four. Its average against $\gamma$ is therefore at least $4/3$. In its expansion the constant term is one and the absolute values of the other coefficients sum to three. Thus at least one $k\in\{1,2,3\}$ satisfies $|\widehat\gamma(k/e)|\ge1/9$.

The uniform component modulo $e$ and $e>3$ give $|\widehat p(k/e)|\le b_e$, hence $|\widehat p^*(k/e)|\le b_e+9b_j$. On the other hand, the interval convolution formula gives
$$
 |\widehat p^*(k/e)|=(1-b_j)\,|\widehat\gamma(k/e)|
 \frac{|\sin(\pi k r)|}{j|\sin(\pi k/e)|}.
$$
Using $|\sin(\pi x)|\ge2\operatorname{dist}(x,\mathbb Z)$ and $j|\sin(\pi k/e)|\le\pi k r$ yields a positive integer $l$ satisfying
$$
 |r-l/k|\le600(b_j+b_e). \tag{2}
$$
Positivity follows from $r\ge1/4$ and error less than $1200\delta$. Exchange $j,e$ to get the same accuracy for $1/r\approx l'/k'$ with $1\le k'\le3$. The product of the approximating fractions differs from one by less than $1/9$ and has denominator at most nine, so it equals one. Thus the reduced fraction in (2) belongs to the fixed set
$$
 \mathcal R=\{1/3,1/2,2/3,1,3/2,2,3\}.
$$
Distinct elements of the set are separated by at least $1/6$, so the approximating ratio is unique.

## One set of ratios for all good classes

Use (2) to associate $j/s$ with a label $r_j\in\{1,3/2,2,3\}$. The label $3/2$ cannot occur together with two. Otherwise the ratio of the corresponding classes would be close to $4/3$ and, by (2), close to $\mathcal R$, with combined error less than $1/6$.

It remains to exclude coexistence of labels two and three. Suppose $j/s$ is near three and $e/s$ near two. For all $1\le t\le s$ the legal weak pattern $(t,t,t)$ gives $p_t\ge (1-b_s)/(3s)$. Put $m=\lfloor s/100\rfloor\ge s/200$. Since $m<j$, for $t\le m$ we have $p^*_t\le c_j\gamma([1,m])$. Sum the lower bounds for the actual prices and use the $9b_j$ error bound to obtain
$$
 \gamma([1,m])\ge j\left(\frac{1-b_s}{3s}-\frac{9b_j}{m}\right)>0.99 ,
$$
The last step uses $j/s\ge3-1200\delta$. Since $m/e\le1/100$, we have $\Re\widehat\gamma(1/e)\ge0.99\cos(2\pi/100)-0.01>0.97$. Here $1.49<j/e<1.51$, so the convolution formula at $k=1$ yields $|\widehat p^*(1/e)|>0.17$, contradicting $|\widehat p^*(1/e)|\le b_e+9b_j\le10\delta$. Therefore all labels belong to the same $S$ from the theorem.

## Weighting errors by the deficits of individual deadlines

Among all classes present choose one of minimum deficit, $j_*$. Then $b_{j_*}\le E/\rho\le2E$. This class is good, but the deficit of $s$ itself may be much greater than $E$, so use scale $L=h j_*/r_{j_*}$. For every good class $j$ the unique fraction approximating $j/j_*$ is $r_j/r_{j_*}$. Indeed, both labels belong to one $S$, the fraction belongs to $\mathcal R$ and their approximations relative to $s$ give error less than $0.001$. Hence (2) and $0<d/h-j(d)<2$ give
$$
 |d/L-r_j|\le1800(b_j+b_{j_*})+6/j_*.
$$
The last error is $O(1/\sqrt a)$ since $j_*\ge a/h-2$. Multiply by $1/d$ and sum over good classes to obtain a contribution of $O(E+1/\sqrt a)$. The bad classes contribute at most their total density, which is at most $E/\delta$. This proves (1). The conservative numerical constants only make the independence from the input explicit.

## Error in days for a fixed number of distinct deadlines

The price analysis needed only an upper bound for the weighted deficit and a sufficiently large minimum block deadline. [Day-by-day quota rounding](../anchors/quota_rounding.md) gives another set of prices directly on actual dates with error $E=O(\sum_{d\text{ present}}1/d)\le O(q/a)$, where $q$ counts distinct deadlines. Repeat the proof taking $j(d)=d$ and $L=j_*/r_{j_*}$. The final $6/j_*$ term from rounding the block deadline then disappears. For fixed $q$ the right side of (1) can thus be replaced by $C'q/a$. If $d_{\max}\le Ba$ and every class contributes density at least $\sigma>0$, the distance in days from each deadline to the same set $LS$ is $O_{q,B,\sigma}(1)$.
