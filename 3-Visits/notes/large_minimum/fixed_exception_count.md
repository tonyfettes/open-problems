# Effective decision for unit density with a fixed number of exceptional tasks

**Theorem.** Given an integer $k\ge0$, a terminating algorithm decides the following assertion. Arbitrarily many tasks of common deadline $D$ together with at most $k$ tasks of arbitrary deadlines admit a 3-Visits schedule whenever density is at most one. If the assertion is false the algorithm can return a counterexample. The parameter is the **number of exceptional tasks**, with no bound on deadline offsets or ratios. For $k\le2$ a [direct construction](../common_deadline/two_exceptional_tasks.md) is available. The following decision procedure handles general $k$.

## Only a constant number of vacant columns are needed for the common deadline

Suppose a counterexample exists and choose one with the fewest tasks in this family. Let it have $m\ge1$ common tasks and $\ell\le k$ other tasks with deadlines $d_1,\dots,d_\ell$, and write $n=m+\ell$. If originally no task was designated common, choose one. For $\ell=0$ three rounds in fixed order suffice, so $\ell\ge1$. By density the integer $r=D-m$ is positive and

$$
\sum_{i=1}^{\ell}\frac D{d_i}\le r.
$$

If $r\ge3\ell$, the exceptions alone form a smaller member of the family and can be finished within the first $3\ell$ days. Follow with three rounds of common tasks, whose first visits are by day $3\ell+m\le D$ and whose return gaps are $m$. It therefore suffices to decide each pair $1\le\ell\le k$ and $1\le r<3\ell$. Moreover, every deadline in a minimal counterexample is below $3n-2$. Otherwise delete that task, schedule the rest and place the deleted task on the last three consecutive days. Fix $\ell,r$ and retain just the following linear restrictions:

$$
 D\ge r+1,\qquad D\le r d_i,\qquad
 1\le d_i\le 3(D-r+\ell).
$$

## Encoding all unschedulable parameters with finitely many date variables

Introduce three date variables per exceptional task. Require the $3\ell$ dates to be distinct, with first visits and successive gaps meeting each deadline. For the common tasks remove all used dates from $[1,3D]$, leaving $S$. Its cardinality equals $3D$ minus the number of exceptional visits in the interval. The window $[j+1,j+D]$ for $0\le j\le2D$ also lies entirely inside. Define $W(j)=D$ minus the number of exceptional visits in that window. Each such count is expressible using finitely many date comparisons and additions since at most $3\ell$ dates are counted.

By the [exact rank formula for one deadline](../anchors/quota_rounding.md), these dates extend to a complete schedule precisely when $|S|\ge3(D-r)$ and both window conditions below hold:

$$
\begin{aligned}
W(0)+2W(j)&\ge3(D-r) &&(0\le j\le D),\\
W(0)+W(j)+W(D+i)&\ge3(D-r) &&(0\le i\le j\le D).
\end{aligned}
$$

Existentially quantify the exceptional dates and negate to obtain a Presburger formula for unschedulability. Intersect with the preceding linear restrictions to obtain an effective finite union of linear sets. Each has form $b+\sum_{j=1}^s\mathbb N u_j$ with nonnegative integer base and generators, first coordinate $D$ and subsequent coordinates $d_i$. Discard zero generators. Every remaining generator has positive first coordinate, since otherwise moving along it would violate $d_i\le3(D-r+\ell)$. [Ginsburg and Spanier's equivalence theorem](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf)

## Checking density exactly in a linear set

If there are no generators, check the base directly. Otherwise for each vector $v$ with positive first coordinate, denote that coordinate by $v_0$ and put $\bar v=(v_1/v_0,\ldots,v_\ell/v_0)$. Let

$$
P=\operatorname{conv}\{\bar u_1,\ldots,\bar u_s\},\qquad
F(y)=\sum_{i=1}^\ell\frac1{y_i}.
$$

All normalized generators have coordinates in $[1/r,3]$, by taking limits along generators in the preceding linear constraints. Every coordinate of $\bar b$ is also at least $1/r$. The density requirement is exactly $F(\bar v)\le r$. The function $F$ is strictly convex on the positive orthant and hence has a unique minimizer on the compact polytope $P$, denoted $y_*$. The minimum $f=F(y_*)$ and the point $y_*$ can be represented and compared exactly as real algebraic numbers. Specifically, represent $P$ using nonnegative barycentric coordinates, clear positive denominators in the function value, and apply quantifier elimination over real closed fields to membership in $P$ and absence of any point with a smaller value. [Tarski's decision method for real algebra](https://www.jstor.org/stable/jj.8501420)

Write $y_*=\sum_j\lambda_j\bar u_j$ with nonnegative weights summing to one. Taking $t_j=\lfloor N\lambda_j/(u_j)_0\rfloor$ gives

$$
v(N)=b+\sum_j t_j u_j,\qquad
v_0(N)=N+O(1),\qquad
\bar v(N)=y_*+O(1/N).
$$

Consider the three possibilities in turn.

1. **$f<r$.** The displayed limit gives an integer counterexample for all sufficiently large indices.
2. **$f>r$.** For any $v$ using at least one generator, its normalized vector is a convex combination of $\bar b$ and some $z\in P$. The weight of the base is exactly $b_0/v_0$. On the region with every coordinate at least $1/r$, each partial derivative has absolute value at most $r^2$. Put $L=r^2\max_j\|\bar b-\bar u_j\|_1$, so $F(\bar v)\ge f-Lb_0/v_0$. Check $b$ separately and enumerate parameters satisfying $v_0\le Lb_0/(f-r)$. Every generator has positive first coordinate, so this enumeration is finite.
3. **$f=r$.** Put $h(y)=\sum_i(y_i-y_{*,i})/y_{*,i}^2$. The first-order condition gives $h\le0$ on $P$, and strict convexity gives $F(y)\ge r-h(y)$ with strict inequality for $y\ne y_*$. If $h(\bar b)<0$, every $\bar v$ satisfies $h(\bar v)<0$, ruling out a counterexample. If $h(\bar b)=0$, the only normalized vector that can satisfy density is $y_*$. It can occur only if all its coordinates are rational, which is decidable for real algebraic numbers. In that case clear denominators and check whether $v_i=y_{*,i}v_0$ admits nonnegative integer coefficients $t_j$, a linear integer feasibility problem.

Finally consider $f=r$ and $h(\bar b)>0$. Since $h(y_*)=0$, all generators with $\lambda_j>0$ in the convex combination above have $h(\bar u_j)=0$. Rounding therefore preserves the exact equality $h(\bar v(N))=b_0h(\bar b)/v_0(N)$. Expanding about $y_*$ for the function $F$, the preceding approximation gives

$$
F(\bar v(N))=r-\frac{b_0h(\bar b)}{v_0(N)}+O(N^{-2})<r
$$

for sufficiently large $N$. Thus an integer counterexample also exists in this tangent case. Once existence is decided, enumerate the linear set until an integer point satisfying the original rational density inequality is found. All steps terminate for the finitely many $\ell,r$ and linear sets.
