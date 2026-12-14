# A unit-density counterexample must have a deadline of square-root multiplicity

A [subsequent bound](../density_bounds/band_gain.md) gives multiplicity greater than $a/34000$ at every minimum $a$ by another method.

**Theorem.** There are absolute constants $c>0$ and $a_0$ with the following property. If a 3-Visits instance of density at most 1 and minimum deadline $a\ge a_0$ is unschedulable, some integer deadline occurs at least $c\sqrt a$ times. The deadline ratio and number of distinct deadlines may be arbitrarily large.

We may take $a_0=2^{44}$ and $c=5\cdot10^{-7}$. Thus in a family with $a\to\infty$ and maximum multiplicity $o(\sqrt a)$, all sufficiently late instances are schedulable. We also prove that at least half a unit of density in any hypothetical counterexample lies in the union of nine short intervals. Their widths relative to the corresponding deadline scale are $O(1/\sqrt a)$.

## Six spare slots per block suffice for rounding

Partition the calendar into blocks. A legal pattern assigns three visit blocks to a task of a given class. A pattern can use a block repeatedly, with coefficient equal to its actual visit count. Suppose a fractional allocation gives each class total pattern mass equal to its integer number of tasks. It can be rounded while preserving every class total and increasing each block load by at most 6.

Fix the integer part of each variable and adjust only its fractional part. At each step preserve the class totals and the retained block-load equalities. Fix a variable when it reaches 0 or 1. If $v>0$ variables remain unfixed, they involve at most $v/2$ classes. Each remaining class total is integral, so no class can have exactly one variable strictly between 0 and 1. The sum of all block coefficients in these columns is at most $3v$. If a retained block has remaining coefficients summing to at most 6, drop its equality. Its load can subsequently increase by at most 6. Otherwise fewer than $v/2$ blocks remain. There are then fewer than $v$ retained equalities. Move in a nonzero direction in their null space until some variable reaches a boundary. Each step drops an equality or fixes a variable, proving the claim in finitely many steps.

## Nearly uniform residue-class prices from a counterexample

Take block length $h=\lfloor\sqrt a\rfloor$, with $a$ large enough that $h>6$. Assign deadline $d$ the following deadline in blocks,

$$
j(d)=\lfloor d/h\rfloor-1.
$$

The available block triples $(u,v,w)$ satisfy $1\le u\le j$, $u\le v\le u+j$, and $v\le w\le v+j$. Each block can hold $h$ visits. Order repeated visits to the same task within a block by day. Consecutive visits are at most $(j+1)h-1\le d$ days apart, and the first visit meets its deadline.

An unschedulable instance has no fractional pattern allocation of capacity $h-6$, since the preceding rounding would give an integer allocation of capacity $h$. Finite linear programming duality gives nonnegative block prices $p_t$ with $\sum_t p_t=1$. Write $c_j$ for the minimum total price of a legal triple, counting repeated visits with multiplicity. Then

$$
\sum_i c_{j(d_i)}>h-6 .
$$

The primal program minimizes the common block capacity subject to the class totals. Each class's dual variable is at most the total price of each of its patterns, so it may be taken to be the minimum such price.

For every $1\le u\le j$, the equally spaced pattern $(u,u+j,u+2j)$ is legal. Let $b_j=1-jc_j$. These $j$ patterns have total price at most 1, so $b_j\ge0$. Also $d-2h<hj(d)\le d$, hence when $2h/a\le1/2$,

$$
\sum_i\frac{b_{j(d_i)}}{d_i}
\ \le\ \sum_i\frac{1}{hj(d_i)}-\frac1h\sum_i c_{j(d_i)}
\ <\ \frac{4h}{a}+\frac6h=:E_a .
$$

The same bound gives $\rho>(1-2h/a)(1-6/h)$, hence $\rho\to1$. Set $\eta=4E_a=O(a^{-1/2})$ and call a class good if $b_j\le\eta$. Bad classes contribute density less than $1/4$, so good classes contribute at least $1/2$, taking $a$ large enough that $\rho\ge3/4$.

Each good class has two properties. The total price after $3j$ is at most $b_j$. Also, projecting all prices onto residues modulo $j$ gives each residue mass at least $c_j$. The projection is uniform mass $1-b_j$ plus a nonnegative remainder of mass $b_j$.

Let $j_0$ be the smallest good block deadline. The first $3j_0$ blocks have total price at least $1-\eta$. For any good class $j>3j_0$, the first $3j_0$ residues modulo $j$ have total mass at most $3j_0/j+\eta$ and at least the total price of the first $3j_0$ blocks. Thus

$$
j_0\le j\le\frac{3j_0}{1-2\eta}\le4j_0
$$

holds for every good class, where the last step uses $\eta\le1/8$. This removes the need for an a priori bound on the longest-to-shortest deadline ratio.

## Approximating nearly uniform prices by nonnegative window weights

We prove a finite stability lemma. Fix any block deadline $j$ and abbreviate $c_j=c'$ and $b_j=b$. There is a sequence $p^*$ such that

$$
\sum_t|p^*_t-p_t|\le9b,\qquad
p^*_t=\sum_{m=0}^{j-1}q_{t-m},\qquad
q_t\ge0,\quad \sum_tq_t=c',\quad q_1\ge c'/3 .
$$

where $q$ is supported on $[1,2j+1]$ and $p^*$ on $[1,3j]$. At $b=0$ this gives an exact nonnegative window decomposition.

**Proof.** For $s=1,\ldots,j$ write $A_s=p_s$, $B_s=p_{j+s}$, $C_s=p_{2j+s}$, and $e_s=A_s+B_s+C_s-c'\ge0$. Then $U=\sum_s e_s\le b$, and the mass beyond the first $3j$ blocks is exactly $b-U$. Set

$$
A'_s=\min_{t\ge s}A_t,\qquad C'_s=\min_{t\le s}C_t
$$

Both minima range only over $1,\ldots,j$. In an equally spaced pattern the first visit may move right and the last visit left, giving $0\le A_s-A'_s\le e_s$ and $0\le C_s-C'_s\le e_s$. The weakly increasing pattern $(s,s,s)$ gives $A_s\ge c'/3$ for each phase. For any $s\le v$, the legal pattern $(s,j+s,j+v)$ gives $B_v\ge C_s-e_s$. Combining this with the phase total at $v$ and nonnegativity yields

$$
A'_v+C'_s-c'\le A_v+C_s-c'\le e_v+e_s .
$$

Choose $\alpha$ to minimize $\sum_s (A'_s-\alpha)_++\sum_s(C'_s-(c'-\alpha))_+$, where $(x)_+=\max(x,0)$. The minimum is the maximum over $0\le k\le j$ of the sum of the largest $k$ entries of $A'$ plus the largest $k$ entries of $C'$ minus $kc'$. To see this, sort the two lists separately in descending order as $x_i,y_i$. For any $\alpha$, their first $k$ terms give the claimed lower bound. Let $k$ be the number of entries with $x_i+y_i>c'$. Choosing $\alpha$ so that $x_{k+1}\le\alpha\le x_k$ and $y_{k+1}\le c'-\alpha\le y_k$ attains equality. At the endpoints $k=0,j$ use only the bounds that exist. An optimum lies in $[c'/3,c']$, since $A'_s\ge c'/3$ and $C'_s\ge0$ hold throughout, and moving any exterior $\alpha$ to the nearest endpoint cannot increase the objective.

Since $A'$ is nondecreasing and $C'$ nonincreasing, the largest $k$ entries of $C'$ occur at $s=1,\ldots,k$ and the largest $k$ entries of $A'$ at $v=j-k+s$. This pairing satisfies $s\le v$, so the above maximum is at most $2U$. Define

$$
A^*_s=\min(A'_s,\alpha),\qquad
C^*_s=\min(C'_s,c'-\alpha),\qquad B^*_s=c'-A^*_s-C^*_s .
$$

Concatenate these three segments to form $p^*$, followed by zeros. All entries are nonnegative, each phase sums to $c'$ over the three segments, and $A^*_1\ge c'/3$. The losses from taking the two minima give
$\sum(A_s-A^*_s+C_s-C^*_s)\le4U$. By $B_s-B^*_s=e_s-(A_s-A^*_s)-(C_s-C^*_s)$, the sum of absolute errors over the three segments is at most $9U$. Including the exterior mass $b-U$ bounds total error by $9b$.

For the convolution decomposition, extend $p^*$ by zero on both sides and set $q_t=\sum_{\ell\ge0}(p^*_{t-\ell j}-p^*_{t-\ell j-1})$. Telescoping gives $p^*_t=\sum_{m=0}^{j-1}q_{t-m}$. In the first segment $q_1=A^*_1$, and the interior values of $q$ are nonnegative forward differences of $A^*$. The second segment starts with $q_{j+1}=c'-C^*_1-A^*_j\ge0$ because the two subtracted terms are bounded by $c'-\alpha,\alpha$ respectively. Its interior satisfies $q_{j+s}=C^*_{s-1}-C^*_s\ge0$. Finally $q_{2j+1}=C^*_j$, and all remaining terms vanish by the constant phase sum. Hence $j\sum q_t=\sum p^*_t=jc'$, proving the lemma.

## At least one of the first five harmonics has a large derivative

Let $r=hj_0$ and map block $t$ to $t/j_0$. Keeping only the first $3j_0$ block prices gives a measure $\pi_a$ on $[0,3]$ with total mass in $[1-\eta,1]$. Write $F_a(x)=\int e^{-2\pi ixt}\,d\pi_a(t)$. If $j$ is a good class and $x=j_0/j\in[1/4,1]$, then

$$
|F_a(kx)|\le 2\eta,\qquad 1\le k\le5.
$$

Indeed the uniform part of the projection contributes zero at these frequencies, since $a\ge2^{44}$ gives $j>5$. The nonuniform mass of at most $\eta$ and the discarded price of at most $\eta$ each contribute one error term.

**Lemma.** If $a\ge2^{44}$, the frequency $x$ of every good class satisfies

$$
\max_{1\le k\le5}|F'_a(kx)|\ \ge\ 1/50.
$$

Apply the stability lemma to each good class. Put mass $q_t/c_j$ at $(t-1)/j_0$ to form a probability measure $\gamma$ with mass at least $1/3$ at zero. Write $D=j/j_0=1/x$ and take the nonnegative Fejér kernel

$$
\Phi(t)=\frac16\left|\sum_{m=0}^{5}e^{2\pi imt/D}\right|^2
=1+2\sum_{k=1}^5(1-k/6)\cos(2\pi kt/D).
$$

Since $\Phi(0)=6$, we have $\int\Phi\,d\gamma\ge2$. The nonconstant coefficients have absolute values summing to 5, so some $1\le k\le5$ satisfies $|\widehat\gamma(k/D)|\ge1/5$. The Fourier transform of the discrete window is $V(u)=\sum_{m=0}^{j-1}\exp(-2\pi imu/j_0)$. The geometric-series formula gives $V(k/D)=0$ and

$$
|V'(k/D)|=\frac{2\pi j/j_0}{|1-\exp(-2\pi ik/j)|}\ \ge\ \frac{Dj}{k}.
$$

Give $p^*_t$ the same coordinates $t/j_0$ as the original prices and write $F^*$ for its Fourier transform. The convolution and the window zero give $|(F^*)'(k/D)|=c_j|V'(k/D)|\,|\widehat\gamma(k/D)|\ge(1-b_j)/25$. Shifting $q$ by one grid unit affects only the phase here. The sum of absolute mass differences between the truncated prices and $p^*$ is at most $9b_j+\eta\le10\eta$. Both are supported on $[0,12]$, so their first derivatives differ by at most $240\pi\eta$. Since $\eta\le64/\sqrt a\le1/65536$, we have $(1-\eta)/25-240\pi\eta>1/50$, proving the lemma.

## Good deadlines lie in a constant number of short intervals

Let $m_0=1/(50\sqrt2)$ and partition $[1/4,1]$ into intervals of length at most $m_0/[50(6\pi)^2]$. In an interval containing good frequencies, fix one of them, $x$. By the lemma, for some $k\le5$ either the real or imaginary part of $F_a(k\,\cdot)$ gives a function $G$ with $|G'(x)|\ge m_0$. From $\operatorname{supp}\pi_a\subseteq[0,3]$ we get $|G''|\le25(6\pi)^2$, so throughout the interval the derivative has constant sign and $|G'|\ge m_0/2$. All good frequencies in this interval satisfy $|G|\le2\eta$. By the mean value theorem any two are at distance at most $8\eta/m_0$.

In integer days, $d=r/x+O(h)$, and the absolute derivative of $1/x$ on $[1/4,1]$ is at most 16. Thus the good deadlines lie in a constant number of intervals of length $O(r\eta+h)$, containing altogether at most $O(r\eta+h+1)$ integer values. Every good deadline is at least $r$ and the good classes have density at least $1/2$, hence there are at least $r/2$ good tasks. By $r\ge a-2h$, $h=\lfloor\sqrt a\rfloor$, and $\eta=O(a^{-1/2})$, some deadline has multiplicity at least

$$
\frac{r/2}{O(r\eta+h+1)}\ \ge\ c\sqrt a .
$$

For conservative numerical values, take $m_0\ge1/75$ and $\pi<4$. At most $2{,}200{,}000$ intervals suffice to partition the frequency range. Within each interval the good frequencies are at distance at most $38{,}400/\sqrt a$. Since $h(j+1)\le d<h(j+2)$ and $r\ge a/2$, the corresponding interval contains at most $615{,}000r/\sqrt a$ integer deadlines. Multiply the two counts and use the lower bound of $r/2$ good tasks to obtain $c=10^{-13}$.

## Nine intervals and a smaller cutoff

For the good class $s=j_0$ take $p^*=\mathbf1_{[0,s-1]}*q$ from the stability lemma. For any good class $j$ use the four-term Fejér kernel on the circle modulo $j$. Since $q/c_s$ has mass at least $1/3$ at a single point, translating that point to zero makes the integral of the kernel at least $4/3$. The nonconstant coefficients have absolute values summing to 3. Thus for some $1\le k\le3$ the Fourier coefficient of $q/c_s$ at frequency $k/j$ has absolute value at least $1/9$. The transform of the original prices $p$ has absolute value at most $b_j$ there, and $\|p-p^*\|_1\le9b_s$. Set $u=j/s\in[1,4]$. The magnitude of the discrete-window geometric series gives

$$
|\sin(\pi k/u)|\le
\frac{9|\sin(\pi k/j)|}{c_s}(b_j+9b_s)
\le \frac{90\pi}{1-\eta}(k/u)\eta .
$$

Choose the integer $m$ nearest $k/u$. Since $|\sin\pi y|\ge2\operatorname{dist}(y,\mathbb Z)$, we get $|k/u-m|\le45\pi(k/u)\eta/(1-\eta)$. When $\eta\le1/65536$ this distance is less than $1/10$, and $1/4\le k/u\le3$, so $1\le m\le3$. Hence $|u-k/m|\le45\pi(k/m)\eta/(1-\eta)<541\eta$. This places all good deadlines in at most nine integer intervals with scales $r k/m$. Each interval contains at most

$$
1082\eta r+h+1\ \le\ 69{,}252r/\sqrt a
$$

integers, since $h(j+1)\le d<h(j+2)$. With at least $r/2$ good tasks this gives the multiplicity lower bound $5\cdot10^{-7}\sqrt a$. Further restrictions on which ratios can occur together are given in [quantitative concentration of harmonic deadlines](../large_minimum/harmonic_concentration.md).

In particular, for fixed multiplicity bound $M$ every counterexample satisfies $a\le\max(2^{44},4\cdot10^{12}M^2)$. A counterexample with the fewest tasks in this class also satisfies $n<14a$ and $d_n<42a$ by the [minimal-counterexample span theorem](minimal_counterexample.md). For distinct deadlines take $M=1$ to bound the shortest deadline by $2^{44}$. This bound serves to establish finiteness.

## A common divisor allows a subset to be scheduled separately

Let $G=\gcd_i d_i\ge2$ and write $D_i=d_i/G$. Suppose a nonempty proper submultiset $S$ satisfies $k=\sum_{i\in S}1/D_i$ with value in $1,\ldots,G-1$. Split the instance. Under the density bound of 1, assign deadlines $kD_i$ to $S$ and $(G-k)D_i$ to its complement. Each subinstance has density at most 1. Given 3-Visits schedules for both, place the first in $k$ residue classes per $G$ days and the second in the remaining $G-k$ classes, taking days in chronological order within each group. Every window of length $d_i=GD_i$ contains exactly $kD_i$ and $(G-k)D_i$ days of the two subcalendars, so the combined schedule respects the original deadlines.

In particular, if deadline $d$ occurs at least $d/G$ times, use $d/G$ of those tasks to obtain $k=1$. Thus in a counterexample with the fewest tasks under the density bound of 1, every class has multiplicity strictly below $d/G$. If a group already comprises the entire instance, a common deadline is directly schedulable. Every deadline class therefore has density below $1/G$, so the good density of at least one half requires more than $G/2$ distinct integer deadlines. In each of the nine intervals the deadlines are multiples of $G$, giving at most $1+O(r/(G\sqrt a)+h/G)$ possibilities. The minimal-counterexample span bound gives $r<42a$, so

$$
G/2 \ <\ 9\bigl(1+O(\sqrt a/G)\bigr),
\qquad G=O(a^{1/4}).
$$

This upper bound on the common divisor uses minimality in the number of tasks. The preceding multiplicity lower bound holds for every counterexample.
