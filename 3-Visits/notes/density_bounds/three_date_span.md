# A shorter deadline span for a minimal three-visit counterexample

At density one the [logarithmic prefix comparison](../counterexamples/log_prefix.md) improves the global bound to $n<4.89a$. It also gives separate bounds for a prescribed minimum and a prescribed lower cutoff.

Fix a density ceiling $0<c\le1$. If an infeasible instance of density at most $c$ exists, choose one with the fewest tasks among **all** such instances. Write $a=d_1\le\dots\le d_n$ for its deadlines and $r=n/a$. Then

$$
1<\frac{3c^{3/2}}{\sqrt r}-\frac{c^2}{r}.
\tag{1}
$$

In particular, at $c=1$ this gives

$$
a<n<\frac{7+3\sqrt5}{2}\,a<6.855a,
\qquad d_n\le3n-3<20.565a.
$$

The bound comes from reserving three dates for one shortest task and measuring how much this increases the density on the remaining dates. It strengthens the [earlier span bound](../counterexamples/minimal_counterexample.md) and yields the universal guarantee $\rho\le4251/5000=0.8502$ below.

## The density cost of three reserved dates

The [small-deadline theorem](../small_minima/small_minima.md) lets us assume $a\ge5$. We have $n>a$, since otherwise three rounds in a fixed order suffice. Also $d_n\le3n-3$, since for $d_n\ge3n-2$ we can schedule the other tasks by minimality, then append the last task on three consecutive days.

Reserve days $a,2a,3a$ for task 1. For each remaining task $j$, write

$$
h_j=\min(3,\lceil d_j/a\rceil),\qquad y_j=a/d_j,
$$

and put $y_1=1$. Every window of $d_j$ consecutive days contains at most $h_j$ reserved dates. Thus a schedule on the free dates with virtual deadlines $d_j-h_j$ would respect every original deadline, including the first-visit bound. Minimality implies that the virtual density exceeds $c$. The original remaining density is at most $c-1/a$, so

$$
\frac1a<\sum_{j=2}^n\left(\frac1{d_j-h_j}-\frac1{d_j}\right)
=\sum_{j=2}^n\frac{h_j/d_j^2}{1-h_j/d_j}.
$$

Since $d_j\ge a$, we have $h_j\le d_j/a+1\le2d_j/a$. The displayed inequality therefore gives $\sum_{j=2}^n h_j y_j^2>a-2$.

Use the increasing convex function

$$
\Phi(y)=
\begin{cases}
3y^2,&0\le y\le1/3,\\
(5y-1)/2,&1/3\le y\le1.
\end{cases}
$$

It satisfies $h_j y_j^2\le\Phi(y_j)$. Up to $1/3$ this follows from $h_j\le3$. Between $1/3$ and $1/2$ the affine part is the secant through the endpoints of $3y^2$. Between $1/2$ and $1$ we have $h_j\le2$ and the affine part majorizes $2y^2$ at both endpoints, hence throughout the interval. Adding $\Phi(y_1)=2$ gives

$$
a<\sum_{j=1}^n\Phi(y_j).
\tag{2}
$$

## Bounding the sum by the prefix densities

Put $R_i=\sum_{j\le i}1/d_j$. The [prefix splitting argument](../counterexamples/minimal_counterexample.md#splitting-off-a-prefix) gives $R_{i+1}>R_i(1+1/(3ci))$ for $1\le i<n$. Since $c\le1$ and $(1+1/(3i))^3\ge(i+1)/i$, multiplying from $i$ to $n-1$ yields $R_i\le R_n(i/n)^{1/3}\le c(i/n)^{1/3}$. Combining with $R_i\le i/a$, put

$$
F(t)=\min\{t/a,\ c(t/n)^{1/3}\},
\qquad v_i=a\bigl(F(i)-F(i-1)\bigr).
$$

The partial sums of the decreasing sequence $y_i$ are at most the corresponding partial sums of $v_i$. Consequently $\sum_i\Phi(y_i)\le\sum_i\Phi(v_i)$. Indeed, choose a nonnegative subgradient $s_i$ of $\Phi$ at $y_i$, choosing the same slope at equal arguments. Then $s_i$ decreases with $i$, and summation by parts gives $\sum_i s_i(y_i-v_i)\le0$. Convexity bounds $\Phi(y_i)-\Phi(v_i)$ by $s_i(y_i-v_i)$ term by term.

Jensen's inequality on each interval $[i-1,i]$ now yields

$$
\sum_i\Phi(v_i)\le\int_0^n\Phi(aF'(t))\,dt.
$$

The branches meet at $t_0=(ac)^{3/2}/\sqrt n<n$. Before $t_0$ the argument is $1$. After $t_0$ it is $ac/(3n^{1/3}t^{2/3})\le1/3$. The integral equals

$$
2t_0+\frac{a^2c^2}{3n^{2/3}}\int_{t_0}^n t^{-4/3}\,dt
=3t_0-\frac{a^2c^2}{n}.
$$

Combining with (2) and dividing by $a$ proves (1). At $c=1$ it gives $(\sqrt r)^2-3\sqrt r+1<0$, yielding the claimed deadline span.

## All instances of density at most 0.8502 are feasible

Take $c=4251/5000$. The right side of (1) decreases with $r\ge1$. At $r=4$ it is strictly less than one, as $(4+c^2)^2>36c^3$. Thus a minimum-task counterexample would satisfy $n<4a$ and $d_n<12a$.

If $a\ge402$, then $1-3/\sqrt a>4251/5000$. The perpetual scheduling theorem of Gąsieniec et al. gives an infinite schedule, from which we retain three visits to each task. Hence $a\le401$ and $d_n<4812$. Removing the task with largest deadline lowers the density by $1/d_n>1/5000$. The sum of the reciprocals of the remaining deadlines is therefore strictly below $17/20$. [Perpetual maintenance of machines, Corollary 1](https://kclpure.kcl.ac.uk/ws/portalfiles/portal/228593344/BGT_JCSS_AAM_August2023.pdf)

For $n\ge10$, Lemmas 12 and 13 of Fujiwara et al. give a periodic schedule for the **original** instance. Their potential equals the sum with the longest task omitted, and their minimum-period condition is $a\ge4$. For $n\le9$, the [exhaustive finite checks](three_visits.md#3-large-computational-checks-for-3-visits-at-density-one) cover the required range $d_n\le3(n-1)$ up to density one. For each prefix of $n-1$ deadlines the verified boundary vector has a last deadline no larger than the given one. This rules out a minimum-task counterexample in every case. [A Simple Computer-Assisted Proof of the 5/6-Bound for Real-Period Pinwheel Scheduling, Section 5](https://arxiv.org/html/2611.10624v1#S5)

Let $\theta_3$ be the infimum of infeasible densities. If $\theta_3<1$, some infeasible instance [attains the infimum](../counterexamples/minimal_counterexample.md#every-density-bound-strictly-below-1-is-finitely-decidable). Equality with $4251/5000$ would contradict the guarantee just proved, so $\theta_3>4251/5000$.

## Keeping a prescribed lower bound on the minimum deadline

Fix an integer $A\ge1$. Among infeasible instances of density at most one **with every deadline at least $A$**, choose one with the fewest tasks, if such an instance exists. Its actual minimum $a\ge A$ and maximum $d_n$ satisfy

$$
a<n<1100a,\qquad d_n\le3n-3<3300a.
$$

These constants are uniform in $A$. In particular, if infeasible instances exist with arbitrarily large minimum deadline, there is a sequence of them with minimum tending to infinity and maximum-to-minimum ratio below 3300.

The fixed-order and last-task arguments still give $n>a$ and $d_n\le3n-3$. Again write $R_i=\sum_{j\le i}1/d_j$. At a cut $i<n$ put $D=d_{i+1}$. If $DR_i\ge3i$ and $D-3i\ge A$, the prefix and the suffix with deadlines tightened by $3i$ both retain the minimum-deadline bound. The suffix density is at most $(1-R_i)D/(D-3i)\le1$. Both pieces would therefore have schedules by restricted minimality, which could be concatenated. Consequently $D<3i/R_i$ or $D<A+3i$. Since $AR_i\le i$ and $R_i\le1$, both alternatives imply $D<4i/R_i$. This gives $R_{i+1}>R_i(1+1/(4i))$ and hence $R_i\le(i/n)^{1/4}$ by multiplying as in the earlier prefix argument.

Suppose first that $d_{i+1}<A+3i$ for every $1\le i\le\lfloor a/6\rfloor$. For $s=\lfloor a/6\rfloor+1$, the first $s$ deadlines are at most $3a/2$ (including the case $s=1$). Thus $s/(3a/2)\le R_s\le(s/n)^{1/4}$. Rearranging and using $s>a/6$ gives $n/a<(3/2)^4\,6^3<1100$.

Otherwise take the least $i\le\lfloor a/6\rfloor$ with $d_{i+1}\ge A+3i$. The first $i$ deadlines are again at most $3a/2$, so $R_i\ge2i/(3a)$. The suffix tightened by $3i$ has minimum at least $A$, hence its density must exceed one or the split would work. Subtract its original density, which is at most $1-R_i$. Because $3i/d_j\le1/2$, this yields

$$
R_i<\sum_{j>i}\frac{3i/d_j^2}{1-3i/d_j}
\le6i\sum_{j=1}^n d_j^{-2},
\qquad \sum_{j=1}^n d_j^{-2}>\frac1{9a}.
$$

Use the same convexity argument as above with $F(t)=\min(t/a,(t/n)^{1/4})$ and the square function. The branches meet at $t_0=(a^4/n)^{1/3}$, giving

$$
\sum_j d_j^{-2}\le\int_0^n F'(t)^2\,dt
=\frac{9}{8a}(a/n)^{1/3}-\frac1{8n}.
$$

Comparison gives $n/a<(81/8)^3<1100$, completing the proof under the prescribed cutoff.
