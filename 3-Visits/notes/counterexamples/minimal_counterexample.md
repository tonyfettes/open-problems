# Deadline span of a minimal counterexample

Fix a density bound $0<c\le1$. If a 3-Visits counterexample exists within this bound, choose one with as few tasks $n$ as possible. Write its deadlines as $a=d_1\le\cdots\le d_n$ and set $x_i=1/d_i$ and $r_i=\sum_{j\le i}x_j$.

**Theorem.** This counterexample satisfies
$$
 a<n<(7+4\sqrt3)a<14a,\qquad d_n\le3n-3<42a.
$$
Thus to prove the unit-density conjecture it suffices to rule out counterexamples with longest-to-shortest deadline ratio less than 42. This holds even if counterexamples occur only at density 1.

If $n\le a$, visit the tasks in a fixed order for three rounds. If $d_n\ge3n-2$, schedule all but the last task by minimality and append the last task on the final three days. We now bound $n/a$ from above.

## Splitting off a prefix

For $1\le i<n$ set $D=d_{i+1}$. If $D r_i\ge3ci$, then $r_i<c$ implies $D>3i$ and
$$
\sum_{j>i}\frac1{d_j-3i}\le(c-r_i)\frac D{D-3i}\le c.
$$
The prefix and the suffix with tightened deadlines both have fewer than $n$ tasks and hence have schedules. Appending the suffix after day $3i$ respects the original deadlines, a contradiction. Thus for every $i<n$,
$$
r_{i+1}>r_i\left(1+\frac1{3ci}\right)\ge r_i\left(1+\frac1{3i}\right).
$$
Using $(1+1/(3i))^3\ge1+1/i$ and multiplying from $i$ to $n-1$ gives $r_i\le (i/n)^{1/3}$.

Taking $i=1$ also yields a sum-of-squares bound over all deadlines,
$$
\sum_{j=1}^n x_j^2>\frac1{3a}. \tag{1}
$$
If $a\le3$, the first term alone is at least $1/(3a)$ and all others are positive. If $a>3$, the tightened suffix must have density greater than $c$, or the schedules could be concatenated. The original suffix density is at most $c-1/a$, so
$$
\frac1a < \sum_{j>1}\frac{3x_j^2}{1-3x_j}
\le \frac3{1-3/a}\sum_{j>1}x_j^2.
$$
Rearranging and adding $x_1^2=1/a^2$ gives (1).

## Bounding the sum of squares with two prefix bounds

Let $F(t)=\min(t/a,(t/n)^{1/3})$. The preceding prefix bound and $x_j\le1/a$ give $r_i\le F(i)$. Set $v_i=F(i)-F(i-1)$ and $x_{n+1}=0$. Since $x_i$ is nonincreasing, summation by parts and Cauchy–Schwarz give
$$
\sum_i x_i^2=\sum_i r_i(x_i-x_{i+1})
\le\sum_i F(i)(x_i-x_{i+1})
=\sum_i v_i x_i
\le\left(\sum_i v_i^2\sum_i x_i^2\right)^{1/2}.
$$
Thus $\sum_i x_i^2\le\sum_i v_i^2\le\int_0^n F'(t)^2\,dt$, where the second inequality uses Cauchy–Schwarz on each unit interval. The two branches meet at $t_0=a^{3/2}/\sqrt n\in(0,n)$. Integrating them separately gives
$$
\sum_i x_i^2\le \frac{t_0}{a^2}
 +\frac1{9n^{2/3}}\int_{t_0}^n t^{-4/3}\,dt
 =\frac4{3\sqrt{an}}-\frac1{3n}.
$$
Combine with (1) and set $u=\sqrt{n/a}$ to obtain $u^2-4u+1<0$, hence $n/a<(2+\sqrt3)^2$.

## Every density bound strictly below 1 is finitely decidable

Gąsieniec et al. proved that an infinite pinwheel instance with shortest deadline $a$ has a schedule whenever its density is at most $1-3/\sqrt a$. Keeping the first three visits to each task and compacting yields a 3-Visits schedule. [Perpetual maintenance of machines, Corollary 1](https://kclpure.kcl.ac.uk/ws/portalfiles/portal/228593344/BGT_JCSS_AAM_August2023.pdf)

Thus for fixed rational $c<1$, if there is a counterexample, there is one satisfying $a<9/(1-c)^2$, $n<14a$, and $d_n\le3n-3$ simultaneously. Enumerate these integer vectors and their finite schedules to decide whether $\rho\le c$ suffices. At $c=1$ the reduction still bounds the deadline ratio but leaves the scale $a$ unbounded.

Another consequence is that if the infimum of densities of unschedulable instances satisfies $\theta_3<1$, some unschedulable instance attains density $\theta_3$. Take $\theta_3<c<1$ and let $B$ denote the finite parameter range just obtained for $c$. For each $c'\in(\theta_3,c)$, a counterexample with the fewest tasks among those of density at most $c'$ lies in the same $B$. The smallest counterexample density in this fixed finite set must therefore equal $\theta_3$.

## A numerical guarantee for all instances

Take $c=17001/20000=0.85005$ and suppose there is a counterexample with the fewest tasks. For minimum deadlines at most 3, the [density-1 theorem](../small_minima/small_minima.md) applies. For minimum deadline $a\ge401$ we have $1-3/\sqrt{401}>c$. It remains to consider $4\le a\le400$, where the span theorem gives $n<5600$ and $d_n<16800$.

When the minimum deadline is at least 4 and density is at most $17/20$, an infinite periodic schedule exists. For $n\ge10$ the ten-task lemma and dimension-reduction lemma in Section 5 of the same paper require only that density after removing the longest task be at most $17/20$. Here $1/d_n>1/20000$, so $\rho-1/d_n< c-1/20000=17/20$, ruling out $n\ge10$. [A Simple Computer-Assisted Proof of the 5/6-Bound for Real-Period Pinwheel Scheduling, Section 5](https://arxiv.org/html/2611.10624v1#S5)

This leaves $n\le9$, $4\le d_i\le3n-3$, and $17/20<\rho\le c$. Enumerate sorted vectors by integer arithmetic over a common denominator. Schedule the task with the earliest current due date, breaking ties by smallest task ID, then independently check the three gaps for each task. There are no vectors for $n\le6$ and respectively 7, 85, and 1001 for $n=7,8,9$. All pass. Hence $\rho\le0.85005$ guarantees schedulability. By the infimum result above we also have $\theta_3>0.85005$. [Small-instance boundary checker](../../scripts/density_bounds/check_density_band.py)

## Ruling out minimum deadline 5 in a minimal counterexample

Take $c=1$ again. In a hypothetical counterexample with the fewest tasks, a split whose tightened suffix has density at most 1 yields a contradiction by minimality. This rule uses the full offset $K=3i$ because the finite 3-Visits schedule only guarantees first visits by the tightened deadlines. Add $(K,b,C)=(3i,1,1)$ to the two periodic rules for [prefix splitting and subtree verification](../small_minima/small_minima.md#minimum-deadline-4). The prefix itself and each auxiliary vector covering an entire subtree still require day-by-day verification. Whenever the new rule cuts off an extension, the tightened suffix has strictly fewer tasks than the original instance, so minimality applies.

Starting at first deadline 5, the verifier reaches prefix depth at most 15. Auxiliary vectors cover 92,286 prefixes, and schedules are verified for every remaining prefix. Thus among all counterexamples of density at most 1, one with the fewest tasks must have minimum deadline at least 6. The argument uses minimality across different minimum deadlines. The [fixed-second-deadline proof](../small_minima/minimum_five.md) now rules out every counterexample with $d_1=5$. [Verification program, run `python3 -B scripts/calendars/check_prefix_subtrees.py 5`](../../scripts/calendars/check_prefix_subtrees.py)
