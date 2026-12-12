# Absorbing a few longer tasks with two common deadlines

**Theorem.** There are $m\ge1$ tasks of deadline $d$, $n\ge1$ tasks of deadline $f\ge d$, and $k\ge1$ exceptional tasks with deadlines at least $e$. Assume $m/d+n/f\le1$. Let

$$
S=f-n-\lceil fm/d\rceil,\qquad
J=\max(0,3k-S),\qquad \eta=Jd/m .
$$

If $\eta\le f$ and

$$
 e\ \ge\ 3m+\min\bigl(3n,\lfloor(3d+\eta)n/f\rfloor\bigr)+k ,
$$

then all tasks admit a 3-Visits schedule. In particular, $m\ge3k$ and $e\ge3d+3kd/m+k$ suffice. If the shorter common class has density at least a fixed $\sigma>0$, then $k$ additional tasks with deadlines at least $3d+(3/\sigma+1)k$ can be included whenever $m\ge3k$. This bound is relative to the shorter common deadline $d$. The second common deadline $f$ can be arbitrarily large.

## Construction and proof

Generate short-class visits at virtual times $jd/m$ and long-class visits at times $jf/n$ for $j=1,2,\dots$. Cycle through the labels of each class and put short events first in a tie. Merge the events and assign them consecutive real days. For a long label, successive events are $f$ apart in virtual time, giving a real gap of at most $n+\lceil fm/d\rceil=f-S$ days. The first visit satisfies the same bound. Similarly, short labels have initial waits and gaps at most $m+\lceil dn/f\rceil\le d$. In particular, $S\ge0$. [Two virtual clocks](../fixed_count/upper_deadline.md)

Keep only the first three events of each label. All short events finish by virtual time $3d$. Take $U=3d+\eta$. After all retained events at or before $U$, insert three rounds of the $k$ exceptional tasks in fixed order. The number of real events before insertion is exactly

$$
P=3m+\min(3n,\lfloor Un/f\rfloor).
$$

All exceptional tasks receive their first visit by day $P+k\le e$ and subsequent gaps are $k\le e$.

The short class has finished. Consider a long-class gap crossing the inserted block. Let its virtual endpoint be $\beta>U$ and the preceding event for that label be at $\alpha\le U$. For a return visit, $\beta-\alpha=f$, and the intersection of $(\alpha,\beta]$ with $(3d,\infty)$ has length at least $\min(f,\eta)=\eta$. For a first visit take $\alpha=0$. The same lower bound follows from $\beta>U$. That intersection is half-open and contains at least $\lfloor m\eta/d\rfloor=J$ events of the original short clock. These events counted toward the original long-class gap bound because short events precede long ones at ties. Keeping only the first three visits removed all these events. Even after adding $3k$ days the gap is at most $f-S-J+3k\le f$. All other first-visit dates and gaps can only decrease.

Finally, when $m\ge3k$ we have $\eta\le 3kd/m\le d\le f$. The density condition on the common classes gives $P\le3d(m/d+n/f)+\eta n/f\le3d+\eta$, yielding the simpler condition.

## Applying the bound to three deadlines

In a counterexample to the general conjecture with the fewest tasks, let $a$ be the shortest deadline. Every deadline is less than $42a$. For a fixed number $q$ of distinct deadlines, quantitative harmonic concentration on the actual dates yields a scale $L$ and a set of harmonic ratios $\mathcal H$ such that the multiplicity $k$ of each deadline $e$ satisfies

$$
k\min(1,\operatorname{dist}(e/L,\mathcal H))\le Cq\, e/a\le42Cq.
$$

Thus a deadline separated from every compatible harmonic position by a fixed relative distance has bounded multiplicity. With three deadlines, suppose the two other classes have densities bounded below by a positive constant and the exceptional deadline satisfies $e\ge(3+\epsilon)d$. At sufficiently large scale the absorption construction rules out a counterexample. Here $d$ is the shorter of the two other deadlines. For a deviation of only $o(d)$ the concentration bound allows the exceptional multiplicity to grow. [Deadline span](../counterexamples/minimal_counterexample.md) · [Quantitative harmonic concentration](../large_minimum/harmonic_concentration.md)
