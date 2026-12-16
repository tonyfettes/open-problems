# Deletion induction with just three reinserted days

[Inserting one task into a given calendar](inserting_one_task.md) gives
an exact test with one day of slack and a limitation of induction when
the smaller word can be arbitrary.

Let $n$ tasks have density $\rho$. Choose a task of deadline $D\ge2$, let $h=D-1$, and temporarily remove it. For each remaining deadline $e$ choose $p\in\{0,1,2,3\}$ and tighten its virtual deadline to $e'=e-p\ge1$. Write $s=e-pD$ so that $e'=ph+s$. For $p<3$ require $s\le h$. All sums below count tasks with multiplicity.

**Reinsertion criterion.** Suppose the smaller instance has a three-visit schedule and
$$
\sum_{p<3}\min\!\left(3-p,\,\left\lfloor\frac{3(n-1)}{e'}\right\rfloor\right)\max(0,s)<h .
$$
Then the original instance has a three-visit schedule.

Compact the virtual schedule to length $T=3(n-1)$. For $1\le c\le h$ insert one day immediately **before** each virtual date $c,c+h,c+2h$, extending the word with empty days if necessary. Give the three inserted days to the removed task. Its actual dates are $c,c+D,c+2D$. It remains to check the other tasks. A virtual gap $(u,t]$ increases by the number of insertion points it contains, taking $u=0$ for a first visit.

- For $p=3$ the increase is always at most three. If $p<3$ and $s\le0$, the gap length is at most $ph$ and the increase at most $p$.
- If $p<3$ and $0<s\le h$, the increase is at most $p+1$. A violation therefore requires a gap of **exactly** $e'$ containing at least $p+1$ insertion points. Fix such a gap and remove its first $ph$ days. Its last $s$ days must contain an insertion point whose column specifies $c$. Each gap rules out at most $s$ phases.
- A task has at most $\lfloor T/e'\rfloor$ full-length gaps, as its three gaps are disjoint. For $p=1$, a gap containing two insertion points must contain virtual day $h$ or $2h$, so at most two gaps can rule out phases. For $p=2$ a gap with three insertion points must contain day $h$, so there is at most one. For $p=0$ retain the upper bound of three gaps.

The union bound gives the criterion. Reinsert using a permitted phase and delete empty days. Relative to periodically inserting an entire column, this releases dates immediately after the third visit, so even an arbitrarily large original deadline loses at most three days. [Periodic column insertion](../sparse_bands/sparse_harmonic_pumping.md)

**Density.** Write $\rho'$ for the virtual density. Subtracting term by term gives
$$
h\rho'=D\rho-1-\sum\frac{s}{e(e-p)} .
$$
Thus the virtual instance can tolerate some negative offsets. Under the standard choice $p=\min(3,\lfloor e/D\rfloor)$ all $s\ge0$, and $\rho\le\delta\le1$ implies $\rho'\le\delta$.

**Restriction on any minimal counterexample.** Choose a counterexample with the fewest tasks among those of density at most $\delta\le1$. For every deadline $D\ge2$ that occurs, the virtual instance is schedulable. Substituting the standard choice into the criterion therefore gives a left side of at least $D-1$. In particular, take the minimum deadline $d$ and relax the rounding upper bounds to obtain
$$
d-1\le
2\sum_{d<e<2d}(e-d)
+\sum_{2d<e<3d}(e-2d).
$$
This requires no bound on the number of tasks or distinct deadlines in $[3d,\infty)$. If all deadlines lie in $\{d,2d\}\cup[3d,\infty)$, the instance cannot be a globally minimal counterexample in task count. The deadlines after deletion may leave this subclass, so the conclusion is a necessary condition on minimal counterexamples.

The [exhaustive small-gap checker](../../scripts/counterexamples/check_retiring_column.py) independently computes the dates inserted for every phase and verifies the bounds on forbidden phases.
