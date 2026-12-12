# A fixed short deadline and two consecutive long deadlines

**Theorem.** Let $m$ tasks have deadline $g$ and let each of the remaining $c$ tasks have a deadline in $\{b,b+1\}$, where $4b\ge7g$. For arbitrary nonnegative multiplicities, total density at most one guarantees a 3-Visits schedule. This covers any consecutive pair of long deadlines near $2g$, including $2m+c\ne2g$.

Put $r=g-m$. If a group is empty, use the two-deadline theorem. Otherwise $r>0$, and long tasks contribute at most $r/g$ to the density. Set

$$E=cg/r,\qquad B=\lfloor E\rfloor,\qquad \theta=E-B.$$

If $E\le b$, tightening every long deadline to $b$ still leaves total density at most one. Apply the [two-deadline virtual clock](../fixed_count/upper_deadline.md). Otherwise density gives $b<E\le b+1$. If $E=b+1$, all long tasks must have deadline $b+1$ and a schedule again exists. Henceforth write $B=b$ and $0<\theta<1$. Let $p$ count the tasks with deadline $B+1$. From

$$\frac{c-p}{B}+\frac p{B+1}\le\frac cE$$

we get $p\ge c\theta(B+1)/E>c\theta$. Thus density gives an integer quota: at least $\lfloor c\theta\rfloor+1$ tasks can wait an extra day.

## Evenly spaced rounding for long tasks and retirement of short tasks after three visits

First we give a lemma that also applies to nonconsecutive deadlines. Suppose

$$c\le3r\le2c,\qquad 2c+3m\le2B.$$

If all long deadlines are at least $B$ and, whenever $\theta>0$, at least $\lfloor c\theta\rfloor+1$ of them reach $B+1$, then a legal schedule exists. Long deadlines may be arbitrarily large.

Choose a phase $0\le\phi<1$. Place long-task slot $i$ on day

$$
t_i=\begin{cases}
1+\lfloor(i-1)g/r+\phi\rfloor,&i\le3r,\\
3m+i,&i>3r.
\end{cases}
$$

The first formula advances exactly $r$ slots in $g$ days. Assign the remaining $m$ residues modulo $g$ one per short task. They retire after three rounds. From day $3g+1$ onward, every day is available for long tasks. Repeat one permutation three times in those slots. The task of rank $i$ visits on days $t_i,t_{i+c},t_{i+2c}$ for $1\le i\le c$.

Every first visit is by $B+1$, and all except $i=c$ are by $B$ since $g/r\ge1$. All third visits occur after the short tasks retire. The sequence $t_j-j$ is nondecreasing, so the second-to-third gap is largest at $i=1$. If $1+c\le3r$, then $t_{1+c}\ge1+B$ and the largest gap is at most $2c+3m-B\le B$. If $1+c>3r$, every day between the second and third visits is already available and the gap is $c\le B$.

It remains to check the first return. Extending the first slot formula indefinitely only delays dates after retirement. All first visits are in the first $3r$ slots, so the infinite calendar upper-bounds the first return gap. That bound has the following distribution.

$$\lfloor(i-1)g/r+\phi+E\rfloor-\lfloor(i-1)g/r+\phi\rfloor.$$

For $\phi$ uniform on $[0,1)$, the gap equals $B+1$ with probability $\theta$ and $B$ otherwise. Hence there is a common phase for which at most $\lfloor c\theta\rfloor$ first returns need the larger gap $B+1$. Including the last task to start, at most $\lfloor c\theta\rfloor+1$ relaxed quotas are needed. When $\theta=0$, every first visit is also by $B$ and no extra quota is needed. Assign the relaxed tasks to the positions requiring them. To choose a phase it suffices to check $\phi=k/r$ for $0\le k<r$.

## Applicability to all multiplicities

Return to $b<E<b+1$ and $4b\ge7g$, which imply $c/r>7/4$. If $m=1$, then $b=\lfloor cg/(g-1)\rfloor\ge c$, so at most one deadline is below $n-1=c$ and the [second-smallest-deadline theorem](../fixed_count/second_minimum.md) applies. If $c\ge3r$, cycle through all short tasks three times, followed by three rounds of long tasks. The last long task starts by $3m+c\le E$, hence also by $B$. The remaining case has $m\ge2$ and $3r/2<c<3r$. From

$$2E-(2c+3m)=m(2c/r-3)>1$$

we obtain the integer inequality $2c+3m-2B=2\theta-m(2c/r-3)<1$, hence $2c+3m\le2B$. The lemma applies, proving the theorem. [Construction and task-by-task verification](../../scripts/calendars/check_binary_consecutive.py)
