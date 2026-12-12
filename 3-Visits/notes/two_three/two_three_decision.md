# Deciding feasibility for 2-to-3 deadlines of fixed width

Suppose the $a$ short tasks have deadlines in $2g\pm w$ and the $b$ long tasks have deadlines in $3g\pm w$. Consider positive integer deadlines and instances of density at most 1. Write $T=3a+2b$.

## How many short tasks must retire in the first row?

Suppose $T\ge6g-13w$ and the instance is feasible. There exists a schedule in which the first $g$ days contain the third visits of only $E=O((w+1)^2)$ short tasks. When $g\ge2000(w+1)^2$, the bound improves to $250(w+1)$.

**Proof.** If $g<2000(w+1)^2$, each retirement consumes three days, so $E\le g/3$. Now assume $g\ge2000(w+1)^2$ and write $L=5(w+1)$.

* If $a<50L$ we always have $E\le a$. If $b<10L$, every short task must receive a first visit by day $2g+w$, so $a+2E\le2g+w$. Substituting $3a\ge6g-13w-2b$ gives $E\le(16w+2b)/6$.
* Otherwise use the [six-row construction](two_three_frame.md). If $T\le6(g-w)-7$, the first four rows of the subcalendar contain the first two visits of each short task and the first visit of each long task. Third short visits start in row five. After compaction they still occur after $2a+b\ge T/2>g$, so $E=0$.
* If $T>6(g-w)-7$, both tables contain a short task visited on the original days $1,2,3$. All $L$ copies finish by day $3L\le g$. At least five inserted segments precede the third visit of every other special short task. Ordinary short tasks have their third visits in segment five or six. Use $H=G-5L$, $T=6G+f$ and $0\le f\le7$ from the construction. Each segment has at least $H$ days, and $4H\ge 4((6g-13w-7)/6-5L)>g$. Thus this schedule has exactly $E=L$.

This answers the [early-retirement question in the six-row column scan](two_three_prices.md). The tight count hypothesis is the regime where the column scan applies.

## A terminating algorithm for each fixed width

**Theorem.** Given a positive integer $w$, one can decide whether an infeasible instance of the above 2-to-3 deadlines exists. The scale $g$ and all multiplicities may be arbitrarily large.

Bounded $g$ can be enumerated directly since $n=a+b\le 3g+w$. For $g\ge2000(w+1)^2$, the slack case $T\le6(g-w)-7$ already admits a periodic schedule. Otherwise, if $a\ge50L,b\ge10L$, the six-row construction applies. In the remaining cases one group has size bounded in terms of $w$. The density bound gives $T\le6g+3w$, so $\delta=T-6g$ ranges over finitely many values.

* If $a<50L$, enumerate the $a$ short tasks and their integer deviations. Since $T=2n+a$, the long center is $3g=n+(a-\delta)/2$ and the short center is $2g=(2n+a-\delta)/3$.
* If $b<10L$, enumerate the $b$ long tasks and their integer deviations. Since $T=3n-b$, the short center is $2g=n-(b+\delta)/3$ and the long center is $3g=(3n-b-\delta)/2$.

In either case ordinary deadlines equal $n$ plus a bounded integer. Each of the fixed number of exceptional tasks has a rational affine deadline in $n$. Impose the congruence and lower bound making $g$ integral and enforcing $g\ge2000(w+1)^2$, then apply the [decision algorithm for one band and a fixed number of exceptions](../binary_bands/binary_band_decision.md). The algorithm recognizes schedules with finitely many states, then filters counterexamples of density at most 1 by univariate polynomial inequalities on a semilinear representation. This proves termination. The full decision procedure for this subclass has yet to be run.
