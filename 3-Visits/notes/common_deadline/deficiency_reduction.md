# A common period with a fixed number of unoccupied columns

Suppose there are $m=d-r\ge1$ jobs of period $d$ and an arbitrary number $k$ of further jobs with periods $e_1\le\cdots\le e_k$. The density hypothesis is $\sum_i d/e_i\le r$. The further periods may coincide and may fall below $d$.

## One unoccupied column

**Theorem.** For $r=1$, every such instance has a three-visit schedule, for all $d$ and all $k$.

Whenever $e_k\ge3(m+k)-2$, remove that job. Upon restoring it, give it three consecutive visits directly after the schedule for the smaller instance. Its first day is $3(m+k)-2$. Repeat until the remaining instance, called the core, has $k=0$ or $e_k\le3(m+k)-3$. In a nonempty core, density implies $kd\le e_k$. Hence
$$
             (k-3)(d-3)\le3 .
$$
For $2\le d\le4$, apply the [small-minimum theorem](../small_minima/small_minima.md). Henceforth assume $d\ge5$. For $k\le2$ use [the theorem for two arbitrary further jobs](two_exceptional_tasks.md).

For $k=3$, the core bound is $e_3\le3d+3$. Consequently
$$
\frac{1}{e_1}\le\frac1d-\frac2{3d+3},\qquad
e_1\ge\frac{d(3d+3)}{d+3}>2d,\qquad e_3\ge3d .
$$
Leave column 1 free in three consecutive rows of $d$ days, assigning each common job to one of the other columns. Put the jobs with periods $e_3,e_2,e_1$ in that order at the three free dates $1,d+1,2d+1$. After day $3d$, visit these three jobs twice in the same order. Their first return gaps are respectively $3d,2d+1,d+2$ and their final gaps are 3.

This leaves $k=4$ and $d\in\{5,6\}$. The core bound $e_4\le3d+6$ gives $e_1\ge d(3d+6)/6\ge3(d-1)+4$. Finish the common jobs in three rounds, then visit the four further jobs in three rounds. This proves the theorem. The [constructor and replay](../../scripts/calendars/check_deficiency_one.py) implement the part for $d\ge5$.

## Bounds valid for all positive deficiencies

For any $r$, the same removal rule gives
$$
   k(d-3r)\le 3r(d-r-1),\qquad
   (k-3r)(d-3r)\le3r(2r-1).                        \tag{1}
$$
Indeed $kd\le re_k$ by density. In particular, when $d\ge6r$ we have $k\le5r-1$, and when $d>6r^2$ we have $k\le3r$.

Deleting a whole suffix gives a sharper count for general $r$. Keep the $m=d-r$ common tasks and the first $i$ exceptions, $0\le i<k$. After any compact schedule for this prefix, visit the remaining $k-i$ exceptions in three identical rounds. The last first visit is on day $3(m+i)+k-i$ and the return gaps are $k-i$. Thus whenever $e_{i+1}\ge3m+k+2i$, the suffix can be deleted and later restored. Repeat until every remaining coordinate satisfies
$$
 e_{i+1}\le c_i=3(d-r)+k+2i-1 \qquad (0\le i<k).
$$
The reduction preserves every unschedulable instance as an unschedulable prefix. For $k>1$ the bounds $c_i$ are distinct. Strict convexity of the reciprocal therefore gives
$$
 r/d\ge\sum_i1/e_i\ge\sum_{i=0}^{k-1}1/c_i
   >\frac{k}{3(d-r)+2k-2},\qquad
 (k-3r)(d-2r)<r(3r-2).
$$
In particular $d\ge3r^2$ forces $k\le3r$ in this reduced prefix. For four vacant columns the resulting cutoff is $d\ge48$. The earlier bound (1) applies when only the single longest task is removed at each step.

The last count $k=3r$ admits a direct construction at sufficiently large $d$. Put $c=6r-3$. The core bound gives $e_k\le3d+c$, and hence
$$
 e_1\ge \frac{d(3d+c)}{d+rc}
      = 3d-\frac{(3r-1)cd}{d+rc}\ge 3d-(3r-1)c .
$$
For $d\ge 2(3r-1)c+2r+2$, this is at least $5d/2+r+1$. Leave $r$ consecutive columns free starting at $p=\lfloor d/2\rfloor+1$ in each of three rows of length $d$. Give each further job one of these $3r$ free dates, then schedule two full rounds of them in the same order after day $3d$. The latest first visit is $2d+p+r-1\le5d/2+r$. The largest first-return gap is $3d+1-p\le5d/2+1$ (the subsequent rows give smaller gaps since $r<d$). The last gap is $3r$. Thus at $d\ge\max(6r^2+1,2(3r-1)c+2r+2)$ every possible counterexample in this family reduces to at most $3r-1$ further jobs.

## Finite decision for each fixed deficiency

**Theorem.** For every specified integer $r\ge1$, it is decidable whether every instance in this family of density at most one has a three-visit schedule. The number, periods and multiplicities of the further jobs are all unrestricted.

For $d\ge6r$, (1) bounds $k$ in a core by $5r-1$. The parameters satisfy the linear restrictions $d\le re_i$ and $e_i\le3(d-r+k)-3$. For each fixed $k,r$, impose these restrictions and $d\ge6r$ in [the decision algorithm for a fixed exceptional count](../large_minimum/fixed_exception_count.md). Its Presburger test for an unschedulable calendar and its test of $\sum_i d/e_i\le r$ inside each resulting linear set apply verbatim. Each detected counterexample belongs to the original family. Conversely a counterexample has an unschedulable core.

The small-$d$ argument proves a separate fact: **for every prescribed positive deadline $d$, the density-one conjecture for all instances containing that deadline is decidable**. One can also fix the minimum deadline. In fact, fix any $d$ and $1\le m<d$, and put $q=(1-m/d)$, $\eta=(1-q)/2>0$. A least counterexample among instances with these $m$ designated jobs has the following restrictions for every $j=0,\ldots,k-1$. Write $s=3(m+j)$. If
$$
 e_{j+1}\ge s+\lceil9/\eta^2\rceil\quad\hbox{and}\quad
 e_{j+1}\ge s(1-\eta)/\eta ,
$$
remove the last $k-j$ jobs and schedule the earlier ones by minimality. Tighten every remaining period $e_i$ by $s$. Their minimum is at least $9/\eta^2$ and their density is bounded by
$$
 \sum_{i>j}\frac1{e_i-s}\le q\frac{e_{j+1}}{e_{j+1}-s}\le1-\eta .
$$
They therefore admit a perpetual schedule. Retain each of their first three visits, compress empty days, and append the result after the prefix. This meets the original deadlines and contradicts minimality. The perpetual guarantee used here is Corollary 1 of [Gąsieniec et al., Perpetual maintenance of machines with different urgency requirements](https://kclpure.kcl.ac.uk/ws/portalfiles/portal/228593344/BGT_JCSS_AAM_August2023.pdf).

Thus $e_{j+1}<A+B(m+j)$ with $A=\lceil9/\eta^2\rceil$ and $B=\lceil3/\eta\rceil$. A least counterexample must satisfy
$$
  \sum_{j=0}^{k-1}\frac1{A+B(m+j)} \le q .
$$
The left side diverges as $k$ increases. One can compute a finite cutoff by summing rational numbers until the sum exceeds $q$. This bounds $k$ and every $e_i$ using only $d,m$. Enumerate these finitely many cores and check their schedules. To require minimum $d$, retain only exceptions at least $d$, a restriction preserved by taking an initial segment. For the fixed-deficiency theorem enumerate $r+1\le d<6r$. These algorithms establish decidability for the stated parameters; the general enumerations have not been run.
