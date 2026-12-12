# Two common deadlines near a three-to-one ratio accommodate an arbitrary third deadline

**Theorem.** Suppose three deadline classes $d,f,e$ have multiplicities $a,b,k$, and write $w=|f-3d|$. If $k\ge1$, $a,b\ge20(k+w)$, and total density is at most one, every task can receive three visits. The same construction covers $f=3d$ and deviations on either side, with arbitrary positive integer $e$. In particular if both ordinary multiplicities are bounded below by a positive proportion of $d$, the theorem covers $k+w=o(d)$. [Scheduling program and daily verification](../../scripts/calendars/check_ternary_rare.py)

Write $M=\max(3d,f)$ and $D=M-3a-b$. By the density condition,
$$
3a+b+\frac{Mk}{e}\le \frac{Ma}{d}+\frac{Mb}{f}+\frac{Mk}{e}\le M .
$$
Thus $D>0$, $e\ge Mk/D$, and $e\ge k$. Also $d\ge a\ge20(k+w)$, so $2d\le f\le4d$. The spare capacities for the two common deadlines satisfy
$$
d-a\ge db/f\ge b/4\ge5(k+w),\qquad
f-b\ge fa/d\ge2a.
$$

## Scheduling the required number of early visits to the third class

For a group of third-class tasks choose integer $t\in\{0,1,2,3\}$ as the number of visits each receives by day $M$. If $t\le2$, visit all tasks in the group in a fixed order after each of the following three dates,
$$
\left\lceil\frac{rM}{t+1}\right\rceil,\qquad r=1,2,3 .
$$
If $t=3$, cycle through the group for three consecutive rounds at the start of the calendar.

If $D\ge3k$ use $t=3$ throughout. First visits and gaps are at most $k\le e$. If $D<3k$ set $j=\lfloor D/k\rfloor$ and $s=(j+1)k-D$. Give the first $s$ tasks $t=j$ and the remaining $k-s$ tasks $t=j+1$. At a shared starting date schedule tasks with $t=j$ first. The total visits by day $M$ are exactly $js+(j+1)(k-s)=D$. Indeed distinct positive starting times differ by at least $M/6\ge10(k+w)$ before rounding. At most $k$ tasks follow each start, and the initial three rounds occupy at most $3k$ days. Thus distinct blocks do not overlap, and a block starting immediately after $M$ lies entirely after day $M$.

Write $P=M/(j+1)$. Density gives
$$
e\ge \frac{Mk}{D}=P+\frac{Ps}{D}\ge P+s,
$$
since $P\ge M/3\ge d\ge D$. Thus the first $s$ tasks first appear by $\lceil P\rceil+s$ with return gaps at most $\lceil P\rceil$. If the later group's $t=j+1$ equals 1 or 2, its first visits and gaps are at most $\lceil M/(j+2)\rceil+k$, including delays from giving the first group priority at shared starts. Since $P-M/(j+2)\ge M/6\ge10(k+w)$, this is also below $P$, a lower bound for $e$. If $t=3$ the group cycles three times at the start. All third-class visits are now scheduled.

## Reserving first-visit days for long tasks

Let $h=M-f$. If $h>0$ then $M=3d$ and $h=w$. Select $h$ short tasks, each with its own residue $x\in\{d-h+1,\ldots,d\}$, and visit it on $x,d+x,2d+x$. Every return gap is $d$, and all third visits fall after day $f$. No reservation is needed when $h=0$.

The short reservations are disjoint from third-class visits. For $h>0$, the reserved days lie in the intervals of length $h$ ending at $d,2d,3d$ (inclusive). Positive starting times of the third class are multiples of $M/6=d/2$ before rounding, and visits begin the day after rounding up. Visits at the same anchor therefore follow the short reservations. Different anchors are at least $10(k+w)$ apart. The three initial rounds also precede all short reservations.

On the other days cycle first through the remaining $a-h$ short tasks three times, then through all $b$ long tasks three times. Each ordinary short task's first visit or gap, counting from day zero, is at most
$$
(a-h)+3(k+h)\le d .
$$
since it waits at most one round of its own group and the entire calendar contains only $3(k+h)$ extra reserved days. Once the long tasks start cycling, their return gaps are similarly at most $b+3(k+h)\le f$.

By day $f$ the short tasks have used at most $3a-h$ days and the third class at most $\min(D,3k)$. Thus the available first-visit slots for long tasks number at least
$$
f-(3a-h)-\min(D,3k)\ge M-3a-D=b .
$$
This guarantees every long task appears on time. Sort all reserved days in advance, fill gaps with ordinary tasks in order, and output the tasks on nonempty days.
