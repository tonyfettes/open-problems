# $2g,3g-1$ and one arbitrary deadline with small multiplicities

Together with the [five-column table for groups of at least six tasks](offset_one_rare.md), this covers all multiplicities.

**Theorem.** If at least one ordinary class has multiplicity at most 5, density at most one guarantees a three-visit schedule. We give a reduction for the unbounded parameters and finite certificates.

Let the counts for deadlines $2g,3g-1$ be $a,b$. The third class consists of one task with deadline $e$. Suppose total density is at most one. Write

$$
R=6g-3a-2b,\qquad
e_{\min}=\left\lceil\frac{2g(3g-1)}{g(R-2)+a}\right\rceil .
$$

This is the exact lower bound imposed by density, and the denominator must be positive. It suffices to consider $e=e_{\min}$. An empty ordinary class permits the two-class clock construction. A singleton permits the [construction for a common deadline and two exceptional tasks](../common_deadline/two_exceptional_tasks.md). Assume $a,b\ge2$.

If $R\ge9$, visit the exceptional task on the first three consecutive days, then schedule the ordinary classes with virtual clocks for $2g-3,3g-4$. Indeed $3a+2b\le6g-9$ and $(3g-4)/(3g)\ge(2g-3)/(2g)>0$, so the tightened total density is at most one. This leaves $1\le R\le8$.

## Reserving a few phases of a small calendar

Designate one ordinary class as the majority, with deadline $D$ and multiplicity $D-r$. The other contains $z$ tasks of deadline $f$. Take an integer $r\le H\le D$ and schedule the following tasks in a virtual calendar.

- $H-r$ tasks of deadline $H$.
- $z$ tasks of deadline $F$ and one exceptional task of deadline $E$.

A valid virtual schedule satisfying $F\le Hf/D,\ E\le He/D$ certifies the original instance. Place virtual day $t$ on actual day $\lceil tD/H\rceil$. A virtual gap of $u$ lasts at most $\lceil uD/H\rceil$ actual days. The phases used repeat every $D$ days. Give each of the remaining $D-H$ phases modulo $D$ to one majority task to fill out the required counts.

For fixed smaller ordinary multiplicity $z$ and fixed $R$, the value $r$ is independent of $g$. The following small-calendar certificates cover entire infinite parameter rays.

**Bounded $b=z$.** Take $D=2g$, so $r=(2z+R)/3$. In the small calendar take

$$
F=\lceil3H/2\rceil-1,\qquad E=\lfloor3H/R\rfloor.
$$

Whenever $g\ge H$, we have $F\le H(3g-1)/(2g)$. From $e\ge6g/R$ we get $E\le He/D$. Thus a schedule for these virtual deadlines covers all $g\ge H$.

**Bounded $a=z$ with $s=R-2>0$.** Take $D=3g-1$, so $r=(3z+s)/2$. In the small calendar take

$$
F=\lfloor2H/3\rfloor,\qquad E=\lceil2H/s\rceil-1.
$$

We always have $F\le 2gH/(3g-1)$ and $e/(3g-1)\ge 2g/(gs+z)$. It suffices, therefore, that

$$
g\ge\max\left(\left\lceil(H+1)/3\right\rceil,\
                 \left\lceil zE/(2H-sE)\right\rceil\right).
$$

The denominator $2H-sE$ is positive. For $R=1$ a positive density margin requires $g<z$. For $R=2$ and $g\ge2z$ we have $e\ge 12g-4>3(a+b)$, so after scheduling both ordinary classes, use the final three days for the exceptional task.

**Separate construction for $a=2,\ R=4$.** Here $b=3g-5$. When $g\ge3$, $e_{\min}=3g-3$. In every $D=3g-1$-day block reserve phases $1,g,g+2,2g+1$ and give each remaining phase to one deadline-$D$ task. The two short tasks use days $(1,2g+1,4g+1)$ and $(g,3g,5g)$, and the exceptional task uses $(g+2,4g-1,6g-1)$. These nine days are distinct. The short tasks have return gaps $2g$, and the exceptional task's first visit and return gaps are $g+2,3g-3,2g$. Smaller feasible $g$ already fall in the case with multiplicity at most 1.

## Independent verification of the finite certificates

For $2\le z\le5$ take each $R=1,\ldots,8$, retaining only combinations for which both $a,b$ are integers. Apart from the separate case above, 22 infinite rays require small-calendar certificates. The checker assigns $H$ to each ray, computes the virtual deadlines, multiplicities, and starting $g$ by exact integer arithmetic, then generates and checks a complete small schedule day by day. The largest starting point is $g=155$, attained at $a=5,R=3,H=16$.

Below these starting points and in the finite range left by bounded $a$ with $R\le2$ there are 267 distinct instances. Cases with two small ordinary classes can be found from either side, giving 281 occurrences counting both sides. In eight occurrences the exceptional task can be appended. For the others the checker records three days per minority task and independently verifies distinctness and deadlines. It then checks whether their complement accommodates all $D-r$ majority tasks of deadline $D$.

Specifically, let $W(j)$ be the number of free days in $j+1,\ldots,j+D$ after removing minority visits. In addition to checking for at least $3(D-r)$ free slots in the first three $D$-day blocks combined, check

$$
W(0)+2W(j)\ge3(D-r),\qquad
W(0)+W(j)+\min_{0\le i\le j}W(D+i)\ge3(D-r)
\qquad(0\le j\le D).
$$

The [exact rank formula for a common deadline](../anchors/quota_rounding.md) makes these conditions necessary and sufficient. A minority visit on day $t$ can change the two window counts only at $t,t-D,t-2D$, so it suffices to scan these critical integers and both endpoints. The small-calendar embedding and due-date heuristic only find candidate days. Every finite instance is reverified by this criterion or a complete visit word. Run `python3 -B scripts/calendars/check_offset_rare_sparse.py` to reproduce all finite checks. [Checker](../../scripts/calendars/check_offset_rare_sparse.py)

The program also verifies complete visit words for all 267 finite inputs. To enlarge an existing arrangement, embed all original tasks by the same phase map, then assign each new residue modulo $D$ to a new majority task. Sort and compact the visits, then recheck the three dates for every label.
