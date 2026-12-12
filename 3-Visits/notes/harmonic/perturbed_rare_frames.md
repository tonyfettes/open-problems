# Accommodating an arbitrary third deadline when one common deadline is tightened

**Theorem.** Let $g,w,k$ be positive integers and $a,b\ge80(w+k)$. Either of the following pairs of deadlines $(d,f)$ is allowed,
$$
(d,f)=(2g,3g-w)\quad\text{or}\quad(d,f)=(2g-w,3g).
$$
The multiplicities of deadlines $d,f,e$ are $a,b,k$ respectively, with arbitrary positive integer $e$. Total density at most 1 guarantees a three-visit schedule. In particular this covers all scales and all $e$ when $w=k=1$ and both ordinary groups have at least 160 tasks. [Scheduling program and day-by-day checks](../../scripts/calendars/check_perturbed_rare_frames.py)

We place the [four small schedules for exact $2g,3g$](../two_three/sparse_exact_two_three.md) in ordinary columns, then use the [five-column schedules](../two_three/two_three_frame.md) to advance the start of the ordinary columns across rows so that each affected ordinary task saves at least $w$ days.

## Properties of the original five-column schedules over nine rows

When tightening $3g$ use the original schedule requiring the longer deadline for $A$, which uses $(a_0,b_0)=(6,6)$ ordinary tasks. When tightening $2g$ use the schedule requiring the longer deadline for $B$, which uses $(4,9)$ tasks. Both tables have an $A$ task with visits $(1,2,3)$. Extend the cut positions of the first six rows for three more rows. The nine cuts are
$$
(c_1,\ldots,c_9)=(3,3,2,2,1,1,0,0,0).
$$
For original day $x>0$ let $R(x)$ count the preceding cuts. In the first $c_r$ columns of row $r$ its value is $r-1$ and in the other columns it is $r$. Set $R(0)=0$. Checking both tables task by task gives the following for the first three visits, counting from day zero. With standard multiplier $p=2$ or $3$, each gap $x\to y$ satisfies $R(y)-R(x)\le p$. At equality with $p$ we have $y-x\le5p$, and for the tightened group $y-x\le5p-1$. This includes third visits in rows seven and eight. The program's `audit_outer_seeds` computes these facts from the two original tables.

Replicate each original column into $w$ adjacent columns. Retain these $5w$ columns and insert the remaining $H=g-5w$ columns of each row after retained column $c_r w$. Replicate each original task $w$ times, keeping the within-column order. A gap crossing $p$ cuts has actual length at most $pH+5pw=pg$, with a further saving of at least $w$ days for the tightened group. A gap crossing fewer than $p$ cuts is at most $(p-1)H+39w\le pg-w$. The last step uses $6g\ge3a+2b\ge400(w+k)$. Tasks in the retained columns therefore meet their actual deadlines.

In the $H$ inserted columns the ordinary tasks use their standard deadline of $p$ rows, with nonincreasing local column index when visits are exactly $p$ rows apart. All cuts $c_r$ are nonincreasing. In particular, for $A$ visits in the first six rows we have $c_{r+2}\le c_r-1$, and for $B$ visits in the nine rows we have $c_{r+3}\le c_r-1$. At row difference $p$ this advances a tightened task by at least $w$ days. At row difference smaller than $p$ the gap is at most $(p-1)g+(H-1)\le pg-w-1$ because the cuts are nonincreasing and the ordinary columns are consecutive within each row. The first visit occurs no later than the end of the ordinary columns of row $p$, by day $pg-(5-c_p)w\le pg-w$. Thus all ordinary tasks in the insertion also meet their deadlines.

## Additional days provided by density beyond the integer slack

Let $D=6g-3a-2b$. If the group with standard multiplier $p$ is tightened and has $m$ tasks, multiplying the original density by $6g$ gives
$$
(D-\delta)e\ge6gk,\qquad \delta=\frac{(6/p)mw}{pg-w}>0 .
$$
Hence $D>0$ and $e\ge k$. The five-column schedules satisfy $3a_0+2b_0=30$, so after removing the retained columns of width $5w$, the integer slack in the ordinary columns is still $D$.

First suppose $D<3k$. Set $j=\lfloor D/k\rfloor\in\{0,1,2\}$ and $s=(j+1)k-D$. At the front of the insertion use the [construction with four small schedules](../two_three/sparse_exact_two_three.md), first taking $s$ copies with usage $j$ and then $k-s$ copies with usage $j+1$. Set $P=6g/(j+1)$. The first $s$ third-class tasks appear by $P+s+3w$, since their first visits stay in the first $s$ inserted columns of row $P/g+1$ and the cuts delay them by at most $3w$. By $P\ge2g>D$,
$$
e-P\ge\frac{P(s+\delta)}{D-\delta}\ge s+\frac{2g\delta}{3k}.
$$
When tightening $3g$ the last term is at least $4bw/(9k)$, and when tightening $2g$ it is at least $aw/k$. Both exceed $3w$, so the first visits are on time. The return gaps were already at most $P$ or $k$ respectively. The nonincreasing cuts can only shorten them.

The last $k-s$ third-class tasks occupy the first $3k$ ordinary-column positions. For $j=0$ their first visits are at most $3g+3k+3w\le6g$, and for $j=1$ at most $2g+3k+3w\le3g$. For $j=2$ they finish all three visits in row one. The respective values of $e$ exceed $6g,3g,2g$. The return gaps are respectively at most $3g,2g,k$ by the same small schedules and monotonicity of the cuts.

## When the third class may need an early first visit

If $D\ge3k$ take $m_0=\min(k,w)$. Replace $m_0$ retained-column tasks of type $A$ whose visits all occur at the start by third-class tasks, moving the same number of $A$ tasks into ordinary columns. The ordinary columns now have slack $D-3m_0\ge3(k-m_0)$. Use small schedules of usage 3 for all remaining $k-m_0$ third-class tasks at the front of the ordinary columns.

The first row's cut follows retained column $3w$, so the third class can occupy the first $3k$ days of the calendar. If $k\le w$, place their visits at the front of the original $3w$-day block and finish the remaining early $A$ tasks within that block. If $k>w$, the original $3w$ days and the next $3(k-w)$ ordinary-column days already belong to the third class. Cycle through this class three times in fixed order during these $3k$ days. First visits and return gaps are at most $k\le e$. The reordered ordinary $A$ tasks finish within the first $3w$ days, well within their deadline.

In both cases each ordinary class uses at most $9w$ tasks in the retained columns and $4k$ in the four small schedules, so enough tasks are available. For the remaining counts $a',b'$ and remaining $h$ ordinary columns the integer slack gives $3a'+2b'\le6h$. Put two $A$ tasks or three $B$ tasks in each column. If the final column must mix classes, it can only contain one $A$ and one $B$, which can alternate there. All ordinary $A$ tasks finish within six rows and all ordinary $B$ tasks within nine, as the cut estimates require. Compact unused days to finish.

**Nonuniform tightening.** The same proof allows task $i$ of the selected group to be tightened by $w_i$ days with $0\le w_i\le w$, giving $\delta=\sum_i(6/p)w_i/(pg-w_i)$. If $\sum_i w_i\ge7kw$, we still have $2g\delta/(3k)\ge3w$. Another sufficient condition is $g\ge6k(w+1)$, since at $D<3k$ we already have $Ps/D\ge4(w+1)s\ge s+3w$ without requiring positive $\delta$. All remaining steps use only the maximum tightening $w$.
