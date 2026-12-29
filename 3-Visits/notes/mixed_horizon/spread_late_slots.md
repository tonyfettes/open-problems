# A larger range for the three-visit prefix

[First construction](late_slots.md) · [Exchange theorem](last_visit_exchange.md) · [Constructor and audit](../../scripts/mixed_horizon/check_late_slots.py)

Sort positive integer deadlines $d_1\le\cdots\le d_n$ with
$\rho=\sum 1/d_i\le1$. Write
$$
 r=\max\left(\{0\}\cup\{i:2d_i+2<2n+i\}\right).
$$

**Theorem.** If $8r+12\le3n$, feasibility is equivalent to
feasibility of the first $r$ tasks. If also $d_j<j+2r$ for any
$j>r$, the instance has a schedule.

The [earlier proof](late_slots.md) gives this result for
$3r+4\le n$. Here the first and last late dates jointly control
the density of the prefix. This allows tighter spacing of earlier
visits. Reassigning the slow tasks at the end handles first visits
too early to use the former return rule.

**Proof status.** The reduction below is analytic. In particular,
a globally fewest-task counterexample must have $8r+12>3n$ by
minimality alone. For the unconditional conclusion with
$d_j<j+2r$, use the [computer-assisted bound of $19/20$](../density_bounds/prefix_scale.md)
on the smaller instance from Section 4. No result for a fixed
minimum is needed.

## 1. Using both ends of the late dates

Use the definitions and temporary marks from
[the first construction](late_slots.md#1-the-last-free-dates).
The first $r$ tasks are fast, the rest slow. Recall
$$
 M=n+2r,\quad q=\max(0,\max_{j>r}(j+2r-d_j)),\quad B=3r-q.
$$
For $q=0$ three rounds of the slow tasks can follow the prefix.
Henceforth $q>0$. Mark one date per slow task, from largest to
smallest on the latest date through $M$ allowed by its deadline.
The free dates are $1,\ldots,B$ followed by $t_1<\cdots<t_q$.
Set
$$
           D=t_1-1,\qquad W=t_q,\qquad P=W-q.
$$
For $j>r$, $d_j\ge n+\lfloor(j-1)/2\rfloor$. As before this gives
$q\le2r-\lfloor(n-1)/2\rfloor$ and $D\ge2n-2r+q-2$, using the
last slow rank attaining $q$. Thus
$$
\begin{gathered}
 n\le4r,\qquad q\le2r/3-1,\qquad
 P\ge D\ge10r/3+q+6\ge6q+11,\\
 d_r<D,\qquad P\le M\le6r<3B,\qquad D-q>2M/3 .                 \tag{1}
\end{gathered}
$$

Let $R$ be the fast density. The slow tasks with marks before a free
date are exactly those due strictly before it. So $D-B$ are due by
$D$ and a further $P-D$ before $W$. This yields the useful bound
$$
             R\le B/D-(P-D)/W\le B/P .                           \tag{2}
$$
Indeed $DP\ge BW$ since $D-B\ge q$ and $P\ge B$.

## 2. Separating consecutive ranks

Match the last $q$ fast jobs to $t_1,\ldots,t_q$ in order by the
key $(\min(kd_\ell,W),d_\ell,\ell,k)$ for job $k$ of task $\ell$.
Here the cap is $W$. All matches have $kd_\ell\ge t_i$ by counting
due jobs at $t_i-1$ exactly as [before](late_slots.md#2-which-tasks-to-postpone).
No first visit is matched. Let $G_k$ consist of tasks with first
matched visit number $k=2,3$. Write $m_k=|G_k|$, $m=m_2+m_3$,
$f=r-m$. We have $m_2=q-m$, $m_3=2m-q$. The selected tasks
are the last $m$ fast tasks. For $G_2$ the two matched dates differ
by at most $M-D<D/2$, within the deadline.

For one group of size $s$, let $w_i$ be the dates of its **first**
matches in increasing order, $c_i$ the corresponding nondecreasing
deadlines. We need
$$
               w_i+j-i\le(k-1)c_i+c_j\qquad(i\le j).             \tag{3}
$$
Here is a refinement of the earlier proof for $6q\le D<9q$.
Assume failure and set $F=w_i-1$, $l=j-i+1$, $z=kc_i-F$,
$\delta=c_j-c_i$. Thus $1\le z$, $z+\delta\le l-1$ and
$kc_i<W$ since $w_i+j-i\le W$.

Assign job $h$ of a fast task of deadline $d$ weight
$\min(1,\max(0,h-F/d))$. As in
[the weight argument](late_slots.md#separating-the-earlier-visits),
the total is at least the number of matches from $w_i$ on.
Remove the weights of those matches except the $l$ first matches
for the group members $i,\ldots,j$. Weight at least $l$ remains.
Its positive terms have
$$
           F<hd\le F+z+k\delta\le F+3(l-1)<3F/2 .
$$
This interval contains at most one multiple from the first three
multiples of any $d$, since consecutive such multiples have ratio
at least $3/2$. The contribution up to $F+z$ is bounded by $zR$.
Only the $l$ retained group matches can contribute more. For each,
the additional weight is at most
$k(c_h-c_i)/c_h\le k\delta/c_j$, using $h$ as group index.
Consequently
$$
       l\le zR+\frac{k^2 l\delta}{F+z+k\delta}
          \le zR+\frac{9l\delta}{F+z+3\delta}.                  \tag{4}
$$
If $D\ge9q$ this is at most $z+\delta<l$. Otherwise
$10r/3+q<9q$, so $r<12q/5$ and (2) gives
$R\le(3r-q)/(10r/3+q)<31/45<7/9$.
Use $F\ge6l$ and increase $\delta$ to $l-z$ in (4). This gives
$$
             l\le\frac79 z + \frac{9l(l-z)}{9l-2z}<l ,
$$
where the strict comparison follows by subtracting the right side
from $l$, giving $14z^2/(9(9l-2z))>0$. This proves (3).

## 3. Three ordered sets of earlier visits

For $G_2$, $c_i\ge P/2$. Indeed if $2c_i<W$ at least $B+i$
fast jobs have uncapped due dates at most $2c_i$, so $2c_iR\ge B+i$.
For $G_3$ we have the stronger
$$
               c_i\ge\frac{P(B+i)}{3B} .
$$
Even if $3c_i\ge W$, every job preceding this one has actual due
date at most $3c_i$. This uses the second component $d_\ell$ of
the sorting key when capped. Now $3c_iR\ge B+i$ and (2) suffice.

Within each group separately, use first visits $p_i$ given by
$$
\begin{aligned}
 p_0&=\begin{cases}
       \lfloor P/2\rfloor-s & (k=2),\\
       \lceil P(B+s)/(3B)\rceil-s & (k=3),
       \end{cases}\\
 p_i&=\max(p_{i-1}+1,w_i-(k-1)c_i).
\end{aligned}
$$
By (3) every term from an earlier $w_j$ is at most $c_i$.
The contribution $p_0+i$ also fits by the preceding lower
bounds and $P/(3B)<1$, using integrality of $c_i$.

For $G_3$ take the middle date
$$
                    v_i=\min(p_i+c_i,D-s+i).
$$
These dates are strictly increasing. The cap $D-s+i$ exceeds
$2M/3\ge w_i-c_i$ by (1), so the last return is timely.
We check that these sets are ordered and disjoint.

* The $G_3$ firsts satisfy
  $p_i\le(W-s)/3+i+2/3$. This holds for $p_0+i$ since
  $p_0\le\lceil P/3\rceil$ and $W-s\ge P$. It also holds for
  every $w_j-2c_j+i-j\le(W-s+j)/3+i-j$.
  Thus the last such first is at most $W/3+2m_3/3+2/3$,
  strictly before $P/2-m_2$ by $P\ge6q+11$ and $q=m_3+2m_2$.
* All $G_2$ firsts exceed $P/2-m_2$ and are at most
  $W/2+m_2/2$, by $w_j-c_j\le(W-m_2+j)/2$.
* The $G_3$ middle dates exceed $W/2+m_2/2$. For the capped
  term use $D-q>2M/3$ and $W/2+m_2/2\le2M/3$.
  For $p_i+c_i$ use the strict lower bound
  $2P/3-(1-P/(3B))m_3$. It suffices that
  $$
          P\ge(9-2P/B)m_3+9m_2 .
  $$
  We have $P>9q/2$ and $P\ge(9-2P/B)q$. For the latter,
  $(3r+q)P-9qB$ is at least
  $10r^2-62rq/3+10q^2>0$ since $r\ge3q/2$.

Thus all earlier visits lie through $D$. For a $G_3$ task with
both earlier visits through $B$ their gap equals its full deadline,
since $D-q>B$. This last fact reduces the cost of lifting the
remaining tasks.

## 4. Lifting the remaining fast tasks

Release the slow marks, retaining all fast dates just assigned.
Use the earliest $3f$ remaining dates. They end by $B$, since
$B-2m_3-m_2=3f$. Put
$$
        H=\left\lfloor\frac{P-2m+2}{9}\right\rfloor .
$$
No assigned date is among $1,\ldots,3H$. Indeed $3H$ is at most
$\lceil(P-2m)/3\rceil$, bounded by the $G_3$ value of $p_0$
since $P\ge B$. And $P/2-m_2\ge (P-2m)/3$ by (1).

Use shortened deadlines
$$
                  d'=\max(\min(d,H),d-m)
$$
for the first $f$ tasks. A compact schedule lifts. For the first
term all three visits finish before any interruption. For the
second term each interval of $d$ days through $B$ loses at most
one day per selected task by Section 3 and $d\le d_{f+1}$.
As in [the earlier proof](late_slots.md#3-the-remaining-fast-tasks),
one may end the deletions at $B$.

### A linear estimate in the reciprocal deadline

Normalize by $P$. Write
$$
 u=r/P,\quad x=m/P,\quad y=q/P,\quad e=6/P,\quad
 h=(1-2x-e)/9 .
$$
Then $0<x\le y\le1/6$, $e\le6/17<2/5$, $H\ge Ph>0$, and
$$
                        u\le 3(1-y-e)/10 .                     \tag{5}
$$
Take an upper bound $Pa$ on the first $f$ deadlines and an upper
bound $C$ on their original density as follows.

| Case | $a$ | $C$ |
| --- | --- | --- |
| $m_3\ge2$ | $(1+y)/2$ | $3u-2y+x-(2x-y)/a$ |
| $m_3\le1$ | $1$ | $3u-3x+e/6$ |

For the first row, every $G_3$ deadline is strictly below $W/2$.
Otherwise its second and third jobs would have consecutive keys
with capped value $W$ straddling the selection boundary. Every
job from a smaller task would then be unselected, and every larger
selected task would have its second visit selected as well. This
would give $m_3=1$. Thus $d_f<W/2=Pa$. Subtract $m_3/(Pa)+m_2/P$
from (2) to get $C$ since $d_r<P$. For the second row subtract
$m/P$ from (2) and use $q\ge2m-1$.

For $z=d/P\le a$ one has
$$
 \frac{P}{d'}\le
 \frac{a(h+x)}{h(a-x)}\frac1z-\frac{x}{h(a-x)} .                \tag{6}
$$
Indeed $a>h+x$. For $h+x\le z\le a$ the right side is the
secant line of $1/(z-x)$ as a function of $1/z$, through the
two endpoints. The function is convex, so the line is an upper
bound. For $h\le z\le h+x$ the right side is at least $1/h$.
For $z\le h$ it is at least $1/z$ since its slope exceeds one.

Summing (6), the shortened density is below $19/20$ if
$$
 \mathcal D =
 \frac{19}{20}(1-2x-e)(a-x) -(1+7x-e)aC+9x(u-x)>0.              \tag{7}
$$
We include the constant check to keep the reduction independent
of numerical optimization.

### Checking the constants

In either row of the table (7) decreases in $u$. Indeed
$3a(1+7x-e)>9x$ since $a\ge1/2$. In the first row use (5) at
equality. The change from $e=0$ to the actual $e$ is
$$
 e\left[a\left(\frac{17}{20}-\frac{29}{10}y-\frac9{10}e\right)
    +\left(\frac{73}{10}a-\frac{15}{4}\right)x+y\right]\ge0
$$
by $y\le1/6$, $e<2/5$, $a\ge1/2$, $y\ge x$.
At $e=0$ the derivative with respect to $y$ is
$$
       19/40-73x/20+(1+7x)(29y/10-x/2)>0
$$
using $y\ge x$. Thus set $y=x$. The resulting expression is
$$
           1/40-3x/8+7x^2/10+133x^3/20>0.
$$
Replacing $x^3$ by its tangent $3x/100-1/500$ at $1/10$
gives a quadratic with positive leading term and negative
discriminant.

In the second row $2x\le y+e/6$, so $x\le1/8$ and (5) gives
$u\le3(1-2x)/10-e/4$. At that upper bound, the change from
$e=0$ is
$$
           e(8/15-121x/60-7e/12)\ge0 .
$$
The constant term $1/20-33x/20+211x^2/10$ is again strictly
positive by its discriminant. This proves (7).

## 5. Assigning the slow tasks

Write $a_1<\cdots<a_{n-r}$ for the empty dates through $M$.
For position $j$ reserve $a_j,M+j,M+n-r+j$ together. It requires
deadline
$$
                  c_j^*=\max(a_j,M+j-a_j)
$$
since the last gap is $n-r$ and slow deadlines are larger.
Match these requirements to the slow deadlines in increasing
order. We show that for every slow deadline $d$ at least as many
requirements are at most $d$ as there are slow tasks due by $d$.

There are enough positions satisfying $a_j\le d$. As in the
[earlier construction](late_slots.md#4-releasing-the-slow-marks),
the $B$ initial fast visits have only moved later as a set.
The second test for a position is that $a_j-j$, the number
of fast dates preceding it, be at least $g=M-d$.

The first $3f$ dates are fast. Suppose $g>3f$, the only case
requiring work. Then
$$
      d\le n-r+3m-1<D,\qquad
      g\le\lceil3r/2\rceil\le 3f+m_3
$$
by (1), the slow lower bound $d\ge n+\lfloor r/2\rfloor$ and
$3f+m_3=3r-m-q$. Put $v=g-3f$. By the time the $v$-th
$G_3$ first visit occurs, either no slow position has occurred
or there have been at least $3f+v=g$ fast visits. In fact after
the first slow position all $3f$ residual fast visits have already
taken place. Thus the number of positions lost to the second
test is at most
$$
   \max(0,p_v-g)\le\max(0,(W-m_3+2)/3-3f)
$$
using the first bound of Section 3.

At least $d-B$ slow positions are at or before $d$.
At most $2d-2n-r+2$ slow tasks are due then by their rank bounds.
The difference is at least $n-r+q-3m-1>0$.
To see this covers the loss, subtract $(W-m_3+2)/3-3f$.
The result is at least
$$
         (2n+4r+2q-16m-5)/3\ge (2n+4r-14q-5)/3>0
$$
by (1). This finishes the proof.

### Why permute the tasks?

Take $(28^{15},51,65^{28})$ with $n=44$, $r=15$, $q=9$.
Here $M=74$, $D=P=65$, $m_3=9$ and $f=6$. The $G_3$ firsts
are days 20 through 28. Days 1 through 18 are fast, so the
first two slow positions are 19 and 29. In deadline order the
deadline-51 task would have to wait from 19 to 75. Position two
gives dates $29,76,105$ and works. Thus increasing deadline
order can fail even when the same positions permit a schedule.

## 6. Finite tests

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_late_slots.py --extended --limit 14 --trials 50000
~~~

The [checker](../../scripts/mixed_horizon/check_late_slots.py) uses
the same residual replay and independent gap tests as the
[first construction](late_slots.md#5-checks), with the new
date rules, the secant estimate and an independent count at
each slow deadline. It checks the example in Section 5 separately.

* Two smoke tests with $q=0$ and 137,336 cases with
  $3\le r\le14$, $n=\lceil8r/3\rceil+4$, any possible positive
  $q$, slow deadlines all $M-q$ and at most two distinct fast
  deadlines were replayed.
* A further 50,000 seeded trials used $3\le r\le160$ and
  $\lceil8r/3\rceil+4\le n\le4r$. Both groups occurred in
  25,584 trials. The increasing order of slow deadlines failed
  the assigned waits in 29 trials.

All runs replayed complete words. These tests are separate from
the proof and from the computation establishing $19/20$.
