# Starting the guards earlier in the second row

[Three visits](../../README.md) · [Paired paths](mixed_paths.md) · [Mixed horizon](../mixed_horizon/mixed_horizon.md)

**Theorem (analytic proof).** Write $D$ for the minimum, occurring
$D-r$ times. If $D\ge4r$ and the density is at most one, three visits
are possible, with arbitrary other deadlines. This covers every
minimum occurring at least $3D/4$ times. The case $r=0$ is immediate.

We use the [restoration rules](../mixed_horizon/second_visit_exchange.md)
and adapt the paired paths. We charge only the tasks still present
at the mixed horizon. Different orders in rows two and three let
guards with little slack start earlier. Some paired columns may lie
inside the initial block of common visits. The proof does not assume
an exchange conjecture or the result for $D\ge7r$. The
[Lean development](../../../lean/README.md) includes the mixed horizon,
restoration, the [earlier theorem for $D\ge7r$](../../../lean/Pinwheel/ThreeVisits/MixedPaths/Main.lean)
and the [full theorem for $D\ge4r$](../../../lean/Pinwheel/ThreeVisits/ShiftedGuards/Main.lean).

### An example with two steps

Take nine copies of 12, five of 23 and one of 36. The density is
$206/207$ and the mixed horizon is 38. In the first three rows of
width 12, reserve columns 3 and 4 for the two steps. The guard of
deadline 23 starts at day 14 and has initial row-three column 1.
It gives that column to the first pair, takes column 3, gives it to
the next pair and takes column 4. The resulting dates are

| Tasks | Dates before deleting surplus visits |
|---|---|
| Common | $(1,2,13)$ and $(j,12+j,24+j)$ for $5\le j\le12$ |
| Guard | $(14,28,39)$ |
| First pair | $(3,25,40)$ and $(15,37,43)$ |
| Second pair | $(4,27,41)$ and $(16,38,44)$ |
| Long | $(26,42)$ |

Row two uses column 1 to finish a common task and column 2 for
the guard. Row three uses column 2 for the long task. The mixed
instance needs just two visits per 23 and one per 36. Keeping the
initial visits and closing gaps gives a schedule of length 38.

## The two cuts

Take $r>0$ and let $T$ be the last violating rank in the list
$d,\lceil 3d/2\rceil,2d+1$. If $T\le3D$ apply the mixed horizon theorem.
Otherwise retain exactly the visits with bounds strictly below $T$.
Each surviving exception with demand $j$ satisfies $jd<3T/2$.
Consequently $T\le3(D-r)+3Tr/(2D)$ and $T\le18D/5$.
In particular a survivor with deadline above $3D$ needs just one visit.

Sort the surviving exceptions by deadline $d_i$. Set
$$
 k=\max_i(i-(d_i-3D)_+),\qquad q=\#\text{surviving exceptions}-k .
$$
There is a witness $k+v$ with $0\le v\le q$ and $d_{k+v}\le3D+v$.
The final $q$ tasks can start at $3D+j$ for rank $k+j$.
If $k\le r$, then after the first $r$ exceptions all demands are one.
For $N$ surviving exceptions, $T>3D$ implies $N>r$. This gives
$T\le3D+N-r\le d_N$, contradicting survival.
Thus $k=r+t$ with $t>0$.

In units of $2D/d$ the cost of all exceptions is at least
$$
 \sum_{i=1}^k\max(2D/d_i,2/3)+q/2.                              \tag{1}
$$
The first $k+v$ cost at least $2D/(3D+v)$ each, with any excesses
above $2/3$ added separately. Since $(k+v)D\le r(3D+v)$,
$4k+3v\le3D$, giving $(k+v)2D/(3D+v)\ge 2k/3+v/2$.
Each remaining cost exceeds $1/2$.

## Cutting the short prefix

Write $s_i=\min(D,d_i-D)$. Keep the longest suffix through $k$
with $s_{b+i}\ge\max(i,q)$ for every retained rank $i$. Here $b$
is the number dropped. If $b>0$ some $0\le I\le k-b$ satisfies
$s_{b+I}\le\max(I,q-1)$. A witness at a capped value is unnecessary
since $k\le3r$ by (1), and $q\le T-3D<D$ since the last $q$ demands
are singles with $d_{k+q}\ge3D+q$ when $q>0$.

Charge each dropped task two. For $I<q$ cover the increase by
$2bq/D$ from the last term of (1). If $b\ge r$, already the first
$r$ tasks cost strictly more than $2r-2rq/D$ in this case, impossible.
For $I\ge q$, $I>0$ by positivity, and
$(b+I)D\le r(D+I)$ gives $b<r$ and $I\le4(r-b)/3$.
Deduct $2b/(D+I)$ from each of the first $I$ remaining costs.
They still cost at least $2(D-b)/(D+I)\ge3/2$.

Set $a=r-b$ and $\beta=1/2-2b/D\ge2a/D$. Renumber the
$a+t$ remaining early tasks from one, using $s_i,d_i$ from now on
for this shorter list. Their adjusted costs $c_i$ are
$\max(2D/d_i,2/3)$ less the deductions above if made. We have
$$
 \sum c_i+\beta q\le2a,\qquad
 t\le2a,\qquad 3\beta q\le2(2a-t).                              \tag{2}
$$
The dropped tasks join the common group, now of size $D-a$.

If $a\ge2t$, retire $t$ common-style tasks on days $1,\ldots,3t$
in consecutive triples. Use columns $3t+1,\ldots,D$ of width $D$
for all remaining tasks except the last $3t$ active tasks and the $q$
late singles. Give the former dates $D+i,2D+i,3D+q+i$ in order.
The suffix test suffices. Delete surplus visits, close gaps and restore.

## Choosing the roles

From now on $a<2t$. Put
$$
\begin{aligned}
 m&=2a-t,\quad w=(a-t)_+,\quad H=(t-a)_+,\quad u=\#\{i:s_i<a\},\\
 E_j&=d_{a+j}\quad(1\le j\le t),\\
 C&=\max\big(\{w\}\cup\{j-(E_j-2D-u)_+:1\le j\le t\}\big),\\
 P&=C-w,\quad g=t-C-H,\quad G=m-P,\quad A=a+C,\quad R=2a-w-P.
\end{aligned}
$$
In particular
$$
 G=3w+g-H,\quad A=G+2P+H,\quad R=G+g+H+P,\quad
 E_{C+i}\ge2D+u+i\quad(1\le i\le t-C).                         \tag{3}
$$

The first $G$ tasks are guards. Then come $P$ consecutive pairs,
$H$ crossing tasks, and $g+H$ long tasks. The last $H$ long tasks
will start in row three opposite the crossing tasks in row two.
There are $m$ returns in the three rows, one per guard and one
per pair, giving $a+t+m=3a$ visits for the active tasks.
All other row positions go to common-style tasks.

Every cost is at least $2/3$. Both the deducted prefix and the
first $u$ tasks cost at least $3/2$ apiece. For the latter we
can use the stronger bound
$$
 c_i\ge\frac{2(D-b)}{D+a}\ge\frac{3D/2+2a}{D+a}
 =\frac32+\frac{a}{2(D+a)}\ge\frac43+\frac aD .                 \tag{4}
$$
Indeed if $I<a$ the adjusted costs through $I$ are at least
$2(D-b)/(D+I)$, and for $I\ge a$ the deduction is at most
$2b/(D+a)$. The last inequality follows from $a/D\le1/4$.
The baseline $2/3$ leaves $2m/3$ by (2), so both prefix lengths are
at most $4m/5$. This gives $u\le G$ if $P=0$, and places both
prefixes within the first $A$ in all cases since $m\le a+w$.

For $P>0$ choose a witness $C+y$ for the maximum defining $C$.
Thus $d_{A+y}\le2D+u+y$. Each cost through $A+y$ is at least
$2D/(2D+u+y)$, so
$$
 (A+y)/(2D+u+y)\le a/D .
$$
Write $L_i=(c_i-1)_+$, and let $n_+$ count the tasks through $A$
with $d_i\le2D$. Charge one each through $A+y$ plus $L_i$
through $A$, charging $2/3$ thereafter. Only $A+y-n_+$ tasks
can be overcharged. Since $2a-A-2(t-C)/3=(G-H)/3$, we get
$$
 \sum_{i\le A}L_i+\beta q+(H+y)/3
 \le G/3+(A+y-n_+)(u+y)/(2D+u+y).                              \tag{5}
$$
The error is at most $(a/D)(u+y)$. Absorb the part for $u$ by
(4), leaving $1/3$ on each of those tasks, and the part for $y$
by $y/3$. For any $s_i<D/2$ the cost exceeds $4/3$ even when
adjusted. It follows that $u\le G$, $G\ge H$, and every task after
the guards has $s_i\ge D/2$. Both deducted and urgent prefixes are
among the guards. If $M$ counts guards with $s_i\ge D/2$ (available
guards), then
$$
                 M\ge H+3\beta q.                              \tag{6}
$$
In particular $g\ge H$, $P+2H\le a$ when $H>0$, $2w+P\le a$
when $w>0$, and $q\le D/4$. For $P=0$ we only need $g\ge H$
and $2w\le a$, which follow from (2) and $a<2t$.
In particular $H$ may exceed $a/2$ when $P=0$.
For either value of $P$ we have $R\le2a\le D/2$.

## Margins for positive pairs

In a pair $i$ put $A_i=D-s_{G+2i-1}$ and $B_i=D-s_{G+2i}$.
Thus $A_1\ge B_1\ge A_2\ge\cdots\ge0$. A positive pair has
$A_i>0$. Set
$$
 L=\min(P,M),\qquad
 z=\max(\{0\}\cup\{1\le j\le g:E_{C+j}<2D+u+L+H+j\}),\quad U=u+z .
$$
When $P>0$, for every positive pair
$$
           D/2-A_i\ge i+U/2+q+H .                              \tag{7}
$$
For $H>0$ and $s_{A-H+1}<D$ we also have this inequality with
$i=P+1$ and $A_i=D-s_{A-H+1}$, still assuming $P>0$.

Here are details of the estimate. Write $X=2i-1$, $N=G+X$,
$V=A-N=2P+H-X$, $\delta=s_N-D/2\ge0$. Since $s_N<D$ we have
$n_+\ge N$. Through $N$, excluding the first $u$ tasks, we can
charge at least
$$
               L_j\ge \frac13-\frac{8\delta}{9D+6\delta}.
$$
A deduction leaves at least $1/2$ in $L_j$. Through $u$ use (4),
keeping the exact bound $c_j\ge3/2+a/(2(D+a))$.
If $z>y$, the next $z-y$ tasks after $A+y$ each improve on
the baseline $2/3$ by at least $2D/(2D+u+L+H+g)-2/3$,
using the witness for $z$. Split the error in (5) by
$$
 (V+y)\frac{u+y}{2D+u+y}
 \le \frac{Vu}{2D}+y\frac{V+u+y}{2D+u+y}.
$$
Write
$$
\begin{aligned}
 B&=G+3X/4-u-H/4,\qquad Y=V+g+H,\\
 \gamma&=1/2+3a/(2(D+a))-3V/(2D),\\
 \eta&=1-3(Y+u)/(2D+u),\\
 \theta&=1-3(u+L+H+g)/(2D+u+L+H+g).
\end{aligned}
$$
Multiplying (5) by three, using $y\le t-C=g+H$ and the
preceding improvements gives
$$
 X+H+3\beta q+\gamma u+\eta y+\theta(z-y)_+
             \ \le\ \frac{8(N-u)\delta}{3D+2\delta}.             \tag{8}
$$

We check the coefficients explicitly. By $2w+P\le a$ for
$w>0$ and $P+2H\le a$ otherwise,
$$
 B\le3a/2-3V/4-u-3H/2,\quad Y\le2a,\quad g\le a.
$$
Indeed $B=G+3P/2+H/2-3V/4-u$. We claim
$$
 D\min(\gamma,\eta,\theta)\ge 2a-V-4u/3-2H\ge4B/3 .           \tag{9}
$$
For $\gamma$, $D\gamma\ge16a/5-3V/2\ge2a-V$.
At $u=0$ the difference $D\eta-(2a-V-2H)$ is
$D-2a-Y/2-g+H\ge0$. As $u$ increases the derivative of
$D\eta$ is at least $-3/2+3Y/(4D)$, enough when $Y\ge2D/9$.
Otherwise the initial difference is at least $D-2a-3Y/2\ge D/6$,
enough for a loss of $u/6$. For $\theta$ use $L+H+g\le3a/2$.
The function $D-3Dx/(2D+x)$ increases in $D$ for
$0\le x\le3a$ and $D\ge4a$. At $D=4a$, $x=3a/2+u$ it
starts above $2a$ and has derivative in $u$ at least
$-96/(19/2)^2>-4/3$.

Here $B>0$ since $G\ge u+H$ by (5) and (4).
Multiplying out (8), the $2\delta(X+H)$ term moves to the
right, leaving at most $8B\delta$ there. Thus
$$
 \delta\ge\frac{3D}{8B}(X+H+3\beta q)+U/2 .
$$
Now $8B\le12a$, $3\beta\ge6a/D$ and $X=2i-1\ge i$.
This proves (7).

## The crossing columns

Number the crossing tasks backwards by $1\le j\le H$, so
$b_j=D-s_{A+1-j}$ is nondecreasing. A column $x$ refers to
days $x,D+x,2D+x$. A tail position $\tau$ is day $3D+\tau$.
The first $q$ tail positions go to the late singles and the next
$u$ to the urgent guards, those with $s_i<a$.

If $P>0$, take $\tau_j=q+u+j$ for the crossing seconds.
If $P=0$, let $\ell$ count the positive $b_j$ and order those
crossings first, preserving order within both groups. Thus
$\tau_j=q+u+j+\ell$ for $j\le H-\ell$, and
$\tau_j=q+u+j-(H-\ell)$ otherwise. In both cases use
$$
 x_0=g+u,\qquad x_j=\max(x_{j-1}+1,b_j+\tau_j).
$$
Give crossing $j$ the days $D+x_j,3D+\tau_j$, and give the long
task of deadline $E_{a+j}$ day $2D+x_j$.

**First waits of the crossing tasks.** For $P>0$ the formula is
$x_j=\max(g+u+j,b_j+q+u+j)$. It gives
$x_j\le\lfloor(D+U)/2\rfloor$ and $x_j\le D-b_j$ by (7),
$g+u+H\le2a$, $q\le D/4$, $u+H\le a$. When $b_j=0$, for the
first bound use $q+u+j\le D/2$.

For $P=0$ and $\ell>0$ we need
$$
                       2s_{m+1}\ge D+q+u+\ell.                 \tag{10}
$$
Write $v=q+u+\ell$. If (10) fails, the first $m+1$ costs
are each at least $4/3-4v/(9D)$ by $4D/(3D+v)$ and the
deduction bound. The first $u$ gain at least $1/6$ each.
The next $\ell-1$ costs are at least one. Charging $2/3$ otherwise,
the excess over the right side in (2) is at least
$$
 \frac23+\frac{\ell-1}3+\frac u6+\beta q-\frac{4(m+1)v}{9D}>0 ,
$$
since $m+1\le a$ and $\beta\ge2a/D$. This proves (10).
For $P=0$ and $H>0$ we have $g=a$, $q\le Dm/(3a)$ by (2).
Hence $q+u+\ell+2H\le D$, using $u+\ell\le a$ and checking
$0\le H\le a$ at the endpoints for $D(a-H)/(3a)+a+2H$.
The recursion gives
$$
           x_j\le\max(a+u+j,\ q+u+\ell+j,\ b_j+q+u+\ell).
$$
The first term is at most $2a$, the second at most $(D+q+u+\ell)/2$,
and (10) controls the third when $\ell>0$. If $\ell=0$ all $b_j$
vanish, so the second term dominates the third. Thus
$x_j\le D-b_j$ also in this case.

**The long first waits.** Put $E=E_{a+j}$. The term $g+u+j$
fits in $E-2D$ by (3). In both cases even $q+u+2H$ fits.
Otherwise $E<2D+q+u+2H$. The first $2a+j$ costs are at least
$2D/E$, so $(2a+j)/E\le a/D$. The urgent tasks gain at least
$1/2$ over this cost since $E\ge2D$. The excess in (2) is at least
$$
 j+2(H-j)/3+\beta q+u/2-(a/D)(q+u+2H)>0 .
$$

Any remaining failure has $b_j>0$ and $E<2D+b_j+q+u+j$.
Indeed for $P=0$ any positive $b_i$ enters the recursion
with $\tau_i\le q+u+i$. In that case $x_j\le
\max(2a,(D+q+u+\ell)/2)$ by (10), and $q+u+\ell\le D/3+a$.
For $P>0$ we have $x_j\le(D+U)/2$ and $U\le2a$.
Set $\delta=1-2D/E$, $\epsilon=(q+u+j)/(2D)$. Thus
$0\le\delta<2/7$, and for $P>0$ even $\delta<3/11$.
By the harmonic mean inequality
$$
   2D/(2D-b_j)+2D/E\ge8D/(2D-b_j+E)\ge2-\epsilon .
$$
Charge $1-\delta$ through rank $2a+j$, improving the charge
to $1+\delta-\epsilon$ through rank $A+1-j$. All urgent tasks
lie there and gain at least $1/2-\delta$ more. Any deducted
cost also meets its bound. Thus the excess in (2) is at least
$$
 j+(2P+2-3j)\delta+2(H-j)/3+\beta q+
 (1/2-\delta)u-(a+P)\epsilon .
$$
For $P=0$, $1-3\delta>1/7>a/(2D)$, which suffices.
For $P>0$, use the sharper bound $U\le G+g=2a-w-2P-H$.
Writing $v=P/a\le1$ gives $\delta<(3-v)/(11-v)$ and hence
$$
       \min(1-3\delta,1/2-\delta)>(1+v)/8\ge(a+P)/(2D).
$$
As $\beta\ge2a/D$, the excess is strictly positive again,
proving every long first wait at a crossing.

## Choosing paths

Think of each of the $G$ guards as having a key, a row-three
column. A path begins at an available guard's key $y$.
For every pair $i$ on it take a new column $p$ with
$$
                   y+A_i\le p\le D-B_i .                       \tag{11}
$$
The first member gets days $p,2D+y$, the second gets day $D+p$
and inherits key $y$ for a tail appointment. Replace the guard's
key by $p$ and continue. A zero pair ($A_i=0$) uses $p=y$ in
its own column, without a guard. The final keys of the guards
are their row-three second visits.

Let $p_+$ be the number of positive pairs. If $M\ge p_+$, give
each positive pair its own available guard as a special path.
Otherwise use the following **insertion case** if both
$2(w+P)<a$ and $H+M\le g$ hold. Set
$$
 J=\begin{cases}
     \max(G+H,g+u+M,m)&\text{in the insertion case},\\
     G+g&\text{otherwise},
   \end{cases}
 \qquad B=J+H+P+q+H .                                          \tag{12}
$$
In the insertion case $P\le g$, so $J\le G+g$.
Always $J\ge3w+g=G+H$ and $J\ge g+u+L$.
The first $J$ columns outside crossings will be protected.
This smaller reservation is useful when the ordinary steps
would otherwise start too far to the right.

When $M<p_+$, go through available guards in increasing order.
For a guard of slack $s$ use the longest remaining prefix of
positive pairs satisfying
$$
                         \sum A_i\le s-B .                      \tag{13}
$$
If no pair fits, give the guard just the next pair as a special
path. Stop when no positive pairs remain.

**Why the paths suffice.** Assume $M<p_+$. We have
$n_+\ge G+2M+1$. Applying (5) and (4), the total of
$L_i$ for the available guards and the paired tasks satisfies
$$
     \sum L_i+\beta q+H/3+Mu/D\le M/3 .                         \tag{14}
$$
Indeed the $G-M$ unavailable guards contribute $1/3$ each,
plus at least $ua/D$. For the error in (5) use
$$
 (A+y-n_+)(u+y)/(2D+u+y)
 \le (2P+H-2M)u/(2D)+ y/3 .
$$
To justify this splitting use $y\le g+H$ and
$2P+H+g+H\le2a$. In the split as for (8) the coefficient
of $y$ is at most $(2a+u)/(2D+u)\le1/3$ when $u\le a$.
Here $u<a$ follows from $s_i\ge i$ on the suffix. Finally
$P+H/2\le a$. This proves (14).

Put $\epsilon=(B/D-3/8)_+$. Then
$$
                   M\epsilon\le\beta q+H/3+Mu/D.                \tag{15}
$$
For $2(w+P)\ge a$ we have $R\le3a/2$, $B=R+q+H$,
$M<P\le a$. For $2(w+P)<a$ we have $M<P<a/2$.
In the insertion case
$$
 J+H+P\le3a/2+H+u
$$
by checking the three terms of (12). In the other case
$H+M>g$ gives $H>a-2P$ (since $w=0$ when $H>0$),
so $R<3a/2+H$. In these last two cases
$B\le3a/2+2H+q+u$. The bounds $2M/D\le1/4$ in these cases
and $M/D\le\beta$ prove (15).

Suppose a positive pair is still waiting after all available
guards. On every closed path write $l=1-s/D$,
$a_i=A_i/D,b_i'=B_i/D$ locally and let $a_*$ be the next
positive displacement. Then
$$
        l+\sum a_i+a_*>5/8-\epsilon.
$$
This follows from maximality in (13), also for a special path.
The charge of the path in (14) is
$f(l)+\sum(f(a_i)+f(b_i'))$ for $f(x)=x/(2-x)$.
Increasing $l$ to $\min(l+\epsilon,1/2)$ costs at most
$\epsilon$ since $f'\le1$ on $[0,1/2]$. This brings the
charge to at least $1/3$. Indeed this is immediate at $1/2$,
and otherwise the [closed-path estimate](slow_pairs.md#there-are-enough-guards)
applies. In detail, write $l'$ for the increased argument.

* For one pair, $b_1'\ge a_*$ and convexity gives charge
  greater than $3f(5/24)=15/43$.
* For at least two pairs put $c=5/8-l'$. The total paired
  displacement exceeds $c$ since the last $b_i'$ covers $a_*$.
  For $l'\ge3/10$ use $f(x)\ge x/2+x^2/4$ to get more than
  $5/16+(l')^2/4>1/3$.
* For $l'\le3/10$, $a_1\le l'$ and $a_*$ is at most the sum
  of the later $a_i$. This later sum exceeds $(c-l')/2$.
  The $b_i'$ cover it as well as $a_*$. Hence total paired
  displacement exceeds $c+(c-l')/2$. The charge is greater
  than $15/32-l'/2+(l')^2/4>1/3$.

Thus the paths alone cost at least $M/3-M\epsilon$.
The waiting positive pair costs strictly more than zero,
contradicting (14) and (15), including when $M=0$.

## Placing the steps and the two different orders

Promote the first $L$ available guards. Reorder these so that
special paths come first in their original relative order,
then ordinary paths, then unused promoted guards.
Reserve the $H$ crossing offsets. Except for the $P$ step
columns, we will use the first $G+g$ noncrossing columns.
Call this increasing list $Z$. We describe ranks in $Z$ now,
before placing steps. Its last column is at most $R$, and
the first $J$ members will be the first $J$ noncrossing columns.
The length-$G+g$ order of initial guard keys and long firsts
on this list in row three is

1. urgent guards $1,\ldots,u$,
2. the first $z$ of the $g$ noncrossing long tasks,
3. the $L$ promoted guards,
4. the other $g-z$ noncrossing long tasks,
5. the unpromoted guards in original order.

These long firsts and the promoted keys are in the protected
part. No crossing interrupts the first $U$ offsets.
The $i$-th long first among these $g$ has offset $u+i$ for
$i\le z$, and at most $u+L+H+i$ otherwise, so (3) and the choice
of $z$ give the deadline. Promoted source number $l$ is at
$U+l\le y\le U+H+l$.

**Step positions.** For special path $l$ with sole pair $i\ge l$
take $p=\lfloor(D+U)/2\rfloor+l$. It lies beyond $2a$ and all
crossings. Inequality (7) gives (11). Mark all these positions.
If ordinary paths occur, skip the first $J+q+H$ offsets outside
crossings and special columns. Starting each ordinary path at
the last skipped offset as virtual predecessor, take at each step
the earliest unused column at least the virtual predecessor plus
$A_i$. Update the virtual predecessor to this column.
The real source is no later than the starting virtual predecessor.
Even provisionally allowing unbounded columns, the endpoint is
at most
$$
            J+q+H+H+P+\sum A_i\le s .
$$
In fact each of the at most $H+P$ blocked offsets can delay this
increasing sequence, including its initial skip, at most once.
Since $s\le D-A_i$ by slack order this proves (11).
Give zero pairs the largest remaining columns one by one,
avoiding crossings. These are beyond $D-R\ge2a$ and, when
needed, beyond the skipped offsets since they are among the last
free positions and the skipped offsets precede an ordinary step.
More explicitly the skip ends no later than
$G+g+q+H+H+P=R+q+H$ and among the first $D$ offsets there
are at least $D-H-P$ outside all crossings and steps.
This is at least $J+q+H$ since $R+q+H\le D$.
All steps avoid the protected prefix, so $Z$ is now defined.

**Firsts of the guards.** In row two give urgent guard $i$
offset $i$. For unavailable guards $u<i\le G-M$ use the
actual offset
$$
 i+\sigma,\qquad
 \sigma=\max(0,H+M\mathbf1_{\rm insertion}-2w).
$$
These positions are at most $G+H$, hence lie in the protected
prefix and precede every crossing (when $H>0$, $G+H=g$).
They are at most $\max(i,a)$ by $G=a+w-H-P$, so they meet
their deadlines. The key of any of these guards has offset at
most $i+g+H+L+P\mathbf1_{\rm insertion}$, as no step
interrupts $Z$ outside the insertion case. The difference from
the first offset is at most $a$, using $g+P=a-2w$.
This is why we need only $s_i\ge a$ outside the urgent group.

Use the last $M$ ranks of $Z$ for the available guard firsts,
promoted ones first. These ranks are free since $\sigma\le g$.
All offsets are at most $2a\le D/2$, so the firsts are legal.
Promoted guard number $l$ starts at offset at least $U+l$
since $G-M\ge u$ and $g\ge z$. Thus the special endpoint is
at most $D/2$ later in offset. An ordinary endpoint is at most
$s$ and a guard without a path retains a key at most $2a$.
This checks both waits for all guards through row three.

## Filling the common dates and tail

Use $w$ common triples $(i,w+i,2w+i)$ for $1\le i\le w$.
Let $x_j$ now denote the $j$-th column outside the $P$ steps.
There are $g$ unassigned positions of $Z$ in row two. At the
$i$-th of these, say $v_i$, complete the triple
$$
                   (3w+i,x_{3w+g+i},D+v_i).
$$
The first $3w+g$ columns are outside steps, and
$v_i\le x_{3w+g+i}$ because its rank in $Z$ is at most $G+i$
and there are at most $H$ intervening crossings. Each gap is legal.

The occupied columns in rows two and three agree. Outside steps
they form a set of size $G+g+H=3w+2g$, whereas row one has used
the initial segment of that size among nonsteps. Thus when
complementary columns of the three rows are matched by rank
we get legal triples since the columns can only decrease.
The count is $w+g+D-R=D-a$ common-style triples.

The $m$ final keys are distinct. They consist of the initial guard keys
and the step columns. A step exchanges its new and predecessor keys
between the guard and the second pair member. In increasing order of key $y$
let $\rho(y)$ be its rank. The first $u$ are the urgent guards
whose third visits have already been assigned at tail positions
$q+1,\ldots,q+u$. In key order, after the crossing seconds, use
tail position $q+H+\rho(y)$ for every other key. For a guard this
is its third visit. We need $q+H+\rho(y)\le s_i+y$.

* When $H=0$, use $\rho(y)\le y$ and the suffix test. An
  unavailable nonurgent guard when $H>0$ has at least $g\ge H$
  long firsts before its key. This handles it too.
* If $P>0$, available guards have $s_i\ge D/2\ge q+H$.
  For $P=0$ all nonurgent guards follow the $g$ long firsts
  in key order on the calendar.

For a second pair member the appointment is its second visit.
We need $q+H+\rho(y)+B_i\le p$.

* For special path $l$ the key rank is $u+l$ and (7) gives
  the inequality. For a zero pair $p>D-R\ge q+H+m$ by
  $D\ge4a$, $q\le D/4$, $H+m=a+w$.
* For ordinary steps in the insertion case we have
  $p\ge J+q+H+A_i\ge m+q+H+B_i$. Otherwise $J=G+g$.
  The first step has $p\ge y+q+H+A_i$ by the initial skip.
  For subsequent steps there are $q+H$ skipped columns before
  $y$ that cannot be keys. They are after $Z$, outside
  crossings and special columns, before all ordinary steps,
  and avoided by zero pairs. Thus $\rho(y)\le y-q-H$
  and (11) suffices.

Now give the first member of pair $i$ its third visit at tail
position $q+H+m+i$. For a positive pair (7) gives
$s_{G+2i-1}\ge D/2+q+H+i$, and $m\le3a/2$. For a zero pair
$s_{G+2i-1}=D$. Both meet the gap bound since $q+H+m+P=q+A$
is at most $D$ when pairs occur.

Append in order the following groups, using increasing label
order inside each group.

1. Seconds of all $g+H$ long tasks.
2. Thirds of the second members of pairs and of the crossing tasks.

The first group ends at $q+a+t\le D$. Indeed (2) gives
$q\le Dm/(3a)$, while $a+t=3a-m$ and $t>a/2$.
Thus all these long tasks reach their seconds from row three
within $2D$ days. They need no third in the mixed instance.
The last group has both dates in the tail after position $q$,
and $a+t+P+H\le4a\le D$ bounds the final waits. These are all
required visits, possibly with surplus. Keep only each task's
initial visits up to its mixed demand, close the calendar and
restore all remaining visits in order. This completes the
construction. $\square$

## Finite checks

From `3-Visits/` run

```sh
python3 -B scripts/common_deadline/check_shifted_guards.py --limit 4 --trials 200000
```

[The checker](../../scripts/common_deadline/check_shifted_guards.py)
uses exact fractions for the density and charges and checks all dates
before and after thinning on every input reaching the new construction.
The calendar audit checks distinctness, counts, first waits and both
gaps directly. It also runs the older restoration algorithm after
thinning on the grid, the seven regression examples and every hundredth
random input (zero-based indices divisible by 100). Use `--stride 1`
to replay restoration on the entire sample.

* With $D=4r$, $1\le r\le4$, the grid takes $r+1$ through $3r$
  exceptions from the set of $D+1,D+r,3D/2,2D-1,2D,2D+1,5D/2,3D,3D+1$.
  Of the 19,095 multisets passing the density test, 3,259 had
  $T>3D$. All 3,259 passed including restoration.
* With seed 32107 and $2\le r\le75$, $4r\le D\le7r$, 113,699
  of 200,000 samples reached the new construction. They included
  12,705 with a path of at least two steps and 12 with a step
  inside the span of $Z$. All passed the calendar audit, including
  1,177 with restoration checked.

The grid omits other deadlines even at these small widths. The
calculations are tests of the construction and are not needed for
the theorem.
