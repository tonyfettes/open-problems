# Two arbitrary deadline classes, at any density

Consider $x$ tasks with deadline $A$ and $y$ tasks with deadline $B>A$.
All four inputs are positive integers. Write $n=x+y$ and $Y=B-y$.
[The virtual clock](../fixed_count/upper_deadline.md) already handles
$x/A+y/B\le1$, for any visit count. The question here is how much room
there really is for three visits, for example after rounding other
deadlines down to $A$ and $B$.

## Exact test

Write
$$
C(t;d,z)=\lfloor t/d\rfloor z+\min(t\bmod d,z)
\qquad(0\le z\le d).
$$
It counts the first $z$ positions in each block of length $d$, through
day $t$.

**Theorem.** Reject if $x>A$ or $n>B$. Accept if $n\le A$.
In the remaining cases use the following tests.

* If $A<B<2A$, put
  $$
  P=\min\{x,\lfloor (B-n)/2\rfloor,\lfloor(A-x)/2\rfloor,2A-x-n\},
  \qquad X=x-P.
  $$
  Accept exactly if $P\ge0$ and
  $$
  C(\ell A;B,Y)\ \ge\ \ell X+3P
  \qquad(1\le\ell\le B/\gcd(A,B)). \tag{1}
  $$
* If $B\ge2A$, put $s=Y-2x$ and $h=B-2A$.
  Reject if $s<0$, and accept if $s\ge x$. For $0\le s<x$,
  accept exactly if $h=0$ or
  $$
  0<h<A,\qquad C(A-h;h,\min(h,3s))\ge x-s. \tag{2}
  $$

In every feasible case the long tasks can be visited in cyclic order
on the earliest dates left free by the short tasks. In the first test,
one can finish $P$ short tasks by day $A$ and serve the other short
tasks cyclically on the subsequent short dates. The short dates in that
construction are the first $3x$ marks of a $B$-periodic set.

The two initial rejections are first-visit counts. When $n\le A$, three
identical rounds work. We prove the rest without any density assumption.

## Window bounds used for necessity

Extend a schedule with idle dates as needed. Write $S(t)$ for the number
of short visits through day $t$, and
$$
F(t)=S(t+A)-S(t),\qquad G(t)=S(t+B)-S(t).
$$
The [class date inequalities](class_dates.md#exact-counts-for-three-intervals)
for the short tasks imply
$$
F(0)+2F(t)\ge3x,\qquad F(0)+S(2A+t)-S(t)\ge3x
\qquad(0\le t\le A). \tag{3}
$$
For the second inequality use equal window indices. Each length-$B$
window has at most $B-G(t)$ long visits, hence
$$
G(0)+2G(t)\le 3Y\qquad (0\le t\le B). \tag{4}
$$
Conversely, the stronger condition $G(t)\le Y$ for **every** $t\ge0$
suffices for placing the long tasks. Every length-$B$ window contains
at least $y$ free dates, so cycle through them, starting at the first
free date, and stop after $3y$ visits. Deleting idle dates at the end
of the construction preserves every upper bound.

## Nearby deadlines, construction

Let $A<B<2A$. For $V(t)=C(t;B,Y)$ we have
$$
V(t)=\min_{m\ge0}\{mY+(t-mB)_+\},\qquad (u)_+=\max(u,0).
$$
Here and below the indices are integers. Let $L=B/\gcd(A,B)$.
Since $LA$ is a multiple of $B$, the last inequality of (1) gives
$LAY/B-LX\ge 3P\ge0$. Increasing $\ell$ by $L$ adds this same
nonnegative number to $V(\ell A)-\ell X$. Consequently (1) holds for
every $\ell\ge1$.

Define a prefix count on the infinite calendar by
$$
T(t)=\min_{j\ge0}\{V(t+jA)-jX\}\qquad(t\ge0).
$$
The same periodicity allows $0\le j<L$ in this minimum. We have
$T(0)=0$. Each function in the minimum has increments zero or one,
hence so does $T$. Mark the dates when $T$ increases. Then
$$
T(t+B)=T(t)+Y,\qquad T(t+A)\ge T(t)+X,\qquad T(A)\ge X+3P.
$$
The second bound drops the term $j=0$ after shifting indices. The last
is (1) for all positive indices.

Use the first $3P$ marks for three visits each to $P$ short tasks.
Use the next $3X$ for three rounds of the other $X$ short tasks.
All first visits occur by $A$, and between successive visits of the
same continuing task we advance $X$ marks in at most $A$ days.
The used short dates have $G(t)\le Y$, so finish by the long rotation.

This also gives a linear-time implementation in the length of the
calendar. Start with the $B$ prefix values $V(0),\ldots,V(B-1)$ and
relax $T(t)\le T(t+A)-X$ around each residue orbit, adding $Y$ for a
wrap on the right. Two passes in the direction from $t+A$ to $t$ suffice.
Every path of fewer than $L$ edges is then represented, and longer paths
cannot improve the minimum.

## Nearby deadlines, necessity

Use the abbreviations
$$
h=B-A,\qquad g=n-A,\qquad s=B-n,\qquad r=A-x.
$$
Thus $0<h<A$, $g>0$, $h=g+s$, $y=r+g$ and $Y=x+s$.
Write
$$
k=S(A)-x=2p+\epsilon,\qquad u=Y-S(B)=2q+\delta,
\qquad \epsilon,\delta\in\{0,1\}.
$$
First visits give $k,u\ge0$. We have $k\le r$ and $k+u\le s$.
By (3) and (4),
$$
\begin{aligned}
F(t)&\ge x-p &&(0\le t\le A),\\
S(2A+t)-S(t)&\ge 2x-k &&(0\le t\le A),\\
G(t)&\le Y+q &&(0\le t\le B).
\end{aligned} \tag{5}
$$
In particular $x-p\le F(A)\le S(B)-S(A)+2A-B$, giving
$$
p+\epsilon+u\le r-g. \tag{6}
$$
This proves $P\ge0$.

It suffices to prove, for all $\ell\ge1,m\ge0$,
$$
D+(\ell-3)P\ge0,\qquad
D=mY+(\ell A-mB)_+-\ell x=\max(mY-\ell x,\ell r-my). \tag{7}
$$
Indeed, minimizing over $m$ gives (1).

For $\ell=1,2$ use $r,s\ge2P$ and $r-g\ge P$ (the last bound handles
$\ell=2,m=1$). If $m\ge\ell$ or $\ell\ge2m$, then $D\ge0$ by
$Y\ge x$ or $y\le2r$, respectively. This also handles $\ell=3$
except at $m=2$, where $3x+2y\le\max(3A,2B)$ counts mandatory visits.

Suppose now $\ell\ge4$ and $1\le b=\ell-m<m$.
If $P=x$ then $s\ge2x$ and $mY-\ell x=ms-bx\ge0$.
If $g\le P$ then $r\ge2P$ gives
$D+(\ell-3)P\ge (2b-m+\ell-3)P=3(b-1)P\ge0$.
In the remaining cases $g>P$ excludes a strictly smaller cap from
$\lfloor r/2\rfloor$. Indeed, if $P=\lfloor r/2\rfloor$, then
$r-g\le P$. Thus
$$
P=\min(\lfloor s/2\rfloor,r-g)\ge p+q, \tag{8}
$$
using $k+u\le s$ and (6).

### A path of windows

We claim that any schedule satisfies
$$
0\le D+(\ell-3)p+(b-2)\epsilon+(m-3)q-\delta. \tag{9}
$$
To bound $S(A)-S(0)$ from above, walk from $0$ to $A$ with $m$
steps $+B$, $\ell-1$ steps $-A$ and $|bA-mh|$ unit steps, all unit
steps in the same direction. Use (5) on the following path.

1. Select $m$ integers $h_i\in[0,h]$ summing to $\min(mh,bA)$.
   Accumulate these increments in order and then add $(bA-mh)_+$
   positive unit increments. Whenever the running position reaches
   or passes $A$, subtract $A$ until $b-1$ such resets have occurred.
   The total advance before resets is $bA$, so this ends at $A$
   and each new increment starts in $[0,A]$.
2. Implement an increment $h_i$ from $t$ by $+B$, then $h-h_i$
   negative unit steps, then $-A$. If it causes a reset, combine
   the last step and the reset into $-2A$. The single backward
   step ends in $[0,A]$, or the double step ends in $[0,A]$.
   A reset on a positive unit increment is a single backward step
   from $A$. There are at most $b-1$ double steps.

The first $+B$ step costs exactly $Y-u$, the others at most $Y+q$.
Unit steps cost at most $(bA-mh)_+$ in total. A single backward step
costs at most $-x+p$ and a double at most $-2x+k$, a surcharge of
$\epsilon$ over two singles. Hence
$$
x+k\le mY-u+(m-1)q+(\ell A-mB)_+
        -(\ell-1)(x-p)+(b-1)\epsilon.
$$
This is (9).

The left side of (7) minus the right side of (9) equals
$$
(\ell-3)(P-p-q)+bq-(b-2)\epsilon+\delta.
$$
This is nonnegative if $q\ge1$, $\epsilon=0$, $b\le2$ or $P>p+q$.
For the last case use $\ell-3\ge b-2$.

### The remaining odd case

Now $q=0,\epsilon=1,P=p$. By (6) we have $r-g>P$, so (8) and
$k+u\le s$ force $s=2P+1=k$ and $u=0$. Put $K=s+P=3P+1<h$.
Subtract $F(t+h)\ge X$ from $G(t)\le Y$ for $0\le t\le A-h$.
Every $h$ consecutive dates in $[1,A]$ contain at most $K$ short
visits. Writing $A=jh+v$ with $0\le v<h$, partition into blocks
and bound the last partial block by the final length-$h$ window:
$$
X+K=S(A)\le jK+\min(v,K).
$$
In particular $X\le jK$ and $A-X\ge j(h-K)+K$.
If $m\ge bj+1$ then $mY-\ell X=mK-bX\ge K$.
If $m\le bj$ then $\ell(A-X)-my=b(A-X)-m(h-K)\ge bK$.
In both cases $D+\ell P\ge K>3P$. This proves (7) and finishes
necessity.

## Separated deadlines

Let $B=2A+h$, $h\ge0$. By day $B$ at least $2x$ short and $y$
long visits are due, so $s=Y-2x\ge0$. If $s\ge x$, use the short
rounds first and the long rounds second. Now suppose $s<x$.
Since all short visits are due by $3A$, we must have $h<A$.

**Necessity.** Let $j$ short tasks finish by $B$, so $j\le s$.
Record each later finish at $B+i$ by its offset $i\in[1,A-h]$.
Let $J(t)$ count recorded offsets at most $t$, including $J(t)=0$
for $t\le0$. Such a task has its middle visit after $A$ and its
first visit at least $h+i$. Hence, for $0\le t\le A-h$,
$$
S(t)\le J(t-h)+3j,\qquad G(t)=2x+j+J(t)-S(t).
$$
By (4), $2(J(t)-J(t-h))\le3(s+j)\le6s$. For $h>0$ at most $3s$
offsets lie in each block of $h$ positions, including an initial
partial block. Partition into full blocks **from the right**, then
use the initial partial block. This gives (2) since there are
$x-j\ge x-s$ offsets.

**Construction.** Choose $x-s$ offsets in $[1,A-h]$, taking the
first $\min(h,3s)$ in each successive block of length $h$ until
enough have been chosen. For $h=0$ use the first $x-s$ offsets.
Use $J$ for these new counts. We have $J(t)-J(t-h)\le3s$.
For each selected $i$ use the triple
$(h+i,A+h+i,2A+h+i)$. The remaining free dates repeat with period
$A$ and have $A-(x-s)\ge s$ positions in each period. Give the
earliest $3s$ of them to the other $s$ short tasks in cyclic order.
For $0\le t\le A-h$,
$$
S(t)=\min(t,J(t-h)+3s)\ge J(t),\qquad
S(B+t)\le 2(x-s)+3s+J(t)=Y+J(t).
$$
Thus $G(t)\le Y$ there, and $G$ cannot increase later since
$S(B+t)$ has reached $3x$. This gives the long rotation and proves
the theorem.

## Finite verification

Run from `3-Visits/` with assertions enabled.

```sh
python3 -B scripts/few_classes/check_two_classes.py --brute 7 --sweep 26 --trials 10000
```

The [checker](../../scripts/few_classes/check_two_classes.py) enumerates
nonempty unions of disjoint legal short triples independently by
subset recursion. For $1\le A\le7$, it finds respectively
$1,9,55,345,2251,15183,104959$ distinct unions. For each
$A<B\le3A$ and $1\le x\le A$, the largest possible upper bound on
$y$ from (4) alone agrees with the largest $y$ constructed, including
zero when no positive $y$ works.

The sweep takes $1\le A\le26$, $A<B\le3A+1$, $1\le x\le A$ and
$1\le y\le B-x+1$. It checks every returned word against the
original visit rules, including 11,708 words above density one.
Another 10,000 seeded trials with $2\le A\le1000$ include 3,649
such words. The sweep and trials check that every rejection is
above density one. They do not independently establish infeasibility
for the rejected inputs outside the subset check.
