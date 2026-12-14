# Reserving an entire prefix and a bound of four times the minimum plus 90

[Counterexamples](README.md) · [Logarithmic prefix bound](log_prefix.md) · [Checks](../../scripts/counterexamples/check_prefix_retirement.py)

**Theorem.** A globally fewest-task counterexample at density at most
one would have
$$
                       n<\min(4.89a,4a+90)
$$
for minimum deadline $a$. This proof uses neither a numerical cutoff
nor any search. The two bounds cross near $a=101$. The additive
constant here is a convenient bound, with no claim of optimality.

Write $d_1=a\le\cdots\le d_n$ and $y_i=a/d_i$. Thus $y_1=1$ and
$\sum_i y_i\le a$. Put $T=n/a$. The
[logarithmic prefix proof](log_prefix.md#2-no-restriction-on-the-minimum)
gives $T<4.89$, and its three-date argument gives
$$
      a<\sum_i B(y_i),\qquad
 B(y)=\begin{cases}3y^2&y<1/2,\\2y^2&y\ge1/2.\end{cases} \tag{1}
$$
Indeed $B$ bounds the actual charges $h_i y_i^2$ and $B(1)=2$.

## 1. Accounting for the last visit of a prefix

Take $1\le k<n$, $S=\sum_{i\le k} y_i$, $H=S/k$ and any
$y_{k+1}\le v\le y_k$. We claim
$$
              \sum_{i>k} y_i(H-3y_i)_+ < (1+v)a/k. \tag{2}
$$
This compares the average of an arbitrary prefix with **all** the
long deadlines. If $S+1+v\ge a$, the left side is at most
$S(a-S)/k<(1+v)a/k$. Otherwise give the prefix the increases of
$\lfloor pt\rfloor$ at rate $p=(S+1)/a<1$. On this calendar use
deadlines $\lfloor p d_i\rfloor>(S/a)d_i$. Their density is less
than one. By global minimality the prefix is schedulable and uses
only the first $3k$ of its slots. Every $d_i$-day window for a
suffix task loses at most
$$
 h_i=\min(3k,\lceil p d_i\rceil),\qquad
 h_i y_i\le\min(3k y_i,W),\quad W=S+1+v<a .
$$
Thus $d_i-h_i>0$, and scheduling the suffix at these deadlines
would let us run it in the unused dates, checking both initial
and return waits. Its virtual density therefore exceeds one.

Multiply $\sum_{i>k}y_i/(a-h_i y_i)>1$ by $a-W$ and subtract
from $\sum_{i>k}y_i\le a-S$. This gives
$$
  1+v>\sum_{i>k}\frac{y_i(W-h_i y_i)}{a-h_i y_i}
       \ge \frac{k}{a}\sum_{i>k} y_i(H-3y_i)_+ ,
$$
which proves (2). Retiring the prefix after three visits is
essential for the term $3y_i$.

## 2. Choosing a dividing value

Suppose $n\ge4a+90$. We have $4<T<4.89$ and $a>100$.
By $d_n\le3n-3$, every $y_i$ exceeds $m=1/(3T)>1/15$.

Take the largest $k$ with $T y_k\ge1+3k/(2a)$. It exists since
$y_1=1$, and $k<n$ since $y_n\le1$. Put
$$
 v=\max\left(y_{k+1},\frac{1+3k/(2a)}T\right),\quad
 q=Tv-1,\quad u=1/v .
$$
Then $y_{k+1}\le v\le y_k$ and
$$
                2aq/3-1<k\le 2aq/3 . \tag{3}
$$

We need $q>1/5$ and $v>3/11$. If either fails then $v\le3/10$.
Write $t=k/a$. On the first $k$ ranks bound $B(y)\le2y$.
On the rest $B(y)=3y^2\le3(v+m)y-3vm$ by the secant on $[m,v]$.
As $3(v+m)<2$, use $S\le k$ in (1) to obtain
$$
 1<2v+1/T+t\left(2-3v-(1-v)/T\right). \tag{4}
$$
For $q\le1/5$ we have $t\le2/15$. The right side increases with
$v,t,1/T$ in this range. At $(v,t,T)=(3/10,2/15,4)$ it is
$73/75$. For $v\le3/11$ we have $t\le 2(3T/11-1)/3<1/4$.
Again increase $v,t$ to their upper bounds. The result
$$
 \frac6{11}+\frac1T+\frac{2(3T-11)(13T-8)}{363T}
$$
is convex in $T$ and strictly below one at both 4 and 5.
This proves both necessary bounds.

## 3. Comparing both ends of the list

Take $\ell=\lfloor (T-u)a\rfloor$. The two end groups do not
overlap since $kv\le a$. Also $T-u=Tq/(1+q)>2/3$.
Write $w=y_{n-\ell+1}$, and let $L$ be the average of the last
$\ell$ values. Thus $H\ge v\ge w\ge L$. By (2) and $y_i\ge m$,
$$
           H-3L<3T(1+v)a/(k\ell). \tag{5}
$$

To relate this to $T$, define
$$
 P(y)=B(y)/3-(v+w)y+vw.
$$
For $y\in[w,v]$, $P(y)\le(y-v)(y-w)\le0$. For $y\le w$,
$P(y)\le v(w-y)$. For $y\ge v$ we claim
$P(y)\le(y-v)/2$. This holds immediately at $v$ and below $1/2$.
For $y>v$ and $y\ge1/2$,
$$
 \frac{P(y)}{y-v}
 =y-w-\frac{y^2}{3(y-v)}
 \le 1-w-\frac1{3(1-v)}<1/2 .
$$
Indeed the expression increases in $y$ since
$y^2/(y-v)=y+v+v^2/(y-v)$, and $w>1/15$, $v>3/11$.

By (1) and the total budget, and then (3) and $\ell v\le aq$,
$$
\begin{aligned}
 a(1/3-v-w+Tvw)
   &<\sum_i P(y_i)\\
   &\le k(H-v)/2+\ell v(w-L)\\
   &\le (aq/3)\big(H-v+3w-3L\big).
\end{aligned}
$$
The terms involving $w$ cancel. Substitution of (5) gives
$$
 \begin{aligned}
 (2v-1)^2+(T-4)v^2 &<3Tq(1+v)a/(k\ell),\\
 (u-2)^2+T-4 &<3Tq\,u(u+1)a/(k\ell). \tag{6}
 \end{aligned}
$$
The square in this inequality explains the coefficient four. A
large ratio $n/a$ near four forces the dividing value near $1/2$.

## 4. Keeping the rounding errors

From $a>100$, $q>1/5$ and $T-u>2/3$, we have
$$
 k>\frac{37}{40}\frac{2aq}{3},
 \qquad \ell>\frac{197}{200}(T-u)a.
$$
Substituting into (6) yields
$$
 n-4a<\frac92\frac{40}{37}\frac{200}{197}
   \frac{T u(u+1)(T-4)}{(T-u)(T-4+(u-2)^2)}. \tag{7}
$$
For $1\le u\le2$ the last fraction is at most 12 since
$T/(T-u)\le2$. Otherwise put $z=T-4>0$ and $r=u-2\in(0,5/3)$.
Then
$$
 \frac{(2-r+z)(z+r^2)}{z}\ge(\sqrt{2-r}+r)^2
                         \ge(4/3+r/2)^2 .
$$
The first inequality is AM–GM and the second follows by concavity
of $\sqrt{2-r}$ and comparison with $4/3-r/2$ at 0 and $5/3$.
The function $(r+2)(r+3)/(4/3+r/2)^2$ increases on this interval
by differentiation. Its endpoint is $616/169$. In (7) we obtain
$$
 n-4a<\frac92\frac{40}{37}\frac{200}{197}\cdot4.89
                             \cdot\frac{616}{169}<89.
$$
This contradicts the assumed excess of at least 90. $\square$

## 5. Finite regression tests

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/counterexamples/check_prefix_retirement.py --limit 7 --trials 3000
~~~

The [program](../../scripts/counterexamples/check_prefix_retirement.py)
checked 170,783 prefix cuts on all sorted density-admissible inputs
of two through seven tasks with deadlines at most 14. The short
tail estimate applied to 43,619 cuts. In the remaining cuts the
virtual suffix was above one in 44,008 cases, all satisfying (2).
The other 83,156 cuts gave compact schedules, using an independent
small backtracking scheduler for each half and checking all visits
in the original calendar. In 32,414 of these lifts retirement
increased at least one virtual suffix deadline.

Separately, among 3,000 seeded large profiles with $n\ge4a+90$,
540 met the density budget and (1). All 540 violated (2) at the
chosen cut and both virtual densities were at most one. In 12 cases
the corresponding suffix density without retirement exceeded one.
The code checks the inequalities on those profiles, without solving
the two large subinstances. No finite sample is used to establish
the theorem.
