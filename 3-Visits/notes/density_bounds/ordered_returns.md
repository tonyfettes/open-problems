# Sharp density threshold for ordered reservations with repetitions

[Density bounds](README.md) · [Distinct deadlines](distinct_returns.md) · [Checker](../../scripts/density_bounds/check_ordered_returns.py)

Sort positive integer deadlines as $d_1\le\cdots\le d_n$, allowing
repetitions, and reserve
$$
 P_i=\min_{k\ge i}(d_k-k+i)
$$
for label $i$. These are the componentwise latest strictly increasing
dates through the respective deadlines. They need only be one visit
per label, in any chronological position.

**Theorem.** The sharp density guarantee for three visits **with these
prescribed reservations** is
$$
 \alpha=\frac{2}{\sqrt3}-\frac13=0.821367\ldots .
$$
For $\rho=\sum_i1/d_i\le\alpha$ the algorithm below works. For every
larger bound some input within the bound has no completion of these
reservations, even if the other two visits are chosen arbitrarily.
Reservations are prescribed on the original calendar. After a successful
completion idle days can be deleted.

For the unrestricted problem [a larger bound is known](README.md).
The failure family consists of two classes and has schedules even for
arbitrarily many visits. In particular, improving just the choice of
the second and third sets of dates cannot prove density one. For
[distinct deadlines](distinct_returns.md) the same strategy reaches
a density strictly above one.

## 1. Rule and ranks

Assume $\rho\le\alpha$. Then $d_i>i$ since $\rho\ge i/d_i$, so $P_i$
are positive. Call dates outside $P$ free and put
$$
 a_i=P_i-i,\qquad F(u)=u-\#\{k:P_k\le u\},\qquad
 v(m)=\#\{k:a_k<m\}\quad(m\ge1).
$$
The $a_i$ are nondecreasing. Free date number $m$ is $m+v(m)$,
since exactly $a_k$ free dates precede $P_k$. In particular,
$$
 F(u)<m \ \Longleftrightarrow\ u<m+v(m).
$$
If $J=v(m)>0$, then $d_J=P_J<J+m$. Indeed $J=n$ or
$a_J<a_{J+1}$, forcing the minimum defining $P_J$ to occur at $J$.

In descending label order give each label the latest unused free
date $Q_i$ through $P_i+d_i$. Write
$$
 L_s=F(P_s+d_s)-s,\qquad l_i=\min_{s\ge i}L_s.
$$
As in the distinct case, $Q_i$ has free rank $i+l_i$ provided all
$L_s\ge0$. The bounds $P_i+d_i$ increase strictly, so at each step
the rank is the smaller of $F(P_i+d_i)$ and the next rank minus one.
Finally assign the $i$-th earliest date outside $P,Q$ to label $i$.
It suffices that this date be at most
$$
 M_i=d_i+\max(P_i,Q_i),
$$
since the two reservations already form a valid pair. The other visit
may split their gap or precede both.

## 2. A rank estimate

**Lemma.** If $L_s\le r$ for some integer $0\le r\le s$, then
$d_s<3r$. In particular every $L_s$ is positive.

**Proof.** Put $D=d_s$, $a=a_s$ and take $k\ge s$ with $d_k=k+a$.
Thus $k\ge D-a\ge s$. We will show that either
$\rho\ge1-r/(2D)$ or $\rho\ge\alpha$. The latter is impossible
since $\alpha$ is irrational. The former implies $D<3r$ since
$\alpha<5/6$.

The first $k$ tasks alone cost at least
$$
 \frac{s}{D}+\frac{k-s}{k+a}\ge 1-\frac aD .
$$
This suffices for $2a\le r$. Otherwise set $J=v(s+r+1)$. By the
free rank identity, $J\ge D+a-r>D-a$, so $d_J\le J+s+r$ and
$a\le a_J\le s+r$. If $k\le J$ we have
$$
 \rho\ge\frac{s}{D}+\frac{k-s}{k+a}+\frac{J-k}{J+s+r}.
$$
This is concave in $k$ on $[D-a,J]$, hence bounded below by the
smaller endpoint value. If $k>J$ the first two terms alone give
at least the value at $J$. Both endpoint values increase with $J$.
Substituting $J=D+a-r$ gives the two bounds
$$
 1-\frac aD+\frac{2a-r}{D+a+s},\qquad
 \frac{s}{D}+\frac{D+a-r-s}{D+2a-r}.
$$
The first is at least $1-r/(2D)$ since $a+s\le D$.
The second has derivative in $a$ of sign $2s+r-D$. If this is
nonnegative, use $a=r/2$ to obtain $1-r/(2D)$. Otherwise use
$a=s+r$ and $r\le s$ to obtain, with $x=s/D$,
$$
 \frac{s}{D}+\frac{D}{D+2s+r}\ge x+\frac1{1+3x}\ge\alpha .
$$
The final inequality follows by minimizing at
$x=(\sqrt3-1)/3$. This proves the lemma. $\square$

## 3. Completing the remaining visits

Suppose the $i$-th remaining date exceeds $M=M_i$. Let $u$ count
the $Q$ dates through $M$, so $u\ge i$. Then
$$
 u+l_u\le F(M)<u+i .
$$
Choose $t\ge u$ with $L_t=l_u<i$. Write $l=l_i$, so $0<l<i$.
Applying the lemma at an index realizing $l_i$ gives $d_i<3l$.

Let $h=v(i+l)$ and $J=v(i+t)$. Then $Q_i=i+l+h$ and $h\le J$.
As $F(P_t+d_t)<i+t$ and $F(M)<i+t$, we have
$$
 J>d_t+a_t-i,\qquad J>d_i+l+h-t,\qquad d_J<J+i+t. \tag{1}
$$
Indeed $M\ge d_i+Q_i$ and $d_t\ge t\ge i$ ensures $J>0$.

**Case $h<t$.** Here $a_t\ge i+l$, hence $d_t\ge t+i+l$ and
$J>t+i+2l$. Applying (1) to the tasks after $i$ through $J$ gives
$$
 \rho>\frac{i}{3l}+\frac{J-i}{J+i+t}>
 \frac{i}{3l}+\frac{t+2l}{2t+2i+2l}
 \ \ge\ \frac1{3x}+\frac{1+2x}{4+2x}\ \ge\ \frac56,
 \qquad x=l/i .
$$
The second fraction increases in $t$ since $l<i$. The last expression
decreases on $0<x\le1$. This is impossible.

**Case $h\ge t$.** Put $x=l/i$, $z=d_i/i$, $y=h/i$, $w=J/i$.
Then $0<x<1$, $0<z<3x$, $w\ge y\ge1$ and $w>z+x$. Since
$d_h<h+i+l$ and $d_J<J+i+h$,
$$
 \rho\ge\frac1z+\frac{y-1}{y+1+x}+\frac{w-y}{w+1+y}.
$$
For fixed $y$ the last term increases in $w$, so use
$w=\max(y,z+x)$. For $y\ge z+x$ the resulting expression
increases in $y$. On $1\le y\le z+x$ its derivative is
$$
 \frac{2+x}{(y+1+x)^2}-\frac{2(z+x)+1}{(z+x+1+y)^2}.
$$
The ratio $(z+x+1+y)/(y+1+x)$ decreases, so there can be no
interior minimum. At $y=1$ or $y=z+x$ the sum of the last two
terms is at least $(z+x-1)/(z+x+2)$ since $x\le1$. The same
lower bound is trivial if $z+x<1$. Consequently
$$
 \rho\ge 1+\frac1z-\frac3{z+x+2}
 \ \ge\ 1+\frac1z-\frac3{4z/3+2}\ \ge\ \frac56 .
$$
The final expression decreases up to $z=3$. This contradiction
proves the rule.

## 4. Sharpness and the first failure

Take integers $A,x$ with $1\le x\le A/3$. Use $x$ tasks of deadline
$A$ followed by $A$ tasks of deadline $B=A+3x-1$. The prescribed dates
are the entire interval $[2x,B]$, the first $x$ going to the short tasks.
No short label can get a later visit than its reservation. A first such
visit would have to arrive by $(3x-1)+A=B$. Thus the short labels require
$2x$ other dates before $2x$, which is impossible.

For $A\to\infty$ and $x=\lfloor A(\sqrt3-1)/3\rfloor$ the densities
$$
 \frac{x}{A}+\frac{A}{A+3x-1}
$$
tend to $\alpha$ from above. This proves sharpness even for arbitrary
completion of $P$. The underlying two-class instances have density
at most one for $A\ge5$ and this choice of $x$. In fact $3x\le A$
gives $x(A+3x-1)\le x(2A-1)<A(3x-1)$.

## 5. Reproduction

From the repository root with assertions enabled run

~~~sh
python3 -B 3-Visits/scripts/density_bounds/check_ordered_returns.py --max-D 19 --family 1000
~~~

**Finite verification.** The [program](../../scripts/density_bounds/check_ordered_returns.py)
compares density with $\alpha$ by an integer square root after scaling
by the least common multiple of the deadlines in range. It checks the
rank estimate, the rank of every $Q_i$ and the compact words for
1,586,131 nonempty multisets of deadlines through 19 within the bound,
including 1,552,152 with repetitions. For all 996 values $5\le A\le1000$
in the family above it checks failure of the rule and verifies a separate
two-clock schedule. The smallest sampled density was $355591/432750$
at $(A,x,B)=(1000,244,1731)$. These checks are independent of the
proof for unbounded inputs.
