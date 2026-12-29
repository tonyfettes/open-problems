# Density one for three arbitrary deadline classes

[Three visits](../../README.md) · [Two classes at any density](two_classes.md) · [Checker](../../scripts/few_classes/check_three_classes.py)

**Theorem.** Let $A<B<C$ be arbitrary positive integers and let
$x,y,z$ be positive integers. If
$$
\frac{x}{A}+\frac{y}{B}+\frac{z}{C}\le1,
$$
then the $x+y+z$ tasks with these deadlines and multiplicities admit
three visits. There is no restriction on the smallest deadline, the
ratios or the multiplicities. Together with the two-clock construction
this proves the density-one conjecture for at most three distinct
deadlines.

The proof uses the previously proved cases
[minimum at least $n-2$](../fixed_count/minimum_minus_two.md)
and [maximum at most $n+2$](../fixed_count/maximum_plus_two.md).
It uses no exhaustive verification. The general conjecture for more
classes remains open.

## Idea

Fix one class in evenly spaced columns. On the remaining dates try to
finish **one** task of the shorter residual class early, then cycle
through its other tasks. Cycle through the longer class in the complement.
Difference inequalities give a sufficient test. Failure of this test
forces either very little room in a first window or an integer identity
$\ell W-m j=1$. Two such identities with the same shorter class are
incompatible. In the main remaining case we put an extra short visit
in row one and move the others along a sequence of columns. The
integer identity for the other two classes then gives exactly the
spacing needed for the long tasks.

We use idle dates freely. At the end delete unused dates, which can
only improve first waits and gaps. A set of dates containing at least
$k$ dates in **every** length-$d$ window supports $k$ tasks with
deadline $d$ by cycling through them in order and stopping after three
rounds. Indeed the first $k$ dates are timely and each return advances
$k$ dates of the set.

## 1. Fixing one class

Use local names $a<b$ and $i,j$ for the two remaining deadlines and
counts. Let the fixed class have deadline $d$ and count $k$. Reserve
the dates when $\lfloor tk/d\rfloor$ increases. The pattern repeats
every $d$ days and supports the fixed class. For now keep reserving
its dates even after the third visits. Set
$$
 R=1-k/d,\qquad U(t)=\lceil Rt\rceil,\qquad
 \eta=1-i/a-j/b-k/d\ge0.
$$
Thus $U$ counts the free dates through $t$. Every interval of length
$h$ has at least $\lfloor Rh\rfloor$ free dates. Put
$$
 W=\lceil Ra\rceil-i=\lceil a(j/b+\eta)\rceil,\qquad
 S=\lceil Rb\rceil-i-j=\lceil i(b-a)/a+b\eta\rceil.
$$
These are both positive. Define $e=\lceil Ra\rceil-\lfloor Ra\rfloor$
and $f=\lceil Rb\rceil-\lfloor Rb\rfloor$.

**Lemma 1.** If the following two constructions both fail, then either
$W=1$, $S=1$, or there are integers $\ell>m\ge1$, $r=\ell-m$, such
that
$$
\begin{aligned}
 e&=1,\qquad D=\ell a-mb\ge0,\qquad \ell W-mj=1,\\
 mS&\le r(i-1)+1,\qquad
 1=\ell\bigl(a\eta+\{ak/d\}\bigr)+D j/b. \tag{1}
\end{aligned}
$$
Braces denote the fractional part. If $D=0$ then
$(\ell,m)=(2,1)$ and $\eta=0$. We call (1) the third case of the
lemma. Two useful consequences are
$$
 r-1\ \le\ r i-mS\ <\ i/W,\qquad
 \ell a\ge m b. \tag{2}
$$

**First construction.** If $Ra,Rb$ are integers, schedule the residual
tasks by the [two-clock construction](../fixed_count/upper_deadline.md)
with deadlines $Ra,Rb$. Their new density is at most one. Placing
this word on the free dates is valid by the window bound for $U$.
The same argument works with floors whenever the rounded density is
at most one.

**Second construction.** On prefix indices $0,\ldots,3b$ seek
integer counts $T$ starting at zero. For indices in this range require
$$
\begin{aligned}
0\le T(t+1)-T(t)&\le U(t+1)-U(t),\\
T(t+a)-T(t)&\ge i-1,\qquad T(a)\ge i+2,\\
T(t+b)-T(t)&\le U(t+b)-U(t)-j .
\end{aligned} \tag{3}
$$
The increases of $T$ mark free dates. Use the first three marks for
one short task and the next $3(i-1)$ for the other short tasks in
cyclic order. They start by $a$ and finish by $3a$ by the window
bounds, including when $i=1$. Every length-$b$ window has at least
$j$ other free dates. The long rotation finishes by $3b$.

**Proof of the alternative.** Use directed edges of cost $c$ from
$p$ to $q$ for constraints $T(q)-T(p)\le c$. In particular the
stronger initial inequality gives an edge $a\to0$ of cost $-i-2$.
If there is no negative cycle, shortest path distances from 0 give
the required integers. All vertices are reachable by unit steps.
If there is a negative cycle there is a simple one, by splitting at
repetitions.

Count $\ell$ edges of displacement $-a$ (including the stronger edge
if used) and $m$ edges of displacement $+b$. Unit steps are counted
separately even if a length coincides. The cost equals the sum of
the increases of $U$ on all forward steps, minus
$\ell(i-1)+mj$ and minus 3 if the stronger edge occurs. By telescoping,
the sum of the forward increases equals the sum of the backward
decreases. It is at least
$$
 \max(\ell\lfloor Ra\rfloor,m\lfloor Rb\rfloor).
$$
This already suffices without the stronger edge. When $\ell a\ge mb$,
use $\lfloor Ra\rfloor>i+ja/b-1$. When $\ell a<mb$ and $m\le\ell$,
use $\lfloor Rb\rfloor>j+ib/a-1$. For $m>\ell$ simply use
$\lfloor Rb\rfloor\ge i+j$.

With the stronger edge, the first lower bound improves by $e$ since
the edge ends at 0. If $m>0$, the second improves by $f$. Indeed,
start the walk at 0. Up to and including its first $+b$ step, the
forward increases sum to at least $U(b)$. Thus a negative cycle
requires
$$
\begin{aligned}
 \ell(W-e+1)+e-mj&\le2,\\
 m(i+S-f)-\ell(i-1)+\mathbf1_{m>0} f&\le2. \tag{4}
\end{aligned}
$$
Assume $W,S\ge2$. The first inequality excludes $m=0$ and the
second excludes $m\ge\ell$. In particular $\ell\ge2$. Rearranging
the second gives
$$
 m(i+S)-\ell i\le 2-\ell+(m-1)f\le1-r\le0.
$$
Since $i+S\ge ib/a$, this proves $D\ge0$ and the bound for $mS$.
At $D=0$, equality forces $Rb=ib/a+j$ integral, hence $\eta=0$,
$f=0$ and $\ell=2,m=1$.

If $e=0$, the first inequality in (4) implies $\ell=2$ and
$2W=j$. This requires $D=0$ since $W\ge ja/b$. Both $Ra,Rb$ are
then integral, handled by the first construction. So $e=1$, and
$\ell W> \ell ja/b\ge mj$. Equation (4) forces the difference to be
one. Substituting $W=ja/b+a\eta+\{ak/d\}$ proves (1).
Finally $j/W<b/a$ and $S\ge i(b/a-1)$ give
$r i-mS\le i(\ell-m b/a)<i(\ell-mj/W)=i/W$, proving (2). $\square$

## 2. Reductions using all three choices

Return to $A<B<C$, $x,y,z$. Use the same $\eta$ for the density
shortfall in all three applications of Lemma 1. Write $W_{AB},S_{AB}$
when $C$ is fixed, and similarly for $AC,BC$. Set
$$
 n=x+y+z,\quad u=B-A,\quad v=C-B,\quad
 w=B-x-y,\quad c=C-n,\quad p=xu/A.
$$
We can assume
$$
 n-A\ge3,\qquad c\ge3,\qquad u+v\ge6 \tag{5}
$$
by the two results cited at the start. Density gives $x<A$ and
$w\ge p+zB/C>0$. Assume neither construction of Lemma 1 works
for any choice of fixed class.

**One preliminary case.** If $x=A-1$, set $t=y+z\ge4$ by (5).
If $B\ge3x+t$, finish the $x$ short tasks in three rounds and use
three rounds of the other $t$ tasks. If $C\ge3(x+y)+z$, schedule
the first two classes by the two-clock construction, then append
three rounds of the last class. If both tests fail, put $L=3x+t-1$.
By strict Cauchy–Schwarz since $B<C$,
$$
 \frac1A\ge\frac{y}{B}+\frac{z}{C}>
 \frac{t^2}{yB+zC}\ge\frac{t}{L+2yz/t}\ge\frac{t}{L+t/2}\ge\frac1A .
$$
The last step uses $At-L=(A-1)(t-3)+1\ge t/2$. This is impossible.

We next treat $W_{BC}=1$ separately in Section 3. Otherwise
$W_{BC}\ge2$, and we claim that
$$
 S_{AB}=1,\qquad 0<p\le1,\qquad
 w-1\le zB/C<w,\qquad z\ge w\ge2. \tag{6}
$$
In fact $S_{AB}=\lceil p+B\eta\rceil=w-\lfloor zB/C\rfloor$ and
$W_{BC}=w-\lfloor p\rfloor$, so it suffices to show $S_{AB}=1$.

Suppose $S_{AB}\ge2$. Then $S_{AC}\ge S_{AB}$ by monotonicity.
Consider the two pairs $AB$ and $AC$.

* If $W_{AB}=W_{AC}=1$, then $A-x\le2$ since
  $W_{AB}+W_{AC}\ge A-x+A\eta$. We have already handled $x=A-1$.
  Equality $A-x=2$ requires $\eta=0$ and $Ay/B=Az/C=1$.
  Fix $A$ and use the first construction with deadlines $2y,2z$.
* If $W_{AB}=1$ but $W_{AC}>1$, the pair $AC$ is in the third
  case of Lemma 1. In particular $Ay/B$ is nonintegral, so
  $\{Ay/B\}=Ay/B$ as $Ay/B\le1$. Equation (1) for $AC$ gives
  $1\ge\ell Ay/B\ge mCy/B>1$, impossible.
* If $W_{AC}=1$ but $W_{AB}>1$, similarly $\{Az/C\}=Az/C$.
  Now (1) for $AB$ gives $1\ge\ell A(\eta+z/C)\ge mB(\eta+z/C)$,
  contradicting $W_{BC}\ge2$.
* Otherwise both pairs are in the third case. Thus
  $A\eta+\{Az/C\}\le1/2$ and $A\eta+\{Ay/B\}\le1/2$ by (1).
  At least one inequality is strict, as equality would require
  respectively $B=2A$ and $C=2A$. Yet
  $A\eta+\{Az/C\}+\{Ay/B\}$ is a positive integer, a contradiction.

This proves (6). Sections 4 and 5 handle the third case of Lemma 1
for $BC$, and Section 6 handles $S_{BC}=1$.

## 3. When $W_{BC}=1$

We have $0<zB/C\le B(1-x/A)-y\le1$, hence $C\ge zB$.
Equality gives $B(1-x/A)=y+1$ and $C(1-x/A)=z(y+1)$,
handled by fixing $A$. Suppose $C>zB$. Put $q=A-x\ge2$.
Then $W_{AB}=q$, $S_{AB}=w$.

If $w=1$, then $zB/C\le 1-p$ and $p<1$. The construction
in Section 4 applies with $b=z-1$ and $v-bB=C-zB>xu$.
This includes $b=0$. Otherwise use the third case of Lemma 1
for $AB$. With the indices there,
$$
 \ell q-m y=1,\qquad D=\ell A-mB=\ell x-m(x+w)+1\ge r.
$$
Since $Az/C<1$, (1) gives
$1\ge\ell Az/C+r y/B$. Consequently
$$
 C>z(\ell A+r y)=z(\ell(x+y)+1).
$$
If $\ell\ge3$ or $z\ge2$, schedule $A,B$ by the two-clock
construction and append $z$ tasks in three identical rounds.

It remains that $\ell=2,m=1,z=1$. Here
$$
 y=2q-1,\quad B=2A-D,\quad D\ge1.
$$
Density gives $qD<A$ and
$$
 C\ge\frac{AB}{A-qD}=2A+\frac{(2q-1)AD}{A-qD}>2A+qD.
$$
Use three rows of length $A$. Give each short task an unchanged
column, leaving precisely $p_j=jD+1$ for $1\le j\le q$ free.
Denote the $B$ labels by $U_1,\ldots,U_{2q-1}$ and the $C$ label
by $Z$. Fill the free positions of each row in order, then append
the tail.

| Part | Visits |
| --- | --- |
| Row 1 | $U_1,\ldots,U_q$ |
| Row 2 | $U_{q+1},\ldots,U_{2q-1},U_1$ |
| Row 3 | $U_2,\ldots,U_q,Z$ |
| Tail | $U_{q+1},\ldots,U_{2q-1},U_1,\ldots,U_q,Z,Z,U_{q+1},\ldots,U_{2q-1}$ |

All $B$ labels start by $A+p_{q-1}\le B$. From row one,
$U_1$ waits $A+(q-1)D\le B$ and the others wait $2A-D$.
Every row-two visit of rank $j$ returns at $3A+j$ with gap
$2A+j-p_j\le B$. Every $U$ of rank $j$ in row three returns at
$3A+q+j$ with gap at most $A+q-1\le B$. Repeated $U$ labels
in the tail have gap $2q+1\le B$ by $qD<A$. Finally $Z$ starts
on $2A+qD+1\le C$ and returns after $A+2q-qD-1\le B$ days,
then after one day.

## 4. A row with one extra short visit

Here is the construction used in the main case. Use
$$
 b=z-w\ge0,\qquad H=xu<A,\qquad h=H+1,\qquad
 V(t)=\lfloor t/B\rfloor w+\min(t\bmod B,w).
$$
The letter $b$ now counts tasks in excess of $B$, as $b=n-B$.

**Lemma 2.** Suppose $w\ge1$, $B-H\ge w$, $v>H$ and
$$
 V(jv-H)\ge jb+1\qquad(j\ge1). \tag{7}
$$
Then the instance has a schedule.

**Proof.** Define
$$
 T(t)=\min_{j\ge0}\{V(t+jv)-jb\},\qquad t\ge0.
$$
The terms are integers bounded below by zero by (7). The minimum is
well defined and $T(0)=0$. As in the [two-class construction](two_classes.md#nearby-deadlines-construction),
$T$ has increments zero or one and satisfies
$$
 T(t+B)=T(t)+w,\qquad T(t+v)\ge T(t)+b .
$$
Furthermore
$$
 T(1)=1,\qquad T(B-H)=w,\qquad T(v-H)\ge b+1.
$$
For the first two equalities the term $j=0$ gives the stated value,
and all others are bounded below using (7) and periodicity of $V$.

Mark the increases of $T$ shifted right by $H$ days. In each row
of length $B$ the marks use $w$ columns, all at least $h$, including
$h$. Indeed $T(B-H)=T(B)=w$, so no marks wrap to the first $H$
columns. Every length-$C$ window contains at least $w+b=z$ marks.
Even **deleting the first mark** at $h$ preserves this guarantee.
The first $C$ days have $T(C-H)=w+T(v-H)\ge z+1$ marks and a window
containing that first mark cannot lose any earlier mark.

Write $c_i=1+iu$ for $0\le i\le x$, so $c_x=h\le A$. Put all
$y$ middle-class tasks in stationary columns, one per column, in
three rows of length $B$. Use precisely the columns outside the
marks and $c_0,\ldots,c_{x-1}$, numbering $B-w-x=y$.
Give short task $i$ the dates $c_i,B+c_{i-1}$ for $1\le i\le x$.
Task 1 also gets $c_0$ in row one. Task $i\ge2$ also gets
$2B+c_{i-2}$. All first visits are timely and each cross-row gap is
$B-u=A$. Only the first mark was consumed. Cycle the long class on
the remaining marks. $\square$

For the case $w=1$ in Section 3, $H<A$ since $p<1$, $B-H\ge1$,
and $v-bB>H$ gives $jv-H\ge jbB+1$. These are exactly the needed
conditions.

**A useful integer criterion.** Suppose $b\ge1$, $H<A$, and for
some integers $r,m\ge1$ we have
$$
 r w-m b=1,\qquad D=rB-mv\ge1,\qquad
 \Delta=w v-b B\ge H+1. \tag{8}
$$
Then Lemma 2 applies. In fact
$$
 B-w=(D-1)w+m\Delta\ge H+1.
$$
For each $j\ge1$ write $jb=q w+s$ with $0\le s<w$. By
$mb\equiv-1\pmod w$, $\lambda=(j+ms)/w$ is a positive integer.
Hence
$$
\begin{aligned}
 w(jv-qB-s)
 &=s(B-w)+j\Delta\\
 &=w\bigl((D-1)s+\lambda\Delta\bigr)\ge w(H+1).
\end{aligned}
$$
Thus $jv-H\ge qB+s+1$, giving (7) since $s+1\le w$.
The case $j=1$ also proves $v>H$.

## 5. When $BC$ satisfies the integer identity

Use (6) and the third case of Lemma 1 for $BC$. We have
$W_{BC}=w-\lfloor p\rfloor$ and $xB/A=x+p$ is nonintegral.
Thus $p<1$ and $W_{BC}=w$. Put $H=xu<A$ and $b=z-w\ge0$.
Then (1) gives
$$
 r w-m b=1,\qquad D=\ell B-mC=rB-mv\ge0 .
$$
As $w\ge2$, we have $b\ge1$. Also
$$
 \Delta=w C-zB=w v-bB\ge pC=HC/A>H
$$
by density. This proves (8) when $D\ge1$.

If $D=0$, then $\ell=2,m=1,C=2B$, $\eta=0$ and $z=2w-1$.
Density now gives $p=1/2$, so $A=2H$ and $B=(2x+1)u$.
For $AC$,
$$
 K=W_{AC}=\left\lceil\frac{(2w-1)x}{2x+1}\right\rceil\le w,\qquad S_{AC}=x+1.
$$
If $K<w$, then $(2w-1)x\le(w-1)(2x+1)$ implies $w\ge x+1$,
hence $K\ge x$. If $K=1$, this forces $x=1,w=2,z=3$.
Then $Az/C=1$ and $Cy/B=2y$ are integers and so is $Ay/B$
by density equality. Fix $B$ and use the first construction.

Thus $K\ge2$ and only the third case could apply to $AC$.
Its indices $\ell',m'$ would have $\ell'A\ge m'C>2m'A$, so
$\ell'-m'\ge2$. For $K<w$, (2) would give $1<x/K\le1$.
For $K=w$, we instead have
$\ell' K-m'z=(\ell'-2m')w+m'>1$, contradicting (1).
This finishes the case.

## 6. When $S_{BC}=1$

Assume (6). Recall $u=B-A,\ v=C-B,\ c=C-n\ge3$. Write
$$
 X=\frac{x(u+v)}{A},\qquad q=\frac{yu}{B},\qquad
 L=\frac{yv}{B}+C\eta.
$$
Thus $0<L\le1$ and $c=X+L$. Since $X\ge2$ and
$X=p(1+v/u)$ with $p\le1$, we have $v\ge u$. In particular
$0<q\le1$. If $q=1$, then $v=u,\eta=0$, and $X=2p\ge2$
forces $p=1$. Both $xB/A$ and $xC/A$ are integers, handled
by fixing $A$. Assume $q<1$.

For $AC$ the initial parameters are
$$
 K=W_{AC}=A-x-y+1=w-u+1,\qquad
 N=S_{AC}=c-\lfloor yv/B\rfloor\ge2 .
$$
If $K=1$ then $x+y=A$ and $u=w\ge2$. But $x\le A/u$,
$y\le B/v$, hence
$$
 1\le 1/u+(1+u/A)/v.
$$
We have $u<A$ since $p\le1$ and $x\ge1$, except possibly
$u=A,x=1$. In that exception $y=A-1$ and $v\ge A$ force
$A\le3$. As $A=2$ is already covered by $x=A-1$, only $A=3$
is possible, giving $q=1$. With $u<A$, $u\ge3$ is impossible
since $v\ge u$. For $u=2$ use $v\ge4$ by (5), again impossible.

So $AC$ is in the third case of Lemma 1. Use its indices $\ell,m,r$
and put $D=\ell A-mC$. Here $\{yA/B\}=1-q$. Equation (1) implies
$$
 q\ge 1-1/\ell,\qquad
 1\le v/u\le 1/q\le\ell/(\ell-1),\qquad
 2\le X\le2+1/(\ell-1).
$$
If $c=4$, we must have $\ell=2$, $X=3$, $L=1$, $p=1$ and
$v=2u$. Again fixing $A$ works since $xB/A,xC/A$ are integral.
As $c\le4$, it remains to consider $c=3$.

Suppose first that $D>0$. Then $q>1-1/\ell$, hence $v<2u$,
and $u+v\ge6$ forces $u\ge3$. Since $v\ge u$, we get
$$
 z=C-3-x-y\ge C-3-A/3-B/3\ge C/3
$$
using $2u+v\ge9$. Now $Dz/C<1$ in (1), so $D<3$ and
$0<Dx/A<1$. On the other hand
$$
 Dx/A=r x-mX\ge r-1+m(N-X) \tag{9}
$$
by (2). If $N=2$, then $yv/B=1$, hence $X=2$ and
$Dx/A$ is an integer, impossible. If $N=3$ and $\ell\ge3$,
the right side of (9) is at least
$\ell-1-m/(\ell-1)\ge1$, also impossible.

This leaves $\ell=2,m=1,N=3$. In this case $x\ge N=3$ by (2).
Also $1/2<q\le y/(x+1)$ since $u/A\le1/x$, so $y\ge3$.
The identity $2K-z=1$ and $c=3$ give $D=x+y-4$. Thus
$D<3$ forces $x=y=3$ and $D=2$. But $q\le3/4$ and $z/C\ge1/3$
would give $2(1-q)+2z/C>1$ in (1).

Finally if $D=0$, we have $\ell=2,m=1,\eta=0$, $C=2A$ and
$q=1/2$. Then $X=x$ is an integer and $0<L=3-x\le1$, so $x=2$
and $yv/B=1$. Together with $q=1/2$ this gives $v=2u$ and
$$
 (A,x,B,y,C,z)=(3u,2,4u,2,6u,6u-7),\qquad u\ge2.
$$
At $u=2$ give labels 0 and 1 deadline 6, labels 2 and 3 deadline
8, and labels 4 through 8 deadline 12. The following word is a
direct witness.

```
0 2 1 4 5 3 0 6 1 2 7 8 0 3 1 4 5 2 6 3 7 8 4 5 6 7 8
```

For general $u$ place day $t$ of this word on day $\lceil tu/2\rceil$.
All gaps scale by at most the ceiling of the scaled gap, including
the wait from day zero. There are 12 reserved columns in a period of
$6u$ days, since shifting $t$ by 12 shifts the image by $6u$.
Assign one further long label to each of the $6u-12$ other columns
for three rows. This proves the last case and the theorem. $\square$

## Verification and reproduction

Run the [constructor and checker](../../scripts/few_classes/check_three_classes.py)
with assertions enabled from the `3-Visits/` directory.

```sh
python3 -B scripts/few_classes/check_three_classes.py --all 27 --frontier 46 --trials 20000
```

The constructor uses the existing algorithms for the two initial
ranges in (5). With the minimum $n-2$ it appends very large deadlines
directly when $C>3n-3$. The remaining branches use the formulas here.

The implementation tests for the third case of Lemma 1 by computing
the least positive inverse $\ell$ of $W$ modulo $j$. This applies
after excluding $W=1$ and requires $W<j$ and $\gcd(W,j)=1$ by (1).
Then $m=(\ell W-1)/j$ is positive and smaller than $\ell$. Replacing
$(\ell,m)$ by $(\ell+t j,m+t W)$ for positive $t$ decreases
$\ell a-m b$ strictly since $W>ja/b$. It also increases the second
left side in (4), with slope
$W(i+S-f)-j(i-1)>0$ since $i+S\ge ib/a$, $W>ja/b$ and $W<j$.
Thus it suffices to check the first candidate. The implementation
keeps the factor $f$ in (4). For example with residual classes
$(12,6),(18,7)$ and fixed class $(9,1)$, the weaker inequality for
$mS$ alone permits a spurious $(3,2)$ candidate with $D=0$.
A possible candidate merely routes the program to another construction.

For (3) the program relaxes the directed edges and checks the resulting
prefix inequalities. In Section 4 it evaluates the periodic minimum
using the two-class residue algorithm, reducing $v$ modulo $B$ and
subtracting the corresponding full periods from $b$. It checks the
marked columns, the initial count and every cyclic length-$v$ window.
All branches finish by checking every task in the compact word
against its original deadline.

**Finite results.** Each row is a separate sample. The samples may
overlap. The second row takes the largest positive admissible $z$
for each choice of $A,B,C,x,y$. Smaller positive $z$ can also be
obtained by dropping entire long tasks. The trials use seed 382.

| Input range | Words checked | Floor construction | Difference inequalities | Section 4, $w=1$ | Section 5 | Section 3, odd $y$ table | Section 6, scaled word |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Every admissible triple of counts, $C\le27$ | 916,809 | 314,570 | 26,064 | 176 | 41 | 22 | 3 |
| Largest $z$, $C\le46$ | 2,096,884 | 1,054,730 | 608,888 | 2,563 | 627 | 430 | 6 |
| Seeded trials | 20,000 | 8,498 | 3,288 | 605 | 10 | 760 | 0 |

Other words use the initial ranges, one-column case or appending.
The counts are checks on the implementation. The argument for
unbounded deadlines and multiplicities is in Sections 1–6.
