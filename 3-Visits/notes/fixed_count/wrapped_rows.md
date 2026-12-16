# Third visits before the third row

[Fixed counts](README.md) · [Previous row theorem](extra_opening.md) · [Density bounds](../density_bounds/README.md) · [Constructor and tests](../../scripts/fixed_count/check_wrapped_rows.py)

**Theorem (analytic).** Let $a=d_1\le\cdots\le d_n$ be positive integers
and $\rho=\sum_i 1/d_i$. Each of the following conditions suffices for
three visits.

* $\rho\le1$, $5(n-a)+3(d_n-n)\le n+3$ and $7d_n\le9(a+1)$.
* $\rho+8/a\le1$, with no bound on $d_n$.

In particular $4d_n\le5a+3$ works at density one, including the
ratio $5/4$. Indeed this implies both band inequalities when $d_n\ge n$,
and otherwise simple repetitions work by density. The stronger band
bounds above allow a more flexible split for the second assertion. Neither
statement settles arbitrary ratios at density one.

In the [cumulative insertion construction](cumulative_rows.md#1-placing-moving-tasks)
the first placement of a task needing a left shift of $Q$ must leave
$2Q$ columns to its left. We allow the last shift to go past the left
edge, using the end of the previous row. The columns there must tolerate
a new delay, so we put high capacities at that end. The same columns
already had to be kept out of reach of some first visits. This use of
the end also works when different tasks have different deadlines.

## 1. Opening dates

Assume the first hypothesis. Put $U=n-a$ and $V=d_n-n$. For $U\le1$
or $V\le1$ use repeated rounds or the
[unit cases](fixed_count_threshold.md). Their exception has density
greater than one. Hence assume $U,V\ge2$. Thus
$$
              n\ge5U+3V-3\ge13,\qquad 3V/2\le a .
$$
We have $\sum_i(d_i-n)>0$ by strict Cauchy-Schwarz. If there is just
one deadline above $n$, use the
[one-long-task chain](cumulative_rows.md#2-retirements-and-the-end-of-row-one).
It only needs the sum of the deficits below $n$ to be at most $V-1$
and $V\le a$. Otherwise at least three deadlines are at least $n$,
since $2V<n-2$.

As in [the extra opening](extra_opening.md#1-take-as-many-extra-first-round-positions-as-possible),
take the largest integer $s\ge2$ such that
$$
        d_{n+1-j}\ge n+s+1-j\quad (1\le j\le s+\lfloor s/2\rfloor).
$$
The value two works and $s\le V$. Put
$$
      s=2t+\delta,\qquad \delta\in\{0,1\},\qquad
      k=3t+\delta,\qquad m=n-t,\qquad B=d_n-m .
$$
Here $k\le3V/2\le a$ and $B\ge k$. The last $k$ tasks, in order,
have deadlines at least $m+1,\ldots,m+k$. Call these the end tasks.

Finish tasks $1,\ldots,t$ in consecutive triples at the start. If
$Q=m-d_{t+1}\le0$, repeat the remaining list in order three times.
The end tasks start in time and all the others start by $m$.
Henceforth $Q>0$. When $\delta=1$ give task $t+1$ a visit on day $k$.
This brings the number of opening dates to $k$ in both cases.

There are $m$ remaining labels, including the one with an opening
visit when present. Write $b_i=d_i-m$ for their offsets. Put
$$
    u=Q/m,\quad b=B/m,\qquad
    5Q+3B+t\le m+3,\qquad 7B\le2m,\qquad 0<u<1/5.             \tag{1}
$$
These follow from $a\le m-Q$ and the two band inequalities,
using $Q\ge1$ and $B\ge3$.

Maximality of $s$ gives an integer $0\le h\le k+\delta$ with
$d_{n-h}\le n+s-h$. Thus except for the last $h$ offsets all are
at most $P=k-h$. We will prove $h<k$.

## 2. A capacity estimate

Use the dimensionless sum
$$
 Z=(1-u)\sum_{i>t}\frac{b_i}{m+b_i}\ \ge\ t.                       \tag{2}
$$
Indeed the sum before multiplication equals $m-m\sum_{i>t}1/d_i$,
and the retired labels have deadlines at most $m-Q$.

We have $G=(1-u)b/(1+b)\le2/9$. If $h\ge k$, at most $h$
offsets are positive. This contradicts (2) by $Z\le hG$ except
possibly for $t=1,\delta=1,h=5$. In that case the other $m-5$
offsets are at most $-1$, giving
$$
 Z\le10/9-(1-u)(m-5)/(m-1)<1
$$
since $m\ge12$. This proves $h<k$.

Define
$$
  \pi=P/m,\qquad F=(1-u)\frac{\pi+2u}{1+\pi},\qquad
  D_0=(1-u)\frac{\pi}{1+\pi}.
$$
The following inequalities will handle all cases.
$$
\begin{array}{ll}
           PF+hG-u<t &(\delta=0\ \text{or}\ h>0),\\[2mm]
           kF-u-2u^2-D_0<t &(\delta=1,\ h=0).                     \tag{3}
\end{array}
$$

First $F$ increases with $\pi\le b\le3(1-5u)/7$, by (1) and $B\ge3$.
Thus $F\le(1-u)(3-u)/(10-15u)\le8/25$, the last inequality being
$25u^2+20u\le5$. This proves the even case. For $\delta=1$ we
have $1-5u\ge10t/m$ by (1) and $B\ge3t+1$.

* If $h>0$, then $\pi\le3(1-5u)/10$ and
  $F\le F_*=(1-u)(3+5u)/(13-15u)$. As $2/9\le F_*\le8/25$,
  $PF+hG-u\le3tF_*+2/9-u$. This is below $t$ since
  $1+u-2/9-3F_*=(10-42u)/(9(13-15u))>0$.
* If $h=0$, write
  $kF-D_0=3tF+2u(1-u)/(1+\pi)$. As $3F<1$ it suffices to check
  $4F-D_0<1+u+2u^2$. The left side increases with $\pi$ since
  $3-8u>0$. Substitute $\pi=2(1-5u)/5$, an upper bound since
  $3t+1\le4t$. The right side minus this upper bound is
  $$
                  \frac{(1-5u)(1-2u+4u^2)}{7-10u}>0 .
  $$

## 3. Dividing the columns

Let $q_1=Q\ge q_2\ge\cdots\ge q_r>0$ be the demands $-b_i$
of the negative offsets in order. Set $q_i=0$ for $i>r$.
The other $M=m-r$ labels are the columns with capacities $b_i\ge0$.
Set
$$
             W=q_{1+\delta},\qquad w=W/m,\qquad C=k+Q+W .
$$
We first show there are at least $C$ positive capacities.

Here is the accounting used several times below. At most $C$ positive
capacities contribute at most
$$
 L=(1-u)\left((C-h)\frac{P}{m+P}+h\frac{B}{m+B}\right)
   =PF+hG-\frac{(1-u)P}{1+\pi}(u-w).                              \tag{4}
$$
The offset $-Q$ contributes $-u$. When $\delta=1$, $-W$ is a
different offset if $W>0$. Put $\phi(x)=x^2/(1-x)$. When also
$h=0$, the loss in (4) from $w<u$, together with
$-(1-u)w/(1-w)$ for this other offset, gives
$$
                L-u-(1-u)w/(1-w)\ \le\ kF-u-2u^2 .             \tag{5}
$$
Indeed $w/(1-w)\ge2\phi(w)$ and
$0\le\phi'(x)\le9/16$ for $0\le x\le1/5$. Also
$P/(1+\pi)\ge 4/(1+2/7)>2$ in this case. These facts give (5)
even for $w=0$. With fewer than $C$ positive capacities, one can deduct $D_0$ from
(4) since $C>h$. This contradicts (2) by (3)–(5).

Keep the last $k$ columns as the end tasks in increasing order.
From the other columns take a reserve of size $W$ immediately before
them. The remaining $J=M-k-W\ge Q$ columns are called active.
Their capacities in nonincreasing order are $p_1,\ldots,p_J$.
We specify the reserve, one possible reduction of a capacity and an
integer $\ell$ of initial insertions.

* By default take the largest $W$ available capacities as the reserve
  and set $\ell=1$.
* If $\delta=1,h=0,W>0$, count the available capacities at least two,
  excluding the end tasks. For fewer than $Q$ keep the default.
  For at least $Q+W$ keep the reserve and use $\ell=2$.
  For an intermediate count use the largest $Q$ capacities at the
  start of the active list, the next $W$ as the reserve and the rest
  after the initial $Q$ active columns. Lower $p_Q$ to two for the
  calculation and set $\ell=2$.

In every case the active list remains nonincreasing,
$p_Q\ge\ell$, and each of the final $k+W$ capacities is at least
$p_Q-\delta$. No capacity after the first $Q$ active columns has
been lowered. Write $A(j)=\sum_{v=1}^j p_v$ and $S_i=\sum_{v=1}^i q_v$.

**Claim.** We have
$$
 A(J)-A(Q-1)\ \ge\ 1+S_r-S_\ell+(\ell-1)q_{\ell+1}.                \tag{6}
$$
Use (4) on the first $Q-1$ and final $k+W$ columns. Their contribution
is at most $L-D_0$. Each remaining capacity contributes at most
$(1-u)p_j/m$. In the case of clipping, column $Q$ needs attention.
If its true capacity is $c>2$, exchange its role in this **estimate**
with a reserve column of capacity one, which exists by the
intermediate count. Charge $c$ in place of that reserve capacity
in (4), and charge at most $2(1-u)/m$ for the column of capacity
one, as allowed by the lowered $p_Q$.

Each demand costs $(1-u)(q_i/m+\phi(q_i/m))$. By integrality failure
of (6) gives $A(J)-A(Q-1)\le S_r-S_\ell+(\ell-1)q_{\ell+1}$.
Consequently
$$
 Z\le L-D_0-u-(1-u)\left(
    (\ell-1)(w-q_3/m)+\sum_{i=2}^r\phi(q_i/m)\right).             \tag{7}
$$
Here $\ell=2$ is used only with $q_2=W$, and the $-u$ already
includes the cost from $\phi(u)$. In the first case of (3) this
is impossible.

Let $\delta=1,h=0$. If $\ell=2$, put $v=q_3/m\le w$. The
parenthesis is at least $w-v+\phi(w)+\phi(v)\ge2\phi(w)$ by the
derivative bound. As in (5), this contradicts the second case of (3).
For $\ell=1,W=0$ use (5) directly. In the remaining case with
$\ell=1,W>0$, among the $C-1$ chosen columns at least $W$ outside
the end tasks have capacity at most one. In (7) we may reduce $L$ by
$$
            (1-u)w\big(P/(1+\pi)-1\big)\ \ge\ 2(1-u)\phi(w).
$$
This gives the same contradiction and proves (6).

## 4. Three copies of the columns

Put $e_i=Q$ for $1\le i\le\ell$. For $\ell<i\le r$ take the least
$j\ge Q$ with
$$
       A(j)\ge A(Q-1)+1+S_i-S_\ell+(\ell-1)q_{\ell+1}
$$
and set $e_i=j$. By (6) we have $Q\le e_1\le\cdots\le e_r\le J$.

After the $k$ opening dates write three copies of the full list of
$M$ columns, in order. Insert visits of demand $q_i$ after the
following numbers of **column entries**, ignoring other insertions.
$$
\begin{array}{c|c|c}
             e_i & M+e_i-q_i & 2M+e_i-2q_i
\end{array}                                                       \tag{8}
$$
Omit the last entry for $i=1$ if $\delta=1$. Break ties in each
group by increasing $i$. Each group is in order. The first ends
strictly before the second, and the second ends by $M+J$ while
the third starts no earlier than $2M-W>M+J$. In particular the
third group can start **before** the end of the second copy.

The first group ends by date $k+J+r=m-W$. This checks first waits
except possibly for the task given an opening visit. That task
waits $Q+1\le m-Q$ from day $k$. All subsequent gaps of a moving
task are at most $m-q_i$, by subtracting the counts in (8) and
adding at most $r$ for the intervening insertions including the
new visit. All columns before the end tasks first appear by $m$,
and the end tasks start by their respective limits.

We check the gaps of the columns. Relative to $m$, the extra wait
of column $j$ between the first and second copies is the sum of
$$
\begin{aligned}
 X_j&=\#\{i:e_i-q_i<j\le e_i\},\\
 Y_j&=\#\{i>\delta:M+e_i-2q_i<j\}.
\end{aligned}
$$
These are disjoint in position. $X_j$ vanishes after $J$, whereas
$Y_j$ can be nonzero only after $M-W$.

**First shifts.** For $j\le Q$, if the last index $v$ contributing
to $X_j$ exceeds $\ell$, then
$$
    p_j q_v\ \ge\ A(e_v)-A(Q-1)
    \ >\ S_v-S_\ell+(\ell-1)q_{\ell+1}\ \ge\ (v-1)q_v .
$$
Here $e_v<j+q_v\le Q+q_v$. Thus $v\le p_j$. Otherwise the count
is at most $\ell\le p_j$. For $Q<j\le J$ use the cumulative insertion
argument. If the extreme contributing indices are $f,v$ then $f>\ell$
and
$$
 (v-f)q_v\le S_v-S_f<A(e_v)-A(e_f-1)\le p_j q_v .
$$
Indeed $j\le e_f\le e_v<j+q_v$. Thus $X_j\le p_j$ throughout.

**Early thirds.** Every $i$ with $e_i-2q_i<0$ has
$e_i-q_i<q_i\le Q\le e_i$. It contributes to $X_Q$. The first
label always contributes there, and when $\delta=1$ its third
insertion is omitted. Thus $Y_j\le p_Q-\delta$, as allowed by the
last $k+W$ columns.

**Second shifts.** The extra wait between the second and third
copies is at most
$$
             \#\{i:e_i-2q_i<j\le e_i-q_i\}.
$$
The omitted insertion and the insertions already counted in $Y_j$
can only lower that wait. If $v$ is the last index counted here,
each such $i$ has
$$
          e_i-q_i\le e_v-q_v<j+q_v,\qquad e_i\ge j+q_i\ge j+q_v .
$$
Consequently all contributed to $X_{j+q_v}$. This is an active
column and its capacity is at most $p_j$. This completes the proof
for the band.

For example on $(21^4,27^{20})$ we have $s=3,t=1,k=4,m=23$,
$Q=W=2,M=20$ and $\ell=2$. The three demands have $e_i=2,2,3$.
After one opening visit of the first of them, their last group in
(8) uses counts 38 and 39. These insertions give visits on days
49 and 51, before the second copy ends on day 52.

## 5. Unrestricted deadlines

Now suppose $\rho+8/a\le1$. We adapt
[prefix rounding](../density_bounds/ten.md#2-choosing-a-prefix)
to the two band conditions. Write $x_i=a/d_i$. Take the longest
prefix of length $j$ such that, with $v=x_j$ and $S=\sum_{i\le j}x_i$,
$$
   v\ge7/9,\qquad
   S/v\le j+7/10\quad\text{or}\quad (5-3/v)S\ge j+1/10 .          \tag{9}
$$
The first condition is always required, along with at least one
of the last two. The singleton works. Put $y=x_{j+1}$ if there is
a suffix, and zero otherwise. Define
$$
        z=\min(1,8-9y),\qquad c_i=\lfloor(S+z)/x_i\rfloor
        \quad(i\le j).
$$

### Scaled density

If $y\le7/9$ then $z=1$ and $c_i\ge S/x_i$, so
$\sum_{i\le j}1/c_i\le1$. Otherwise put
$\eta=4/5-y$ and $H=S-jy$. Failure at the next index gives
$$
            H>7y/10>49/90,\qquad
            (5-3/y)H<5(j+1)\eta+1/10 .
$$
Here $5-3/y>8/7$ and $8/7-(1/10)(90/49)=47/49$.
Thus $\eta>0$ and $H<(245/47)(j+1)\eta$. As $H\le j(1-y)$
we have $j\ge3$. Also $z=4/5+9\eta$ and $z-y=10\eta$.

Put $w_i=x_i/(S+z-x_i)$. The ratio of their maximum to their
minimum is at most
$$
             (S+z-y)/(y(S+z-1))\le7/5
$$
by $y>7/9$, $z\ge4/5$ and $S>(j+7/10)7/9$. Therefore
$$
 \sum_{i\le j} w_i(x_i-z)
 \le (\max w_i)H-(\min w_i)j(z-y)<0 ,
$$
since $(7/5)(245/47)(4/3)<10$. Hence
$\sum_{i\le j}1/c_i<\sum_{i\le j}w_i
=1+\sum_{i\le j}w_i(x_i-z)/S<1$.

### Scaled schedule and suffix

We always have $4/5\le z\le1$. If $S/v\le j+7/10$,
then $c_j\le j+7/10+9/7<j+2$. Use the unit cases or repeated
rounds. Otherwise $7c_j\le9(S+z)<9(c_1+1)$ and
$$
   5c_1-3c_j>(5-3/v)(S+z)-5
            \ge j+1/10+(8/7)(4/5)-5>j-4.
$$
By integrality $5(j-c_1)+3(c_j-j)\le j+3$, so the first theorem
gives a schedule.

Take as prefix slots the dates at which $\lfloor pt\rfloor$
increases, with $p=(S+z)/a<1$. Each $d_i$-day window has at
least $c_i$ such slots for a prefix task. If there is a suffix
starting at $D=d_{j+1}$, put $L=1-p-1/D$. Since $z+9y\le8$,
$$
           \rho-S/a+8/D\le L .
$$
In particular $L>0$. On the complementary slots use deadlines
$f_i=\lfloor(1-p)d_i\rfloor>Ld_i$. Their density plus eight
divided by their minimum is at most one, so use induction on
the task count. Each $d_i$-day window contains at least $f_i$
complementary slots, proving all waits after interleaving.
Delete unused days. $\square$

## 6. Finite checks

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_wrapped_rows.py --all 23 --trials 30000
~~~

The [script](../../scripts/fixed_count/check_wrapped_rows.py) constructed
and audited every list satisfying the first theorem with $n\le23$
and $U,V\ge2$. Of 3,321,672 lists, 2,848,861 were outside
$4d_n\le5a+3$. There were 342,177 calendars with an early third
insertion. In 35 cases replacing $A(Q-1)+1$ by $A(Q)$ in the
construction would have run out of capacity. On 30,000 seeded band
profiles, 25,359 used early thirds. The case lowering $p_Q$ to two
occurred 359 times. A further 30,000 unrestricted profiles included
660 at $\rho+8/a=1$ and used 30,292 splits. Each final word was
checked day by day. These computations are regression tests only.
