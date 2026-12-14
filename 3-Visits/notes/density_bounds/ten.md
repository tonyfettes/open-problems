# Prefix rounding at a cost of ten

[Analytic bounds](README.md) · [Extra opening visit](../fixed_count/extra_opening.md) · [Exact checks](../../scripts/density_bounds/check_ten.py)

**Theorem (analytic).** Given positive integer deadlines
$d_1=a\le\cdots\le d_n$, three visits are possible whenever
$$
                      \rho+\frac{10}{a}\le1,\qquad
                      \rho=\sum_i\frac1{d_i}.                         \tag{1}
$$
For example $a\ge1000$ suffices at density $99/100$. The argument
improves the [charge of eleven](../fixed_count/extra_opening.md#5-one-band-and-the-unrestricted-density-guarantee).
The proof still needs positive slack. None of the checks below are
hypotheses.

## 1. A slightly larger range for the rows

We first extend [the extra opening theorem](../fixed_count/extra_opening.md).
Use its notation through this section. In particular $U=n-d_1$,
$V=d_n-n$ and $\beta_n=1+2/(n^3-n)$. For $U,V\ge2$ it suffices that
$$
 \rho\le\beta_n,\qquad n\ge6U+V+1,\qquad 2n\ge9V+2U+4.               \tag{2}
$$
There is nothing new if $n\ge5V+U$, so assume $n<5V+U$.
Then $V>4$, $5U<4V$ and $n<6V$.

The setup through the determination of $h$ is unchanged. Indeed
$n\ge9V/2+4$ gives $2V<n-2$, $3V/2\le n-U$, and $k+\delta<n$.
The proof of $h<k$ uses the upper bounds $9V/2$, $4V+5$ and
$9V/2+7/2$, all smaller than $n$. The short-task waits still
satisfy $m\ge2Q+1$ since $t+Q\le U$.

Replace [inequality (4) of that proof](../fixed_count/extra_opening.md#3-a-capacity-inequality)
by
$$
 t(m+P)+\delta(Q+P)
 \ \ge\ CP-W+1+h(B-P)\frac{m-W}{m+B}.                              \tag{3}
$$
This retains exactly the scaled value of $E=h(g(B)-g(P))$ in
that proof. Its scaled density error is less than one, so (3)
implies the same strict inequality (5) there and all subsequent
insertion bounds.

Move the terms other than $tn$ to the right and subtract 1 from
the right to study the required margin. The resulting expression
is convex in $h$ because $P=k-h$ and the coefficient of $h^2$ is
$(m-W)/(m+B)$. At $h=0$ the old integral estimate gives margin at
least one by $n\ge6U+V+1$. At $h=k-1$, where $P=1$, the expression
divided by $t$ is
$$
 t-1+(1-\delta)Q/t+\frac ht
 \left(1+(B-1)\frac{m-W}{m+B}\right).
$$
The factor in parentheses is bounded by
$B(m+1)/(m+B)\le Bn/(n+V)<6B/7$. Since $t\le V/2$,
$h\le3t$ and $B\le3V/2$, the quotient is at most
$V/2+U+27V/7<9V/2+U\le n-2$. This gives the required margin.
This proves (2) with the very same schedules.

## 2. Choosing a prefix

Start afresh with the input of (1). Write $x_i=a/d_i$. Choose
the longest prefix of length $m$ such that, writing
$v=x_m$ and $S=\sum_{i\le m} x_i$,
$$
 v\ge9/11,\qquad
 \left(\frac S v\le m+\frac34\quad\text{or}\quad
       (6-1/v)S\ge4m+\frac{21}{10}\right).                         \tag{4}
$$
At least one task qualifies. The tests can be scanned in order.
The excess $S/v-m$ cannot decrease on adding the next task.
If $v\ge5/6$ and this excess exceeds $3/4$, the second alternative
holds since $6v-1\ge4$. Once $v<5/6$, the left side of the second
alternative increases by at most $6v-1<4$ at each further step.

Let $u=x_{m+1}$ if the suffix is nonempty and $u=0$ otherwise.
We will use integer prefix deadlines $b_i$ satisfying
$$
 \sum_{i\le m}1/b_i\le1,\qquad b_i x_i\le S+z,\qquad z+11u\le10.      \tag{5}
$$
If $u\le9/11$, take $z=1$ and $b_i=\lceil S/x_i\rceil$.
All three claims follow immediately.

Otherwise put
$$
 \eta=5/6-u,\qquad L=S-mu,\qquad z=10-11u=5/6+11\eta .
$$
Both alternatives in (4) fail at $m+1$, giving
$$
 L>3u/4>27/44,\qquad (6-1/u)L<6(m+1)\eta+21/10.
$$
As $6-1/u>43/9$ and $43/9-(21/10)(44/27)>4/3$, it follows that
$\eta>0$ and $L<(9/2)(m+1)\eta$. Also $m\ge4$ since $L\le2m/11$.

Use $b_i=\lfloor(S+z)/x_i\rfloor$ in this case. To check the
density, let $w_i=x_i/(S+z-x_i)$. The denominators are positive and
$$
 \frac{\max w_i}{\min w_i}
 \le\frac{S+z-u}{u(S+z-1)}<2
$$
since $S\ge1$, $z\ge5/6$ and $u>9/11$. Therefore
$$
 \sum_i w_i(x_i-z)
 \le (\max w_i)L-(\min w_i)m(z-u)<0 .
$$
Here the sums are over the prefix, $z-u=12\eta$ and
$9(m+1)<12m$. Thus
$$
 \sum_{i\le m}1/b_i<\sum_i w_i
 =1+\frac1S\sum_i w_i(x_i-z)<1,
$$
as required in (5).

## 3. Scheduling the rounded prefix

In either case $5/6\le z\le1$ and $b_1\ge S+z-1$.
If $b_1\ge m$, repeat the list three times. Otherwise $m\ge3$
by density. Set $U=m-b_1$ and $V=b_m-m$. Necessarily $V\ge1$.
If $U=1$ or $V=1$, apply [the unit cases](../fixed_count/fixed_count_threshold.md).
Their sole exception has density greater than one.

Suppose $U,V\ge2$. We have $9b_m\le11(b_1+1)$, so
$$
                 2m\ge9V+11U-11\ge9V+2U+4.
$$
If $S/v\le m+3/4$, then $b_m\le(S+z)/v\le m+3/4+11/9<m+2$,
impossible. Hence the second alternative in (4) gives
$$
 6b_1-b_m\ge (6-1/v)(S+z)-6
 \ge4m+21/10+(43/9)(5/6)-6>4m .
$$
By integrality $m\ge6U+V+1$. Apply (2) to the rounded prefix.

## 4. Combining schedules

Mark dates where $\lfloor pt\rfloor$ increases at rate $p=(S+z)/a$,
and use the prefix schedule on them. Here $0<p\le1$ by (1).
If there are remaining tasks let $D=d_{m+1}$ and $B=1-p-1/D$.
Now $S/a$ is the original prefix density and (5) gives
$$
              0<\rho-S/a\le1-S/a-10/a\le B-10/D .
$$
Give every suffix task the deadline $f_i=\lfloor(1-p)d_i\rfloor>Bd_i$.
Its new minimum is $f_{m+1}$ and
$$
 \sum_{i>m}1/f_i+10/f_{m+1}\le(\rho-S/a+10/D)/B\le1 .
$$
Induct on this smaller instance, using the other dates.
Every interval of $d$ days, including the first one, has at least
$\lfloor pd\rfloor$ marked and at least $\lfloor(1-p)d\rfloor$
unmarked dates. This transfers all three waits by (5) and the
choice of $f_i$. Unused dates may be deleted. $\square$

## 5. Regression tests

~~~sh
python3 -B 3-Visits/scripts/density_bounds/check_ten.py --limit 20 --trials 5000
~~~

The [checker](../../scripts/density_bounds/check_ten.py) replayed
all 1,076 nonempty sorted inputs satisfying (1) through maximum
deadline 20, including 13 equalities. All of these used the ceiling
rule. Separately it tested 5,000 seeded lists satisfying (2) with
$n<5V+U$, checking the capacity inequalities with rational arithmetic.
On 5,000 further seeded inputs of (1), including eight equalities,
the full recursion used the floor rule 1,402 times. In 33 such
prefixes some deadline was strictly below its ceiling-rule value.
There were 39 uses of the additional row range in these schedules.
