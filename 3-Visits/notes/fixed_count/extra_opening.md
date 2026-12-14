# An extra opening visit, a ratio of 6/5 and a cost of eleven

[Fixed counts](README.md) · [Cumulative rows](cumulative_rows.md) · [Analytic bounds](../density_bounds/README.md) · [Constructor and checks](../../scripts/fixed_count/check_extra_opening.py)

[Prefix rounding](../density_bounds/ten.md) extends the row range and reduces the charge to $10/a$.

**Analytic results.** Let $a=d_1\le\cdots\le d_n$ be positive
integer deadlines and $\rho=\sum_i 1/d_i$. Each of the following
conditions suffices for three visits, including equality.

* $\rho\le1$ and $5d_n\le6a$.
* $\rho+11/a\le1$, without a span restriction.

Thus, for example, $99/100$ is guaranteed from minimum 1100 on.
These improve [the ratio $7/6$ and the charge $12/a$](../density_bounds/scaled_bands.md).
There is no finite enumeration in the proofs.

We first prove a statement at the stronger fixed-count ceiling
$\beta_n=1+2/(n^3-n)$ for $n\ge3$. Write
$U=(n-a)_+$ and $V=(d_n-n)_+$. If
$$
         \rho\le\beta_n,\qquad
         n\ge\max(6U+V+1,5V+U),                                  \tag{1}
$$
a schedule exists except for $E_n=(n-1,n^{n-2},n+1)$.
For $U\le1$ or $V\le1$ use the
[unit-width theorems](fixed_count_threshold.md).
The argument below is for $U,V\ge2$, so $n\ge15$.

## 1. Take as many extra first-round positions as possible

Put $s_i=d_i-n$. As in [the earlier rows](cumulative_rows.md#2-retirements-and-the-end-of-row-one),
$$
 \sum_i s_i = n^2(1-\rho)+\sum_i s_i^2/d_i
 \ \ge\ -2n/(n^2-1)+4/(n-2)>0.
$$
If only one $s_i$ is positive, the total of the absolute negative
offsets is at most $V-1$. Use the one-long-task chain from that
section. It only needs the last column to be at most $V\le a$.
Otherwise at least three offsets are nonnegative, since
$2V-(n-2)<0$.

Take the largest integer $s\ge2$ satisfying
$$
       d_{n+1-j}\ge n+s+1-j\qquad (1\le j\le s+\lfloor s/2\rfloor). \tag{2}
$$
The value 2 works. Write
$$
 s=2t+\delta,\quad \delta\in\{0,1\},\quad
 k=s+t,\quad m=n-t,\quad B=V+t.
$$
Then $s\le V$ and $k\le3V/2\le a$. Finish the first $t$ labels
in consecutive triples at the start. Put $b_i=d_i-m$ for $i>t$.
If $Q=m-d_{t+1}\le0$, repeat the other labels three times in
increasing order. The last $k$ satisfy (2) and all earlier ones
start by $m$. Henceforth $1\le Q\le U-t$.

When $\delta=1$, give $X=t+1$ **one extra visit**, on day $k$.
We will give it the other two visits in rows one and two. Write
$W=(m-d_{t+1+\delta})_+$, so $0\le W\le Q$ and $W=Q$ if
$\delta=0$. After the $k$ opening dates, use three rows of width
$m$, leaving one cell empty in row three if $\delta=1$.
Put the last $k$ labels at the end of each row in order. They
start on the dates in (2) and all have $d_i\ge m+1$.

## 2. Moving the remaining labels

Apart from $X$ when present and the fixed end, let $r$ labels have
negative offsets. Call their absolute offsets $q_1\ge\cdots\ge q_r>0$,
with $q_1=W$ if $r>0$. The other $M=m-k-\delta-r$ labels form
a list of columns with nonincreasing capacities
$p_1\ge\cdots\ge p_M\ge0$ equal to their offsets $b_i$.
An insertion after column $e$ comes after exactly $e$ of these
labels, regardless of other insertions.

Put
$$
 H=Q+W-1,\quad C=k+\delta+H,\quad
 A(v)=\sum_{j\le v}p_j,\quad S_i=\sum_{j\le i}q_j.
$$
We will prove that at least $H+1$ capacities are positive and that
$$
 L_i=\min(M,m-k-\delta-i-q_i)\ge H+1,\qquad
 A(L_i)\ge S_i+A(H)-W+1.                                        \tag{3}
$$
Let $e_i$ be the least index whose cumulative capacity attains
the right side. Then $e_1=Q+W$ if there are any insertions.
In row $j=0,1,2$ insert label $i$ after $e_i-jq_i$ columns,
breaking ties in order. The positions in each list are
nondecreasing and nonnegative. The first dates meet their bounds
by (3) and the negative labels move left by $q_i$ per step.

The [insertion lemma](cumulative_rows.md#1-placing-moving-tasks)
applies with an initial shift $A(H)-W+1$. For clarity, if more
than $p_v$ labels cross column $v$ on the first step, take their
extreme indices $u,w$. Then
$$
 p_v q_w\le S_w-S_u<A(e_w)-A(e_u-1)\le p_v q_w.
$$
The last inequality uses $v\le e_u\le e_w<v+q_w$.
On the second step, let $w$ be the last crossing index. Each
crossing $i$ had $e_i\ge v+q_i\ge v+q_w$ and
$e_i-q_i\le e_w-q_w<v+q_w$, so all crossed $v+q_w$ on the first
step. Its capacity was at most $p_v$.

The extra label $X$ is the reason for using $Q+W$ in place of
$2W$. When present put it after $Q$ columns in row one and before
all columns in row two. Its waits after day $k$ are $Q+1$ and
$m-Q$, legal since $m\ge2Q+1$. It precedes every ordinary
insertion in those rows. Its first move crosses only columns
$1,\ldots,Q$, all positive, and the other first moves cross none
of them since $e_i-q_i\ge Q$. Leave its row-three cell empty at
the start of the row, or simply delete it, which only shortens
gaps. Ordinary column labels first appear by $m$, and their
rightward movements are within capacity. This proves feasibility
given (3).

## 3. A capacity inequality

Maximality in (2) gives an $h$ with $0\le h\le k+\delta$ and
$d_{n-h}\le n+s-h$. Thus at most $h$ offsets $b_i$ exceed
$P=k-h$. In fact $h<k$. Otherwise positivity of $\sum s_i$ gives
$$
                n<h+hV/(h-s).
$$
For $\delta=0$ the right side is $3t+3V\le 9V/2$.
For $\delta=1$ it is at most $3t+2+(3+1/t)V$. This is convex
in $t$ on $[1,(V-1)/2]$, and at the endpoints is at most
$4V+5$ and $9V/2+7/2$ respectively. Both are at most $5V+2$
since $V\ge3$ in this case. This contradicts (1).
Hence $1\le P<m$, the fixed end contains all exceptions to $P$,
and $B\ge P$ when $h>0$.

We claim
$$
        t(m+P)+\delta(Q+P)>CP-W+h(B-P).                          \tag{4}
$$
Equivalently
$$
        tn> t^2+(C-\delta-t-h)P-W-\delta Q+hB.
$$
The right side is convex in $h$ since $P=k-h$. At $h=0$,
dividing by $t$, the right side becomes
$$
 \begin{cases}
 t+6(t+Q)-3-Q/t &\delta=0,\\
 t+6t+3(Q+W)+2 &\delta=1 .
 \end{cases}
$$
Both are at most $6U+V$ as $t+Q\le U$ and $t+2\le V$ in the
odd case. At $h=k-1$ the quotient is
$t-1+(1-\delta)Q/t+hB/t<5V+U$, since $h\le3t$ and $2t\le V$.
This proves (4).

Write $g(b)=mb/(m+b)$, $E=h(g(B)-g(P))$, and
$$
 Z=\sum_{i>t+\delta}g(b_i)+\delta g(P).
$$
The term $\delta g(P)$ accounts for one extra position in $C$.
It is only a term in the estimate. By density and the first
$t+\delta$ deadlines being at most $m-Q$,
$$
 Z\ge\frac{tm^2+\delta m Q}{m-Q}+\delta g(P)-\frac{2m^2}{n^3-n}.
$$
Multiplying by $(m-W)(m+P)/m^2$, the first two terms together
become
$$
          [t(m+P)+\delta(Q+P)]\frac{m-W}{m-Q}.
$$
The error after multiplying is less than one since $P<m$ and
$n\ge15$. The scaled contribution of $E$ is at most $h(B-P)$.
Thus (4) with its integral strict margin yields
$$
                 Z>E+\frac{m^2(CP-W)}{(m-W)(m+P)}.                \tag{5}
$$

## 4. Verification of the insertion bounds

If fewer than $H+1$ capacities are positive, counting the fixed
end and the extra term in $Z$ gives
$$
 Z\le Cg(P)+E-mW/(m-W)\le E+\frac{m^2(CP-W)}{(m-W)(m+P)}.
$$
Here the negative term comes from the first ordinary insertion
if $W>0$. This contradicts (5) and also settles the case $W=0$.

For $W>0$ the rest is the [cumulative row estimate](cumulative_rows.md#4-every-insertion-fits)
with $H$ initial columns. Fix $i$ and put $q=q_i$, $S=S_i$,
$K=L_i-H$, $y=M-L_i$. Suppose $K\le0$ or (3) fails.
If $K>0$, take $z$ to be the mean of the next $K$ capacities
after $H$. Integrality gives $Kz\le S-W$. If $K\le0$, take
$z=P$, which satisfies the same inequality since $S\ge W$.
By concavity, the last $K+y$ capacities contribute at most
$(K+y)g(z)$. Hence
$$
 Z\le Cg(P)+E+(K+y)g(z)-mS/(m-q).
$$
For $y=0$ the last two terms are at most $-mW/(m-q)$.
Otherwise $K=m-C-q-i$ and $y=q+i-r\le q$. Put $J=S-Kz\ge W$.
The same terms are at most
$$
 \frac{g(z)(Cq+iq-Kz)-mJ}{m-q}
 \ \le\ \frac{g(P)Cq-m^2W/(m+P)}{m-q}.
$$
Indeed $iq\le S$ and $m-g(P)=m^2/(m+P)$. The latter upper bound
also holds for $y=0$. Substitution contradicts (5), using $q\le W$
and $CP\ge W$. This proves (3), hence (1).

## 5. One band and the unrestricted density guarantee

Suppose $5d_n\le6a$ and $\rho\le1$. Normalize the deadlines to
$b_i=\lceil\rho d_i\rceil$. They have density at most one and
$b_i\le d_i$. If $b_1\ge n$ simply repeat the order. Otherwise
use $U=n-b_1$ and $V=b_n-n$. We have
$$
 b_n\le \left\lceil6(n-U)/5\right\rceil,\qquad
                    n\ge6U+5V-4 .
$$
Necessarily $V\ge1$. For $U,V\ge2$ this implies (1), and the
unit cases are already known. The exception $E_n$ has density
above one. For $n\le2$ the original minimum is at least $n$.
This proves the ratio assertion.

Finally suppose $\rho+11/a\le1$. Take the longest prefix with
$5d_i\le6a$, and let its density be $R$. Use its normalized
deadlines $\lceil R d_i\rceil$ on the calendar marked by increases
of $\lfloor pt\rfloor$ at rate $p=R+1/a$. They fit since
$\lceil R d_i\rceil\le p d_i$. For a nonempty suffix with
minimum $D>6a/5$ put $L=1-p-1/D$. Then
$$
       0<\rho-R\le 1-R-11/a\le L-11/D.
$$
Every suffix deadline $d$ becomes $\lfloor(1-p)d\rfloor>Ld$.
Thus its density plus eleven over its new minimum is at most
$(\rho-R+11/D)/L\le1$. Induct on the smaller suffix and interleave
the schedules. Each $d$-day window including the initial one has
at least $\lfloor pd\rfloor$ prefix slots and $\lfloor(1-p)d\rfloor$
suffix slots. This proves the unrestricted guarantee.
$\square$

## 6. Regression tests

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_extra_opening.py --all 22 --trials 4000
~~~

The [checker](../../scripts/fixed_count/check_extra_opening.py) tested
464,564 sorted inputs with $U,V\ge2$ through 22 tasks under (1).
These sizes overlap the earlier range. The odd construction was
used 182,663 times. In 63,547 cases with moves $W<Q$, including
46,383 with $W=0$. Ten individual insertions attained their limit.
Of 4,000 seeded boundary inputs, 1,563 lay outside the condition
$n\ge7U$. The code also checked the capacity inequalities with
exact fractions on those trials. Finally it built and replayed
4,289 full schedules with 6,545 splits, including 380 inputs at
$\rho+11/a=1$. The computations are separate from the proofs.
