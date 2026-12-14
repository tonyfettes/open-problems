# Three visits with minimum deadline at least n−2

[Fixed-count overview](README.md) · [Threshold and obstruction](fixed_count_threshold.md) · [Constructor and checks](../../scripts/fixed_count/check_minimum_minus_two.py)

**Theorem.** For $n\ge3$ tasks with positive integer deadlines at
least $n-2$ and
$$
 \rho=\sum_i 1/d_i\le\beta_n=1+\frac{2}{n^3-n},
$$
there is a three-visit schedule unless the input is
$E_n=(n-1,n^{n-2},n+1)$. Here exponents denote multiplicity. The upper
deadlines can all differ and have no size bound. In particular density
at most one suffices in this range.

This is a mathematical proof. It uses the [earlier fixed-count results
for minimum at least $n-1$ and maximum at most $n+1$](fixed_count_threshold.md).
It does not use any finite search or the [maximum $n+2$ theorem](maximum_plus_two.md).
The main construction finishes one shortest task in the first three days.
This leaves room to delay two long tasks and use one vacancy in row two.
Both returns can then be certified by counting just adjacent pairs of
short tasks.

## 1. Range and notation

It remains to prove the case with minimum $P=n-2$ and maximum at
least $n+2$. For $n=3$ a deadline of one violates the bound when the
maximum is capped as below. More generally, if the maximum is at least
$3n-2$, remove a longest task. The remaining minimum is at least
$(n-1)-1$ and the remaining density is strictly below $\beta_{n-1}$.
Use the earlier theorem (including the two-task result), then append
three visits. Thus we may take
$$
 P\ge2,\qquad n+2\le\max d_i\le 3n-3=3(P+1).
$$

Let $a\ge1$ tasks have deadline $P$ (type $A$), and $b\ge0$ have
deadline $P+1$ (type $B$). Call the remaining $m=n-a-b$ tasks
$C_1,\ldots,C_m$ with deadlines $D_j=n+c_j$ in nonincreasing order,
$c_1\ge2,\ c_m\ge0$. Write
$$
 \eta=\beta_n-1,\qquad z=\eta P(P+1)=\frac{2P}{(P+2)(P+3)}\le\frac15.
$$
The last bound uses $(P-2)(P-3)\ge0$ for integer $P$.
We have $m\ge2$. For $m=0$ the density is at least $n/(n-1)$,
and for $m=1$ the first $n-1$ tasks contribute at least one, leaving
less than $1/[3(P+1)]$ for the last task. The density bound is
equivalent to
$$
 \sum_{j=1}^m\frac1{D_j}
 \le \frac{m-2}{P}+\frac{b+z}{P(P+1)}. \tag{1}
$$

## 2. Three preliminary cases

In the following row constructions, fill unlisted columns with
the remaining tasks in the same position in each row.

**Exactly two $C$ tasks.** Put $Q=P+1$. Then $a+b=P$ and $a<P$ by
(1) and $D_1\le 3(P+1)$. The bound
$$
 \frac1{D_1}+\frac1{D_2}
 \le \frac{1-a/P}{Q}+\eta < \frac1{Q+a}
$$
follows from $a/P-Q\eta>a/(Q+a)$, since
$a(a+1)/(P(Q+a))\ge2/(P(P+2))>Q\eta$.
Hence $D_2>Q+a,\ D_1>2(Q+a)$. Use the
[two-long-task rows](two_long_deadlines.md) of width $Q$ in
columns $1,\ldots,a+1$, writing $X=C_2,Y=C_1$:
$$
\begin{array}{c|l}
1&A_1,A_1,A_2,\ldots,A_a\\
2&A_1,A_2,\ldots,A_a,X\\
3&A_2,\ldots,A_a,Y,X
\end{array}
$$
Append $X,Y,Y$. Every $A$ starts by $a+1\le P$ and every return
gap is at most $Q-1$. The long tasks start on $Q+a+1$ and $2Q+a$
and return within $Q+1$ days.

**Only $C_1$ exceeds $n$.** Let $h_i$ be the positive deficits $n-d_i$
in nonincreasing order, $U=\sum h_i/(n-h_i)$ and $H=\sum h_i$.
Then
$$
 U\le 1-\frac n{D_1}+n\eta <1,\qquad
 nU-H=\sum_i\frac{h_i^2}{n-h_i}\ge\frac4P>n^2\eta .
$$
Thus $H<n-n^2/D_1<c_1$. These are precisely the conditions for the
[one-long-task rows](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline).
Use width $n$, columns $1,1+h_1,\ldots,1+H$ (successive partial sums).
In the first row write all short tasks in order with the first repeated
at the beginning, in the second write all shorts and $C_1$, and in the
third omit the first short and end with two copies of $C_1$.
The partial sums through $i$ are strictly below $n-h_i$ by $U<1$.
This checks first visits of the shorts. Each shift to the preceding
column shortens a gap by at least the required deficit. The long task
starts by $n+1+H\le D_1$.

**$m=3,\ b=0$.** Here $a=P-1$. Write $X,Y,Z$ for the three $C$ tasks
in increasing deadline order. Their deadlines are at least
$2P,2P+1,3P$, respectively. Indeed (1) gives
$$
 1/d_X\le 1/P+\eta-2/[3(P+1)] <1/(2P-1),
$$
where the strict inequality follows from $z\le1/5$ and
$5P^2-16P+18>0$. Similarly $2/d_Y\le1/P+\eta-1/[3(P+1)]<1/P$
and $3/d_Z\le1/P+\eta<3/(3P-1)$.
In columns 1 and 2 of three rows of width $P$, write
$(A_1,A_1)$, $(A_1,X)$, $(Y,Z)$. Append $X,X,Y,Z,Y,Z$.
The three long tasks start on $P+2,2P+1,2P+2$ and make their first
returns with gaps $2P-1,P+2,P+2$. The other gaps in the tail are
at most two.

## 3. A row of short runs

Now $m\ge3,\ c_2\ge1$ and if $b=0$ then $m\ge4$. Set
$$
 R=\begin{cases}m-1& b>0,\\ m-2& b=0.\end{cases}
$$
In particular $R\ge2$. Suppose for the moment that
$$
 a-1\le \min(c_1-2,c_2+1)+\sum_{j=3}^{R}(c_j+1). \tag{2}
$$
Split $a-1$ into nonnegative run lengths bounded by the respective
terms on the right. A run consists of that many distinct $A$ tasks.
Use three rows of width $n$.

Give $A_1$ days 1, 2 and 3. In row two, write the following in order.

1. Write $C_2$, the first run, then $C_1$.
2. For $j=3,\ldots,R$ write the run of capacity $c_j+1$, then $C_j$.
3. If $b>0$, write all the $B$ tasks. Otherwise write $C_{m-1}$.
4. Leave column $n-1$ vacant and put $C_m$ in column $n$.

Let $q_i$ denote the row-two column of label $i\ne A_1$, and
$h_i=n-d_i$, possibly negative. Every $A$ run has length at most
one plus **each** of its two neighbouring $C$ excesses. The first
two $C$ tasks in the row have $q_{C_j}\le c_j$, so both can start
there. All other labels in this row must receive a row-one date.

### Completing row one

For each remaining $A$ or $B$ reserve day $q_i+h_i$. These are
distinct, because a $C$ separates the last $A$ from the $B$ tasks.
Every $A$ in row two is in $[2,n-4]$ and every $B$ in $[3,n-2]$.
Thus all these first visits lie in $[4,d_i]$.

Give the other $C$ tasks the unoccupied days in $[4,n]$ in increasing
order of $q_i+h_i$. We show that every assignment meets its lower
bound $q_i+h_i$, which proves the first return gap. For $3\le t\le n$
it suffices to show
$$
 \#\{i:q_i+h_i>t\}\le n-t. \tag{3}
$$
The two postponed tasks have lower bounds at most zero, and the
reserved short tasks consume exactly their lower bounds. Subtracting
them leaves precisely the sorted matching tests for the other $C$ tasks.

For $t\le n-2$ there are $n-1-t$ columns $q_i>t$. The only way for
two more tasks to cross the cut is an $A$ at $t-1$ and a short task at
$t$. They must both be in the same $A$ run. If the run has length $x$
and the next $C$ task is at $q$, then $q-t\le x-1\le c$ for its
excess $c$. Hence its lower bound $q-c$ is at most $t$, paying for
one crossing. At $n-1$ and $n$ the bounds follow immediately from
the last possible short-task positions. This proves (3).

### Completing the calendar

Assign one additional visit to each label in row two, in increasing
order of $e_i=2n+q_i-h_i$, to
$$
 2n-1,\quad 2n+1,\ldots,3n-2 .
$$
These are the vacancy and the first $n-2$ days of row three. Every due
date is at least $2n$. By $2n+t$ for $0\le t\le n-2$, at most $t+1$
such visits are due. Indeed there are $t$ columns $q_i\le t$. Two
further demands would require a short task at $t+1$ and an $A$ at
$t+2$. Again they are in one run. Its **preceding** $C$ task at $q$
has $t-q\le x-2<c$, so $q+c>t$ and its own demand is later.
The sorted assignments therefore meet every due date.

A match before the row-two visit of a label with a row-one date
merely splits a legal gap. For $C_1,C_2$ the row-two dates precede
the vacancy. Give them the last two days $3n-1,3n$. Even a return
from $2n-1$ to $3n$ has gap $n+1$, allowed for both tasks. This
completes the construction under (2).

## 4. When can the run capacity fail?

Put $T=\sum_{j=2}^R D_j$ and $T'=T+D_1-D_2$. Since $R\ge2$,
failure of (2), by integrality, implies at least one of
$$
 T\le a-R-1+(R-1)n,\qquad T'\le a-R+2+(R-1)n. \tag{4}
$$
The first bound comes from $c_2+1$ and the second from $c_1-2$.
In particular $T$ is at most the larger right hand side.
Also $a\ge R$ since all but the first run have capacity at least one.
We bound the reciprocal sum of $D_2,\ldots,D_m$ from below by
$(m-1)(R-1)/T$, since their average is at most $T/(R-1)$.
Task $C_1$ contributes at least $1/[3(P+1)]$.

**If $b>0$**, then $R=m-1$ and $T\le(m-1)P-b+1$. Consequently (1)
would require
$$
 \frac P3+\frac{(m-2)(b-1)(P+1)}{(m-1)P-b+1}\le b+z.
$$
The second term is at least $(b-1)(P+1)/(2P-b+1)$ since $m\ge3$
and $b-1<P$. Thus
$$
 P/3-1-\frac{(b-1)(P-b)}{2P-b+1}\le z. \tag{5}
$$
This is impossible. For $P\ge8$ the fraction is at most $2P/11$.
Put $x=(b-1)/P$ and use $x(1-x)/(2-x)\le 2/11$ by
$11x^2-13x+4>0$. Then $P/3-1-2P/11\ge7/33>1/5$.
For smaller $P$, $a\ge m-1$ gives $1\le b\le P-3$. For
$P=4,5,6,7$ the maxima of the fraction over these integer $b$ are
$0,1/3,3/5,9/11$, respectively. Each gives a left side above $1/5$.

**If $b=0$**, (4) becomes
$$
 T\le(m-2)P-3\qquad\text{or}\qquad T'\le(m-2)P. \tag{6}
$$
In either case $T\le(m-2)P$. For $m\ge6$ we have $P\ge2m-4\ge8$.
The reciprocal lower bound exceeds $(m-2)/P$ by at least
$$
 \frac1{3(P+1)}-\frac1{(m-2)P}\ \ge\
 \frac{(P-3)/12}{P(P+1)}>\eta ,
$$
contradicting (1).

For $m=5$ we have $P\ge6$. If $T=D_2+D_3\le3P-3$, the reciprocal
sum is at least $1/[3(P+1)]+8/[3(P-1)]>3/P+\eta$. If
$T'=D_1+D_3\le3P$, then $\sum D_j\le2D_1+3D_3\le15P/2$.
This gives reciprocal sum at least $10/(3P)>3/P+\eta$. This
eliminates both alternatives.

## 5. Four remaining longer tasks

Here $b=0,\ m=4,\ P\ge4$ at failure of (2). Write $X,Y,L,H$ for
the longer tasks in increasing deadline order. By (6),
$d_H\le2P$ or $d_L\le2P-3$.

If $d_H\le2P$, all four deadlines equal $2P$. Even one decrement
would exceed the budget by adding $1/[2P(2P-1)]>\eta$ to $2/P$.
In rows of length $P$ use columns 1 and 2. Write
$(L,H),(X,Y),(L,H)$, then append $X,Y,L,H,X,Y$ after the rows.
All four longer tasks have first waits and gaps at most $2P$.

Suppose instead $d_L\le2P-3$. Put
$x=2P-d_X,\ y=2P-d_Y,\ w=2P-d_L$, so $x\ge y\ge w\ge3$.
We need three consequences of (1):
$$
 2x<P,\qquad x+y+w<P,\qquad d_H\ge2P+w.
$$
For the first, $1/d_X\le2/P+\eta-2/(2P-3)-1/[3(P+1)]<2/(3P)$.
For the second, $1/d_X+1/d_Y+1/d_L\le2/P+\eta-1/[3(P+1)]<9/(5P)$,
so their deadlines sum to more than $5P$. Both strict estimates
follow from $z\le1/5$ and $P\ge4$. For the last,
$\sum D_j\ge8P$ by integrality and $16/(8P-1)>2/P+\eta$.
In fact $d_H\ge2P+x+y+w$.

Use columns $u=1+x,\ v=u+w$ in rows of width $P$.
Then $u\le P-x,\ v\le P-y$. Write
$(H,L),(X,Y),(L,H)$, again appending $X,Y,L,H,X,Y$.
Swapping $H,L$ gives gaps $2P+w$ and $2P-w$. Their next gaps are
at most $P+2$. The starts $P+u,P+v$ and next gaps
$2P+1-u,2P+2-v$ for $X,Y$ all meet their deadlines. Their final
gaps are four. This exhausts (6) and proves the theorem.

## 6. Reproduction and a limitation of the runs

For $n=16$, take $(14^{12},25,25,25,45)$. The density is
$12/14+3/25+1/45<1$, but (2) allows only ten tasks in the runs
and eleven are needed. The swap in Section 5 works with $u=4,v=7$.
Thus the capacity argument by itself would not suffice.

From the repository root, with assertions enabled, run

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_minimum_minus_two.py --all 9 --frontier 19 --trials 10000
~~~

The [checker](../../scripts/fixed_count/check_minimum_minus_two.py)
constructs each word, then calls the
[shared day-by-day verifier](../../scripts/calendars/verify_theorems.py).
The enumerated inputs have minimum $n-2$, maximum in $[n+2,3n-3]$
and density at most $\beta_n$. All decisions use integer weights.
For $4\le n\le9$ it tests all such sorted inputs. For $10\le n\le19$
it tests those also minimal among all inputs at the same ceiling.
As in the [pair enumeration](../anchors/tight_pairs.md#finite-fixed-count-verification)
the cheapest possible decrement is on a largest entry. This is a test
of the algorithm on a smaller sample, independent of the proof.

| Sample | Profiles | Invalid words |
|---|---:|---:|
| All sorted inputs in the test range through 9 | 1,270,590 | 0 |
| Minimal inputs in the range from 10 through 19 | 280,949 | 0 |
| Seed 382, varying $n$ up to 500 | 10,000 | 0 |

The tests include all branches, with extra regressions for the
three-task and both four-task endings. The unrestricted minimum
remains open.
