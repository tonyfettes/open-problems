# Saving one day on every return

[Two visits](../../README.md) · [Ordinary theorem](../../density_one.md) · [Constructor and checks](../../scripts/shorter_returns.py) · [Application to three visits](../../../3-Visits/notes/mixed_horizon/splitting_pairs.md)

**Theorem (analytic).** Let $d_1,\ldots,d_n$ be positive integer
deadlines, $n\ge1$, and $\rho=\sum_i 1/d_i\le1$. Except when every
$d_i=n$, one can give each task two visits $a_i<b_i$ on distinct
days in $[1,2n]$ satisfying
$$
                a_i\le d_i,\qquad b_i-a_i\le d_i-1.
$$
In the exception the first visits have to fill $[1,n]$, so that the
sum of the $n$ gaps is $n^2$. Even one saving is impossible there if
the other gaps are at most $n$.

The extra day matters when one schedules on a fraction of the dates.
The number of available days up to a deadline may round up, while
the number in a later interval of the same length rounds down.
We prove the stronger gap bound by changing the distribution of the
large deficits in the [proportional block proof](../../density_one.md).
This extension is not part of the Agda proof.

## 1. The prefix test

Sort the deadlines, reserve $p_n=d_n$ and
$p_i=\min(d_i,p_{i+1}-1)$ in reverse order. We have $d_i\ge i$ by
density and hence $p_i\ge i$. Reassign deadlines within each maximal
consecutive block of reservations, always with $p\le d(p)$. Write
$$
 A(u)=\#\{p:p\le u\},\qquad L(u)=\#\{p:p+d(p)\le u\}.
$$
We need the following inequality at every integer $u\ge1$.
$$
                     A(u-1)+L(u)<u.                              \tag{1}
$$
Indeed match the tasks in order of $p+d(p)$ to the earliest unused
unreserved days. The task on row $p$ gets its other date by
$p+d(p)-1$. If that date is earlier than $p$, both visits lie in
$[1,d(p)]$ and the gap is at most $d(p)-1$ as well. Compress idle
days at the end of the construction. This permits reservations even
beyond $2n$.

A block of size $m$ ending at $D$ occupies $H+1,\ldots,D$ for
$H=D-m$. Its original deadlines satisfy $H+i\le d_i\le D$ in
local increasing order. In particular the last one is $D$ by the
backward recursion. Its density is $\alpha=\sum_{i=1}^m1/d_i$.
We use subscripts on $A,L$ for individual blocks.

For $2m\le D$, leave each task on its own row. For all $u\ge1$,
$$
                A_B(u-1)+L_B(u)\le (m/D)u\le\alpha u .           \tag{2}
$$
Equality with $\alpha u$ requires all deadlines in the block to
equal $D$ and $u=2D$. Indeed, for $u\le D$ no task is due and the
first inequality is strict. For $u>D$ with $i\ge1$ tasks due, we
have $u\ge 2(H+i)$ and
$$
         (m/D)\cdot 2(H+i)-(m+i)=(m-i)(D-2m)/D\ge0 .
$$
With all deadlines $D$ the stronger $u\ge D+H+i$ makes this strict
for $i<m$. The case $u>D$ with no task due is strict as well.
Thus when every block satisfies (2), the sum proves (1). Equality
would require all blocks to have the same endpoint and the single
resulting block has density at most $1/2$ if every deadline is $D$.

## 2. The one block of density above one half that may use rounding

There is at most one block $B$ with $2m>D$, since $\alpha>1/2$.
Consider such a block. Write
$$
 \begin{gathered}
  g_i=D-d_i,\quad g_1\ge\cdots\ge g_m=0,\qquad
  \beta=\sum_i g_i/d_i=\alpha D-m,\quad R=1-\alpha,\\
                  H=\beta+RD,\qquad 0\le R<1/2 .
 \end{gathered}
$$
Here $H>0$, since $H=0$ implies the excluded instance by density.
Use
$$
  K=\begin{cases}\lfloor\beta\rfloor+1&R>0,\\ H&R=0,\end{cases}
       \qquad \eta=\beta-K+1 .
$$
Thus $1\le K\le H$ and $0\le\eta\le1$, with $\eta=1$ precisely
for $R=0$.

Call $g_i\ge K$ large. For each large deficit form
$S_i=\sum_{j\le i}g_j$ and choose the least positive integer $e_i$
satisfying **both**
$$
           S_i<K e_i,\qquad
           S_i\le (K-1)e_i+\eta D .                              \tag{3}
$$
Use a weak first inequality when $R=0$. Assign it row
$p'_i=\max(H+i,e_i)$. The first inequality permits a rate of $K$,
and the second reduces this to $K-1$ after $\eta D$. When $K=1$
the second inequality is independent of $e_i$.

These choices fit by $d_i$ because $S_i\le\beta d_i$, and
$\beta d_i\le(K-1)d_i+\eta D$. The $e_i$ increase strictly since
$S_i$ increases by at least $K$ at each step and both right hand
sides in (3) increase by at most $K$ per day. In detail, at
$e_i-1$ at least one test fails for $S_i$, so at $e_i$ it fails
for $S_{i+1}$. The $p'_i$ increase strictly as well. Give the
remaining tasks the remaining rows in order. If $h$ tasks were
assigned, at least $i-h$ rows by $d_i$ remain for every $i>h$.

For $u=D+v$ a large task contributes to $L_B(u)$ when
$p'_i-g_i\le v$. Call this contribution of the first kind if
$e_i>v$, and of the second kind otherwise. **At most**
$$
             \kappa(v)=\begin{cases}
                      K&v\le\eta D,\\ K-1&v>\eta D
                      \end{cases}                               \tag{4}
$$
**are of the first kind.** For the first such index $i$, if it
exists, $S_i\ge Kv$ when $v\le\eta D$, because the first test in
(3) is then the more restrictive one. This also holds for $v\le0$.
We have $S_i>Kv$ when $R=0$. If $v>\eta D$, then
$S_i>(K-1)v+\eta D$. For $\kappa(v)>0$ take $j=i+\kappa(v)$ if
it is still a large index. Since $S_j-S_i\ge\kappa(v)g_j$,
(3) gives $e_j>v+g_j$ in either case. This rules out $j$ and
all later large indices. When $\kappa(v)=0$, the second inequality
in (3) already rules out the first such $i$.

## 3. A strict count inside the second block of days

We claim that at every integer $1\le v<D$,
$$
            L_B(D+v)<\beta+\alpha v+R.                           \tag{5}
$$
Suppose at least $t=\lceil\beta+\alpha v+R\rceil$ tasks contribute.
Set $C=H+t-v$ and $\kappa=\kappa(v)$. We will use
$$
           C\ge 2K-1,\qquad C\ge K+\kappa .                      \tag{6}
$$
Indeed $C\ge 2\beta+R(D-v+1)>2K-2$. For $v\le\eta D$ we
have
$$
 C\ge H+\beta-R(v-1)\ge
  2K-1+(H-K)(1-\eta)+\eta^2+R>2K-1.
$$
Here $R=0$ implies $\eta=1$.

Remove the at most $\kappa$ contributions of the first kind.
There are at least $t-\kappa$ remaining, with
$$
     t-\kappa\ge v+K-H,\qquad
     t-\kappa\ge\alpha(v-1)+\eta+K-\kappa>(v-1)/2 .              \tag{7}
$$
For the strict inequality at $v=1$, if $\eta=0$ then $\kappa=K-1$.
A small deficit can contribute only on a row of index at most
$v+K-1-H$. Thus some large index $s\ge t-\kappa$ of the second kind
is needed. To justify this indexing, an index $i$ of the second
kind has $e_i\le v$, and if $p'_i>v$ then $p'_i=H+i$. Rows by
$v$ already have index at most $v-H$. So among the remaining
contributions take any row of index at least $t-\kappa$.
It is $H+s=p'_s>v$. The first $s$ large tasks fill the first $s$
rows. No small deficit on a later row can contribute.
Consequently at least $t$ large tasks contribute. The large due
dates increase with their indices, so $g_t\ge H+t-v=C$.
If $s>t$ then $g_s\ge H+s-v>C$ directly. In either case
$$
               s\ge v/2,\qquad
       sC\le S_s\le\min\{Kv,(K-1)v+\eta D\}.                      \tag{8}
$$
Here $S_s<Kv$ for $R>0$. For $R=0$, (7) gives $s\ge v$.
Thus $C\ge2K$ is impossible.

Only $C=2K-1$ remains, so $\kappa=K-1$. If $H=K$ then
$s\ge t-\kappa=v$, also impossible in (8), since now $R>0$.
If $H\ge K+1$ then $RD=H-\beta\ge1$ and
$$
       R(D-v+1)\le 2K-1-2\beta=1-2\eta .
$$
This implies $D-v+1\le(1-2\eta)D$ and hence $v>2\eta D$.
The second bound on $S_s$ in (8) is strictly below
$(K-1/2)v$, again a contradiction. This proves (5).

## 4. Adding the other blocks

For $D<u<2D$ all earlier blocks contribute at most their densities
times $u-1$, by $d\le H-1<D/2$. Every later block has rows and
deadlines above $D$, so none of its other dates is due. Its
contribution $A_{B'}(u-1)$ is at most its density times $u-1$
by the last-$m$ placement of rows in that block. Hence (5) gives
$$
 A(u-1)+L(u)<m+\beta+\alpha(u-D)+R+R(u-1)=u .
$$

For $H<u\le D$ no small deficit contributes and all contributing
large tasks are of the first kind. If there are $b$ tasks in earlier
blocks, $2b\le RD=H-\beta$, so $2b+K\le H$. For the rounding here,
if $b>0$ then $2b<RD$ by the strict bound on earlier deadlines.
If $b=0$ use $K\le H$ directly. Now
$A(u-1)+L(u)\le u-1-H+K+2b<u$.
For $u\le H$ only earlier blocks matter, and their density is
less than one. For $u\ge2D$ the contribution of $B$ is
$2m\le\alpha u$, with equality only at $2D$ when all its deadlines
are $D$. Equality simultaneously in (2) and this last bound at
density one would require the excluded instance. This proves (1)
and the theorem.

## 5. Checks and a failed direct modification

On $(4,5,5,5,7)$, the ordinary proportional construction assigns
deadline 4 to row 4. Shortening all the returns in place leaves
eight required dates by day 7. The new rule gives it row 2.
The example only obstructs that particular assignment.

From the repository root run

~~~sh
python3 -B 2-Visits/scripts/shorter_returns.py --size 10 --trials 20000
~~~

This checks all 840,276 eligible sorted lists with $2\le n\le10$
and deadlines between $2$ and $2n-2$, including 655 of density
one. The seeded run checks 20,000 further lists, including 5,186 of
density one. The second inequality in (3) strictly increases the
chosen index 243,567 times in the enumeration and 17,091 times in
the seeded run. The program checks (5) at the jumps, the matching
bounds and the actual dates after compression. These are finite
implementation checks.
