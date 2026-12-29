# A bound on the total contribution of deadlines below the task count

[Three visits](../../README.md) · [Fixed counts](README.md) · [Third visits in the second row](wrapped_rows.md) · [Constructor and checks](../../scripts/fixed_count/check_short_load.py)

**Theorem (analytic).** Let $d_1\le\cdots\le d_n$ be positive
integer deadlines. Write
$$
       U=\sum_{d_i<n}\frac{n-d_i}{d_i},\qquad
       V=\sum_{d_i>n}\frac{d_i-n}{d_i}.
$$
Density at most one means $U\le V$. If also $U\le1$, three visits
are possible. This allows arbitrary numbers of deadlines on either
side of $n$ and imposes no bound on the minimum.

More generally for $n\ge3$ and $U\le1$ the same conclusion holds
through density $\beta_n=1+2/(n^3-n)$, except for the known
obstruction $(n-1,n^{n-2},n+1)$.

In particular a density-one counterexample with all tasks retaining
three visits at the [mixed horizon](../mixed_horizon/second_visit_exchange.md)
needs **at least four deadlines above $n$**. Indeed $2d_i\le3n-2$
gives $(d_i-n)/d_i<1/3$ for each such label. The test $U\le1$
can also be used on just the labels with nonzero demands, with $n$
recomputed. A full schedule for them gives a mixed schedule by
deletion and compaction, followed by restoration.

There is an extension to arbitrarily large $U$ with an extra
condition on the largest deadlines in Section 3.

## 1. A row construction with several retirements

Here no density assumption is made. Choose integers $1\le c\le t$,
put $m=n-t$, $h=3t$ and suppose $m\ge h$. Require
$$
 d_i\ge3i-2\quad(1\le i\le t),\qquad
 d_{n-h+j}\ge m+j\quad(1\le j\le h).                         \tag{1}
$$
Complete the first $t$ tasks on days $1,\ldots,h$, each in three
consecutive days. If all remaining deadlines are at least $m$,
three identical rounds in order work by (1).

Otherwise let $r$ be the number remaining with deadline below
$m$. For these moving tasks put
$$
   v_i=m-d_{t+i},\qquad Q=v_1,\qquad
   e_i=\sum_{0\le j\le(i-1)/c} v_{1+cj}\quad(1\le i\le r).
$$
Thus the largest movement in each consecutive block of $c$
tasks adds to the running sum at the start of that block.
Write $L=e_r$ and $R=\max(Q,h)$. We claim that it suffices to have
$$
   h+i+e_i\le d_{t+i}\quad(1\le i\le r),\qquad
   \#\{j:d_j\ge m+c\}\ge L+R .                               \tag{2}
$$

The other $M=m-r$ tasks form a list of columns. Put labels of
deadline at least $m+c$ in the first $L$ and last $R$ columns,
using the largest $h$ deadlines in increasing order at the end.
All other columns have deadlines at least $m$.

After day $h$ write three copies of the column list. Insert
task $i$ of the moving list after the following counts of
column entries, breaking ties in each round by increasing $i$:
$$
               e_i,\qquad M+e_i-v_i,\qquad 2M+e_i-2v_i .       \tag{3}
$$
The three sequences are nondecreasing. The first ends by
$M-Q$, the second starts at $M$ and ends strictly before
$2M-Q$, and the third starts at $2M-Q$. The physical first
day is $h+i+e_i$ and both gaps are exactly $m-v_i$. Every
column $j$ starts by $h+j+r$, which suffices by (1).

For clarity, set $f_i=e_i-v_i$ and $g_i=e_i-2v_i$. Count
$$
 \begin{aligned}
 X_j&=\#\{i:f_i<j\le e_i\},\\
 Y_j&=\#\{i:M+g_i<j\},\\
 Z_j&=\#\{i:g_i<j\le f_i\}.
 \end{aligned}
$$
Compared with $m$ the first return gap of column $j$ has excess
$X_j+Y_j$ and the second has excess $Z_j-Y_j$. These identities
follow by counting insertions strictly before each occurrence
of the column. The term $Y_j$ accounts for third visits inserted
before the second copy of $j$.

For every $i$ with $i+c\le r$, $e_{i+c}-e_i\ge v_{i+c}$.
Thus $f_{i+c}\ge e_i$ and $g_{i+c}\ge f_i$. Within each residue
class of $i$ modulo $c$ the intervals counted by $X$ are disjoint,
as are those counted by $Z$. Both counts are at most $c$, supported
in the first $L$ columns. Only the first $c$ moving tasks can
have $g_i<0$, since $e_i\ge2v_i$ thereafter. Also $g_i\ge-Q$.
Hence $Y_j\le c$ and its support is in the last $Q$ columns,
disjoint from the first $L$. This proves (2).

## 2. One retirement proves the theorem

The cases $n\le2$ at density one are immediate by repetition.
For $n\ge3$ we may assume $d_1\le n-3$ and $d_n\ge n+2$
by the [minimum bound](minimum_minus_two.md) and the
[unit maximum bound](fixed_count_threshold.md#3-a-matching-lower-bound-when-the-largest-deadline-is-at-most-n1).
Let $a$ count the deadlines strictly below $n$. Write
$q_i=n-d_i$ for $1\le i\le a$, $S_i=\sum_{j=1}^i q_j$ and
$H=S_a$. Since $U\le1$,
$$
                    S_i\le n-q_i .                            \tag{4}
$$
Indeed $S_i/(n-q_i)\le U$. Equality in (4) requires $i=a$,
all deficits equal and $U=1$. In particular $2q_1\le n$,
$H\le n-1$ and $a\le H-q_1+1\le n-3$.

**Only one deadline above $n$.** We use the
[single-long threshold](single_long.md). At density $\rho\le\beta_n$,
$$
 d_n-n-H=n^2(1-\rho)+\sum_i\frac{(d_i-n)^2}{d_i}
     \ \ge\ -\frac{2n}{n^2-1}+\frac{9}{n-3}>0 .
$$
Thus $d_n\ge n+H+1$, sufficient by the first line of that threshold
unless (4) is an equality at $i=a\ge2$. Then the other $n-1$
labels already have density one, forcing $d_n\ge(n^3-n)/2$.
This suffices for the second line as well.

**At least two deadlines above $n$.** Use $t=c=1$. The last
three deadlines are at least $n,n+1,n+2$, as needed in (1).
If there are movers then
$$
 Q=q_2-1,\qquad e_i=S_{i+1}-q_1-i,\qquad
 L=H-q_1-(a-1).
$$
The last identity also accounts for any unit deficits, which
contribute zero to $L$. By (4),
$$
 3+i+e_i=3+S_{i+1}-q_1\le n-q_{i+1}=d_{1+i}.
$$
Finally $R=\max(Q,3)\le q_1$, so $L+R\le H+1-a\le n-a$.
These are exactly (2), proving the theorem.

The last argument also works outside $U\le1$. For example,
when $q_1\ge3$, at least two deadlines exceed $n$ and the
largest is at least $n+2$, it is enough that
$$
   \sum_{j=2}^a q_j +\max(4,q_2)\le n,\qquad
   \sum_{j=2}^i q_j + q_i\le n-3\quad(2\le i\le a,\ q_i\ge2),
$$
using $q_2=0$ for $a=1$. This permits an arbitrarily short first
deadline in the row construction.

## 3. Arbitrary load with a condition on the largest deadlines

**Corollary (analytic).** Let $c\ge1$ be an integer. Suppose
$U\le c$, $n\ge15c$, and
$$
                    d_{n-9c+j}\ge n-3c+j\quad(1\le j\le9c).
                                                               \tag{5}
$$
Then there is a schedule. There is no further density condition.
For example $9c$ deadlines at least $n+6c$ suffice for (5).

Take $t=3c$. For $i\le t$ we have $d_i\ge ni/(i+c)$
by $U\le c$, so $d_i\ge3i$. Thus (1) holds. Assume there are
movers. For this proof write $q_j=(n-d_j)_+$. For $1\le i\le r$,
$$
       c e_i\le\sum_{j=t-c+2}^{t+i}(q_j-t).
$$
Indeed charge each $v_{1+kc}$ in $e_i$ to the block of $c$
terms ending at $j=t+1+kc$. The blocks are disjoint, and
all remaining summands are positive. The first $t-c+1$
deficits are at least $t+Q$. The prefix through $t+i$ costs
at least $\sum_{j\le t+i}q_j/d_{t+i}$ in $U$. Thus
$$
        c e_i\le c d_{t+i}-(t+i)t-(2c+1)Q ,
$$
which gives the first part of (2) since $t=3c$.

Let $z$ count the labels with $m\le d_j<m+c$ and put
$b=t+r+z$. Each of these $z$ labels has $q_j\ge2c+1$.
Using $\sum_j q_j\le nc$ and the same blocks through $t+r$
gives
$$
    cL\le nc-(t+r)t-(2c+1)(Q+z),\qquad
    n-b-L\ge2(t+r)+2Q+z .
$$
If $2r+2Q+z\ge t$ this supplies $R=\max(Q,3t)$ spare
columns. Otherwise $r<t/2=3c/2$, so $L\le2Q$ and
$b+L\le t+r+z+2Q<2t$. Now $n\ge5t$ suffices. This proves
the second part of (2) and the corollary.

## 4. Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_short_load.py --limit 34 --tight 26 --trials 10000
~~~

The [checker](../../scripts/fixed_count/check_short_load.py)
constructs each schedule and independently verifies all dates and
counts. These tests are separate from the proofs.

* For $6\le n\le34$ it enumerates all 90,119 nonempty sorted
  positive deficit lists with $q_1\ge3$, $U\le1$. The other
  deadlines are set to $n$ except for one $n+1$ and one $n+2$.
  These are the least favorable end deadlines for the second
  case in Section 2, even though the resulting densities exceed
  one. There were 87,278 calendars with movers.
* For $n\le26$ it checks every nonempty mover list and $t,c$
  satisfying the size and first-date inequalities of Section 1,
  with exactly $L+R$ labels reaching $m+c$ and the least
  compatible end deadlines. All 9,037 calendars passed, including
  405 with $L+Q=M$.
* For Section 3 it generates 10,000 seeded examples with
  $1\le c\le20$ and $15c\le n\le100c$. Of these 9,508 have
  $U>1$ and 2,695 use nonempty mover lists.
