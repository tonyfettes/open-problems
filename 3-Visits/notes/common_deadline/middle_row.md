# Inserting a middle row into a two-visit calendar

[Common deadlines](README.md) · [Two-visit theorem](../../../2-Visits/density_one.md) · [Constructor and replay](../../scripts/common_deadline/check_middle_row.py)

**Theorem.** Suppose $D-r$ tasks have deadline $D$, every
other deadline is at least $2D$, and the density is at most
one. If $7r\le D$, all tasks admit three visits. There is
no upper bound on the exceptional deadlines, the number of
different deadlines or the number of tasks.

The [paths of pairs](slow_pairs.md) cover deadlines between
$D$ and $2D$ when $4r\le D$. The two results allow different
ranges for the **entire** exceptional list. Mixing the ranges
requires an additional argument.

## 1. Reduction to two visits

Assume $r>0$. Order the exceptional deadlines as
$e_1\le\cdots\le e_k$. While $k>0$ and $e_k\ge3(D-r+k)-2$,
set aside that task. Once the remaining tasks have a compact
schedule, restore the deleted labels in reverse order by
appending three consecutive visits to each.

Retain $k$ for the reduced count. If $k\le2r$, shorten the
$k$ deadlines to $2D$ and fill out the list to $2r$ such
tasks. Use alternating blocks of length $D$, each containing
the common tasks followed by one of two groups of $r$ other
tasks. In six blocks every task receives at least three visits.
Keep just the first three visits per actual task.

Let $k=2r+m$, $m>0$. By density and the removal rule,
$$
      kD\le r e_k <3r(D-r+k),
      \qquad k<9r/2,\quad m<5r/2,\quad e_k<9D/2 .               \tag{1}
$$
Indeed $k<3r(D-r)/(D-3r)\le9r/2$ and
$3(D+7r/2)\le9D/2$.

Call the first $r$ exceptional tasks the middle tasks and
the remaining $r+m$ the outer tasks. Leave the middle tasks
aside. On the common tasks with deadline $D$ and the outer
tasks with deadlines $e_i-D$, ask for **two** visits.
The density still permits this change. Put
$$
      v_i=D/e_i,\qquad w_i=D/(e_i-D),\qquad w_*=w_{r+1}.
$$
Since $v_i=(1-v_i)w_i$, we have
$$
\begin{aligned}
 r-\sum_{i>r}w_i
 &= (1+w_*)\left(r-\sum_i v_i\right)
      +\sum_{i\le r}(1-v_i)(w_i-w_*)
      +\sum_{i>r}v_i(w_*-w_i) \ \ge\ 0.                          \tag{2}
\end{aligned}
$$
The three terms are nonnegative by density and order. Thus
we can use the [proportional-block construction](../../../2-Visits/density_one.md)
in the calendar of length $2(D+m)$.

## 2. What the two-visit construction guarantees

Order the $M=D-r$ common labels first among ties. Put
$W=2m<5r$. We prove two properties of the resulting word.

1. Every outer label receives its second date **after** $D$.
2. Through $D+W$ there are at most $r$ dates of outer labels.

The first property will allow a third visit in the tail.
The second will keep enough space at the end of the new
middle row. Both involve the actual placements in the
two-visit proof.

### The first block

The two-visit procedure first deletes labels that can take
its last two dates. All common tasks remain since
$2M-1>D$. All deleted dates are after $2M\ge D+W$.
Use the two-visit theorem's terminology of reserved days
and complementary slots. The first consecutive block of
reserved days has length $L=M+t$ and ends at $D+u$,
where $t$ outer labels belong to this block before assignments
within it, and $0\le u\le t$. Indeed the identical initial
deadlines occupy consecutive reserved days. If the last of
these is forced below $D$, the consecutive block must continue
until a deadline is attained. Write
$$
                 b=D+u-L=r+u-t,\qquad 0\le b\le r .
$$
The only slots through $D$ are $1,\ldots,b$.
There are at most $b+W$ slots through $D+W$.

**Claim.** The first $b+W$ reserved days are assigned to
common tasks. We have $b+W\le M$. If $u=0$ all deadlines
in this block equal $D$ and the assignments retain their order.

Suppose $u>0$. The first $r+t$ exceptional deadlines in the
reduced list are at most $2D+u$, since the last compressed
deadline in the block is $D+u$. The remaining
$m+b-u$ each contribute at least $2/9$ in units of $D$ by (1).
Thus
$$
      r\ge \frac{(2r+u-b)D}{2D+u}+\frac29(m+b-u).
$$
Multiplying through and using $2D+u\ge2D$ in the second term gives
$$
         b\ge 4m/5+(1-9r/(5D))u\ge4m/5 .
$$

The block has $2L>D+u$ since $2M>D$ and $u\le t$.
For its two-visit density $\alpha$ the budget
$\beta=(D+u)\alpha-L$ satisfies
$$
               Mu/D\le\beta<\alpha u .
$$
The lower bound counts just the common deficits. For the upper
bound use $D\alpha<L$, since some deadline exceeds $D$.
Consequently every common label is treated by the
[large-deficit rule](../../../2-Visits/density_one.md#4-blocks-of-length-greater-than-half-their-final-day).
For $i\le b+W$ the reserved day of common label $i$ is
$$
           \max(b+i,\lceil iu/\beta\rceil)=b+i .
$$
Indeed $iu/\beta\le iD/M\le i+i/6$ and
$i\le b+2m\le7b/2$. This proves the claim.

The partners of these earliest reserved days have the smallest
due dates since the reserved days are earliest and their
deadline is minimal. The procedure assigns them the first
$b+W$ slots. Thus through $D+W$ every outer date is a reserved
day. This already proves property 1, since outer labels
have just one reservation each.

### How many outer reservations can occur early?

All $M$ common reservations are by $D$. If there were more
than $r$ outer dates through $D+W$, reserved day number
$M+r+1$ would be at most $D+W$. Before the within-block
assignment its deadline in sorted order is $e_{2r+1}-D$.
There are at most $m-1$ later reservations. The backward
recurrence $p_i=\min(d_i,p_{i+1}-1)$ on sorted deadlines
puts $p_i$ at least at $d_i$ minus the number of later
reservations. Therefore
$$
                   e_{2r+1}\le2D+3m-1 .
$$
The first $2r+1$ original deadlines of the exceptional list
and then the other $m-1$ would imply
$$
         r\ge\frac{(2r+1)D}{2D+3m}+\frac29(m-1)>r .
$$
For the strict inequality,
$$
      r-\frac{(2r+1)D}{2D+3m}
       =\frac{3mr-D}{2D+3m}
       <\frac{3r(m-1)}{2D}\le\frac29(m-1).
$$
This proves property 2.

## 3. The third visits

Sort the common first dates $a_i$ and second dates $b_i$
separately and match them by rank. We still have
$1\le b_i-a_i\le D$ by monotonicity of order statistics.
For $i\le W$, property 2 implies $b_i\le D+i$.
Indeed through $D+i$ at least $D+i-r=M+i$ dates belong
to the common class.

Insert a new row of length $D$ just after day $D$.
Give common task $i$ an additional visit on $D+p_i$ where
$$
                p_i=\max(i,b_i-D)\le a_i\le D .
$$
These positions are strictly increasing. If $b_i\le D$, the
three dates are $a_i,b_i,D+p_i$, with last gap at most $D$.
Otherwise they are $a_i,D+p_i,D+b_i$, with both gaps at
most $D$. We have $p_i=i$ through $W$.

The $r$ free positions $x_1<\cdots<x_r$ in the new row
therefore satisfy $x_j\ge W+j$. Start the middle tasks on
$D+x_j$. The expanded two-visit word ends on day $3D+W$.
Give the middle tasks their second visits on $3D+W+j$.
Both waits are at most $2D$. The outer tasks' first dates
and gaps increased by at most $D$, so they meet $e_i$.
By property 1 their second dates are now after $2D$.

Next finish the outer tasks in increasing deadline order.
The $j$th such final visit is on day $3D+W+r+j$. Its gap
from the second visit is at most $D+W+r+j$. For $j\le r$
this is at most $2D$ by $W<5r$ and $D\ge7r$.
For $j\ge r$, the original density bound on the first
$r+j$ exceptional tasks gives
$$
       e_{r+j}\ge (r+j)D/r\ge D+W+r+j ,
$$
using $j(D/r-1)\ge6r$.
Finally give each middle task its third visit in its original
order. Its last gap is $2r+m<D$. This proves the theorem.
$\square$

## 4. Verification

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_middle_row.py --limit 90 --trials 50000
~~~

The [checker](../../scripts/common_deadline/check_middle_row.py)
uses the existing [two-visit solver](../../../2-Visits/scripts/density_schedule.py)
and checks both properties in Section 2. It builds the
expanded word, restores deleted tasks, and independently
checks all labels, visit counts, first waits and return gaps.

The 3,760 boundary cases include 418 where fewer than $W$
common tasks finish their two visits by $D$, and 224 where
the reduced final word extends past $4D$. At $D=7r$ the
example with $4r$ exceptional deadlines $4D$ has density one
and length $3(D+3r)>4D$. The more precise tail order avoids
a restriction to four rows. The 50,000 seeded trials include
32,516 with fewer than $W$ common second visits through $D$
and 9,919 whose reduced word extends past $4D$. These checks
are separate from the proof.
