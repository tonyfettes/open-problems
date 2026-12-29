# The exact loss from maximizing the sum of reservations

[Middle anchors](../anchors/README.md) · [One unordered reservation](unordered_reservations.md) · [Calendar checks](../../scripts/mixed_horizon/check_reservation_sum.py)

For each deadline $d$ consider a reservation $m$ and a first date
$q\in[1,d]$ with $1\le m\le q+d$. Call these a **placement** if
all $2n$ dates are distinct. The first dates witness the interval
matching and may be reassigned. By the
[unordered criterion](unordered_reservations.md) the reservations
extend to a schedule precisely when
$$
 P(t)=\sum_i\big({\bf1}_{d_i\le t}+{\bf1}_{m_i\le t}
                     +{\bf1}_{m_i+d_i\le t}\big)\le t           \tag{1}
$$
for all $t$, under the rule that the additional job of each label
may use any date through $m_i+d_i$.

A natural optimization is to maximize $\sum m_i$ over placements,
then choose among ties using (1). This also maximizes the sum of
all entries tested by (1). The following family requires a quadratic
loss in this objective, even allowing arbitrary tie breaking.

**Theorem.** For each positive integer $k$ take the density-one
profile
$$
                 ((12k)^{7k},(20k)^{5k},(24k)^{4k}).
$$
Call the classes $A,B,C$ in this order. Allow at most $x$ of the
$A$ reservations through $12k$, where $0\le x\le k$. The maximum
sum over placements is
$$
           M=196k^2+\sum_{t=8k+1}^{24k}t=452k^2+8k .
$$
The maximum with (1) imposed is exactly
$$
                       M-\left\lceil(2k-x)/2\right\rceil^2 .   \tag{2}
$$
For unrestricted reservations the loss is $\lceil k/2\rceil^2$,
since (1) at $24k$ forces $x\le k$ actual early reservations.
With positive phases on every label the loss is $k^2$. The latter
result holds even requiring [exact pairs](../anchors/tight_pairs.md)
$q,m=q+d$ and retaining both dates. The instance itself is feasible.

## 1. Two prefix tests give the loss

Use the set $S$ of the $7k$ reservations of $A$ and the $9k$
first dates of $B,C$. All are in $[1,24k]$. Since each of the
remaining reservations is at most its first date plus its deadline,
$$
               \sum m_i\le 196k^2+\sum_{v\in S}v\le M .
$$
Equality is possible without (1). Use exact pairs with first dates
$(k,8k]$ for $A$, $(8k,13k]$ for $B$ and $(20k,24k]$ for $C$.

For any placement write
$$
 \begin{aligned}
 r &= |S\cap[1,8k]|,\qquad
 z = |(20k,24k]\setminus S|,\\
 y &= \#\{A:m\le12k\},\qquad h=\#\{A:m>20k\}.
 \end{aligned}
$$
Then $h\le r$, since each of those $h$ labels needs a first date
above $8k$ outside $S$. There are $r$ holes in $(8k,24k]$.
Among all $r$ holes the cheapest are the first $r$ positions there.
Every hole above $20k$ costs at least $4k$ more, since $r\le8k$.
Comparing also with the latest possible $r$ dates through $8k$
gives
$$
                         M-\sum m_i\ge r^2+4kz .                \tag{3}
$$

At $24k$ the $16k$ first deadlines, all $7k$ reservations of $A$
and $y$ final jobs are due, so $y\le k$. Among $B,C$ at least
$4k-y$ first dates are by $12k$, since the $7k-y$ other $A$
reservations already consume that much of $(12k,24k]$.
At least $4k-h-z$ first dates of $C$ are above $20k$, because
there is no first date of $B$ there. Thus at least
$4k-y-h-z$ first dates of $B$ are by $12k$, each giving a
reservation by $32k$. At $32k$ we get
$$
 32k\ \ge\ P(32k)\ \ge\
      16k+7k+(7k-h)+(4k-y-h-z)=34k-y-2h-z .
$$
It follows that $2r+z\ge2k-x$. Put $e=\lceil(2k-x)/2\rceil$.
If $r\ge e$ then (3) suffices. If $r<e$ we have
$z\ge 2(e-r)-1\ge e-r$, so (3) is strictly greater than
$e^2$ by $r+e<2k$.

In particular no probability distribution supported on maximizing
placements can pass (1) even in expectation. Adding the two prefix
bounds gives $P(24k)+P(32k)\ge57k-2h-z$ in every placement, while
(3) forces $h=z=0$ at the maximum.

## 2. Attaining the bound for each x

Use the following positions, with all intervals interpreted as
integer dates. Put
$$
 \begin{aligned}
 S&=(8k-e,8k]\ \cup\ (8k+e,24k],\\
 H&=(k,2k+x]\ \cup\ (8k-e,8k],\\
 V&=(0,8k+e]\setminus H .
 \end{aligned}
$$
Take one exact pair $(v,12k+v)$ of $A$ for each $v\in V$. For
the other $x$ take $(k+i,9k+i)$ for $1\le i\le x$.
These first dates avoid $S$, and the $A$ reservations belong to
$S$. The early reservations fit since $e\le k$. The remaining
positions of $S$ give first dates of $B,C$. Assign to $C$
$$
             (10k+x,10k+x+e]\ \cup\ (20k+e,24k] .
$$
Use every remaining position for $B$. In particular the first dates
of $B$ above $12k$ are precisely $12k+H$. There are $7k$ pairs for
$A$ by $|V|=7k-x$, then $4k$ for $C$ and $5k$ for $B$.

For $B,C$ use exact pairs. Their second dates are all above $24k$.
There is no collision between them. A low first of $C$ shifted
by $4k$ lies in $(14k+x,14k+x+e]$, which misses $12k+H$.
A high first of $C$ gives a second above every second of $B$.
This placement has sum $M-e^2$ by the choice of $S$.

### Matching all the remaining visits

We can keep even the first dates. Test (1) with $q_i$ replacing
$d_i$ in the first term, so we count both actual occupied dates
and the additional jobs due. This stronger test suffices by matching
these jobs in increasing order of bound to the earliest vacant days.

* Through $24k$, the only additional jobs due are those of the
  $x$ early labels of $A$, all with bounds above $21k$. The $k$
  vacant dates through $24k$ are all through $8k$.
* At $24k+u$, $0\le u\le8k$, the load is
  $$
     23k+x+u-|H\cap[1,u]|+\#\{B:q\le4k+u\}.
  $$
  Here the term $u-|H\cap[1,u]|$ counts further final jobs of $A$.
  No $B$ is counted by the last term until $u>4k-e\ge2k+x$.
  At that point the first part of $H$ has contributed $k+x$,
  leaving room for $2k$ such $B$ jobs. There are exactly $2k$
  firsts of $B$ through $10k+x+e$, by removing $e$ low firsts
  of $C$ and $x$ early reservations of $A$ from the corresponding
  positions of $S$. For any further such job we have
  $u>6k+x+e\ge8k-e$ by $x+2e\ge2k$. The last part of $H$
  therefore covers every further increase.
* From $32k$ through $40k$, the load at the left endpoint is
  at most $32k$ by the preceding step. Relative to $32k$, all
  new entries in this range are the last $e$ final jobs of $A$
  in $(0,e]$, reservations of $B$ in $H$, and reservations of
  $C$ in $(2k+x,2k+x+e]$. These sets are disjoint.
* From $40k$ through $44k$ neither of the last two classes has
  a final job due, and at most $39k$ entries can be counted.
  From $44k$ through $48k$ there is still no final job of $C$
  due, leaving at most $44k$ entries. After that the test is automatic.

Thus (2) is attained. At $x=0$ all the pairs are exact.
The extension to $x>0$ uses earlier reservations for some labels,
even though all labels in the example can be scheduled with
positive phases if one permits a larger objective loss.

## Finite checks

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_reservation_sum.py --limit 100
~~~

The checker tests the displayed failing maximizers and all 5,150
completed placements with $1\le k\le100$, $0\le x\le k$. It computes
the objective and actual first dates, assigns final jobs by their
bounds, then audits all three waits and the whole compact calendar.
Optimality for arbitrary $k$ follows from the two-prefix argument.
