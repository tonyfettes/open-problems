# Two adjacent triple deadlines with singles and longer pairs

[Three visits](../../README.md) · [Mixed horizon](mixed_horizon.md) · [Pairs through twice the minimum](adjacent_triples.md) · [Calendar checks](../../scripts/mixed_horizon/check_adjacent_singles.py)

**Theorem.** At density at most one let $W$ be the minimum deadline.
At the [mixed horizon](second_visit_exchange.md) $T$, suppose all
retained triples have deadlines in $\{W,W+1\}$. If the number of
retained singles is **at least $T-3W$**, the three-visit instance
is schedulable. Equivalently, with $a$ triples and $b$ pairs it
suffices that $3a+2b\le3W$. There is no extra assumption on the pair
or singleton deadlines. In particular the pair deadlines may exceed
$2W$. The proof below is analytic for $W\ge12$. For smaller widths
we give a separate reduction to an existing finite certificate.

The [late pair result](late_pairs.md) allows
many more pairs but requires no singles.
Here some singles can be scheduled at the end. The number of pairs
that still need a return there is controlled by their own deadlines
and the deadlines of the other singles. One may have to put up to
three long triples' last visits in the tail as well.

## 1. Setup

Use the sorted bounds $d,\lceil3d/2\rceil,2d+1$. We may assume
$T=3W+e$ with $e>0$ by the [mixed horizon theorem](mixed_horizon.md).
As [one common triple deadline](splitting_pairs.md) suffices, assume
both triple classes occur. Let $a=W-r$ be the number of triples,
of which $h$ are long, of deadline $D=W+1$. Let the $b$ pair
deadlines be $B_i$ and the $c$ singleton deadlines $C_i$, each
list in increasing order. We have
$$
 \begin{gathered}
 1\le h<a,\quad 2b\le3r,\quad c=3r-2b+e,\\
 T+i-1\le 2B_i,\quad 3B_i\le 2T-2,\qquad
 2(T+i)-1\le3C_i,\quad C_i<T .                                   \tag{1}
 \end{gathered}
$$
Count the omitted third visits of the pairs and second visits of
the singles **together**. Their bounds are all at most $3T/2-1$
by (1) and $T\ge4$. Therefore
$$
              2(b+c)\le T-2,\qquad e\le3W-6r+2b-2 .             \tag{2}
$$
Density gives
$$
 1\ge \frac aW-\frac h{WD}+\frac{3b/2+c}{T},
 \qquad (a-h/D)e\le Wb/2+3Wh/D .
$$
Thus $e<bD/(2a)+3$.

If $b+c\ge3a+1$, finish the triples in the first $3a$ days
in three identical rounds. Give pair $i$ dates $3a+i,T-b+i$ and
single $i$ date $3a+b+i$. The first waits fit by (1) and
$3a+1\le b+c$, and the pair gaps $b+c$ fit since $c\le3a-2$
by (2). This branch needs only $a\le W$ on the triples.

Hence assume $b+c\le3a$, giving
$$
 e\le3W-6r+b,\qquad r\le 2W/3-2e/9,\qquad b\le W-e/3 .         \tag{3}
$$
For $W\ge9$ we have $e<W$, since otherwise $r\le4W/9$,
$b\le2W/3$ and $e<3(W+1)/5+3\le W$.
If $r=0$ then
$b=0$ and $e\le2$. The active labels number at most $W+2$, so
the [minimum minus two theorem](../fixed_count/minimum_minus_two.md)
applies after raising all their demands to three. Delete surplus
visits and compact.

**Finite dependency for $W<12$.** The number of active labels is
$n=W+2r+e-b$. At $W\le8$ we have $n\le4W-2$ by (2).
At $9\le W\le11$ we have $3n\le6W+2e-b-2<8W$.
Hence $n\le30$ throughout. Use the
[fixed-count certificates](../fixed_count/box_counts.md) on the
active labels, then delete surplus visits and compact. In both
reductions restore the omitted visits of the original instance.

Below take $W\ge12$, $r\ge1$. Only the density of the active
tasks and (1) through (3) are used.

## 2. A cut through the singleton list

Let $z_0$ be the largest integer in $[0,e]$ for which the last
$z_0$ singles can take days $3W+1,\ldots,3W+z_0$ in order.
We have $z_0<e$ since $C_c<T$. Set $k=c-z_0>0$. By maximality
there is $0\le j\le z_0$ with
$$
                     C_{k+j}\le F=3W+j .
$$
Indeed otherwise we could prepend one more singleton. Put
$q=z_0-j$.

For $z=z_0+d\le e$ consider using $d$ more tail positions for
long triples and $u=e-z$ for pairs. Define
$$
 N(z)=\#\{i:B_i\ge2W+z\},\qquad
 \kappa(z)=2u-b-N(z).
$$
We choose the **least** $d\ge0$ with $\kappa(z)\le0$. Such a
$d$ exists at least at $z=e$. We prove that the last $z_0$ singles
and $d$ additional jobs due at tail position 3 fit the first $z$
tail dates, in particular $d\le3$. Also
$$
 d=2\ \Longrightarrow\ h\ge D/2,\qquad
 d=3\ \Longrightarrow\ z_0=0,\quad h>11D/15,\quad r<4W/15 .
                                                                    \tag{4}
$$

### The cost of a failed choice

Charge $F$ times the density. At least $k+j$ singles cost at
least one, and each of the other $q$ costs more than $F/T$.
The triples cost $3a-H_j$ where
$$
        H_j=(3-j)h/D-j(a-h)/W\le (3-j)a/D .
$$
Every pair costs at least one since $B_i<2T/3$, $T<4W$.
The $b-N(z)$ pairs with $B_i\le2W+z-1$ each cost at least
$3/2- (3z-3-2j)/(4W+2z-2)$. Since $k=3r-2b+u+d$,
for **every** trial value of $d$ this gives
$$
 \frac{\kappa(z)}2\le H_j-d-\frac{qF}T+
      (b-N(z))\,\frac{(3z-3-2j)_+}{4W+2z-2}.                    \tag{5}
$$
Any known extra cost of the first $k+j$ singles above one can
be subtracted on the right as well.

In any failed trial $d'$ we have $j\le2$. Indeed, for $j\ge3$
the numerator of the last fraction at $z'=z_0+d'$ is
$j-3+3q+3d'$. Its contribution is at most
$(j-3)b/(4W)+3(q+d')b/(4W)$, canceled by the other terms
since $a/D\ge b/(4W)$ by (3), $b<W$ and $F/T>3/4$.

### Fitting the extra jobs

At $d=0$ the singleton tail fits by choice. Suppose it fits with
$d'$ additional jobs due at position 3 and this trial fails
$\kappa(z')\le0$. We claim one more additional job fits if we
extend the tail by one date. For otherwise there is a saturated
prefix of length $j'\ge3$ for those $z'$ jobs, by the sorted
deadline test. Here $j'\le z'$, all $d'$ added jobs are due,
and exactly $i=j'-d'$ of the $z_0$ singles are due. Therefore
$C_{k+i}\le3W+j'$ (if $i=0$, use $C_k\le3W+j$ and $j\le2$).
Repeat the charging argument at $F'=3W+j'$ with $q'=z'-j'$.
There are now $k+i=3r-2b+u'+j'$ singles due, where $u'=e-z'$.
Thus (5) applies with $j',q',z'$, **omitting** the term $-d'$.
The last numerator is $j'-3+3q'$ and the same cancellation
contradicts positive $\kappa(z')$. This proves the claim by
induction. Assign the jobs in deadline order and denote the
increasing positions of the $d$ added jobs by $\tau_i$. They
satisfy $\tau_i\le3-d+i$.

### When two or three shifts are required

For $d=2$ or $3$ use (5) at the last failed trial $d'=d-1$.
The part from $3q$ in the numerator is paid by $qF/T$, so
$$
 1/2\le (3-j)h/D-d'+(j+3d'-3)b/(4W).
$$
For $d'=1$, $j=0,1$ both give $h\ge D/2$, and $j=2$ would
require $h>D$. For $d'=2$ the cases $j=1,2$ are impossible
by $h\le D-r-1$ and $b\le3r/2$. For example $j=1$ would give
$5/2\le 2-2(r+1)/D+3r/(2W)<2$. Hence $j=0$,
$$
               5/2\le3h/D+3b/(4W).
$$
In fact $q=0$. If $q\ge1$, retaining its net charge gives
$5/2\le3h/D-3/4+3b/(2W)<9/4$, again impossible. Now
$W\ge6r+11-3bD/(2W)>15r/4+9$ by $h\le D-r-1$.
This proves (4), including $h>11D/15$ since $b<2W/5$.
There are at least $d$ long triples in every case.

## 3. The columns

Now keep the successful $d,z,u$. Put
$$
 x=(u-N(z))_+,\quad l=u-x,\quad f=\min(d,2),\quad
 p=\max(r,b),\quad g=p-r,\quad Q=p-b .
$$
There will be $x$ pairs crossing to the tail with a first date
near the middle of row two and $l$ others crossing from flexible
positions. The definition of success gives $x+u\le b$ and
$2x\le b$. The last $l$ pair deadlines are at least $2W+z$.
Retiring $g$ triples in row one leaves $W-p$ others. We have
$3g\le p$ by $2b\le3r$.

### Choosing the free positions

Choose $p$ columns divided into two lists. Take the $x$
columns $Y_i=K+i$ with
$$
 K=\max(f+u+Q,\lceil(W+z-b)/2\rceil).
$$
For $d\ge2$ increase $K$ if necessary to be at least both
$p+2-x$ and $W-h+2-x$. Take $L_1<\cdots<L_{p-x}$ to be
the first $p-x$ positions above $f$ outside the $Y_i$. In
particular $L_i=f+i$ for $i\le u+Q$. Make **one change**
when $d\ge2$ and $x=0$, replacing $L_p$ by
$\max(W-h+2,p+2)$. Let $y$ be the largest selected column.

The low and high lists fit through $W$. For $d=0,1$ use
$p\le W-1$, $u+x+Q\le p$, $z<W$ and $2x\le b$. For $d\ge2$
use $r\le W-D/2-1$ and $p\le3r/2\le3W/4-9/4$.
In this last case
$$
                    \max(W-h+2,p+2)\le y\le W-d+2 .
$$
Indeed $K+x$ from the ceiling term is at most
$\lceil(W+z)/2\rceil$. At $d=3$ we have $z=3$.
When $d=3$, even $y\le2W/3$ by (4) and $p\le3r/2$.

For use in checking the first waits we record
$$
              2p-b+2f+1\le W+z .                               \tag{6}
$$
For $d=0,1$ and $p=r$, use
$2r-b\le W-\lceil(b+e+2)/3\rceil$ from (2) when $b\ge1$.
For $p=b$ use $b\le W-1$, and if $f=1$ we need $b\le W-2$
when $z=1$. In fact $d=1,z=1$ requires failure at $z'=0$,
so $2e>b$. Together with (3) this excludes $b=W-1$ for
$W\ge12$. For $d\ge2$ use $2r\le W-3$, $b\le3W/4-9/4$
and $z\ge2$. We only use (6) when $b\ge1$.

If $x>0$, then
$$
 W+z-b\le2K,\qquad 2K+x+1\le W+z+b,\qquad 2K\le W+e+2f .      \tag{7}
$$
For $f+u+Q$ use $u+x\le b$ and (6). The ceiling term works
since $x\le b-1$. For the two extra terms at $d\ge2$ use
$p+5\le W+z$, $2h\ge W+1$ and
$p-x\le u+Q+1$. The last bound holds because the preceding
trial failed, so $2(u+1)>b+N(z-1)\ge b+N(z)$.
In particular $2(p+2-x)\le 2(u+Q)+6\le W+e+4$
by (6) and $u\le b$.

### Placing the triples

For $d=0$ give the unselected columns to the triples, with
offset unchanged over the three rows. For $d=1$, use all
unselected columns except 1 for fixed triples. Give a long
triple the dates $(W+1,2W+2,3W+\tau_1)$. Thus in row two we have the
selected set available, and in row three the same set with 2
replaced by 1.

For $d=2,3$ use the following triples.

* Take a fixed column for each unselected position in $[3,y)$.
* At positions $v=y,\ldots,W-d+1$ put long triples
  $(v,W+v+1,2W+v+d-1)$.
* Use $d$ long triples with dates
  $$
          (W+1-d+i,\ 2W+2-d+i,\ 3W+\tau_i),\qquad 1\le i\le d.
  $$

The rows are disjoint since the last group starts immediately
after the preceding first visits, its seconds similarly follow
the preceding seconds, and its thirds are in the tail. The
first two groups of visits of the last group can cross row
boundaries, using offset 1 in row two and offsets 1 and 2
in row three. All waits fit by $\tau_i\le3-d+i$. The free positions in row
two are 2 and the selected set. In row three they are the
selected set plus $y+1$ if $d=3$.

In every case we have placed $W-p$ triples. For $d\ge2$ only
$W-y+2\le\min(h,W-p)$ of these need the longer deadline. For
$d=1$ we need just one. Use any $3g$ free dates in row one
to retire $g$ other triples. There are $p+\mathbf1_{d>0}\ge3g$ such dates
and every wait within row one fits. For $d\ge2$ the other extra
free date before row three is at offset 2 in row two. Place the last $z_0$
singles at the tail dates assigned in Section 2. Thus the
first $z$ tail dates are assigned.

## 4. The pairs

For $1\le i\le x$ use two pairs at once,
$$
 \begin{array}{c|c}
 \text{rank}&\text{dates}\\ \hline
 i & W+L_i,\ 2W+Y_i\\
 b-u+i & W+Y_i,\ 3W+z+i .
 \end{array}
$$
Here $L_i=f+i$ and $Y_i$ does not use position 2 at $d=1$.
The first line fits by $L_i=f+i$, $i\le u\le e$, (1)
and $2K\le W+e+2f$.
For the second line $2B_{b-u+i}\ge3W+z+b+i-1$. Apply (7)
for the first and the gap.

For $1\le i\le l$ use ranks $b-l+i$ at
$$
                       W+L_{x+i},\quad 3W+z+x+i .
$$
Their deadlines are at least $2W+z$ and $L_{x+i}\ge x+i$.
For the remaining $b-u-x$ pairs, use ranks $x+i$ for
$1\le i\le b-u-x$ with both visits at offset $v=L_{u+Q+i}$
in rows two and three. At $d=1$ replace the row-three offset
2 by 1 when applicable.

Here $v\le f+u+Q+i+x$ except for the possible change of $L_p$.
Thus $W+v\le B_{x+i}$ by (1) and (6), expanding at the hardest
index $i=b-u-x$. If the changed $L_p$ is used, $x=0$ and the
last vertical pair has rank $b-u$. We have $u=b-1$ by failure
of the preceding trial and $N(z)\ge u$. For the $W-h+2$ term
use $W-h+2\le\lceil W/2\rceil+1$ and $e\ge2$. For $p+2$
use $2p+4\le W+b+z-1$ from (6), since $d\ge2$ and $f=2$.

## 5. Deadlines of the early singles

Use all remaining dates in order for the first $k$ singles.
The first $2p+f-b-3g$ fit since they are through $2W$.
In row three there are $Q+u$ slots at the first $Q+u$ low
positions, with the replacement of 2 by 1 when $d=1$, and
one further slot at $y+1$ if $d=3$. The $i$-th low position
has offset at most $f+i$ before any change to $L_p$.
By (1) the required inequality is
$$
                   i+f+1\le 2e+4p-2b-6g .
$$
It follows from $i\le Q+u$, $e=z+u\ge1$, $z\ge f$,
$Q=p-b$ and $p\ge3g$.

Two possible large offsets remain. Use (5) at the last failed
trial, with the same $z_0,k,j,q$.

* At $d=2$ the changed $L_p$ goes to a single only if
  $x=0$ and $u=b$. Then all pairs have $B_i\ge2W+z$.
  At the preceding trial $d'=1$ the left side of (5) is 1
  and the last term vanishes. Thus $h\ge2D/3$ and less than
  one unit is available above the baseline charges on singles.
  Here $y=\max(W-h+2,p+2)\le W/2$ since $p\le3r/2$ and
  $r\le W-1-2D/3$. If $C_k<2W+y$, each of the first
  $k=3r-b+2$ singles costs more than $6/5$. There are at
  least five for $r\ge2$. At $r=1$ we have $p=1$, so
  $y=W-h+2$ and the excess for at least four singles is at
  least one since $5(h-1)\ge3W$.
* At $d=3$ we have $z_0=0$. At $d'=2$ the left side of (5)
  is at least $1/2$, leaving less than $1/2$ for extra charges
  because $3h/D+3b/(4W)<3$. In particular $u=b$ is impossible,
  since then $\kappa(z-1)\ge2$. Thus the only possible high
  slot for a single is $y+1$. If it misses its deadline then
  all $c$ singles are due through $2W+y$. Each costs at least
  $9/8$ since $y\le2W/3$. We have $c=3r-2b+u+3\ge4$ since
  $2(u+1)>b$ and $r\ge1$. This is again impossible.

This finishes the mixed calendar. Restore the omitted visits by
the original rank inequalities. $\square$

## 6. Finite checks


From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_adjacent_singles.py --trials 250000 --stride 200
~~~

The [checker](../../scripts/mixed_horizon/check_adjacent_singles.py)
samples $12\le W\le200$, $r\ge1$, $1\le h<a$, $2b\le3r$
and $0<e<W$. It lowers blocks of equal deadlines and in three
out of four trial indices attempts unequal deadlines as well.
It filters the proposals by exact density and requires bounds
sufficient to restore the pair thirds before the omitted singleton
seconds and thirds. This restricts the sampling, whereas the proof
uses the sorted restoration ranks.

Of 250,000 trials, 175,157 reached the constructor. All passed
the day and gap checks. Of these 22,641 used the opening of
Section 1. The numbers for $d=0,1,2,3$ were respectively
123,852, 24,631, 3,477 and 556. The column construction retired
at least one triple in 64,007 cases. Every 200th accepted index
starting at zero also passed full restoration, 876 cases.
These are finite tests.
