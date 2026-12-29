# A linear extension of the mixed horizon for every minimum

[Three visits](../../README.md) · [Restoration](second_visit_exchange.md) · [Variable cut](mixed_tail.md) · [Three rows](../fixed_count/near_minimum.md)

Use the list of bounds $d,\lceil3d/2\rceil,2d+1$ and write $T$ for
the last rank with a strictly smaller bound, zero if there is none.
Let $W$ be the minimum deadline.

**Theorem (analytic).** At density at most one, a sufficient condition
for three visits is
$$
                        T\le(3+10^{-22})W .
$$
In particular $n\le(1+10^{-22}/3)W$ suffices, with no restriction
on the other deadlines. The small coefficient leaves generous margins
in one construction. The result gives a direct bound independent of
the [large-minimum cutoff](../large_minimum/computable_large_minimum.md).
For small minima the [extra day](extra_horizon.md) is stronger.
We do not get a bound on $T-3W$ in general.

The proof uses the rank inequalities for the omitted visits. It
also works with the density hypothesis on just the retained labels.
Some pairs use disjoint columns of their own. Other pairs share
moving columns with the ordinary permutation problem. The point of
Section 1 is that a large number of prescribed columns can be added
to the latter construction, even when they are very close together.

## 1. Inserting columns in three lists

Suppose some labels have one position in each of three lists, and
their rank increases from list to list are at most $p$. The lists
may also contain other entries. Insert a slot after $v,v+p,v+2p$
old entries respectively. All three cuts must be within the lists.
An old label before the slot in one list is before it in the next.
Thus every old rank increase can only decrease. This applies
simultaneously to any family of such insertions measured in the old
lists, with any order at a tie. The bound $p$ needed here is on
**rightward** motion alone.

We also use two facts from
[the short interval argument](../fixed_count/near_minimum.md#2-filling-intervals-of-columns).

* For integer allowances in $[-U,P]$ with $U,P\ge1$, a sum at
  least $2UP$ suffices to realize the allowances on both transitions
  of three permutations. Nonnegative allowances always work.
* A list of such allowances can be split into two prescribed sizes
  with each sum differing from its proportional share by at most
  $U+P$.

## 2. Labels and scales

Only $T=3W+e$ with $1\le e\le10^{-22}W$ needs proof.
Retain just the visits with bounds less than $T$. Use $a,b,c$
for the numbers of triples, pairs and singles, and $D_i,B_i,C_i$
for their deadlines, sorted within groups. From the
[variable cut](mixed_tail.md) we can assume
$$
 \begin{gathered}
 -e/3\le W-a<12e,\qquad 2b+c=3(W-a)+e,\quad b<19e,\quad c<37e,\\
 2D_i\le T-2,\quad 3B_i\le2T-2,\quad C_i<T,\\
 2B_i\ge T+i-1,\qquad 3C_i\ge2(T+i)-1 .                    \tag{1}
 \end{gathered}
$$
Fewer than $e$ triples have $D_i\ge W+e$, by the
[qualifying triples construction](extra_horizon.md#1-using-long-triples)
since $b+e\le W$.

Call triples below $W+100e$ ordinary. Their number $m$ satisfies
$W-13e<m\le W+e$. Write $q_D<e$ for the number of other triples.
Set
$$
          \lambda=10^{-6},\qquad \delta=\lambda/4 .
$$
Form a set $N$ of the $q_D$ other triples and all pairs with
$B_i\le(3/2+\lambda)W$. Each label of $N$ will get two visits in
the main rows. The $q_D$ triples get one more visit in the tail.

For each remaining pair put
$$
 \alpha=(2-B_i/W)_+\in[0,1/2-\lambda],\qquad f(x)=x/(2-x).
$$
If all these $\alpha$ are below $.001$, call this the small case,
put $\theta=.001$, and take an empty initial list. Otherwise put
$\theta=10^{-9}$ and take the initial list of all $\alpha\ge\theta$
in decreasing order. If the unused count is odd add its largest
$\alpha$ to the end of the list. This leaves $2V$ pairs with
$\alpha\le\theta$ for $V$ virtual labels. Denote the resulting list
by $\alpha_1,\ldots,\alpha_l$ and put $F=\sum_{i=1}^l f(\alpha_i)$.

In the small case $l\le1$. In the other case $F\ge.0005$ and
$l\le1+2F/\theta$. These facts avoid any loss proportional to the
total number of pairs when charging for the change of scale below.

## 3. Paths in the initial list

Choose the least $G$ of the same parity as $l$, $0\le G\le l$,
for which the following rule succeeds. The first $G$ pairs are
guards, each with a path, possibly empty. Group the remaining
$2P=l-G$ pairs consecutively into steps with parameters
$(A_i,a_i)$, larger first. In order of the guards, take as many
consecutive unused steps as possible subject to
$$
       \alpha_j + A_{\rm first}+\sum_{\rm later} a_i
                                    \ \le\ 1-\delta             \tag{2}
$$
on path $j$. Success means every step is used. Empty paths always
satisfy the test. Taking $G=l$ works. Every empty path can take a
first step if one remains.

For later use we give two estimates. First,
$$
                         F\ge .49(G-2).                         \tag{3}
$$
When $G\ge3$ run the failed rule at $G-2$. Each path has a first
step. Its left side in (2) plus the next unused $a$ exceeds
$1-\delta$. The sum of the actual parameters of the guard and its
assigned steps covers this sum, since the unused part of the
first step alone is at least the next $a$. Use $f(x)\ge x/2$
and sum over the disjoint paths.

Second, let
$$
                 S_j=1-\alpha_j-\sum_{i\text{ on }j}a_i .
$$
Then $S_j\ge\delta$. If $F_j$ denotes the charge from the guard
and its steps, we also have
$$
                        S_j\ge .828-F_j.                        \tag{4}
$$
Indeed $x-f(x)\le .172$ on $[0,1/2]$ and
$f(A_i)+f(a_i)\ge a_i$. Keeping $A_{\rm first}$ in (2) but
$a_{\rm first}$ in $S_j$ will allow a late start on a path.

## 4. Scale, sources and the density budget

Write $q=|N|+G$. Set $h,r$ by
$$
 3h-r=3(m+V+P)+2q+c=T-q_D-V-P,\qquad 0\le r\le2.            \tag{5}
$$
There are $q_D+V+P$ tail visits. We have
$W-4e\le h\le W+e$, $|m-h|\le14e$, $q\le20e$. The following
four tests define the largest integer $k\ge0$ passing at least one.

1. At least $3k$ ordinary deadlines are at least $h+2k$.
2. At least $9k$ members of $N$ have deadline at least $3h/2+2k$.
3. At least $9k$ singles have deadline at least $3h$.
4. At least $6k$ of the $2V$ pairs have deadline at least $2h+4k$.

Thus $k<5e$, using the count below (1) for test 1.
A virtual label combines two of the $2V$ pairs, called $X,Y$
with $d_X\ge d_Y$. The grouping may be arbitrary, subject to
keeping any selected endpoint pairs together. $X$ gets the
first- and third-row dates, $Y$ the middle date and a tail visit.
Define allowances before adding $k$ by
$$
   x=d-h\ \text{ for an ordinary label},\qquad
   x=\lfloor(d_X-2h)/2\rfloor\ \text{ for a virtual label},
   \qquad \hat x=\min(x,2k+1).
$$
The sum over the ordinary and virtual labels satisfies
$$
 \begin{aligned}
   h^{-1}\sum\hat x &\ge -D+U-5\cdot10^{-6}(k+1),\\
   D&=r/3+G/6-.499999 F,\\
   U&=\sum_N(h/d-2/3)_++\sum_C(h/d-1/3)_+ .                   \tag{6}
 \end{aligned}
$$

To see this, compare $h\rho$ with (5) divided by three. Each
ordinary label costs at least $1-x/h$ by the reciprocal tangent.
A virtual label costs at least $1-(x+1/2)/h$ by the tangent at
$2h$. The list of $l$ pairs costs at least
$l/2+F/2-6el/W$, since $W/d=(1+f(\alpha))/2$ up to the possible
excess $d-2W\le e$. This is at least
$l/2+.499999F-6e/W$. Its reference cost is
$2G/3+P=l/2+G/6$. All these comparisons use only the retained
density.

Clipping loses at most $3(k+1)104e$ ordinary days and
$6(k+1)5e$ virtual days by the failure of tests 1 and 4 at
$k+1$. Negative contributions to $U$ before taking positive
parts cost at most
$$
 \frac{4}{9h}\big(2(k+1)q+9(k+1)(\lambda W+6e)\big)
        +\frac{9(k+1)13e}{9h}.
$$
This uses the tangents at $3h/2,3h$ and the failure of tests
2 and 3. Including $V/(2h)$ and $6e/W$, the total error is
below that in (6).

From (3),
$$
      D\le\begin{cases}
           5/6 &\text{in the small case},\\
           1-.000249 &\text{otherwise}.
          \end{cases}                                         \tag{7}
$$
Indeed for $G=2$ in the second case use $F\ge.0005$, and
for $G\ge3$ the bound from (3) decreases with $G$.

## 5. Layout of the rows

First suppose $k\ge1$ and put $z=3k-r$, $w=h-k$. Use any
passing test to supply the last $z$ columns. This section also
describes the basic layout for $k=r=0$, where $z=0$.

* In test 1 use $z$ stationary ordinary labels at the end. It
  suffices to have $z$ distinct ordinary deadlines at least
  $w+i$ in order, $1\le i\le z$.
* In test 2 use $3z$ selected members of $N$ and set $j=z$.
  Otherwise set $j=0$.
* In test 3 use $3z$ selected singles and set $u=z$. Otherwise
  set $u=0$.
* In test 4 use $z$ stationary virtual labels formed from $2z$
  selected pairs.

Let $I=q-3j$, $c'=c-3u$, $c_0=\min(c',I+z)$ and put
$$
                   s=(I+z-c_0)/3,\qquad L=(c'-c_0)/3.
$$
These are nonnegative integers by (5). Make three active intervals
of length $w-I-L$, ending on days
$$
                     w+z,\qquad 2w+z,\qquad 3w+z=3h-r .         \tag{8}
$$

The opening has $s$ ordinary labels finished in consecutive triples
and $c_0$ singles, followed by $L$ more singles. Avoid any selected
ordinary endpoints. Before intervals two and three put $L$ singles
and then the same ordered list of $I$ labels from $N$ and the
guards, omitting the $3j$ selected members. The two dates of a
guard at this stage are called its first date and key. It may
exchange its key along a path, as described below.

The active columns consist of
$$
                    (m-s)+V+P+2j+u=w-I-L.
$$
Here the $P$ slots for the steps are inserted by Section 6.
In test 2 the $2j$ columns have first-row dates
$\ell_i=\lfloor h/2\rfloor+i$ and $v_i=w+i$ for $1\le i\le j$.
For each $i$ use three selected labels on the dates
$$
     (\ell_i,w+v_i),\quad (v_i,2w+\ell_i),\quad
                         (w+\ell_i,2w+v_i).
$$
All their first waits and gaps are at most $3h/2+2k$, since
$j\le3k$. In test 3 the $u$ columns are filled by the selected
singles, whose deadlines are at least $3h$. In test 4 each
terminal $X$ has gap $2w$ and $Y$ starts by $2h+k-r$.
The remaining ordinary and virtual columns will use permutations.

The boundary dates in this layout are legal, as follows.

* The opening ends by $50e$. A label of $N$ before interval two
  starts by $h+2k+L+I\le W+50e$ and returns after $w$ days.
  Every third visit for $N$ fits anywhere in the tail after (8).
  The second date was at least $2w$, so the remaining gap is
  at most $T-2w<W+100e$.
* Use the **largest** $3u$ singles for test 3, and the others
  in deadline order. Only the $L$ preceding interval three
  need checking. Day $2w+z+i$ has single rank $c'-L+i$.
  By (1) it suffices that $2c'-2L-i\ge z+1$, true for
  $1\le i\le L$ since then $c'=I+z+3L$.
* A virtual $X$ outside a terminal column needs only the
  first-to-third gap bound $2h+2x\le d_X$ and starts by
  $h+2k$. For $Y$ outside a terminal column we will leave
  at least $g=\lceil1.1\theta h\rceil$ real positions on
  both sides in row two. Its first date is between
  $h+g-100e$ and $2h-g+100e$. Thus the first wait and the
  gap to any tail date fit $d_Y\ge(2-\theta)W$.
  Terminal $Y$'s also have ample room for the gap to the tail.

### The permutations for a positive source

Let $k\ge1$. By (6) and (7) the total of $\hat x+k$ is at
least $.16kh$ in the small case and $.00023kh$ otherwise,
since $m\ge h-14e$. Each allowance is at most $4k$.
Choose $g$ ordinary labels at each end of the moving columns,
all with $x+k\ge0$, and keep them stationary. This is possible
even after fixing all the endpoints and retirements, by the
total just obtained and the fact that there are at most $10e$
virtual labels. The end positions here exclude the terminal
$z$ columns. After removing these labels and all endpoint and
retirement choices, at most $2g+50e$ removals, the remaining
total is at least $.14kh$ and $.00020kh$ respectively.

Apart from the step slots, there is one free interval, or two
separated by the $\ell_i$ block. In the latter case each has
length at least $.4h$, since all the prescribed dates apart
from the $2g$ positions account for fewer than $100e$ positions
in one row. Split proportionally in this case. The lower bound
on any allowance is $-U_0$ where
$$
                           U_0=\lceil.6\theta h\rceil .
$$
Even after a splitting error $U_0+4k$, the total on each
interval exceeds $2U_0(4k)$ in both cases. Use Section 1.
Stationary ordinary dates start by $w$, moving ones by
$w-g\le W$, and the rank increases ensure the required gaps
from the base width $w$. Section 6 preserves these bounds.

If $k=0$, (6) and integrality show that at least $.08h$
ordinary labels in the small case and $.0001h$ otherwise
have $x\ge0$. Indeed if $M$ have this property then
$\sum\hat x\le2M-m+V$. We may still use this construction
with $k$ set to one if the weaker form of test 1 above holds
for $z=3-r$. Keep the clipping at one. The budget just
used follows from (6) at zero. This includes all of $r=2$.
If $r=1$ and we cannot do this, all ordinary deadlines are
at most $h$.

## 6. Inserting the paths

In this section we measure phase in units of $h$ from
days $0,h,2h$ in the three rows. Allow the following change
to the boundary positions in the basic layout. Some guards
may have their key moved from phase zero to a phase $b_j$
with
$$
             0\le b_j\le S_j-\delta/2 .                       \tag{9}
$$
The first date remains near phase zero in row two or moves
later, to phase at most $.72$. Phases here specify dates up
to $200e$ days. All unmoved keys have $b_j=0$.

For each step choose a phase $t_i$ in order on its path.
Put $\xi=10^5e/h$ and use
$$
       t_{\rm first}=\max(A_{\rm first},b_j+a_{\rm first})+\xi,
       \qquad t_i=t_{i-1}+a_i+\xi\quad\text{thereafter}.
$$
Each path has at most $1+1/\theta$ steps, since all but at
most one of the parameters are at least $\theta$. In the
small case there are no steps. The total added on a path is
below $\delta/10$. Thus by (2) and (9)
$$
    A_i+\xi\le t_i\le1-\alpha_j-\delta/3\le1-A_i-\delta/3.
                                                                    \tag{10}
$$

Insert one slot in each row for every step. More precisely,
use the list of ordinary and virtual positions, including
the stationary end positions but excluding the terminal $z$,
any $\ell_i$ block, and the step slots themselves. Insert after
$\lfloor ht_i\rfloor$ positions in row one and increase
this cut by $p=\max(2,4k)$ per row. If there is an $\ell_i$
block, increase all three cuts for a step by $4000e$ whenever
$|ht_i-h/2|\le2000e$. The cuts are legal by (10), since
at most $100e$ positions are missing from a list of length $h$.
This determines in advance which steps precede the $\ell_i$
block, so its place between the two free intervals is fixed
to give the exact dates in Section 5. The $2000e$ clearance
is more than the displacement from the opening, the extra
cuts and the other inserted slots combined. In Section 7
there may also be boundary visits inserted within a
list. Ties with them can be broken either way. All step
dates are within $5000e$ of their specified phases, measured
in days.

These cuts do not increase any ordinary or virtual gap by
Section 1 applied to the lists before the step slots.
The lists exclude the fixed insertions. The old labels never
cross an $\ell_i$ block, and the two sides of any bonus cut
in Section 7 are permuted separately. Equivalently, compute
the change in each gap by counting only the new slots before
the two positions. The terminal columns are after every step.

Use the **longer** deadline of step $i$ at its row-one
slot and at the previous row-three slot on the path, starting
with the key. Use the shorter at its row-two slot and in the
tail. The guard takes the final row-three slot, or its own
key on an empty path. For the longer deadline the phase
difference is at least $a_i+\xi$ in the required direction.
For the shorter, (10) gives the lower phase needed for the
tail gap and the upper phase needed for its first date.
The guard's gap fits by (10), or by (9) on an empty path.
Its first date when moved must meet its own deadline, checked
in Section 7. The margins $\xi h$ and $\delta h/3$ absorb
the errors of $5000e$ at each end, the difference between
$W$ and $h$, and $|T-3h|\le13e$. This proves the path rule.

## 7. No source, with complete rows

Assume $k=0$ and the weaker test at one has failed.
If $r=1$ and $P+V>0$, break up one step or virtual label
into two new guards with empty paths. For a step remove the
first step of any nonempty path. Inequality (2) persists
since the next $A$ is at most the old first $A$.
This adds one to the main length and removes one tail day,
so $h$ is unchanged and $r$ becomes zero. The value of
$r/3+G/6$ is unchanged. Keep the old $F$ in (6), even when
two new guards came from a virtual label. Give those two
charge zero in (4), which still holds since $\alpha\le.001$.
The deletion from the allowance sum costs at most one.
Thus in what follows we may use (6) with error $6\cdot10^{-6}$
at $k=0$. The count bounds in Sections 5 and 6 still apply.

We now handle $r=0$, including this change. Use $G$ for the
current count, so $D=G/6-.499999F$. We have
$$
 F\ge .49(G-4),\qquad D\le2/3 .                               \tag{11}
$$
Use (3) before breaking up a step or virtual label. If
$q=c=0$, go directly to Section 9.

Set the following thresholds according to Section 2.

| Case | $\sigma$ | $\tau$ | $\mu$ |
|---|---:|---:|---:|
| Small | $.005$ | $.012$ | $.0035$ |
| Other | $.00001$ | $.00010$ | $.00002$ |

If $\sum\hat x\ge\sigma h$, use the basic layout of Section 5
with $k=z=0$. After the $2g$ stationary ends and any retirements
there is one interval of sum at least $\sigma h-2g-50e>2U_0$.
Section 1 applies with positive cap one.

Henceforth $\sum\hat x<\sigma h$, so
$$
                 U<D+\sigma+6\cdot10^{-6}.                    \tag{12}
$$
Put $D'=D$ except if $q=c=G=1$, in which case take
$D'=D-(h/C_1-1/3)_+$. For this exception in the small case,
if $C_1\le2.02h$ go to Section 9. Define the integer
$$
                         J=\lceil(D'+\tau)h\rceil .
$$
By (11), (12) we have
$\tau-\sigma-6\cdot10^{-6}<J/h<.68$. The following
modification saves a day on **each** step throughout a prefix.

### Moving three boundary visits

Keep the ordinary and virtual columns in the same two groups
in all rows, the first of size $g+J$, with the $g$ stationary
ends as before. These sizes exclude the path slots, which are
inserted later. Move one visit from the boundary before interval
two to the cut after this first group, and two from the boundary
before interval three to the same cut in that row.
Before inserting any steps, the first group now has base
gaps $h-1,h-1$, the second $h,h$. This holds because the two
lists start one and two days earlier, respectively. Keep all
unmoved boundary entries in their old order, closing the gaps
towards the left. For an unmoved member of $N$ the gap can
increase by at most one day, harmless by $d\ge W+100e$.
The tails still fit. Singles moved earlier keep their deadlines.

There are two configurations with too few boundary positions
in the basic layout, namely $(q,c)=(1,1),(0,3)$. Indeed
$c\equiv q\bmod 3$. In these configurations put one ordinary
label of deadline at least $h$ on $1,2,h+1$. The remaining
$h-2$ columns, including the steps, occupy $[3,h]$ in row
one, $[h+2,2h]$ with one insertion and $[2h+1,3h]$ with two
insertions. Use the same cut as above. This gives exactly the
same base gaps. For $(1,1)$ insert the first date of the one
member of $N$ or guard in row two, its second date or key
and the single in row three. For $(0,3)$ use all three singles.

Here are the choices and bounds in detail. The moved positions
have phase
$$
                b=(g+J)/h\le D'+\tau+1.2\theta+1/h
$$
up to $200e$ days in the respective rows, even with the step
slots added. A moved guard will have this phase for its key,
and if its first date moves too, for both.

* If $G\ge2$, choose the two guards with largest $S_j$ for
  the keys and one of them for the first date. By (4) the
  second largest $S_j$ is at least $.828-F/(G-1)$.
  This exceeds $D+.09$. In fact for $G=2,3$ use
  $D>-\sigma-6\cdot10^{-6}$ to bound $F$. For $G\ge4$ the
  difference is bounded below by
  $$
       .828-G/6+(.499999-1/(G-1))\,.49(G-4)>.09 .
  $$
  The minimum over these integers is checked at $G=4,5,6$
  since the expression increases thereafter. Thus (9)
  holds and $1+b<2-\alpha_j-.05$ for the moved first date.
* If $G=1$, move this guard's key and first date. Here
  $D\le1/6$, $F<.345$ by (12), and (4) again suffices.
  If $G=0$ then $D=0$. In either case use members of $N$
  for as many of the remaining boundary moves as available,
  moving a first date only if its second also moves.
  By (12) each such deadline is greater than $1.19h$,
  whereas $b<.181$. Both first and second waits therefore
  fit. If only the second moves, its gap to the tail decreases.
* With $q=0$ use the largest two singles in row three
  and one other in row two. With $q=1$ use the largest
  single in row three. For $G=0$ each single exceeds $2.9h$
  by (12). For $G=1$, $c\ge4$ the largest exceeds $2.6h$
  by (12) applied to their sum. This leaves $q=c=G=1$.
  Write $C_1/h=2+v$ with $v>0$ by (1), (5). Then
  $D'\le v/(4+2v)-.499999F$. In the small case $v>.02$,
  and otherwise $F\ge.0005$. In either case
  $b+200e/h<v$, as required.

### Allocating the prefix

Remove the ordinary retirements or the special ordinary label,
and $g$ stationary ordinary positions at each end with $x\ge0$.
These are available by the count at the end of Section 5.
Add one to the allowance for the $J$ free positions of the
first group, and nothing for the remaining positions. By (6)
the total after this bonus is at least
$$
          (\tau-6\cdot10^{-6})h-2g-50e .
$$
In the two cases this exceeds $.0095h$ and $.00009h$
respectively. The $J$ largest free values with the bonus
have sum at least $\mu h$ by averaging. Explicitly, before
the bonus the free average is at least
$-\max(0,D'+6\cdot10^{-6}+2g/h+50e/h)/(1-2g/h-50e/h)$.
Multiply one plus this bound by $(D'+\tau)h$, using
$-\sigma-6\cdot10^{-6}<D'\le2/3$. The minimum is at
an endpoint of this range by concavity.

Start instead with the $J$ smallest values. If their net
already reaches $\mu h$ the rest are nonnegative by integrality.
Otherwise swap toward the largest until first reaching the
target. The overshoot is at most $U_0+1$, leaving more than
$2U_0$ for the complement. Since $\mu h>4U_0$, Section 1
applies with caps two and one. The prefix bonus is valid for
a virtual label too, since the two rank changes add to at
most $2(\hat x+1)$ across two base gaps of $h-1$.
The stationary ends, first dates, tail and path insertions
work as in Sections 5 and 6. This completes the case.

## 8. One position left over

It remains to handle $r=1$ with $P=V=0$. Now $G\le2$,
since a guard can always take a first step. All ordinary
deadlines are at most $h$. Put
$$
                         H=\sum_{\rm ordinary}(h-d).
$$
We will use one label $Z$ in an ordinary column. If $q>0$,
take the largest deadline from $N$ and the guards together,
and call it $d_Z$. If $q=0$, then $c\equiv2\bmod3$.
Use the largest two singles as $Z$, in increasing order at
the first two dates of $Z$, deleting its last date.

In either case the remaining counts $(q',c')$ and one more
ordinary column satisfy (5) with residue zero. Use the basic
layout with $k=z=0$, retiring only true ordinary labels. Let
$R$ be the opening length before the active columns, so
$R<50e$. We first verify the inequalities needed for the
chain.

**If $q>0$**, put $A=d_Z/h$. Then $1<A\le2+10e/h$.
By density and the ordinary tangent,
$$
  H/h\le 1-1/A+
    \sum_{\rm other\ N,\ guards}(2/3-h/d)
                  +\sum_C(1/3-h/d).
$$
The positive terms from $N$ and the singles sum to less
than $5\cdot10^{-6}$ by the failed tests at one.
If there is a guard, $Z$ is one, so at most one other guard
contributes, by at most $(2/3-1/A)_+$. Thus $H<.68h$.
For $A\ge1.15$ we get $R+1+H\le d_Z-h$, since
$$
        (A-1)^2/A-(2/3-1/A)_+>.018 .
$$
For $A<1.15$ there can be no other label among $N$ and the
guards, since its negative term has magnitude at least
$1/1.15-2/3>1-1/1.15+5\cdot10^{-6}$.
Then $T=3h-1+q_D\le3h$, so all single terms are nonpositive,
and $1+H\le d_Z-h$ by strict inequality and integrality.
Also $H<.131h$ and each single has deadline above $2.15h$
by the same density bound. In this one case put the $c/3$
columns of singles just **after** the chain in all three
rows instead of at their beginnings. They end before
$2h+1+H+c/3<2.15h$, and we now take $R=0$.

**If $q=0$**, put $A=C_c/h$. Now $T=3h-1$ and
$2<A<3$ by (1). The same argument gives
$H/h\le1-2/A<1/3$. We need $R+1+H\le C_c-2h$.
This holds for $A\ge2.1$ by the displayed bound and
$R<50e$. Otherwise $c=2$, since $c\ge5$ would give
$c/A>(c+1)/3$ and violate density. Then $R=0$ and
$H\le(C_c-2h)/2$ suffices by integrality.

**The chain.** Take the remaining positive deficits
$b_1\ge\cdots\ge b_s$ of ordinary labels $A_i$. Use the
columns $1,1+b_1,\ldots,1+\sum b_i$ of the active lists,
using successive partial sums, for the three orders
$$
 (A_1,A_1,A_2,\ldots,A_s),\qquad (A_1,A_2,\ldots,A_s,Z),
                 \qquad (A_2,\ldots,A_s,Z,Z).
$$
This is the [one-long-label chain](../fixed_count/near_minimum.md#one-residual-long-label).
All early dates are by $R+1+H<W$ and each ordinary
cross-row gap saves its required deficit. The inequalities
just proved give the first date of $Z$ or the second single
date. For a real $Z$ the gaps after the first date are at
most $h$. Use just the first two chain dates for $Z$,
and if it is a triple keep its scheduled tail visit, since
the second chain date is at least $2h+1$. The first single
if used starts by $2h$.
The other active columns are stationary with deadlines $h$.
If there are no remaining deficits take stationary columns,
placing $Z$ first. In this stationary case a triple $Z$ keeps
its three column dates and drops its tail date, and a pair
or two singles keep the first two column dates.
The other boundary dates and the tail fit as in Section 5.

## 9. Even number of deadlines near twice the width

The two cases sent here have $m$ ordinary labels and $2v$
other labels, $m+v=h$. For $q=c=0$ these are the $2V$
members of the virtual group ($P=0$). For $q=c=G=1$
in the small case they include also the guard and the single.
Give all $2v$ labels two visits for now. One surplus visit
in the latter case will be deleted. If $v=0$ use the
[ratio theorem](../fixed_count/extra_opening.md).
Otherwise $1\le v\le10e+1$. Their offsets $z_i=d_i-2h$
are between $-.0011h$ and $.02h$. At most one exceeds $10e$
and at most seven are at least four, by (1) and the failure
of test 4. We use the
[sparse double-period construction](../single_band/single_sparse_double_period.md)
with explicit margins.

Suppose first that one of the following suffixes is available.

1. An ordinary label $R$ has deadline at least $h+1$.
   Reserve $R$ and one virtual label.
2. There are at least four slow labels and one of them has
   $z_i\ge1$. Reserve two virtual labels and use that slow
   label as one of their $Y$'s.

Retire one other ordinary label on days $1,2,3$, then take
three rows of length $h-1$. Use a prefix and suffix of
$\lceil.01h\rceil$ slots each, filled by stationary ordinary
labels of deadline at least $h$ except for the suffix choices.
Here are the precise suffix orders, with ranks measured in
the entire row. Put $a=h-1-\lceil.005h\rceil$.

* In case 1 put $R,X$ last in row one, in this order.
  Put $R$ last in the later rows and use rank $a$ for $Y$
  in row two and $X$ in row three.
* In case 2 put $X_1,X_2$ last in row one. In row two put
  the qualifying $Y$ last and the other at rank $a$.
  Put $X_1,X_2$ at $a,a+1$ in row three.

Maintain the order of the ordinary fillers. They move right by
at most one per transition and start by $h$. The special $R$
starts at $h+1$ and has gaps $h,h-1$. Each $X$ saves more
than $.004h$ across the rows. The latest $Y$ if present
starts at $2h+1$ and the others in the suffix start before
$2h-.004h$. All $Y$'s return after the rows in a tail of
$v$ days. Their first visits are at least $h+.009h$ even in
the central part of row two, sufficient for that gap.

For completeness the filler and central budgets follow directly
from density. Clip the ordinary $x$ and the $x$ of the remaining
virtual labels at one. The ordinary sum alone is at least
$-.006h$ before any removals. Indeed the slow positive offsets
sum to at most $.02h+70e+8v$, with tangent weight $1/4$,
and ordinary clipping loses at most $3\cdot104e$ by test 1.
Thus at least $.48h$ ordinary labels have $x\ge0$.
For the combined sum, use the tangent estimate for the virtual
labels in (6) on the remaining pairs, and the actual slow tangents
on the reserved pairs. The costs of clipping positive virtual
offsets and of omitting the reserved pairs are together at most
$(.02h+70e+8v)/2$ days, since their underlying slow labels
are disjoint. Rounding down loses at most $v$ more. After the
ordinary removals and clipping the combined sum still exceeds
$-.04h$. In the central interval add one per label for the
width $h-1$. The total exceeds $.9h$ and the allowances lie
between $-\lceil.001h\rceil$ and two. Section 1 gives the
permutations, with ample room at both ends. This proves both
suffix cases.

If neither suffix is available all ordinary deadlines are at
most $h$. When every $z_i\le0$, density forces exact equality
at both centers. Use one fixed column per ordinary label and
one per virtual pair with $Y$ returning in the tail. Otherwise
$v=1$ and the larger offset $z$ is at least one. Write
$H=\sum_{\rm ordinary}(h-d)$. Density gives
$4H\le z_1+z_2\le2z$, so $H\le.01h$. Put one exact ordinary
label on $1,2,h+1$ and take the remaining $h-2$ ordinary
positions in each row. In row two insert the shorter slow
label after $\lfloor h/2\rfloor$ positions. In row three insert
the longer after $l=2H-t$ positions, where $t$ is the number
of positive ordinary deficits. Its date $2h+1+l$ fits
since $l+1\le z$, including $t=0$. Give both a return just
after row three. The shorter starts near $3h/2$ and the
two tail gaps are below $1.6h$.

For each deficit $b\ge1$ of a label $A$ use two private lists
$U,V$ of $b-1$ exact labels each. Take orders $UVA,UAV,AUV$.
The packets occupy precisely the first $l$ positions, with
base gaps $h-1$ on both steps. Each $A$ saves $b-1$ more and
the fillers move right by at most one per step. There are enough
exact labels since $l\le.02h$. The other ordinary ranks are
stationary with gaps at most $h$. This ends the construction.

In every case delete any surplus visits, close any gaps and
[restore the omitted visits](second_visit_exchange.md) in
rank order. This proves the theorem. $\square$

## Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_narrow_horizon.py --trials 30000
~~~

The [checker](../../scripts/mixed_horizon/check_narrow_horizon.py) constructs
29 specified mixed calendars at width $10^{26}$, and others at nearby
widths. In the seeded run 23,154 of 30,000 additional profiles met
the density condition. All these mixed calendars passed. The four
sources, both types of break-up, coincident step slots, movement of
a key on a nonempty path, the clearance at the half-width and the
double-period suffixes are exercised. The run includes 62,765 steps.

Each test profile has one large population of identical deadlines.
The checker recomputes the last violating rank from multiplicities.
It assigns dates to the large population in repeated order, with a
run giving a translation of a whole interval of label ranks to days.
The auditor intersects consecutive lists of these intervals and checks
the constant gap on every intersection, and checks the latest first
date on every run. It checks the named tasks individually. This is
exact on those profiles. The test does not enumerate inputs, exercise
every split of the allowance list or rerun restoration on this scale.
In particular the profiles for the prefix test have only a few
negative labels and do not require the swaps of Section 7.
