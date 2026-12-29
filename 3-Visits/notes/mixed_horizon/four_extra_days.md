# Four extra days at the mixed horizon

[Three visits](../../README.md) · [Three extra days](slack_chains.md) · [Two vacancies](vacancy_paths.md)

**Theorem (with finite dependencies).** For positive integer deadlines
of density at most one, put $W=\min_i d_i$. Sort the restoration
bounds $d_i,\lceil3d_i/2\rceil,2d_i+1$ into $u_j$ and put
$T=\max(\{0\}\cup\{j:u_j<j\})$. There is a three-visit schedule if
$$
                              T\le3W+4 .
$$
The triple slacks are arbitrary. The case $T=3W+4$ uses no
large-width hypothesis and has no restriction on the number of
retained triples. The proof uses the existing
[box certificates](../fixed_count/box_counts.md) through 30 active
tasks, including the finite dependencies of earlier theorems.

## 1. Reductions

By [variable jumps](slack_chains.md) take $T=3W+4$. Keep the visits
with bounds strictly below $T$. By [restoration](second_visit_exchange.md)
it suffices to cover days $1,\ldots,T$ with these visits, with all
waits including the first one at most the corresponding deadline.
Use $a,b,c$ for the counts of triples, pairs and singles. Their
deadlines in increasing order in each group are $W+s_i,B_i,C_i$.
Let $h$ count the positive slacks $s_i$, $p=W-a$, $N=a+b+c$,
$z=\lfloor W/2\rfloor+2$, $v=\lceil T/2\rceil$. By the
[mixed ranks](slack_chains.md#1-mixed-counts-and-slack) and density,
$$
\begin{gathered}
 2b+c=3p+4,\quad N=W+2p+4-b,\quad 2s_i\le W+2,\\
 T+i-1\le2B_i,\quad B_i\le 2W+2,\quad
 2(T+i)-1\le3C_i,\quad C_i\le3W+3,\\
 H=\frac{W+2}{3W+2},\qquad
 \Delta=\sum_i\frac{s_i}{W+s_i}\ge
 \sum_j\frac{W}{B_j}+\sum_j\frac{W}{C_j}-p
 \ge\frac{(8-b)W/6-p}{W+1}.                                  \tag{1}
\end{gathered}
$$
Each summand on the left is at most $H$. For the last inequality of (1), charge each pair at least
$W/(2W+2)$ and each single at least $W/(3W+3)$, then substitute
$2b+c=3p+4$. The omitted third visits
of pairs and second visits of singles together have ranks at least
$T+1,\ldots,T+b+c$. In particular if $C_c\le3W$ then
$T+b+c\le\max(2B_b+1,\lceil9W/2\rceil)$ when both groups occur.

We can assume
$$
 N\ge31,\quad N>W+2,\quad p\ge0,\quad b+c<3a,\quad
 h\ge1,\quad W<4(p+h).
$$
The full input has the same minimum multiplicity as the mixed
instance, since every minimum task is a triple here.
Use the box certificates or [minimum minus two](../fixed_count/minimum_minus_two.md)
on all active tasks, deleting surplus visits and closing gaps. The
only negative $p$ is $-1$, giving $N=W+2$. For the remaining
reductions use [identical triple rounds and the count reduction](sparse_reservations.md#when-bcge3a),
[one triple class](splitting_pairs.md) and [shifted guards](../common_deadline/shifted_guards.md)
since the minimum occurs $W-p-h$ times.

Say $q$ triples qualify if their largest $q$ slacks in increasing
order dominate $1,\ldots,q$. Use these earlier constructions whenever
the indicated inequalities hold.

* If $c<4$ and $b\ge12$, use [few singles](mixed_tail.md#few-singles).
  If $b<12$ and $c<4$ then $N-W=(b+2c+4)/3\le7$ and $W\ge24$.
  Thus [shifted endpoints](mixed_tail.md#shifting-the-endpoint)
  work with $q=1,2,3$ qualifying triples whenever $b\ge3(4-q)$,
  since $2(b-2(4-q))\le W-q$.
* If $c\ge4$, use the [split](extra_horizon.md#2-splitting-the-extra-dates-between-triples-and-pairs)
  with $q=1,2,3$ qualifying triples when $\min(p,b)\ge2(4-q)$.
* Four qualifying triples suffice when $b+4\le W$ by
  [long triples](extra_horizon.md#1-using-long-triples).

Each of these reductions ends a branch. In the rest of the
proof, earlier branches are always removed first. For example,
if four triples qualify we never need a bound on the contribution
of those four to $\Delta$.

When $c<4$, after $b\ge9$ and $N\le W+2$ have been removed the
possibilities are exactly the following.

| $p$ | $b$ | $c$ | $W$ at least |
|---:|---:|---:|---:|
|0|1|2|28|
|1|2|3|27|
|1|3|1|28|
|2|4|2|27|
|2|5|0|28|
|3|5|3|26|
|3|6|1|27|
|4|7|2|26|
|4|8|0|27|
|5|8|3|25|

When $c\ge4$, $2b\le3p$. After the one-qualifier split we have
$b\le5$ or $p\le5$ with $b\le7$. In particular $6p<3W-4+b$
and $N\ge31$ imply $W\ge15$ (and $W\ge16$ for $b\ge3$).
If $b\ge4$ and $h\ge2$ with $s_a\ge2$, the two-qualifier split
leaves only $(p,b,c)=(3,4,5)$. Thus $b+4\le W$ throughout
the remaining cases. A column $x$ means $(x,W+x,2W+x)$.
Give all unassigned dates to singles in order.

## 2. Adjacent triples

Suppose $s_a=1$. Use [many singles](adjacent_singles.md) if $c\ge4$,
[late pairs](late_pairs.md) if $c=0$, and [long horizons](long_horizon.md)
if $b<4$ since then $b+c>3p$. The remaining rows of the table
have $4\le b\le8$ and $c>0$.

**Four pairs.** Here $p=c=2$ and (1) gives
$h\ge2W/3-2\ge W-z+2$. Give the three special triples
$(W+i-2,2W+i-1,3W+i)$ for $1\le i\le3$. Use columns
$4,\ldots,W-2$, shifting the second and third visits in every
column $x\ge z$ right by one and two respectively. Use pairs
$$
 (1,2),\quad(W+2,2W+z),\quad(W+3,2W+z+1),\quad(W+z,T).
$$
All their waits fit $v$. The singles take $3,2W+3$.

**Five through eight pairs.** Write $u_i=(2W-B_i)_+$,
$u=u_{b-1}$. First assume $h\ge u+2$. Set
$y=\max(z+1,W-h+2)$, so $W+y\le B_{b-1}$ by (1).
Use triples $(W,2W+1,3W+1)$ and $(W+1,2W+2,3W+2)$.
Use columns $p+1,\ldots,W-1$ except $z$, shifting the second
and third visits right by one for $x\ge y$. This needs $W-y+2$
long labels including the two special ones. Use pairs
$$
 (1,2),\quad(W+2,2W+z),\quad(W+3,2W+y),\quad
 (W+z,T-1),\quad(W+y,T).
$$
Reserve the last two *ranks* of pairs for the two waits involving
$y$. For $b>5$ add $(z,2W+3)$ and $(W+i,2W+i)$ for $4\le i\le p$.
All waits outside the reserved ranks fit $v$. Only row-one singles
and possibly $2W+3$ remain.

**Failure of the shift.** Suppose $h\le u+1$. The table and
$W<4(p+h)$ imply $h\ge2$, hence $u>0$. Relative to the last
bound of (1), each of the first $b-1$ pair terms, multiplied by
$W+1$, gains at least $1/2+u/4$ because
$(W+1)W/(2W-u)\ge W/2+1/2+u/4$. Therefore
$$
    u+1+p\ge h+p\ge(8-b)W/6+(b-1)(1/2+u/4).
$$
For $5\le b\le7$ the coefficient of $u$ on the right is at
least one, and the constant term already exceeds $1+p$.
For $b=8$, $p=5$ it gives $3u/4\le5/2$, so $u\le3$. Put $x=\lfloor W/2\rfloor$,
$y=x+\max(2,u)$. Use $(W+1,2W+1,T-3)$ and columns
$4,\ldots,W$ except $x,x+1,y$. The eight pairs in rank order are
$$
\begin{array}{ll}
(W+2,2W+x+1), &(W+3,2W+y),\\
(x+1,2W+2), &(W+x+1,T-2),\\
(x,2W+3), &(W+x,T-1),\\
(y,2W+x), &(W+y,T).
\end{array}
$$
The first four pairs fit $v$, the next two fit $v+1\le B_5$.
The seventh gap is at most $2W-u$, and the last first date is
at most $W+x+3\le B_8$. The singles take days 1 through 3.

## 3. From now on some slack is at least two

In the short table ($c<4$), $h\ge2$. Thus $b\ge6$ is done by
shifted endpoints. If $c\ge4$, after the splits the cases with
$h\ge2$ have $b\le3$ or $(p,b,c)=(3,4,5)$.

### Exactly one positive slack

Here $c\ge4$. For $b\le2$, (1) and $6p<3W-4+b$ give
$\Delta>H$, impossible. Thus $b\ge3$, $W\ge16$ and
$p>W/4-1$, so $p\ge4$. When $b\ge6$, $p\le5$ by the split,
$W<4(p+1)$ and $W\ge31-(2p+4-b)$ force $W=23,p=5,b=6$.

For $b=3$ we have $C_{c-1}\ge3W+1$ and $C_c\ge3W+2$.
Otherwise the single cost in (1) is at least the smaller of
$cW/(3W+1)$ and $(c-1)/3+W/(3W+3)$. Together with
$3W/(2W+2)$ and $p<W/2$ this gives $\Delta>H$.
Use the triple $(W+1,2W+1,T-1)$ and columns $p+1,\ldots,W$
except $z$. Use the pairs
$$
            (1,2),\quad (W+2,2W+z),\quad(W+z,T).
$$
The last two singles take $3W+1,3W+2$.

For $b=4,5$ we have $C_c\ge3W+1$. Otherwise
$\Delta\ge(8-b)/6-b/(2W+2)>H$, except possibly for $W=16,b=5$.
There $N\ge31$ forces $p=8,c=18$ and $T+b+c=75>72$,
contrary to the combined omitted ranks in Section 1.
Set $r=2$ and take $Z=\{z,z+1\}$. For the exceptional $b=6$
profile set $r=3$ and $Z=\{z-1,z,z+1\}$. Use the triple
$(W+1,2W+1,T-r)$ and columns $p,\ldots,W$ except $Z$.
For $b=6$ finish one more triple on days 1 through 3.
For the increasing elements $Z_i$ ($1\le i\le r$) use pairs
$$
       (W+1+i,2W+Z_i),\qquad (W+Z_i,T-r+i).
$$
Give the last $r$ pair ranks to the latter in order.
Add $(1,2)$ at $b=5$. All waits fit by (1), since the largest
first date $W+z+1$ is at most $B_b$ and the waits on the earlier
pairs fit $v$. For $b=4,5$ the last single takes $3W+1$.

In these layouts the low third-row single dates have offsets
$2,\ldots,p$ at $b=3$ and $2,\ldots,p-1$ otherwise. With $l$
such dates and $j$ singles after row three, their ranks are
$c-j-l+i$ for $1\le i\le l$. They fit because
$2(T+c-j-l+i)-1\ge3(2W+1+i)$, using $p\ge4$ and the counts above.

### A late single and two or more pairs

Take $h\ge2$, $b\ge2$, $c\ge4$ and $C_c\ge3W+1$. Then
$p\ge2$, $b\le4$ and $z\ge p+2$ by $6p<3W-4+b$.
Use triples $(W+i,2W+i,3W+i+1)$ for $i=1,2$ and columns
$p+2,\ldots,W$ except $z$. Give pairs $(W+z,T),(W+3,2W+z)$
and the first $2(b-2)$ days in consecutive twos. These fit
through $p+1$ since $b=4$ implies $p=3$. Give $3W+1$ to the
last single. The other late singles are $2W+2+i$, $1\le i<p$,
of ranks $c-p+i$. Equation (1) suffices since the difference
$2(T+c-p+i)-1-3(2W+2+i)=4p+9-4b-i$ is at least
$3p+10-4b\ge0$.

## 4. Three triples and one movable vacancy

In this section the easy case with a late single in Section 3
has already been removed. We treat the remaining counts with
at least two pairs, and also the case of a single pair when
$p\ge1$ and three triples do not qualify.

The following layout applies with $p\ge1$, $h\ge3$ and $s_a\ge2$.
Reserve the cheapest available triples meeting $1,1,2$ in that
order. Give them
$$
          (W+j-1,2W+j,3W+j+\tau),\qquad 1\le j\le3,
$$
where $\tau$ is zero or one. Use ordinary columns $p+3,\ldots,W-1$.
A vacancy at $W$ can move to $y\ge p+3$ in both later rows by
spending total ordinary slack $W-y$. For a step from $v'$ to $u$
put an ordinary label of slack at least $v'-u$ at
$(u,W+v',2W+v')$. This is the [single vacancy argument](slack_chains.md#moving-one-vacancy)
with both later visits moved. With $S$ the sum of ordinary slacks
and $E$ the contribution of the three reserved labels to $\Delta$,
$$
                          S\ge(W+1)(\Delta-E).                 \tag{2}
$$
Free offsets in the three rows are now $1,\ldots,p+2$,
$3,\ldots,p+2$ plus $y$, and $4,\ldots,p+2$ plus $y$.
The only unused tail day is $T$ for $\tau=0$ and $3W+1$
for $\tau=1$.

### Two to five pairs

The remaining cases have $2\le b\le5$ with $c<4$ or $C_c\le3W$.
For $c<4$ the table gives $h\ge4$. For $c\ge4$, $b=2,3$ we have
$\Delta\ge(8-b)/6-b/(2W+2)>2H$ (use $W\ge16$ at $b=3$).
At $b=4,p=3$ use $W\ge25$ and $W<4(p+h)$. Thus $h\ge3$.

Three qualifying triples suffice by the split or shifted endpoint,
except when $(p,b,c)=(1,2,3)$. Without three qualifiers all slacks
are at most two or only one exceeds one. In the exception $W\ge27$
and $h\ge6$. As four triples do not qualify, all slacks are at
most three, or at most one exceeds two, or at most two exceed one.
By taking the cheapest adequate labels,
$$
 E\le \max(6/(W+2),H+2/(W+1))
$$
outside the exception. In the exception also allow $9/(W+3)$
and $H+4/(W+2)$ in this maximum. In particular $E<1/2$,
and $E<43/100$ when $b=5$ since then $W\ge26$.

Use $\tau=0$ and $y=\min(W,B_{b-1}-W)\ge p+3$ by (1) and
the remaining counts. Indeed $B_{b-1}-W\ge\lceil(W+b+2)/2\rceil$
and $6p<3W-4+b$. For $y<W$ put $x=(W-y)/W\le1/2$.
Writing $l=c$ if $c<4$ and $l=0$ otherwise, (1) gives
$$
 \Delta-x\ge (8-b)/6-\frac{1/2+l/3}{W+1}
                 +\frac{(b-1)x}{4-2x}-x .
$$
The last two terms involving $x$ together are at least $-1/3$,
$-1/5$, $-1/8$, and $0$ for $b=2,3,4,5$ respectively.
These bounds follow by multiplying through by $4-2x$ on
$0\le x\le1/2$. Thus $\Delta-x>E$ (use $W\ge27$ for
$b=4,c<4$).
Equation (2) supplies the required distance.

Give the last two pairs $(W+3,2W+y),(W+y,T)$. Take
$j=\min(p-1,b-2)$ vertical pairs $(W+i,2W+i)$ for $4\le i\le3+j$
and use consecutive twos at the start for the remaining $b-2-j$.
The early dates fit through $p+2$ by the table and $b\le3$
outside the table except at $p=3,b=4$. The low third-row singles
are $2W+3+j+i$ with ranks $c-(p-1-j)+i$, $1\le i\le p-1-j$.
When this list is nonempty $j=b-2$, and (1) suffices since
$4p+8-4b-j-i\ge0$ for these indices.

### One pair with $p\ge1$ and fewer than three qualifiers

Here $c=3p+2$, $p<(W-1)/2$ and $\Delta\ge(7W/6-p)/(W+1)>0.6$.
If $h=2$ both slacks must exceed one, as $H+1/(W+1)<0.6$.
Then $C_{c-1}\ge3W+1$ and $C_c\ge3W+3$, since either failure
gives
$$
 \Delta\ge\frac{W}{2W+2}+
   \min\left(\frac{cW}{3W+2},\frac{c-1}3+\frac W{3W+3}\right)-p
       >2H .
$$
Whenever these two single deadlines fit, use
$(W+1,2W+1,T-2),(W+2,2W+2,T)$ and columns $p+3,\ldots,W$.
Take the pair $(W+3,2W+3)$ and the last two singles at
$T-3,T-1$. The other late offsets $3+i$, $1\le i<p$,
have ranks $c-p-1+i$ and fit by (1).

Hence $h\ge3$ and $E\le\max(6/(W+2),H+2/(W+1))<1/2$.
If $C_c>3W$, take $\tau=1$, $y=\min(W,B_1-W+3)$,
the pair $(W+3,2W+y)$ and the last single at $3W+1$.
The failed two-single test just used gives a single cost minus
$p$ greater than $1/3$. For $B_1<2W$, write $x=(2W-B_1)/W$.
Then $1/(2-x)-x\ge1/6$, so $\Delta-x>1/2$ and (2) suffices.

Otherwise take $\tau=0$, $y=z\ge p+3$, the pair $(W+z,T)$
and the last single at $2W+r$ with $r=\min(z,C_c-2W)\ge p+3$.
Since $\Delta\ge W/(2W+2)+2/3$, (2) permits the shift to $z$.
If $r<z$, continue from $z$ to $r$ in row three only, using
fresh ordinary labels. Indeed $z/W\le5/8$ and then
$$
 \Delta > W/(2W+2)+5/(2+5/8)-1> 4/3 .
$$
Here $p\ge1$ and increasing $p$ only strengthens the bound.
One exceptional slack with the rest at most one would give
$\Delta\le H+(W-p-1)/(W+1)<4/3$. Thus every slack is at
most two. Now $S\ge(W+1)\Delta-6> W-r+1$, enough to waste
one unit when stopping the first chain at $z$. In either
three-triple layout the other late offsets are $3+i$ of ranks
$c-p+i$, $1\le i<p$, again covered by (1).

## 5. Three qualifiers and at most one pair

First take $b=0$ and $C_c\ge3W+1$, allowing $p=0$. Give the three
qualifying triples $(W+i,2W+i,3W+i+1)$ for $i=1,2,3$.
Take columns $p+4,\ldots,W$ and assign $3W+1$ to the last single.
The other late offsets are $3+i$ with ranks $c-p-1+i$, $1\le i\le p$.

If $b=0$, $C_c\le3W$ and $p\ge1$, put $x=(3W-C_c)/W$.
Then $\Delta\ge4/3+(p+4/3)x/(3-x)\ge4/3+2x/3$.
Thus $h\ge4$ and the last four slacks dominate $1,1,2,3$.
The last four labels contribute at most one in total. Indeed in
the absence of four qualifiers the upper bound is the largest of
$2H+2/(W+1),H+6/(W+2),12/(W+3)$, all at most one for $W\ge15$.
Give these four triples $(W+i-1,2W+i,3W+i)$ for $1\le i\le4$.
Use columns $p+4,\ldots,W-1$. The ordinary slack sum is at least
$W(1/3+2x/3)\ge Wx$. Move the last row-three vacancy from $W$ to
$C_c-2W\ge p+4$ for the last single. The other late offsets are
$4+i$ with ranks $c-p+i$, $1\le i<p$.

For $b=1$, use $(W+i,2W+i,3W+i)$ for the three qualifiers.
Give the pair $(W+z,T)$. Use columns
$\max(4,p+3),\ldots,W$ except $z$. For $p=0$ retire one minimum
label at $1,2,3$. Row three has a vacancy at $z$. Move it to
$\min(z,C_c-2W)$ for the last single. The remaining late offsets
are $3+i$ with ranks $c-p+i$, $1\le i<p$. All the offset lists
in this section fit directly by (1).

To check the move when $x=(C_c-2W)/W<z/W$, the reserved labels
including any retired minimum contribute at most
$$
 \max(2H+1/(W+1),H+4/(W+2),9/(W+3))<0.8
$$
by failure of four qualifiers. Yet
$$
 \Delta+x\ge W/(2W+2)+(3p+2)/(2+x)-p+x
        \ge W/(2W+2)+1>0.8+5/8.
$$
Here $x<1$, and $2/(2+x)+x\ge1$. This pays for the move by
(2), since $z/W\le5/8$. The target offset is at least
$\max(4,p+3)$ by (1).

## 6. No pair, $p\ge1$, fewer than three qualifiers

Equation (1) gives $\Delta>3/4$. With fewer than three qualifiers
and $h\le3$ we could have at most two arbitrary positive slacks,
or three with all at most two or only one exceeding one. Each
possibility gives $\Delta\le\max(2H,6/(W+2),H+2/(W+1))<3/4$.
Thus $h\ge4$.

Use the [two-vacancy calendar](vacancy_paths.md#reserving-two-late-dates)
with
$$
 D=\max(0,3W-C_c,3W-1-C_{c-1})\le W-p-4.
$$
Explicitly give four triples $(W+j-2,2W+j-1,3W+j)$ for
$1\le j\le4$. Take columns $p+3,\ldots,W-2$ and shift their
last $D$ columns by one in row two and two in row three. This
needs $4+D$ positive slacks with at least one slack of two.
The last two singles get $3W-1-D,3W-D$, and the remaining
late offsets are $3+i$ with ranks $c-p-1+i$, $1\le i<p$.

If $h<4+D$, then $D>0$. Write $x=D/W$. At least $c-1$ single
deadlines are at most $3W-D$. Thus
$$
  \Delta\ge4/3-1/(3W+3)+2x/(3-x).
$$
But $\Delta\le\max(2(D+3)/(W+2),H+(D+2)/(W+1))$ since either
all slacks are at most two or only one exceeds one. The second
term is below $1/2+x$, insufficient by the lower bound.
The first equals $2x+(6-4x)/(W+2)$. On $[0,1/2]$ use
$2x/(3-x)\ge2x/3$ and $6/(W+2)\le6/17$ to exclude it.
On $[1/2,1]$ use $2x/(3-x)-2x\ge-1$ and $4/(W+2)\le4/17$.
This proves the needed count without a large-width assumption.

## 7. No spare column

There remain $p=0$ and $b=0,1$. Thus $W\ge27$, $c=4-2b$ and
$h>W/4$. Let $m=W-h\ge1$, $q=W+1$. The case $b=1$ with three
qualifiers and the case $b=0$ with three qualifiers and
$C_4\ge3W+1$ were covered in Section 5.

### One exceptional slack

At $b=0$ there must be at least two slacks of size at least two.
Otherwise $\Delta\le H+(W-2)/(W+1)<4W/(3W+3)$.
At $b=1$ suppose the largest slack $u$ exceeds two. Only this
one can exceed one since three do not qualify. By (1),
$$
     m+1+W/6\le q u/(W+u)<u ,
$$
so $u\ge m+2$ and $m<W/4$. Use three rows of width $q$ starting
at day 1. Give one minimum task $(1,2,q+1)$ and the other minima
$(i+1,q+i,2q+i-1)$ for $2\le i\le m$. Give the exceptional
triple $(q+m+1,2q+m,2q+m+1)$. The remaining triples have
deadline $q$. Take columns $m+2,\ldots,q$ of width $q$ except
$$
                      j=\max(m+2,2q+1-B_1).
$$
The pair uses $q+j,3q+1$ and the singles use $j,2q+j$.
The pair waits fit since $2B_1\ge3q+1$ and $m<W/4$.

To see $C_2\ge2q+j$, first suppose $C_2<2W+m+4$. Then
$$
 1+H\ge W/B_1+2W/C_2+(m+1)/q
 > W/(2W+2)+1-(m+4)/(2W)+(m+1)/q>1+H
$$
for $W\ge28$, impossible. If $C_2<4W+5-B_1$, Cauchy's
inequality gives $W/B_1+2W/C_2>W(1+\sqrt2)^2/(4W+5)>1+H$
for $W\ge28$, another contradiction.

### Insertion in three rows

Take day 1 for a single, then three rows of width $q$. Use an
ordered list of the positive-slack labels preceded by a placeholder.
The last label has the smallest slack at least two. Reserve a
remaining smallest positive slack as penultimate. Place all other
labels in decreasing slack order before these two. The two reserved
positions guarantee first waits at the end of row one. The
penultimate date is $W+1$ and the last is $W+2$. All other
first dates in this row are at most $W$.

The capacities of the unreserved positive labels are $s_i-1$,
listed as $P_1\ge\cdots\ge P_n$. Set $P_0=0$ for $b=1$ and
$P_0=C_4-2W-4$ for $b=0$. We claim
$$
                 \sum_{i=1}^n\min(P_{i-1},P_i)\ge m.          \tag{3}
$$
Distribute the $m$ zero-slack labels into groups of these sizes
or smaller. In row $j=0,1,2$ insert group $i$ after $i+1-j$
original entries, always in the same internal order. Each zero
starts by day $W$ and moves left once per transition, so its waits
fit. In the first move group $i$ crosses positive label $i$, and
in the second it crosses the preceding entry. In a transition each positive
label crosses at most one group. Its extra wait over $q$ is at most
the size of that group, which is covered by its capacity. The placeholder is first in the first
two rows and at position at most $1+P_0$ in the third. For $b=1$
the first two placeholders are the pair and the third is the
last single. Here $C_2\ge2W+4$ by (1). For $b=0$ each is a
single, and the second-row date also fits by (1).

It remains to prove (3). Write $P$ for the sum of $s_i-1$ over
all positive labels. Since $q\Delta\le W-m+P$,
$$
                    P\ge m+(2-b)W/6 .
$$
If all slacks are at most two, the two reserved labels lose at
most two units and the first summand in (3) loses at most one.
Thus (3) holds. In particular this finishes $b=1$.

For $b=0$ the remaining case has $C_4\le3W$ and $\Delta\ge4/3$.
Put $L=P_0$. The rank bound gives $C_4\ge2W+5$, hence $L\ge1$. Also
$$
 \Delta+L/q\ge 4W/C_4+(C_4-2W-4)/q\ge 2-5/q.                \tag{4}
$$
Indeed for $t=C_4-2W\in[0,W]$ use $4W/(2W+t)\ge2-t/W$.

If at least three slacks exceed one, failure of four qualifiers
implies that the two reserved slacks are at most three. Their
total lost capacity is at most four. If $P_1\le L$, the bound on
$P$ proves (3). Otherwise failure would give
$\sum_{i=2}^n P_i+L<m$. Charge the largest unreserved label
at most $H$ and the others at most $s_i/q$ each. This gives
$\Delta+L/q<1+H+4/q$, contrary to (4) for $W\ge27$.

Finally suppose exactly two slacks $u\ge v'\ge2$ exceed one.
Then the only nonzero unreserved capacity is $u-1$, and
$$
 m+2\le q\left(\frac{u}{W+u}+H-\frac13\right)<u+1
$$
because $q(H-1/3)<1$. Also $m>L$ would give
$\Delta+L/q<1+2H$, again contradicting (4). Thus the available
capacity $\min(u-1,L)$ suffices. This proves (3) and completes
the mixed schedule. Restore all omitted visits in rank order.

## 8. Examples

Superscripts denote multiplicities. The active instance
$(25^{18},26^2,49^8,76^3)$ has density $1209891/1210300$
and $T=79$. Its $h=2$ and $u=1$ miss the ordinary shift in
Section 2. Use the eight pairs with $x=12$ and $y=14$.

An instance for the insertion in Section 7 is
$(27^4,29^{22},41,57,58,59^2)$ of density $71963599/71974926$.
Here $T=85$, $a=W=27$, $m=4$, $q=28$ and $P_0=1$.
Reserve two labels of deadline 29 at the end. The first four
capacities are $13,1,1,1$. Take $g_1=g_2=g_3=g_4=1$ and all
other groups empty. The four singles occupy $1,2,30,59$.

## 9. Checks

Run the [restoration checks](../../scripts/mixed_horizon/check_four_extra_days.py)
and the [independent calendar checks](../../scripts/mixed_horizon/check_four_extra_days.js)
from the repository root.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_four_extra_days.py --width 100 --trials 100000
node 3-Visits/scripts/mixed_horizon/check_four_extra_days.js
~~~

The Python checker recomputes the core and restores all visits on 24
targeted instances including both examples. It also audits 27,037
synthetic calendars with tight ranks and 8,162 mixed calendars from
the seeded sample. The JavaScript checker generates selected slack
patterns for $15\le W\le60$, deduplicates them, checks density by
integer arithmetic and recomputes the horizon. It checks 222,479
mixed instances across 19 branches and 5,928 additional synthetic
eight-pair calendars for $25\le W\le2000$ and $1\le u\le3$.
The synthetic checks need not satisfy density one. These computations
exercise the constructions and do not regenerate the box certificates.
