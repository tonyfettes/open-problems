# Packing shorter tasks into columns of the longest period

[Common deadline](README.md) · [Column question and finite checks](../anchors/longest_columns.md) · [Constructor](../../scripts/common_deadline/check_longest_chains.py)

**Theorem.** Let $D$ be a positive integer. For an integer $0<r<D$, take any
list of shorter positive integer deadlines $d_i<D$ such that
$$
                            \sum_i D/d_i\le r .                  \tag{1}
$$
Call the tasks fast, middle or long according as $d_i\le D/3$,
$D/3<d_i\le D/2$ or $D/2<d_i<D$. Let their counts be $f,b,n$.
Write
$$
                     s=r-3f-2b-n\ge0 .
$$
If
$$
                   D\ge30r\qquad\text{or}\qquad s=0,             \tag{2}
$$
the shorter tasks admit three visits in at most $r$ columns
modulo $D$. Thus $D-r$ additional tasks of deadline $D$ can
each stay in one column, with dates $p,D+p,2D+p$.

In particular, density one suffices if at least $29D/30$
tasks have the maximum deadline $D$. There is no bound on the
number of shorter deadline classes. We may take $r$ to be the
ceiling of the left side of (1) and use just some of the
$D-r$ further tasks. The [few-exception proof](first_row_exceptions.md)
also allows deadlines above $D$ under different hypotheses.

The idea is to finish some tasks early and reuse their
columns in later rows. Bounding each collision loss by the
total number of occupied columns can be expensive when many
tasks have deadlines close to a third, a half or two thirds
of $D$. We place selected tasks near these thresholds with
**no** collisions and charge the rest in groups. The number
selected depends on their actual integer margins.

## 1. Column accounting

A column $y$ provides three dates $y,D+y,2D+y$. We can use
a column already occupied in row one as the start of a chain
when its last two dates are free. Call such a column a source.
The estimates below deliberately allow up to $r$ occupied
columns while placing each chain.

If $s=0$, (1) forces exact periods $D/3,D/2$ in the shorter list.
One group alone uses disjoint equally spaced dates at its own period.
If both occur then $D=6g$. In rows of length $g$, a pair of fast
tasks uses one column in rows $1,3,5$ and $2,4,6$. A triple of
middle tasks uses another column, with starts in rows $1,2,3$ and
returns every three rows. For an unpaired fast task use rows
$1,3,5$. If the number of middle tasks is not divisible by three,
put one of them in this same column in rows $2,4,7$. Its row 7
date is in the period-$D$ column of row 1. Handle any remaining
partial triple in a further column. These groups use
$\lceil(3f+2b)/6\rceil\le g$ columns of width $g$ and precisely
$3f+2b$ distinct residues modulo $D$.

Now take $s>0$, so $r\le\eta D$ for $\eta=1/30$.
The baseline numbers of columns for the three types are
$3,2,1$. We call the amounts above baseline in (1) the costs.
Thus a middle task costs $D/d-2$ and a long task costs
$D/d-1=R(u)$, where
$$
                   u=(D-d)/D,\qquad R(u)=u/(1-u).
$$
Ignoring fast costs, the sum of costs is at most $s$.

For a finite multiset of positive integers define its index $I$
as the largest $i\ge0$ such that at least $i$ values are
$\ge i$. If there are $m$ values and each is at most $V$,
their sum is at most $(V+m)I$. Indeed, at most $I$ values
exceed $I$. We use both this estimate and the fact that the
largest $I$ values are at least $I$.

### Near a half

Separate the $c$ long tasks with $0<e=2d-D<\eta D$.
Call the other long tasks ordinary. Set $U=\lceil I/2\rceil$
for the index of these $c$ margins $e$. Each separated task
costs $1-e/d$ and contributes more than $2-2\eta$ to (1).
Hence $c\le 2r/3$ and
$$
             \sum_{\rm separated} e/d
              \le 2(\eta D+c) I/D\le 2U/9 .
$$
Write $S=s-c+U$. For the total cost $\sigma$ of **all**
middle and ordinary long tasks, including any we later retire,
$$
                     0\le\sigma\le S-7U/9 .                      \tag{3}
$$
In particular $S\ge1$, since $U=0$ implies $c=0$.

Assign the largest $U$ separated deadlines in decreasing
order to sources $y=1,\ldots,U$. Each $e\ge y$ because
$I\ge U$. Use
$$
                  p=D-d+y,\qquad p,\ D+y,\ D+p .                \tag{4}
$$
Here $y<p\le d$ and the $p$ increase strictly within the
interval $((1-\eta)D/2,(1/2+\eta)D)$. Put the remaining $c-U$
separated tasks after the $b$ middle tasks in increasing
deadline order, forming a list of length
$B=b+c-U\ge U-1$. They can each use two columns.

### Retirements

If $f=B=0,S=1$, then $s=1$ and all tasks are long. Use the
[one extra column construction](../anchors/tight_pairs.md#one-more-day-than-tasks),
which keeps each deadline-$D$ task in a fixed column.

Otherwise retire all $f$ fast tasks, the first $a$ of the
list of length $B$, and the first $t$ ordinary long tasks
in increasing deadline order, where
$$
 a=\min(B,S),\quad t=\min(n-c,\lfloor(S-a)/2\rfloor),\quad
 \delta=S-a-2t .
$$
Give the retired tasks consecutive triples of dates from 1
in increasing deadline order. The $i$th such task has deadline
at least $iD/r\ge30i$ by (1). Reserve sources
$$
            1,\ldots,H,\qquad H=3(f+a+t)+\delta ,
$$
leaving the last $\delta$ positions idle in row one.
We have $H\ge U$ as needed in (4). Indeed, $H\ge S$, and
if $S<U$ then $U\ge2$, $a\ge U-1$ and $H\ge3a$.
The complete accounting is
$$
                   H+U+2(B-a)+(n-c-t)=r.                        \tag{5}
$$
At the end use dates $p,p+\lfloor D/2\rfloor,D+p$ for each
separated task still unplaced. Choose $1\le p\le\lfloor D/2\rfloor$
avoiding occupied columns for both positions. At most $2r$
values are forbidden. Both gaps fit since $d>D/2$.

It remains to place unretired middle and ordinary long tasks
with at most $H-U$ sources. If $B<S$, only ordinary long
tasks can remain and $\delta\in\{0,1\}$ whenever any remain.

## 2. Two kinds of chains

All groups in this section use increasing order of deadlines,
allowing ties. Assign different sources to different groups.
New columns must always avoid every column reserved so far,
including all the sources.

**Middle.** A group fits one source if
$$
                        \sum (D/d_i-2)\le9/10.                  \tag{6}
$$
Starting with $y$ equal to the source $y_0$, take the first
unused column $z\ge D+y-d_i$, then the first unused
$x\ge z-d_i$. Use dates $x,z,D+y$ and replace $y$ by $x$.

Provisionally allow arbitrarily large column numbers. Each
new lower bound for $z$ is at least its preceding choice,
since $D-d_i-d_{i+1}\ge0$. The same holds for $x$ since
$D-2d_{i+1}\ge0$. Consequently each search skips any one
blocked column at most once over the group.

Suppose the first failure $x>d_i$ occurs at step $i$.
Count skips for $x$ only up to and including $d_i$ at that
step. All counted skips for $x$ lie at most at $D/2$,
those for $z$ strictly above it. All are at least $y_0$.
There were at most $r-2$ reserved columns before this step
by (5), including $1,\ldots,y_0-1$. The new $z$ itself cannot
be a counted skip. So the total number counted is at most
$r-y_0$. Starting at $y_0$, the increments $D-2d_j$ plus
these skips already reach at least $d_i+1$, even if the
last lower bound for $x$ itself exceeded $d_i$. This gives
$$
 d_i+1\le r+\sum_{j\le i}(D-2d_j)
 \le r+(9/10)d_i\le d_i ,
$$
by (6), the order and $d_i>D/3\ge10r$. Thus $x\le d_i$
and $z\le x+d_i\le D$. Also $z-x\ge d_i-r>0$, proving
all waits and the order of the dates.

**Long.** A group fits if
$$
                    \max u_i+\sum u_i\le1-\eta.                 \tag{7}
$$
A singleton fits since $2d_i-D\ge\eta D$.
Start with source $y_0$. Take the least unused
$y_i\ge y_{i-1}+D-d_i$. The total loss to collisions along
the strictly increasing chain is at most $r-y_0$, since
$1,\ldots,y_0$ are reserved and never skipped. Hence for
the last column $y_j$,
$$
             y_j\le r+D\sum u_i\le d_1
$$
where $d_1$ is the first deadline of this group. For task $i$
give the dates
$$
           y_i,\quad D+y_{i-1},\quad
           \begin{cases}
               D+y_j & i=1,\\
               2D+y_{i-2} & i>1 .
           \end{cases}
$$
All waits fit by the last bound, the steps and
$d_{i-1}\le d_i$. The first task takes the only unused date
of its chain in row two. This is why (7) charges its largest
$u_i$ twice.

### Near a third

A middle task can violate (6) even on its own. This happens
exactly when $h=3d-D<d/10$. Let $c_2$ count all such tasks.
If $J=c_2-a>0$, necessarily $a=S$. Let $k$ be the index of
the $c_2$ margins $h$. Since $h<D/20$, (3) gives
$$
     J+7U/9\le \sum_{c_2} h/d
         \le 3(D/20+r)k/D\le k/4 .
$$
Thus $U+J\le k$ and each of the largest $J$ such deadlines
has $h\ge k$. These are exactly the unretired ones.
There are enough sources since $U\le9S/7$ and
$J\le c_2\le10S/9$ by (3), whereas $H\ge3S$.
Use $y=U+1,\ldots,U+J$ in decreasing order of the deadlines,
with
$$
            x=D-2d+y,\qquad z=D-d+y,\qquad x,\ z,\ D+y .
$$
Both gaps equal $d$ and $x\le d$ since $y\le h$.
Both sequences increase strictly. The $x$ lie between
$0.30D$ and $0.37D$, and the $z$ between $0.65D$ and
$0.71D$. Thus these columns avoid the sources and (4).
When no such tasks remain set $J=0$. Make all these
special placements before the ordinary chains.

## 3. Counting groups without retired long tasks

For each type take the longest prefix satisfying (6) or (7)
and repeat. Call a group closed if another task of that type
forced it to end. Each closed middle group costs more than
$9/20$ by monotonicity of the costs. Each closed long group
costs more than $1/2-\eta=7/15$. Indeed, let $u$ be its first
displacement and $x$ the displacement that failed to fit.
If $u\ge1/3$ then $R(u)\ge1/2$. Otherwise the cost exceeds
$$
        R(u)+1-\eta-x-2u\ge R(u)+1-\eta-3u\ge1/2-\eta ,
$$
the last function being decreasing up to $1/3$.
Moreover, a closed group and its forcing task together cost
more than $1-\eta-1/4=43/60$ in either type. For long groups
use $2u-R(u)\le1/4$ and $R(x)\ge x$. For middle groups use (6).

Suppose $a=S$. If the ordinary chains need more than
$H-U-J$ sources, there are at least $3S-U-J-1$ closed
groups since at most two groups are last in their type.
Thus
$$
     S-7U/9\ \ge\ \sigma\
           >\ (9/20)(3S-U-J-1)+(9/10)J .
$$
This is impossible unless $S=1,U=J=0$. In that case at
least two groups are closed. For one choose the last closed
group in its type and include its forcing task, which belongs
to a nonclosed group. Then $9/20+43/60>1$ suffices.

If $B<S,t=0$ and tasks remain then $S=B+1$.
Running out of sources now implies at least
$3(f+B)+1-U$ closed long groups. The inequality
$$
        B+1-7U/9 > (7/15)(3(f+B)+1-U)
$$
is impossible except when $f=B=0$ (already handled) or
$f=U=0,B=1$. In the latter case four closed groups and
the task forcing the last group cost more than
$3(7/15)+43/60>2$.

## 4. With retired long tasks

Assume $B<S,t\ge1$ and ordinary long tasks remain.
We have $a=B,J=0$ and
$$
            L=H-U=3t+3(f+B)+\delta-U\ge3t+\delta-1\ge2
$$
available sources. Here we used $B\ge U-1$.

### Near two thirds

Among the remaining ordinary long tasks, consider the margins
$$
                     0<P=3d-2D\le D/6 .
$$
Let their index be $K$. Take
$$
       q=\max(0,\min(\lfloor K/2\rfloor,K-U,L-1))
$$
pairs from the largest $2q$ such deadlines in decreasing order,
with consecutive entries paired. In each pair $d\le d'$
use a source $y=U+1,\ldots,U+q$ in turn. Set
$$
         X=y+D-d,\qquad Z=X+D-d' .
$$
The two triples are
$$
\begin{array}{c|ccc}
 d  & X & D+y & D+Z\\
 d' & Z & D+X & 2D+y .
\end{array}
$$
Since $y\le K\le3d-2D$, we have $Z\le d$. The gaps are
$d,Z-y$ and $d',d$, respectively. Both $X$ and $Z$ increase
strictly as we proceed. The $X$ lie between $0.27D$ and
$0.37D$ and the $Z$ between $0.55D$ and $0.71D$, disjoint
from (4) and the sources. Reserve these columns first.
Each pair costs at least $2R(5/18)=10/13$.

Apply (7) to the remaining tasks in increasing deadline order.
On failure we have $h=L-q\ge1$ closed groups and a task of
displacement $x$ forcing the next group. Each displacement
in the closed groups and among the $t$ retired ordinary long
tasks is at least $x$.

### Smaller forcing displacement

Let $x\le5/18$. Charge a fraction $1/j$ of the first cost
$R(u)$ of a closed group to the retired tasks. We can do
this as long as the fractions sum to at most $t$, since
each retired task costs at least as much as any first task.
For the other displacements $v$ in the group we have
$R(v)\ge v/(1-x)$. By closure $2u+\sum v>1-\eta-x$.
Thus the group cost with its charge exceeds
$$
            \frac{1-x-\eta-[2u-(1+1/j)(1-x)R(u)]}{1-x}.         \tag{8}
$$
For $j=3$ we have
$$
             2u-\tfrac43(1-x)R(u)\le \tfrac19+x/3 .
$$
This is affine in $x$. At $x=0$ it reduces to
$18u^2-7u+1\ge0$ and at $x=1/3$ to $(3u-1)^2\ge0$.
Consequently (8) is at least
$$
             \frac23+\frac{(2/3)(1/3-x)-\eta}{1-x}>\frac23 .
$$
For $j=4$ use
$$
         2u-\tfrac54(1-x)R(u)
         \le 2u-\tfrac{65}{72}R(u)\le 13/60=1/4-\eta .
$$
The last inequality follows from
$720u^2-473u+78>0$ by its negative discriminant.
So four such groups including their charges, plus the forcing
task of cost $R(x)$, cost more than
$[4(3/4-x)+x]/(1-x)=3$.

If $h\ge3t+1$, charge four groups by quarters and
$3(t-1)$ groups by thirds. Include the forcing task.
All together with the other groups and the $q$ pairs,
$$
   \sigma>2t+1+(7/15)(h-3t-1)+(10/13)q\ge 2t+B+\delta-7U/9 ,
$$
by substitution of $h$ and $\delta\le1$, contradicting (3).

If $h\le3t$, charge all $h$ groups by thirds. With the
forcing task and pairs the cost exceeds the budget in (3)
by more than
$$
  2f+B-\delta/3+U/9+4q/39+
       \frac{x+h[(2/3)(1/3-x)-\eta]}{1-x}.
$$
The fraction is at least $17/90$ and is at least $1/3$
when $h\ge2$, by substitution of $h=1,2$ and linearity
after clearing $1-x$. If $h=\delta=1$, then
$q=L-1\ge2$, and $8/39+17/90>1/3$. This proves
the contradiction in all cases with $x\le5/18$.

### Larger forcing displacement

Let $x>5/18$. Count the $t$ retirements of ordinary long tasks,
one task per closed group, the forcing task and both members
of each pair. The nonretired count is
$$
                 N=h+1+2q=L+1+q\ge3t .
$$
All counted displacements are at least $5/18$. Relative to
cost $1/2$, a saving is possible only for $0<P\le D/6$ and is
$$
             1/2-R(u)=P/(2d)\le\min(3P/(4D),3/26).
$$
Use only positive savings. Among the $N$ tasks at most $K$
can have $P>K$. With $N\le r$ the total saving on these
$N$ tasks is at most $(3/26+1/40)K=73K/520$. Each retired
task saves at most the average of the $N$ by the order.
Hence total savings are at most $73K/390$. When $N>K$,
some counted nonretired task has $P\le K$, so **all** retired
tasks have $P\le K$. Then $73K/520$ bounds total savings
as well, using $N+t\le r$.

By (3) the savings have to reach at least
$$
 M=(N+t)/2-(2t+B+\delta-7U/9)
   =(1-\delta)/2+3f/2+B/2+5U/18+q/2 .                           \tag{9}
$$
For $K\ge2$ each possible restriction on $q$ gives a contradiction.

* If $q+U\ge K$, then $M\ge5K/18$.
* If $q=L-1$, then
  $q+U=3t+3(f+B)+\delta-1\ge2t+B+\delta$.
  At least $K$ tasks cost at least $5/13$ each, so by (3)
  $q+U\ge5K/13+7U/9$. Hence $M\ge5K/26+U/6>73K/390$.
* If $q=\lfloor K/2\rfloor$ and $K\ne3$, then
  $M\ge K/5>73K/390$. For $K=3$ we have $N\ge4>K$ and
  $M\ge1/2>3(73/520)$.

If $K\le1$ then (9) is impossible except with
$f=B=U=q=0,\delta=1$. We treat this final case directly.

## 5. Odd repair

Here all tasks are ordinary long, $s=2t+1$,
$N+t=4t+2=2s$, $N>K$ and the budget is $s$.
The first $2s$ tasks in increasing deadline order have
total positive savings at most $73/520$, since we may
replace the counted tasks by this more urgent prefix.
The total cost after this prefix is at most $73/520$.
No single task costs more than $1/2+73/520$, so the first
$2s$ satisfy
$$
                    5/18\le u_i\le0.395 .                       \tag{10}
$$
Also $r\ge3s\ge9$ and $D\ge270$.

Keep the $t$ retirements. Replace the idle column by an extra
first-row visit. Take the next three deadlines $a'\le b'\le c'$
and use source 1. Put
$$
          p=\lfloor D/5\rfloor,\quad X=p+D-b',\quad Y=1+D-c'.
$$
Their calendar is
$$
\begin{array}{c|ccc}
 a'&p&p+a'&D+Y\\
 b'&X&D+p&D+p+a'\\
 c'&Y&D+1&D+X .
\end{array}                                                      \tag{11}
$$
The first-row columns $p,Y,X,p+a'$ are strictly increasing
in that order and exceed $3t$ by (10). For the first task
we need $Y\le p+2a'-D$, true since
$Y\le1+0.395D$ and $p+2a'-D\ge0.41D-1$.
For the second, $X\le0.595D\le b'$ and the gaps are $b',a'$.
For the third, $Y\le c'$ and the gaps are $c',X-1\le c'$.

There are now $3t-1$ tasks left of the initial $2s$.
Start one long chain for each, at sources $2,\ldots,3t$.
Add all remaining tasks to the first such chain. By (10) and
the tail estimate its left side in (7) is at most
$2(0.395)+73/520<1-\eta$. We spent the one idle column on (11),
so the total column count is unchanged. This proves (2).
$\square$

## 6. Checks and why the odd case matters

With $s=2t+1\ge3$, $r=3s$ and $D$ a large multiple of three,
take $2s$ deadlines $2D/3$ and $D-r$ deadlines $D$.
This is an equality case. After $t$ early retirements the
$3t+2$ remaining long tasks would each need a separate group
under (7). Only $3t+1$ sources are available. The same count
can fail under small heterogeneous perturbations, even below
density one. In (11) the new column $p$ starts a second chain
and the two chains exchange last dates.

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_longest_chains.py --limit 32 --trials 50000
~~~

The [program](../../scripts/common_deadline/check_longest_chains.py)
constructs and replays only the shorter tasks. It checks each
actual date, verifies distinctness, counts residues modulo $D$
and compares the resulting deadlines with the input multiset.
Unused columns immediately supply the fixed tasks. The run
checked 35,632 boundary cases, 352 threshold cases and 50,000
seeded trials. The threshold cases include 27 with $c>s$,
31 using (4) and the near-third placement together, 53 using
(4) with the two-thirds pairs, and 32 odd repairs with a tail.
The random cases used both chain types 17,162 times.
These regressions are separate from the proof.
