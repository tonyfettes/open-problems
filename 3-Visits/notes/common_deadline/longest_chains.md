# Packing shorter tasks into columns of the longest period

[Common deadline](README.md) · [Column question and finite checks](../anchors/longest_columns.md) · [Constructor](../../scripts/common_deadline/check_longest_chains.py)

**Theorem.** Let $D$ be a positive integer. For $0<r<D$, take any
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
                              D\ge1000rs,                       \tag{2}
$$
the shorter tasks admit three visits in at most $r$ columns
modulo $D$. Thus $D-r$ additional tasks of deadline $D$ can
each stay in one column, with dates $p,D+p,2D+p$.

In particular, density one suffices if the longest deadline $D$
occurs $D-r$ times and $D\ge1000r^2$. There is no limit on the
number of shorter deadline classes or on the fraction of the
available columns they require. In this application $s$ is the
number of days left after counting all compulsory visits by $D$,
using at most three per task. In (1) one can also round the
left side up to choose $r$ and add just some of the $D-r$
longest tasks.

The earlier [few-exception proof](first_row_exceptions.md)
allows deadlines above $D$ but needs at most $4r/9$ exceptional
tasks. Here we require $D$ to be a maximum. The proof is
analytic and constructs the shorter tasks without expanding the
$D-r$ fixed ones.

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

Assume $s>0$. By (1), $D/d_i\le s+3$ for each shorter task.
Thus $d_i\ge250r$ by (2). Set
$$
               \eta=3r/D,\qquad s\eta\le 3/1000 .
$$
In addition to the $3,2,1$ baseline visits, a middle task costs
$D/d_i-2$ units and a long task costs $D/d_i-1$. These costs
are nonnegative and sum to at most $s$, even when the extra
cost of the fast tasks is left out.

Separate the $c$ long tasks satisfying $0<2d_i-D<3r$, called
the near tasks. Each costs $1-(2d_i-D)/d_i>1-2\eta$.
We have $c\le2s$, so $2c\eta<1$ and integrality gives $c\le s$.
Let $e=1$ if $c>0$ and $e=0$ otherwise. For the other long
tasks and all middle tasks together the total extra cost $\sigma$
satisfies
$$
        \sigma\le S-e+\varepsilon,\qquad S=s-c+e\ge1,\qquad
        \varepsilon=2c\eta\le 0.006.                             \tag{3}
$$

Use two columns each for $c-e$ near tasks. At the end we may
choose dates $p,p+\lfloor D/2\rfloor,D+p$ with both columns
unused, since at most $2r$ values of $p$ can be forbidden.
If $e=1$, the distinguished near task of deadline $d$ instead
uses just one new column $x=D-d+1$ and source 1, with dates
$$
                            x,\ D+1,\ D+x .                      \tag{4}
$$
Its middle gap is $d$ and $1<x\le d$. Reserve $x$ before the
chains. It exceeds $r$ since $2d-D<3r$.

Use the $S$ extra columns first to retire the $a=\min(b,S)$
shortest middle tasks, and then the $t$ shortest remaining
long tasks outside the near set, where
$$
        t=\min(n-c,\lfloor (S-a)/2\rfloor),\qquad
        \delta=S-a-2t .
$$
Retirement means three consecutive visits at the beginning of
row one. This costs one extra column per middle and two per
long task. Retire all fast tasks here too. Use as sources
$$
              1,\ldots,H,\qquad H=3(f+a+t)+\delta ,
$$
with the last $\delta$ positions idle in row one. We have
$H\ge S$ and reserve source 1 for (4) if needed. Precisely
$H-e$ sources are then available. Counting the rest at baseline,
$$
 H+e+2(c-e)+2(b-a)+(n-c-t)=r .                                  \tag{5}
$$
If no middle or ordinary long tasks remain, this is already a
schedule. Whenever $b<S$ and some remain, $\delta$ is 0 or 1.
One special case below changes the use of the idle column.

## 2. Two kinds of chains

All groups in this section use increasing order of deadlines,
allowing ties. Assign different sources to different groups.
New columns must always avoid every column reserved so far,
including all the sources.

**Middle.** A group fits one source if
$$
                        \sum (D/d_i-2)\le1-3\eta.                \tag{6}
$$
Starting with $y$ equal to the source, take the first unused
column $z\ge D+y-d_i$, then the first unused $x\ge z-d_i$.
Use dates $x,z,D+y$ and replace $y$ by $x$.

To check that the choices fit, provisionally allow arbitrarily
large column numbers. The successive lower bounds for $z$ are
nondecreasing past the preceding choice of $z$, since
$D-d_i-d_{i+1}\ge0$. The next lower bound for $x$ is at least
the preceding $x$ by $D-2d_{i+1}\ge0$. Thus when seeking $z$
each blocked column can cost at most one unit over the entire
group, and the same holds separately for $x$. Up to task $i$,
$$
 x\le3r+\sum_{j\le i}(D-2d_j)
     \le 3r+d_i(1-3\eta)\le d_i,
$$
using (5), (6), the source bound $r$, and $d_i>D/3$.
Moreover $z\le x+d_i\le D$ and $z-x\ge d_i-r>0$.
This proves all three waits.

**Long.** Put $u_i=(D-d_i)/D$ for each ordinary long task,
so the extra cost is $R(u_i)=u_i/(1-u_i)$. A group fits if
$$
                    \max u_i+\sum u_i\le1-\eta.                 \tag{7}
$$
In particular a singleton fits since $2d_i-D\ge3r$.
Start with source $y_0$. Take the least unused
$y_i\ge y_{i-1}+D-d_i$. The total loss to collisions along
the strictly increasing chain is at most $r$. Hence for the
last column $y_j$,
$$
             y_j\le2r+D\sum u_i\le d_1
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

## 3. Counting the groups

Within each type take the longest prefix satisfying (6) or (7)
and repeat with the rest. For middle tasks left after retirement
we have $a=S$. Each extra cost is at most
$(S-e+\varepsilon)/(S+1)\le 1-3\eta$ by (3), since the $S$
retired middle tasks each cost at least as much and
$3\eta(S+1)\le0.018$. So the rule always makes progress.

Call a group closed if a task of the same type failed to fit
and forced a new group. Every closed group costs more than
$1/2-3\eta$ in extra cost. For a middle group, use monotonicity
of the costs and the failure of (6). For a long group, let $u$
be its first displacement and $x$ the displacement that failed.
If $u\ge1/3$ then $R(u)\ge1/2$. Otherwise the cost exceeds
$$
      R(u)+1-\eta-x-2u\ge R(u)+1-\eta-3u\ge1/2-\eta ,
$$
the last function being decreasing up to $1/3$.

A useful consequence is that, for $1\le w\le s$, a budget of
$w+\varepsilon$ permits at most $2w$ groups of one type or
$2w+1$ of both types together. Otherwise at least $2w$ groups
are closed. Their costs leave at most
$\varepsilon+6w\eta\le0.024$ for all the last groups.
In a type having a closed group, the task forcing the last
group therefore has cost at most $0.024$. The preceding
closed group costs more than $0.7$. For middle tasks this
follows by (6). For long tasks use
$$
        R(u)+1-\eta-x-2u\ge 1-\eta-x-1/4
$$
since $2u-R(u)\le1/4$. This stronger lower bound on one
closed group contradicts the budget.

If $b\ge S$, use $w=S-e$ when positive. The
$3(f+S)-e$ sources available suffice since
$2(S-e)+1\le3S-e$. If $S=e=1$, the residual budget is at most
$\varepsilon$ and two groups suffice, one per type.

Suppose $b<S$ so only long tasks remain. If $t=0$ and some
remain, $\delta=1$ and $S=b+1$. The one-type bound with
$w=b+1-e$ gives at most $2(b+1-e)\le3(f+b)+1-e$ groups
unless $f=b=e=0$. When $w=0$, one group suffices provided
there is a source. The remaining cases $f=b=0,S=1$ can be
handled directly.

* For $e=0$ use the [one extra column construction](../anchors/tight_pairs.md#one-more-day-than-tasks).
  It places every period-$D$ task in a fixed column.
* For $e=1$ give the distinguished task (in place of (4))
  dates $1,1+\lfloor D/2\rfloor,D+1$. Start one long chain
  at $1+\lfloor D/2\rfloor$. This larger source fits because
  $\sum u_i\le\varepsilon$, so even the last column is at most
  $1+D/2+r+\varepsilon D\le (1-\varepsilon)D$.

## 4. Charging the retired tasks

It remains to consider $b<S$, $t\ge1$ with long tasks left.
Suppose we run out of sources. There are
$$
             L=3t+3(f+b)+\delta-e
$$
closed groups and a task of displacement $x$ that forced the
next group. All their displacements and those of the $t$
retired long tasks are at least $x$.

Consider $h=\min(3t,L)$ of the closed groups. We may charge
a third of each first task's extra cost to the $t$ retired
tasks since each retired task costs at least as much as any
first task. We claim that for $x\le1/3$, the cost of those
$h$ groups and the $t$ retired tasks together is at least
$$
                h\left(\frac23+
                  \frac{(2/3)(1/3-x)-\eta}{1-x}\right).         \tag{8}
$$
For one closed group starting at $u$, every other displacement
$v$ in it costs at least $v/(1-x)$. By (7) and closure,
$2u+\sum v>1-x-\eta$. Now
$$
             2u-\tfrac43(1-x)R(u)\le \tfrac19+x/3 .
$$
This is affine in $x$. At $x=0$ it reduces to
$18u^2-7u+1\ge0$ and at $x=1/3$ to $(3u-1)^2\ge0$.
Hence
$$
  (1-x)\left(\tfrac43 R(u)+\sum R(v)\right)
                       > 1-x-\eta-(1/9+x/3),
$$
as required. For $x>1/3$ just count at least $h+t$ tasks,
each costing at least $1/2$.

If $L=3t-1$, necessarily $f=b=\delta=0$ and $e=1$.
The budget in (3) is $2t-1+\varepsilon$. Already (8) gives
at least $2t-2/3- (9/2)t\eta$, a contradiction. For
$x>1/3$ the cost is at least $2t-1/2$, also impossible.

Thus $h=3t$. Count also the task of displacement $x$.
For $x\le1/3$ the cost so far is at least
$$
               2t+\frac{2t(1/3-x)+x-3t\eta}{1-x}
               \ \ge\ 2t+1/3-(9/2)t\eta .                       \tag{9}
$$
For $x>1/3$ it exceeds $2t+1/2$. Each of the other $L-3t$
closed groups costs at least $1/2-\eta$. The total error
$(9/2)t\eta+(L-3t)\eta$ can be bounded independently of $f$:
if $f>0$ count only three of the $3f$ additional groups.
With that convention the error is at most
$(9t/2+3b+4)\eta\le7s\eta\le0.021$.
Comparing with the budget $2t+b+\delta-e+\varepsilon$ gives
a contradiction whenever
$$
           1/3+3\min(f,1)/2+b/2-\delta/2+e/2>0.03 .
$$
This leaves only $f=b=e=0,\delta=1$.

## 5. The odd case

Here $s=2t+1$, all tasks are long and $L=3t+1$. There are
at least $4t+2=2s$ tasks, including the task that forced the
new group. Thus $x>1/3$ is impossible. In (9) keep the more
precise fraction and add the last closed group of cost at
least $1/2-\eta$. Since $\varepsilon=0$, comparison with $s$
gives
$$
              (2t-3/2)(1/3-x)\le (3t+1)\eta ,
              \qquad x\ge 1/3-8\eta .
$$
The first $2s$ tasks cost at least $1/2-18\eta$ each since
$R'(u)\le9/4$ for $u\le1/3$. Thus no one of these costs
more than $1/2+36s\eta\le0.608$, and the remaining tasks
cost at most $36s\eta\le0.108$ in total. For the first $2s$
this gives
$$
                        0.30\le u_i\le0.38.                     \tag{10}
$$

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
$Y\le1+0.38D$ and $p+2a'-D\ge0.44D-1$.
For the second, $X\le0.58D\le b'$ and the gaps are $b',a'$.
For the third, $Y\le c'$ and the gaps are $c',X-1\le c'$.

There are now $3t-1$ tasks left of the initial $2s$.
Start one long chain for each, at sources $2,\ldots,3t$.
Add all remaining tasks to the first such chain. By (10) and
the tail estimate its left side in (7) is at most
$2(0.38)+0.108<1-\eta$. We spent the one idle column on (11),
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
checked 35,632 boundary cases including 128 odd repairs and
50,000 seeded trials including 19,249 using both kinds of
chains. Most of the boundary cases test the exact groups at
$s=0$. These regressions are separate from the proof.
