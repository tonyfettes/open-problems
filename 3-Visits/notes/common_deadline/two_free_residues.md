# Two free columns beside a short deadline

Suppose $d-2$ tasks have deadline $d$, $n$ tasks have deadline $f\ge d$,
and one task $X$ has arbitrary deadline $e$. If the density is at most
one, the instance has a three-visit schedule. Furthermore, for $n\ge3$,
all short tasks can keep one residue modulo $d$ for all three visits.

It suffices to consider $d\ge3$ since at $d=2$ no short tasks are
present and the two-period construction applies. For $n\le2$, all tasks
except possibly $X$ have deadline at least the number of tasks minus
one, so the [second-minimum theorem](../fixed_count/second_minimum.md) applies. Below
take $n\ge3$. Density gives
$$
                         n/f+1/e\le2/d .
$$
First suppose $f<3d$. Necessarily $n$ is 3, 4, or 5. Reserve columns
$p<q$ for the non-short tasks. The remaining $d-2$ columns give each
short task its own dates $a,d+a,2d+a$. The six free dates through $3d$
are $p,q,d+p,d+q,2d+p,2d+q$. A calendar below lists their labels and
then the consecutive dates from $3d+1$. Each letter except $X$ is a
different task with deadline $f$.

## Three long tasks

| Range | $p,q$ | Six free dates | After day $3d$ |
| --- | --- | --- | --- |
| $f=2d-a<2d$ | $a+1,2a+1$ | $BCDBCX$ | $DBCDXX$ |
| $f=2d$ | $1,2$ | $BCDXBC$ | $DXBCDX$ |
| $f=2d+1$ | $\lfloor d/2\rfloor,d$ | $BCXDBX$ | $CDBXCD$ |
| $f\ge2d+2$ | $1,2$ | $XXXBCD$ | $BCDBCD$ |

For $a>0$, density implies $2a<d$ and
$$
             e\ge2d+\frac{3da}{d-2a}>2d+3a .
$$
In the first row $B$ returns after $d+a$ and $2d+1-2a$ days, $C$
returns after $2d-a$ and $d+2-a$ days, and $D$ first appears at
$d+a+1\le f$ and returns after $2d-a$ days. The first $X$ date is
$2d+2a+1$ and its remaining gaps are $d+4-2a,1$.

At $f=2d$ density gives $e\ge2d$, so all four tasks can use deadline
$2d$. At $f=2d+1$, density gives
$e-d\ge d(d-1)/(d+2)>(d-1)/2$. Thus $e\ge d+\lceil d/2\rceil$,
covering the first $X$ date $d+p$ and its first gap $2d-p$. Its last
gap is four. The $C$ gap from day $d$ to day $3d+1$ is exactly $f$.
For $2d+2\le f<3d$, density gives $e>d$. All long firsts in the last
row are by $2d+2$; their gaps to their first tail visits are at most
$2d-1$.

## Four long tasks

Write $f=2d+s$ where $0<s<d$. Here $e\ge d/2+d^2/s$.

* If $s<(d+2)/3$, choose $p=d-1,q=d$, put $BCDEBX$ in the six
  holes and $CDEBXCDEX$ afterwards. Here $e\ge3d$. Indeed
  $s\le(d+1)/3$, so $d/2+d^2/s\ge3d$ for $d\ge5$.
  For $d=3,4$ the only such $s$ is 1, which also suffices.
  $X$ starts at $3d$, $C$ has one gap of $2d+1$, and $D,E$ each have
  one gap of $d+3$. The remaining long gaps are at most $2d$.
* If $s\ge(d+2)/3$, choose
  $$
       q=\max(d+2-s,2d+1-e),\qquad p=\max(1,q-s).
  $$
  Put $BCDXEB$ in the six holes, followed by $XCDEBXCDE$.
  Here $s\ge2$, $3\le q\le d$ and $q\le2s$. The first term in $q$
  is at most $2s$ by the case assumption, and the second is at most
  $2s$ since $e>3d/2$. Thus $1\le p<q$, $p\le s$ and $q-p\le s$.
  Also $q\le e-d$. For the second term this follows from $2e\ge3d+1$;
  for the first, $e-(2d-s)\ge d^2/s+s-3d/2\ge d/2$ and $d\ge3$.
  In the specified order the first $X$ date is $d+q$ and the first
  $X$ gap is $2d+1-q$, both at most $e$. $E$ starts at $2d+p\le f$.
  $B$ has first gap $2d+q-p\le f$, $C$ has first gap
  $3d+2-q\le f$, and $D$ has first gap $2d+3-p\le f$ because
  $s+p\ge3$. The other gaps are at most $\max(5,d+5-q,d+4-p)\le f$.

## Five long tasks

Write $f=3d-s$, where density forces $0<2s<d$. It also gives
$e\ge3d+5ds/(d-2s)>3d+5$. Use $p=1,q=s+1$, with $BCDEFB$ in
the six holes and $CDEFBXXXCDEF$ afterwards. $C$ returns from $s+1$
to $3d+1$, exactly $f$ days later. $B$ has gaps $2d+s,\ d+4-s$,
both at most $f$. The first visits of $D,E,F$ are at most $2d+1$,
and each reaches its first tail visit within $f$. The last gaps of
$C,D,E,F$ are eight, and $f\ge8$ follows from $f>5d/2$, $d\ge3$.
The first $X$ date is $3d+6$.

## Long deadlines of at least three short periods

For $f\ge3d$, use the [balanced calendar](../harmonic/separated_period_outlier.md)
when $n+3\le\lceil2f/d\rceil$. Otherwise $e>f/3\ge d$. With any
two short-free residues, the number of free dates through $f$ is exactly
$L=f-3(d-2)\ge2f/d$. If $e\ge f$, then $L\ge n+1$. Assign the
first $n+1$ free dates to the $n$ long labels and $X$, and give all of
them two consecutive rounds starting at day $f+1$. The $j$th first
date is at least $j$ and its second is $f+j$.

If $e<f$ then $L\ge n+2$. For $L\ge n+3$ reserve residues 1 and 2
and give $X$ the first three free dates $1,2,d+1$. There remain $n$
first dates through $f$, followed by two long rounds at $f+1$. In the
last case $L=n+2$ and $e\ge\lceil f/2\rceil$. Give $X$ the days
$1,1+\lfloor f/2\rfloor,f+1$. Leave the residues of the first two
days free, adding any other free column when they coincide. All $n$
remaining free dates through $f$ are used once. Give the long labels
two rounds starting at $f+2$. Since day 1 was reserved, the $j$th
long first is at least $j+1$ and its first gap is at most $f$.
Removing idle dates gives a compact word in all cases.

The [checker](../../scripts/common_deadline/check_two_free_residues.py) replays the modular dates
and each tail entry and also tests the two nontrivial changes of
regime in $e$ for $f\ge3d$.
