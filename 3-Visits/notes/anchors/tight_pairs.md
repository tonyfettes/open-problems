# Reserving two visits exactly one deadline apart

[Middle anchors](README.md) · [Fixed-count problem](../fixed_count/fixed_count_threshold.md) · [C++ checker](../../scripts/anchors/check_tight_pairs.cpp)

A positive result below is a scheduling certificate. Failure of the
restriction is not an infeasibility certificate for the original problem.
The fixed-count claim through 15 tasks is a finite, computer-assisted
result. The all-size claim at density one is open.

## Prefix criterion

On an uncompressed calendar choose phases $1\le p_i\le d_i$. Reserve
the dates $p_i,p_i+d_i$, all $2n$ dates distinct. The remaining visit
of each label can be placed on any unreserved date no later than
$p_i+2d_i$. In particular it may precede either reservation. Inserting
it in the sorted pair splits a legal wait or adds one legal final gap.

**Lemma.** For these phases, completion by that rule is possible iff

$$
\sum_i\sum_{j=0}^2 \mathbf1_{p_i+jd_i\le t}\ \le\ t
\qquad(1\le t\le3n).
$$

Indeed the first two terms count consumed dates and the third counts
jobs due. For larger $t$ the inequality is automatic. Match the jobs
in order of due date to the unreserved dates in order, then delete
idle days. The inequality makes every match timely. Conversely the
two reservations and each due job must all fit by $t$. This is a
prefix matching problem after reservation. Compacting can shorten
the exact gaps. Even before compacting, the two reserved visits need
not be the first two chronological visits.

For example, with deadlines $(3,4,4,6)$ one can use phases $(2,4,3,6)$.
The reserved pairs are $(2,5),(4,8),(3,7),(6,12)$. Completing on
$1,9,10,11$ in due-date order gives a legal schedule. This instance
has no deficiency-zero choice of [supported chronological middle
anchors](../hall_exchange/hall_compressed_phases.md#4-selecting-a-complete-phase-pattern-is-too-restrictive).

The fractional version has a simultaneous solution at density at most
one. Choose each integer phase with weight $1/d_i$. Each day then
has reserved mass at most $\rho$, and the full left side at $t$ is
$\sum_i\min(3,t/d_i)\le t$. The unresolved point is joint integral
rounding of the two reservations with the prefix constraints.

[Fixing the entire maximum class](longest_columns.md) asks for all
tasks with the largest deadline to keep exact phases through all
three visits. A finite computation also obtains exact pairs for
the shorter tasks through maximum period 21.

## One more day than tasks

Here is a direct construction of the **exact pairs** when
$\max_i d_i=D=n+1$ and $\rho\le1$. Ordinary schedulability in this
case is already [known](../fixed_count/unit_long_deadlines.md).
List the positive deficits $g_i=D-d_i$ in nonincreasing order,
$i=1,\ldots,r$. Then

$$
\sum_{i=1}^r\frac{g_i}{D-g_i}\le1,\qquad
S_i=\sum_{j\le i}g_j\le D-g_i.
$$

The second inequality follows by bounding the prefix denominators
above by $D-g_i$. If any prefix attains equality, it must be the
entire list and all its deficits must be equal. With no deficits
choose arbitrary distinct phases. Otherwise use three rows of length
$D$, calling the dates $c,D+c,2D+c$ column $c$.

If every inequality is strict, use the increasing columns
$c_0=1,\ c_i=1+S_i\le d_i$. Reserve the pair
$c_i,D+c_{i-1}$ for short task $i$. Give task 1 the additional date
$c_0$, and each $i\ge2$ the date $2D+c_{i-2}$. Its last gap is
$D-g_{i-1}\le d_i$. The $D-r-1$ remaining columns each give a
deadline-$D$ task all three dates.

In the equality case write $g_i=g$, so $D=(r+1)g$.
Use columns $g,2g,\ldots,rg,D$. Take $p_i=ig$,
so task 1 reserves $g,D$ and task $i\ge2$ reserves
$ig,D+(i-1)g$. Task 1 also gets $D+rg$.
For $i\ge2$ give date $2D+(i-2)g$, which is in column $D$ of
row two when $i=2$. All last gaps equal $D-g$. Fill each untouched
column with a deadline-$D$ task as before.

## Exactly two deadlines

The usual two-clock argument already gives infinite feasibility at
density one. We can additionally prescribe an **exact first return
gap for every task**. The following construction uses one repeating
set of columns, even when the two periods are incommensurate within
a single row.

Let $m$ tasks have deadline $A$ and $v$ tasks have deadline $D>A$,
with $m/A+v/D\le1$. Put
$$
 g=D-A,\qquad z=\left\lceil\frac{mg}{A}\right\rceil,\qquad
 r=m+z,\qquad p_i=\left\lceil\frac{ig}{z}\right\rceil \quad(i\ge1).
$$
Then $1\le z\le g$ and $r\le D-v$. The $p_i$ increase strictly,
$p_m\le A$, $p_z=g$, and $p_{i+z}=p_i+g$. In every row of length $D$
reserve for the short class the following $r$ columns in increasing order:
$$
 p_1,\ldots,p_m,\quad A+p_1,\ldots,A+p_z .
$$
Let $T_j$ denote these reserved dates on the infinite calendar,
so $T_{j+r}=T_j+D$. Cycle through the short tasks. For $1\le i\le r$,
$$
 T_{m+i}=A+p_i .
$$
This is true by definition up to $z$, and thereafter
$T_{m+i}=D+p_{i-z}$. Thus the first $m$ returns each take exactly
$A$ days. For $i=m+s$ with $1\le s\le z$ the return gap is
$p_{m+s}-p_s\le p_m\le A$. Periodicity proves the bound everywhere.
Give each long task one column outside this set and repeat it every
$D$ days. Taking the first three visits gives the claimed pairs.

This also proves the exact-pair claim under the stronger ceiling
$\beta_n$ below, except for $E_2$. To see the only additional case,
suppose $n=m+v$ and $1<\rho\le\beta_n$. Necessarily $A<n$ and
$m\le A$ (otherwise $m/A\ge1+1/A>\beta_n$). If $m<A$, then $n\ge3$
and
$$
 AD<\frac{vA^2}{A-m}\le A^2(n+1-A)
 \le \frac{4(n+1)^3}{27}<\frac{n^3-n}{2}.
$$
Here the first inequality uses $\rho>1$, the penultimate one uses
AM–GM on $A/2,A/2,n+1-A$, and the last uses
$8(n+1)^2<27n(n-1)$ for $n\ge3$. This contradicts
$\rho-1\ge1/(AD)$. Hence $m=A$. For $n\ge3$ we have
$D\ge v(n^3-n)/2\ge3n-2\ge3A+v$. For $n=2$ only $A=1$, $v=1$,
$D\ge3$ is possible, and we exclude $D=3$. In all remaining cases
run the short tasks in three consecutive rounds of length $A$,
then give each long task one of the last $v$ columns of the first
$D$-day row and repeat at period $D$.

## Finite fixed-count verification

The [fixed-count argument](../fixed_count/fixed_count_threshold.md)
defines $\beta_2=4/3$ and $\beta_n=1+2/(n^3-n)$ for $n\ge3$.
Its explicit obstruction $E_n$ is infeasible, and every proper
relaxation is feasible. The following finite verification extends
the computation in that note. It does not depend on a Hall escape
conjecture, an external pinwheel theorem or a previous search ledger.

**Reduction.** For each $n$, a largest deadline at least $3n-2$
permits appending that task after the other $n-1$ tasks. Their density
is strictly below their own ceiling by the decrease of $\beta_n$,
so induction applies, starting with one task. A minimum at least $n$
allows round robin. In the remaining sorted box $1\le d_i\le3n-3$
with $d_1<n$, test the componentwise minimal vectors of density at
most $\beta_n$. Every other vector dominates a tested one. An ordinary
schedule is preserved by deadline increases. If the dominated vector
is $E_n$, use the [immediate relaxations](../fixed_count/fixed_count_threshold.md#2-a-sharpness-family-for-all-task-counts)
unless the input itself equals $E_n$.

**Enumeration.** The [checker](../../scripts/anchors/check_tight_pairs.cpp)
uses integer units $U=\operatorname{lcm}(1,\ldots,3n-3)$ times the
denominator used for the ceiling. At rank $i$ with $r$ entries still
to choose and unspent budget $R$, it considers sorted values $h$
and skips those for which $U/h+(r-1)U/(3n-3)>R$. When $h>1$ and
$(r-1)U/h+U/(h-1)\le R$, even one decrement of a largest remaining
entry would fit, for this and every larger choice. That branch ends.
At the last rank take the smallest sorted value $h$ fitting $R$.
Minimality is equivalent to $U/(h-1)>R$ because the smallest
reciprocal increase occurs at a largest entry. Sort after decrementing
a copy in case of ties. The case $h=1$ cannot occur at the last rank.
For the allowed range $n\le20$ the lcm up to 57 times $20^3-20$
is below $10^{30}$, leaving ample room in unsigned 128-bit integers.
The number of sorted vectors is bounded by $\binom{76}{20}<2^{64}$.

**Certificates.** Try phases in decreasing order, decreasing strictly
within each equal class. The used-date mask excludes any phase for
which either reservation conflicts. At a leaf, scan the prefix test.
For every success a separate pass constructs the entire calendar,
compacts and rechecks the actual three visits per label. Every miss
must equal $E_n$, and exactly one miss must occur at each task count.
The independent obstruction proof is essential here.

| $n$ | Minimal at $\beta_n$ | Misses | Minimal at 1 | Misses |
|---:|---:|---:|---:|---:|
| 2 | 1 | 1 | 0 | 0 |
| 3 | 1 | 1 | 2 | 0 |
| 4 | 7 | 1 | 8 | 0 |
| 5 | 44 | 1 | 46 | 0 |
| 6 | 213 | 1 | 219 | 0 |
| 7 | 1,226 | 1 | 1,250 | 0 |
| 8 | 7,745 | 1 | 7,755 | 0 |
| 9 | 51,385 | 1 | 51,577 | 0 |
| 10 | 355,713 | 1 | 355,944 | 0 |
| 11 | 2,553,453 | 1 | 2,555,954 | 0 |
| 12 | 18,819,496 | 1 | 18,834,050 | 0 |
| 13 | 141,831,684 | 1 | 141,879,958 | 0 |
| 14 | 1,088,182,371 | 1 | — | — |
| 15 | 8,475,147,669 | 1 | — | — |

The two columns use different frontiers. The unit-density run tests
the stronger phase restriction on its own boundary. The $\beta_n$
run suffices to establish ordinary density-one feasibility as well.
Neither run proves that exact pairs work for all nonminimal vectors.

From the repository root, the short runs through nine tasks reproduce
the earlier boundary counts. The larger runs take substantially longer.

```sh
c++ -O3 -std=c++17 -Wall -Wextra 3-Visits/scripts/anchors/check_tight_pairs.cpp -o /tmp/visits-exact-pairs
/tmp/visits-exact-pairs word 3 4 4 6
/tmp/visits-exact-pairs beta 2 15
/tmp/visits-exact-pairs unit 2 13
```
