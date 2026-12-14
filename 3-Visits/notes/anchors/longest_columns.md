# Fixing all tasks with the longest deadline

[Middle anchors](README.md) · [Exact pairs](tight_pairs.md) · [Sparse columns](../common_deadline/longest_chains.md) · [C++ checker](../../scripts/anchors/check_longest_columns.cpp)

**Open strengthening.** For positive integer deadlines $d_i<D$
let $r=\lceil\sum_i D/d_i\rceil\le D-1$. Can we always schedule
these tasks in $r$ columns of period $D$? A column $p$ consists
of the dates $p,D+p,2D+p$, for $1\le p\le D$.
Idle dates are allowed. All unused columns can be given to
deadline-$D$ tasks, one per column.

An affirmative answer implies density one by taking $D$ equal
to the maximum deadline. In fact it is equivalent to being able
to keep the entire maximum class fixed at density at most one,
since one may add $D-r$ tasks. The [obstructions to fixing a
shorter class](../single_band/fixed_residue_limits.md) do not
decide this question. No prescription of the free columns is
part of the question.

The [chain construction](../common_deadline/longest_chains.md)
answers it affirmatively for $D\ge1000rs$, where $s$ counts
the days left through $D$ after all mandatory visits of the
augmented instance. This includes $D\ge1000r^2$. Two classes
and one more day than tasks have [exact-pair proofs](tight_pairs.md).
Below are a sharp obstruction to even spacing, a possible
one-chain recurrence and a finite verification.

## 1. All but two columns may have to move

**Theorem.** For each $k\ge4$ and $w\ge1$ there is an equality
instance with $k$ shorter tasks and $r=k+1$ free columns in which
every successful set of free columns has at most two points in
common with *any* equally spaced set. Both the bound of two and
the necessary maximum spacing below are attained.

Put
$$
 A=(2k-3)w,\qquad G=2A,\qquad D=(k+1)G,\qquad B=G-2w .
$$
The shorter tasks have deadlines
$$
              a=kG-A,\qquad b=kG+2w\ \text{ with multiplicity }k-1 .
$$
There are also $D-(k+1)$ tasks of period $D$. We have
$1/a+(k-1)/b=1/G$ by substitution, so the total density is one.

Write $P_1<\cdots<P_r$ for the free columns, extend them by
$P_{i+r}=P_i+D$ and write $\Delta_i=P_{i+1}-P_i$. We claim
$$
            \Delta_i\ge B\text{ for all }i,\qquad
            \max_i\Delta_i\ge G+A.                              \tag{1}
$$
All $k$ shorter tasks start by $D$. None can finish there since
this would need at least $k+2$ slots. Take for each label its
last index through $r$ and next index afterwards. Each index
gap is at most $k$ since advancing $r$ slots takes exactly $D$
days. Their sum is at least $k^2$ by comparing the latest $k$
preceding indices with the earliest $k$ following ones. Thus
all gaps are $k$ and the preceding indices are $2,\ldots,r$.
The wait from $P_j$ to $P_{j+k}$ is $D-\Delta_{j-1}$, proving
(1) for the first $k$ gaps, including one gap of at least
$D-a=G+A$. If $P_r$ is a first visit then $P_r\le b$. Otherwise
its earlier visit was $P_1$ since $2,\ldots,r$ have distinct
labels. Either way the wrap gap is at least $D-b=B$.

Distinguish a gap of size at least $G+A$. The total excess
above $B$ in the other $k$ gaps is at most $2kw-A=3w$.
No gap segment avoiding the distinguished gap can deviate
from its length in steps of $G$ by as much as $G$, since
$2kw<G$ and $3w<G$. Hence any such segment of length a
multiple of $G$ must have mean exactly $G$, consuming at least
$2w$ of excess. Three columns in the same residue class modulo
$G$ would yield two disjoint such segments avoiding the
distinguished gap, a contradiction. This proves the overlap bound.

For sharpness take $P_1=1$ and gaps
$$
       \Delta_1=G+A,\quad \Delta_2=G,\quad
       \Delta_3=\cdots=\Delta_k=B,\quad \Delta_r=B+w.
$$
They sum to $D$ and $P_r\le b$. Give the shortest task indices
$1,2,2+k$ and the other tasks $j,j+k,j+2k$ for $3\le j\le r$.
All gaps of $k$ slots are legal by (1) with the specified
$\Delta_1$, and $P_2-P_1=G+A\le a$. The second and third
columns have equal residue modulo $G$. The largest gap is
$G+A=3G/2$. In particular even the best translation of an
equally spaced set needs at least $k-1$ changed columns.

The fixed-column condition matters here. All these instances
are schedulable by the exhibited calendar. Also, taking $w$
large gives $D\ge1000rs$ for this example, so even spacing
can fail arbitrarily far into the range of the sparse theorem.

## 2. A single chain and its collision problem

Here is an attempted proof for arbitrary $D$. It explains a
counting advantage of ordering labels by increasing deadline
and a difficulty with forcing all steps onto one chain.

Suppose $d_1\le\cdots\le d_k<D$. Put $p_0=1$ and recursively
choose $1\le p_i\le d_i$ and $b_i\ge0$ by
$$
           p_i=p_{i-1}+D-(b_i+1)d_i .
$$
For task $i$ propose the first-row columns
$$
               p_i+j d_i,\qquad 0\le j\le\min(b_i,2).
$$
All lie in the row since $p_i+b_i d_i=D+p_{i-1}-d_i\le D$.
Include column $p_0$ as well.

**Conditional lemma.** If these columns are all distinct,
they suffice and number at most $r$.

For the count, let $L=\sum_i D/d_i$. Then
$$
     \sum_i(b_i+1)
       =L+\frac1{d_1}-\frac{p_k}{d_k}
                     -\sum_{i<k} p_i(1/d_i-1/d_{i+1})<L ,
$$
since $p_k>1$ and all $p_i\ge1$. Thus the one extra column
still fits. For every $b_i\le1$ give the task date $D+p_{i-1}$.
This gap is exactly $d_i$. For $b_i=0$ add one more visit.

* If $i=1$, use day 1, with $p_1\le d_1$.
* If $i>1$ and $b_{i-1}=0$, use $2D+p_{i-2}$.
* If $i>1$ and $b_{i-1}\ge1$, use $D+p_{i-1}+d_{i-1}$.

The latter two waits are $d_{i-1}\le d_i$. The row-two
extra dates are copies of second columns, separate from all
first columns. This proves the conditional lemma.

Collisions do occur. With $D=7$ and $(4,5,5,5)$ the successive
$p_i$ are $4,1,3,5$, repeating column 1. Even if the initial
source can be any $p_0\in[1,4]$, the recursion always collides
with the source column. The first step from sources
$2,3,4$ respectively gives $1,2,3$ and uses two columns.
The next step adds 2 with the same wrap convention modulo 5.
For source 2 this gives $3,5,2$ and for source 3 it gives
$4,1,3$. For source 4 it gives $5,2,4$. Each repeats the
source. In columns 1 through 6 the dates $(1,2,6)$, $(3,8,11)$,
$(4,9,12)$, $(5,10,13)$ form a valid schedule. The [sparse construction](../common_deadline/longest_chains.md)
uses multiple sources and allows gaps shorter than the period.

The [recurrence and spacing tests](../../scripts/anchors/check_column_paths.py)
replay 1,485 instances of Section 1. On all 105,101 shorter lists
in the range of Section 3 through $D=15$, the recursion from
$p_0=1$ gave 3,742 calendars directly. The other 101,359 lists
had a repeated column.

~~~sh
python3 -B 3-Visits/scripts/anchors/check_column_paths.py --limit 15 --size 300
~~~

## 3. Finite verification

**Computer-assisted bounds.** The column question holds for
$D\le26$. For $D\le21$ there is also a certificate with
[exact pairs](tight_pairs.md) for every shorter task on the
uncompressed calendar. The general implications outside
these ranges remain open.

It suffices to test nonempty sorted lists with $2\le d_i<D$,
$k\le D-2$ and $L\le D-1$. A deadline 1 is impossible and
$L>k$. This also disposes of $D<3$.

The [checker](../../scripts/anchors/check_longest_columns.cpp)
selects starts $1\le p_i\le d_i$ for the pairs $p_i,p_i+d_i$.
It tracks both occupied dates and residues modulo $D$. At each
leaf extend the selected columns to $r$ by the earliest unused
ones. This maximizes the available dates in every prefix among
such extensions. Match one additional job per label by increasing
due date $p_i+2d_i$ to the unreserved dates in those columns.
Such a job may precede the pair. It either subdivides a gap,
becomes the new first visit or follows the pair within deadline.

A separate replay uses only the selected phases and columns.
It constructs all $D-r$ stationary tasks too, tests each date
for collisions and counts visits and gaps on the full calendar.
Only the existence of the successful witnesses matters here.
The enumeration of inputs uses the unit $\mathrm{lcm}(1,\ldots,D)$,
at most 26,771,144,400. Even multiplying this by $26^2$ stays
below $2^{45}$. Reserved dates use fewer than 52 bits.

In **boundary** mode discard the list when its largest entry
can be reduced by one with $L$ still at most $r$. This entry
has the least increase in cost. Repeating a permitted reduction
and recomputing $r$ ends at a retained profile with no larger
column requirement. Relaxing deadlines preserves a schedule and
any unused additional stationary tasks can be dropped. The
gap prescribed by an exact pair need not survive the relaxation.
In **all** mode skip no such profiles.

~~~sh
c++ -std=c++17 -O3 -march=native -Wall -Wextra 3-Visits/scripts/anchors/check_longest_columns.cpp -o /tmp/columns
/tmp/columns all 3 21
/tmp/columns boundary 3 26
~~~

| Run | Replayed profiles | Search nodes |
|---|---:|---:|
| All through 21 | 24,905,933 | 1,042,699,636 |
| Boundary through 26 | 147,408,647 | 280,845,405,942 |

The two runs overlap. These tests neither rule out failures of
the exact-pair restriction at larger periods nor certify
infeasibility of an unrestricted input if that restriction fails.
