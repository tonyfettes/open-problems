# Mixed deadlines by an adaptive middle row

[Common deadlines](README.md) · [Original middle row](middle_row.md) · [Paths of pairs](slow_pairs.md) · [Constructor and replay](../../scripts/common_deadline/check_mixed_middle_row.py)

**Theorem.** Suppose $D$ is the minimum deadline, there are $D-r$
tasks of deadline $D$, $D\ge7r$, and the density is at most one.
If every exceptional deadline is at least $2D-1$ and at most $r$
of them are less than $2D$, there is a three-visit schedule.

We prove more general sufficient conditions in Sections 2–4. For
larger deficits these conditions are not exhaustive. Section 5 gives
an exact interval-matching test for each fixed compressed calendar,
cut, and tail order, and obstructions even if the cut and tail order
are allowed to vary. In particular the general case with at most $r$
short exceptions remains open.

## 1. Compression and order

Assume $r>0$ (otherwise there are no exceptions). Write $M=D-r$ and
$e_1\le\cdots\le e_k$ for the exceptional deadlines. In decreasing
order, delete the last task while its deadline is at least
$3(M+k)-2$, decrementing $k$ after each deletion. Restore these labels
in reverse deletion order by appending consecutive triples. All
subsequent notation refers to the retained list. Let
$$
 s=\#\{i:e_i<2D\}\le r,\qquad
 A=\max(\{0\}\cup\{2D-e_i:1\le i\le k\}).
$$
If $k\le r$, three identical rounds suffice. Otherwise, there are at
least $r$ exceptional labels. If $k>2r$, set $m=k-2r$ and $W=2m$.
As in [the original lift](middle_row.md#1-reduction-to-two-visits),
$$
 kD\le r e_k<3r(D-r+k),\qquad k<9r/2,\quad W<5r,\quad e_k<9D/2. \tag{1}
$$
These estimates do not require any lower bound of $2D$ on the middle
labels.

Remove the first $r$ exceptions as middle labels. For $k>2r$, ask
for two visits to the remaining common and outer labels with deadlines
$D$ and $e_i-D$ ($i>r$), respectively. Since $s\le r$, all compressed
outer deadlines are at least $D$, and the sorted list places all common
labels first (breaking ties in their favor). In particular no short
exception is placed in the compressed list.

Put $v_i=D/e_i$, $w_i=D/(e_i-D)$, and $w_*=w_{r+1}$. The original
identity (2) still holds, even when some middle deadlines are short:
$$
\begin{aligned}
 r-\sum_{i>r}w_i={}&(1+w_*)\left(r-\sum_i v_i\right)\\
 &+\sum_{i\le r}(1-v_i)(w_i-w_*)
 +\sum_{i>r}v_i(w_*-w_i)\ge0 .                       \tag{2}
\end{aligned}
$$
Indeed $v_i=(1-v_i)w_i$, $0<v_i<1$, and the $w_i$ are nonincreasing.
The new instance has density at most one. Use the repository's
[proportional-block two-visit construction](../../../2-Visits/density_one.md).
It produces a word of length $2(D+m)=2D+W$. Sort the first dates of
common labels and their second dates separately, matching by rank:
$$
 1\le a_1<\cdots<a_M\le D,\qquad b_1<\cdots<b_M,\qquad
 1\le b_i-a_i\le D.
$$
The gap bounds survive the rematching by monotonicity of order
statistics. Write $E(u)$ for the number of outer dates through day
$u$ of this compressed word; rematching common labels does not change
this count.

## 2. An extended early-reservation bound

**Lemma.** Let $k>2r$, and let $T,h$ be integers such that
$$
 0\le T\le D-2r,\qquad T\le5\lceil4m/5\rceil,\qquad 0\le h\le r.
                                                               \tag{3}
$$
If
$$
 e_{2r-h+1}>2D+T+m+h-1,                                       \tag{4}
$$
then $E(D+T)\le r-h$. Furthermore all outer visits through $D+T$
are reserved visits in the two-visit construction.

The last assertion in fact requires only (3). To prove it, retain
the original two-visit proof's reserved days and complementary slots.
The two-visit deletion step leaves every common label (since
$2M-1>D$); deleted outer dates occur after $2M\ge D+T$.
All common reservations belong to the first consecutive reservation
block. Let it end at $D+u$ and contain $L=M+\ell$ reservations, and
let $b=D+u-L=r+u-\ell$. The identical common deadlines and the
backward recurrence give $0\le u\le\ell$ and $0\le b\le r$.
The only complementary slots through $D$ are $1,\ldots,b$.
There are at most $b+T$ slots through $D+T$, and $b+T\le M$.

If $u=0$, all deadlines in the first block equal $D$, so the
assignment keeps the common labels first. Otherwise, as in the
original proof, the first $r+\ell$ original exceptions have deadline
at most $2D+u$. The remaining $m+b-u$ each contribute at least $2/9$
in units of $D$ by (1). Consequently
$$
 r\ge\frac{(2r+u-b)D}{2D+u}+\frac29(m+b-u),\qquad
 b\ge\frac45m+\left(1-\frac{9r}{5D}\right)u\ge\frac45m.
$$
The block is a large block: $2L>D+u$. For its compressed density
$\alpha$, write $\beta=(D+u)\alpha-L$. The common deficits give
$Mu/D\le\beta$, and the presence of a larger deadline gives
$\beta<\alpha u$. Thus every common label is in the large-deficit
prefix. For $i\le b+T\le6b$ its assigned reservation is
$$
 \max(b+i,\lceil iu/\beta\rceil)=b+i,
 \qquad iu/\beta\le iD/M\le i+i/6\le i+b .
$$
The first $b+T$ reservations therefore belong to common labels in
both cases. They have the smallest partner due dates: their reserved
dates are earlier and their deadline is minimal. Their partners take
the first $b+T$ complementary slots. Hence every outer date through
$D+T$ is a reservation.

If at least $r-h+1$ outer reservations occur by then, canonical
reserved date number $M+r-h+1$ is at most $D+T$. Before block
reassignment its compressed deadline is $e_{2r-h+1}-D$.
At most $m+h-1$ reservations follow it. The backward recurrence on
sorted deadlines gives a reserved date at least its deadline minus
the number of later reservations. This contradicts (4). $\square$

### Two ways to exclude early reservations from density

For $T=W+A$, condition (4) with $h=0$ follows if
$$
 9A<m+44.                                                    \tag{5}
$$
Indeed, if $e_{2r+1}\le2D+3m+A-1$, density and (1) give
$$
 r\ge\frac{(2r+1)D}{2D+3m+A-1}+\frac29(m-1).
$$
The difference of $r$ and the first term is
$[r(3m+A-1)-D]/(2D+3m+A-1)$. If its numerator is negative the
inequality is already impossible. Otherwise the difference is at
most $(3m+A-8)/14<2(m-1)/9$ by (5) and $D\ge7r$.

For $1\le A\le r$ and $s=r$, condition (4) with $h=A$ follows if
$$
 88A<29m+79.                                                 \tag{6}
$$
Otherwise, writing $B=2D+3m+2A-1$, the first $r$ exceptions contribute
at least $r/2$, the next $r-A+1$ at least $(r-A+1)D/B$, and the last
$m+A-1$ at least $2(m+A-1)/9$. But
$$
 \frac r2+(r-A+1)\frac{D}{B}+\frac29(m+A-1)
 \ge r+\frac{29m-88A+79}{252}>r.
$$
Here we used $D/B\ge1/2-(3m+2A-1)/(4D)$ and $D\ge7r$.

These are uniform sufficient tests. The actual rank inequality (4)
can be checked directly even when (5) or (6) does not apply, and (4)
with $h=A$ is usable also when $s<r$.

In particular $T=W,h=0$ always satisfy (3)–(5), so the original
properties $E(D+W)\le r$ and every outer second date strictly after
$D$ hold for every compressed mixed instance considered here.

## 3. Inserting a row at D or before D

In the large-count case, insert a length-$D$ row immediately after
compressed day $C$, for any integer $0\le C\le D$. The expanded base
ends on day $H=3D+W$. Each old date after $C$ moves later by $D$.
For the middle labels, give their first visits in the inserted row,
their second visits on $H+j$ ($1\le j\le r$), and their third
visits on $H+k+j$, in the same order. Between those two tail rounds,
finish the outer labels in increasing deadline order.

Every outer first wait and return gap of its first two visits grows
by at most $D$, so (2) and the compressed schedule suffice. Its
second visit is strictly after $2D$ (Section 2 and $C\le D$).
The $j$th outer final gap is thus at most $D+W+r+j$. For $j\le r$
this is at most $2D$ since $W<5r$ and $D\ge7r$. For $j\ge r$,
$$
 e_{r+j}\ge(r+j)D/r\ge D+W+r+j,
$$
by the density of the first $r+j$ exceptional labels and
$j(D/r-1)\ge6r>W+r$. The last gap for a middle label is $k<D$.
Only the inserted dates of common and middle labels remain to be
chosen.

### 3.1 Fixed cut: near-2D short exceptions with spare columns

Suppose (3)–(4) hold for $T=W+A,h=0$, and for every short label
$$
               2D-e_j\le r-j\qquad (1\le j\le s).            \tag{7}
$$
Use $C=D$. As in the original lift, insert common label $i$ at column
$p_i=\max(i,b_i-D)\le a_i$. The $p_i$ are strictly increasing.
For $i\le T$, the bound $E(D+i)\le r$ gives at least $M+i$
common dates by $D+i$, hence $b_i\le D+i$ and $p_i=i$.
The $r$ vacancies $x_1<\cdots<x_r$ therefore satisfy
$$
             W+A+j\le x_j\le D-r+j .                         \tag{8}
$$
Give middle label $j$ its first visit at $D+x_j$. For a short label,
(7)–(8) give $D+x_j\le e_j$. For other labels the first wait is at
most $2D$. The second wait is at most $2D-A\le e_j$ in both cases.
Common gaps meet $D$ by the same argument as the original lift.

An explicit sufficient range for (3)–(4) is
$$
 A\le\min\left(D-2r-2m,\ 2m,\ \left\lfloor\frac{m+43}{9}\right\rfloor\right).
                                                               \tag{9}
$$
Indeed $W+A\le4m\le5\lceil4m/5\rceil$, and (5) holds. A simpler
but stronger version of (7) is $s+A\le r$.

### 3.2 Shifted cut: spending early-reservation slack

Suppose $1\le A\le r$ and (3)–(4) hold for $T=W+A,h=A$. In
particular $E(D+W+A)\le r-A$. Insert the row after $C=D-A$.
We now show how to fill all first $W+2A$ inserted columns with
common labels, without assuming (7).

There are at least $A$ common second dates through $D$: all $M$
first dates occur by $D$ and $E(D)\le r-A$. There are at most
$r$ such second dates, and their rank-matched first dates occur by
$C$, since at least $M-A\ge r$ common first dates occur by $C$.
In particular a common label whose old first date exceeds $C$ cannot
have its old second date by $D$.

Fill the first $A$ inserted columns as follows:

* A common label with $a_i>C$ takes column $a_i-C$. Its new visits
  are $a_i,a_i+D,b_i+D$.
* A common label with $C<b_i\le D$ takes column $b_i-C$. Its new
  visits are $a_i,b_i,b_i+D$.
* Fill the remaining early columns with distinct common labels whose
  old second date is at most $C$. There are enough, because there
  are at least $A$ common second dates through $D$. For these
  labels the new third date is at most $D$.

The first two sets of columns are disjoint, being distinct old dates
in $(C,D]$. The labels are also disjoint by the rank observation
above. These placements have first waits and return gaps at most $D$.
Exactly $A$ common labels have been handled.

For the remaining $M-A$ common labels in increasing original rank,
let $i$ be the original index and $j$ the new rank. Choose
$$
                   p_i=\max(A+j,b_i-C).
$$
All these labels have $a_i\le C$. The choices are strictly increasing,
are after $A$, and satisfy $p_i\le a_i+A\le D$ since $j\le i\le a_i$
and $b_i-a_i\le D$. If $b_i\le C$, the inserted visit is the third
and its gap from $b_i$ is at most $D$. Otherwise the inserted visit
splits the old gap and both new gaps are at most $D$, by
$b_i-C\le p_i\le a_i+A$.

For each $1\le j\le W+A$, at least $M+j+A$ common dates occur through
$D+j$, because $E(D+j)\le r-A$. At least $j+A$ are second dates;
removing the $A$ handled common labels leaves at least $j$ such
second dates. Thus the remaining common label of rank $j$ has
$b_i\le D+j$ and takes column $A+j$. (There are enough remaining
common labels because $W+A\le D-2r\le M-A$.)
Hence the vacancies satisfy
$$
                   x_j\ge W+2A+j .                           \tag{10}
$$
Give middle label $j$ its first visit at $D-A+x_j$. This is at most
$2D-A\le e_j$. Its next wait is
$2D+W+A+j-x_j\le2D-A\le e_j$ by (10).
This proves the shifted lift. $\square$

For $s=r$, an explicit sufficient range, using (6), is
$$
 1\le A\le\min(r,D-2r-2m,2m),\qquad 88A<29m+79.               \tag{11}
$$
No restriction on the individual ranks of short deadlines is needed
in (11). In particular $A=1$ always works when $s=r$: $m\ge1$,
$D-2r-2m\ge1$ by (1), and $88<29m+79$. When $s<r$, $A=1$
always satisfies (7) and (9). This proves the large-count part of
the stated theorem.

## 4. At most twice as many exceptions as vacancies

When $r<k\le2r$, no two-visit solver is needed. A sufficient range is
$$
                       A+r\le D,\qquad 2A+s\le D.             \tag{12}
$$
Reserve the $r$ columns $x_j=A+j$ of three rows of width $D$, and
use all remaining columns for fixed common triples. In reserved
column $x_j$, put outer label $r+j$ in rows one and three (if it
exists), and put middle label $j$ in row two. Delete the absent outer
visits after constructing the padded calendar. Following day $3D$
use the same tail order as in Section 3 with $W=0$.
For a short middle label, the first wait is $D+A+j\le2D-A\le e_j$
by (12). For a long middle label, it is at most $2D$.
The second wait is $2D-A$, the final wait is $k\le2r$.
Outer labels have a first wait at most $D$, second wait exactly $2D$,
and third wait at most $D+2r\le2D$. Deleting dummy dates cannot
increase waits. For $A\le1$, (12) is automatic under $D\ge7r$.
This finishes the proof of the theorem, including the restoration
of deleted labels. $\square$

## 5. Exact matching and obstructions to the one-middle-visit template

For a fixed compressed word and rank-matched common dates, a fixed
cut $0\le C\le D$, and a fixed permutation of the middle tail order,
the one-inserted-visit template is feasible exactly when the following
integer intervals admit distinct column representatives. All intervals
are intersected with $[1,D]$. For a common label the interval is
$$
 I_i(C)=\begin{cases}
 [1,b_i+D-C], & b_i\le C,\\
 [b_i-C,a_i+D-C], & a_i\le C<b_i,\\
 [a_i-C,D-C], & C<a_i.
 \end{cases}                                                  \tag{13}
$$
For the middle label of deadline $e$ with tail rank $j$, it is
$$
                      [H+j-C-e,e-C].                         \tag{14}
$$
These bounds are exactly the first-wait and adjacent-gap constraints
for the respective three dates. The last middle gap and the outer
gaps have already been proved valid, independently of the cut and
middle permutation. In the small-count case, use only (14) with
$C=D,H=3D$ and choose the remaining columns for the common labels.

Sort the intervals by their left endpoint; scan columns in increasing
order, always choosing the available interval of smallest right
endpoint (idle if none are available). A missed right endpoint, an
empty interval, or an unmatched interval at the end is an exact
negative result for this matching problem. To see completeness, in
any feasible matching exchange the chosen interval with the interval
on the current column: the latter is available, and has at least as
large a right endpoint, so it can take the chosen interval's later
column. The same exchange works if the current column was idle.
Repeat to agree with the greedy matching. Thus this test is not a
heuristic failure of the original earliest-column choice.

There are three distinct obstructions.

**Empty windows.** For $D=14,r=2$ and exceptions
$(18,41,48,48,48)$ the density is at most one and the list is reduced.
Here $H=44$. Deadline 18 cannot have its first visit by 18 and second
visit on or after 45, regardless of the cut or tail order. This is
not a counterexample to three visits: use fixed common columns
$3,\ldots,14$, and for the five exceptions respectively use triples
$(1,2,15),(16,29,30),(43,44,45),(46,47,49),(48,50,51)$.

**Failure of the fixed cut.** For $D=21,r=3$ and exceptions
$(35,41,41,42,72,72,72)$, the canonical compressed day 21 belongs to
an outer label. Therefore no common interval at $C=D$ can contain
column $D$, and no middle interval can contain it either since all
three middle deadlines are less than $2D$. No fixed-cut assignment
works, even with a reordered middle tail. The exact matching test
finds a witness at an earlier cut, and an independent fixed-common-
column search also finds a full witness (see the replay output).

**Nonempty windows but no cut or tail order works.** Set $D=28,r=4$
and take four short exceptions $44,44,45,45$ and five exceptions
of deadline $96$. The original density is
$$
 \frac{24}{28}+\frac2{44}+\frac2{45}+\frac5{96}<1.
$$
No label can be removed by the initial deletion rule. Here $m=1$,
$W=2$, $H=86$. All four inequalities $2e_j\ge H+j$ hold, so the
individual middle intervals at $C=D$ are nonempty. But the two
44-labels must take tail second visits on days 87 and 88 (both
seconds must be at most 88). The two 45-labels must take days 89
and 90. Their four first visits would have to be distinct days in
$\{43,44,45\}$, which is impossible. This obstruction does not depend
on the common placement, cut, or middle permutation, or even on the
compressed word. Nevertheless, use fixed columns 1–4 for the short
labels and 5–28 for the common labels in all three rows. Follow day
84 by three identical rounds of the five long labels. This gives a
valid full schedule through day 99.

The last example shows that even solving the exact inserted-row
matching problem for every cut and reordering the middle tail cannot
complete the general mixed theorem. Some short labels must be
allowed two or more visits before the end of the expanded base, or
some long labels must be moved into a different role. This is the
point at which the paths-of-pairs mechanism can be useful: it moves
visits between calendar rows rather than just moving insertion
columns. Equation (2) alone cannot settle this missing step.

## 6. Reproduction and scope of the checks

From the repository root:

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_mixed_middle_row.py \
  --boundary 30 --exhaustive --trials 12000 --tight-trials 6000
~~~

The script imports the existing two-visit constructor, checks (2)
with exact rational arithmetic, replays the proved layouts, and also
checks exact interval matching at the fixed cut and, on nonempty
matching failures, at every earlier cut with the sorted tail order.
For nonempty failures with $r\le6$ it additionally searches middle
tail permutations at the original cut. It verifies every returned
full schedule by checking label counts, compact calendar length,
first waits, and all return gaps. It checks the explicit all-cut,
all-permutation obstruction separately, including its positive full
schedule. The first two obstructions also have independently found
fixed-column witnesses from exact triple-cover search.

Results of the run (counts of profiles, not unique profiles across
modes; the random attempt counts include rejected infeasible inputs):

| Mode | Profiles | Three rounds | Fixed-cut interval success | Rescued by an earlier cut | Empty intervals | Nonempty, all cuts fail (sorted tail) |
|---|---:|---:|---:|---:|---:|---:|
| Boundary, $r\le30$ | 5,646 | 1,709 | 3,934 | 0 | 3 | 0 |
| Exhaustive, $(D,r)=(7,1),(8,1),(14,2),(15,2)$ | 85,601 | 311 | 64,071 | 0 | 21,219 | 0 |
| Wide random, 12,000 attempts | 8,358 | 2,144 | 1,427 | 14 | 4,773 | 0 |
| Mild random, 12,000 attempts | 8,345 | 2,154 | 6,092 | 99 | 0 | 0 |
| Tight-window random, 6,000 attempts | 2,322 | 0 | 1,415 | 477 | 0 | 430 |

The exhaustive loop covers all sorted reduced lists with at least one
short and one strictly longer-than-$2D$ exception, at most $r$ short
exceptions, and density at most one, at the indicated four pairs.
The tight-window generator deliberately targets $2e_j\ge H+j$ with
small slack; it exposes failures missed by the wide and mild random
generators. The table counts the sorted-tail interval experiments,
not additional permutation successes. Analytic sufficient-condition
successes can overlap interval successes; the script replays both.

These experiments are separate from the proofs. They do not establish
schedulability or nonschedulability of arbitrary mixed instances for
which no constructor was returned. In particular the 430 tight-window
failures are failures of the fixed compressed calendar with the sorted
tail over all insertion cuts, not failures of the general scheduling
problem.

Across the five modes there were 110,272 profiles (plus the three
explicit obstruction regressions). All 20,141 profiles satisfying
the stated one-below-$2D$ theorem were covered by the analytic
construction or three rounds, including 1,551 with exactly $r$ short
exceptions. No assertion or independent replay failed.
