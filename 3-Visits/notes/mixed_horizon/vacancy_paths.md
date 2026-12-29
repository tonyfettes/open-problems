# Exact vacancy paths and two fewer qualifying triples

[Variable jumps](slack_chains.md) · [Restoration](second_visit_exchange.md) · [Checks](../../scripts/mixed_horizon/check_vacancy_paths.py)

We study the [consecutive vacancies](slack_chains.md#4-several-consecutive-vacancies)
left by special triples. The first two visits of every ordinary
triple stay in a common column. We can assign the ordinary labels
to columns before moving their third visits to the right.

* **Two vacancies.** A subset-sum test is necessary and sufficient
  for arbitrary nonnegative integer slacks. The proof removes all
  path intersections while preserving the multiset of jumps.
* **Any number of vacancies.** There is an exact recursion, polynomial
  for bounded maximum slack. With the number of vacancies part of the
  input the specified movement is strongly NP-complete.
* **Mixed horizon.** Section 4 gives a density-one theorem at
  $T=3W+e$, $e\ge4$, $W\ge\max(52e,e^2)$. If at most $W-4$ tasks
  retain three visits, it suffices for the largest $e-2$ retained
  triple slacks to dominate $1,\ldots,e-2$. The theorem also applies
  with up to $W-1$ retained triples when there are no pairs.

## 1. Paths for one prescribed movement

Translate offsets so that columns $0,\ldots,D-1$ initially contain
ordinary labels and $D,\ldots,D+k-1$ are vacant. We want the first
$k$ positions vacant instead, keeping all other positions outside
this interval unchanged. Take $D\ge1$ and $k\ge1$. We may use the
largest $D$ available slacks, padding with zeros if necessary when
listing only the positive slacks. There must be at least $D$
ordinary labels in all. Moving a third visit from $x$ to $y$ costs
$y-x$ of its label's slack since the last wait is $W+y-x$.

Equivalently, find a bijection from $[0,D-1]$ to $[k,D+k-1]$ with
nonnegative jumps fitting the slacks after a permutation. Ignore
fixed points. The edges form vertex-disjoint increasing paths
from $0,\ldots,k-1$ to $D,\ldots,D+k-1$ in some order. A shared
start and end when $D<k$ makes a path of length zero. Conversely
fill all unused positions by fixed points. Thus the total jump
length must be $kD$.

## 2. Two paths

**Theorem.** Let $v_1,\ldots,v_D$ be the selected slacks, optionally
capped at $D+1$, and $R=\sum v_i$. Two vacancies can move left
by $D$ if and only if
$$
         R\ge 2D,\qquad
         D-1\le\sum_{i\in I}v_i\le R-D+1
         \quad\text{for some subset }I.                       \tag{1}
$$
Only a minimal subset reaching $D-1$ need be considered inside
a feasible subset, so with the cap a subset-sum table through
$2D-1$ suffices. This gives $O(D^2)$ arithmetic operations and
$O(D)$ space for the decision and a witness subset after selection.

Indeed the paths need lengths $D,D$ or $D+1,D-1$. This proves
necessity even with the cap. Conversely (1) gives two sums of at
least $D-1$ with total at least $2D$. If both reach $D$, give their
paths the same length $D$. Otherwise give the larger group the path
from $0$ to $D+1$ and the smaller the one from $1$ to $D$. In
either case trim the jumps within each group to the required total,
discarding zeros. We now have at most $D$ positive jumps, and the
following lemma finishes the proof.

### Removing intersections

**Lemma.** Two strictly increasing integer paths from $0,1$ to
$D,D+1$ in either order, using at most $D$ edges in total, can
be made disjoint by reordering their combined jump multiset.
An endpoint may also be the start of a path with no edges.

A collision means a vertex on both paths. At a collision we can
exchange the two suffixes, so any incoming jump can be paired with
either outgoing jump. No collision set changes in such an exchange.

**Push the last collision right.** Let the largest collision be
$t<D$. There is at least one incoming edge. Choose a shortest
incoming jump $a$. There are two different outgoing jumps, since
equal jumps would give a later collision. Pair $a$ with an outgoing
jump $b\ne a$ and interchange their order. This replaces the vertex
$t$ on that path by $t-a+b$.

If $b<a$, the new vertex lies strictly between $t-a$ and $t$.
The other path has no vertex there by minimality of $a$ (or it starts
at $t$). The collision is gone. If $b>a$, either the collision is
gone or the largest collision has increased. Hence in finitely many
steps we reduce the count or reach a collision at $D$.

**Move back from the endpoint.** A collision at $D$ has a unit
exit to $D+1$. The two paths together have at most $D+2$ vertex
occurrences in $[0,D+1]$. Since there is a collision, some position
$h<D$ is unused. Maintain a collision $t>h$ with a unit exit,
initially $t=D$. In particular $h\ge2$ so both paths enter $t$.

If both incoming jumps are one, $t-1$ is another collision with
a unit exit. Continue there. Otherwise pair an incoming jump of
length at least two with the unit exit. Call this path $A$ and
the other $B$. Write the segment of $A$ as $p,t,t+1$ and put
$x=p+1<t$.

1. If $B$ misses $x$, replace $t$ on $A$ by $x$. The two jumps
   have interchanged and the collision count drops.
2. Suppose $B$ visits $x$ and has a jump greater than one between
   $x$ and $t$. Route the prefix of $A$ ending at $p$ to $t$
   using all these jumps of $B$ together with the unit jump,
   starting with a jump greater than one. Continue with the old
   suffix of $B$ from $t$. Route the prefix of $B$ ending at $x$
   directly to $t+1$ and then along the old suffix of $A$. The new
   direct jump is $t+1-x=t-p$. The first path avoids $x$, and
   the second skips the whole interval $(x,t]$. Thus a collision
   disappears without introducing one.
3. Otherwise $B$ visits every integer in $[x,t]$. Interchange the
   two jumps on $A$, replacing $t$ by $x$. The number of collisions
   stays the same, $x$ has a unit exit on $B$, and $h<x$ because
   $B$ occupied the entire interval. Continue at $x$.

In all continuing cases $t$ decreases strictly above the unused
position $h$. This phase therefore reduces the collision count.
Restart with the last collision until none remains. Each reduction
takes $O(D)$ local steps and there are at most $D+1$ reductions.
This proves the lemma.

For example take $D=4$ and slacks $(4,2,1,1)$. The paths
$(0,4)$ and $(1,2,4,5)$ meet at 4. The second case above gives
$(0,2,3,4)$ and $(1,5)$, using the same lengths. The earlier
[group test](slack_chains.md#4-several-consecutive-vacancies)
only certifies distance two here.

## 3. Three or more paths

**Capacity partition alone fails.** For $k=3,D=6$ take
$(5,5,5,1,1,1)$. Three groups of sum six exist. Total capacity
is tight, so all three jumps of five must be used. Their possible
sources are $0,1,2,3$. The three unit jumps must start among
$2,3,4,5$ to reach the target interval. The two labels at $0,1$
must jump five, occupying $5,6$. A unit jump from $4$ or $5$
is now impossible, yet neither source can jump five. Thus there
is no disjoint realization.

### Exact recursion

Keep the set of $k$ current tips, initially $0,\ldots,k-1$, and
the multiset of unused positive capacities among the $D$ selected
labels. Stop successfully at the tip set $D,\ldots,D+k-1$.
Otherwise let $x$ be the smallest tip, necessarily below $D$.
Try every unoccupied $y$ with $x<y\le D+k-1$ reachable by an unused
capacity. Replace $x$ by $y$ and remove the smallest capacity at
least $y-x$. Take the disjunction over these choices.

The smallest tip must advance. All forgotten vertices are smaller
than it, so only the current tips can block the move. If a solution
uses a larger label, exchanging it with the smallest adequate one
preserves every later bound. This proves exactness by induction.
If the largest capacity is $U$, reject $U<k$ by total length.
The tips span at most $U-1$ after each move because the minimum
increases. There are at most $(D+k)2^{U-1}$ tip sets and at most
$(D+1)^U$ capacity histograms. Memoization is polynomial for fixed
$U$.

### Hardness for variable block size

Use the standard strongly NP-complete
[3-Partition problem, Section 6.3.2](https://hardness.mit.edu/drafts/2023-03-13.pdf#page=170).
Take $3m$ integers $a_i$ of sum $mB$ with $B/4<a_i<B/2$.
Set $k=m$, $D=mB$, and give the $D$ columns the $3m$ positive
slacks $m a_i$ and $D-3m$ zeros. This construction has polynomial
size on unary inputs. Total capacity equals $kD$, so every jump
is forced to take its full length. Each path keeps its residue
modulo $m$ and must go from $i$ to $i+D$. Dividing its jumps by
$m$ gives a group of sum $B$, necessarily with three members.
Conversely any such partition gives disjoint paths by using one
residue per group. A permutation and its slack assignment are a
polynomial certificate. This proves strong NP-completeness for
this local movement problem. The reduction does not constrain
other calendars of a three-visit instance.

## 4. A mixed calendar with two fewer qualifying triples

**Theorem (analytic).** At density at most one let $W$ be the minimum
and $T=3W+e$ the mixed horizon. Suppose
$$
            e\ge4,\qquad W\ge\max(52e,e^2).
$$
Write $a,b,c$ for the numbers retaining three, two and one visits,
$p=W-a$, and $s_i$ for the retained triple deadlines minus $W$,
in increasing order. Assume either $p\ge4$ or $b=0,\ p\ge1$.
If $e-2$ triples qualify, meaning $a\ge e-2$ and
$$
                   s_{a-e+2+i}\ge i\quad(1\le i\le e-2),
$$
then the original instance is schedulable. Compare the
[one missing triple theorem](slack_chains.md#2-one-missing-qualifying-triple)
which uses $e-1$ qualifying triples with weaker width and count
conditions.

### Reductions

We use the [mixed counts and slack bounds](slack_chains.md#1-mixed-counts-and-slack)
with sorted pair and single deadlines $B_i,C_i$. In particular
$$
\begin{gathered}
 2b+c=3p+e,\qquad T+i-1\le2B_i,\quad 3B_i\le2T-2,\qquad
 2(T+i)-1\le3C_i,\quad C_i<T,\\
 \Delta=\sum_i\frac{s_i}{W+s_i}
 \ \ge\ \sum_i W/B_i+\sum_i W/C_i-p,\qquad
 \frac{s_i}{W+s_i}\le H=\frac{W+e-2}{3W+e-2}
 \le\frac13+\frac{2(e-2)}{9W}.                              \tag{2}
\end{gathered}
$$

By the [variable cut](mixed_tail.md) we may assume $p<12e$.
If fewer than $e$ slacks are positive, the minimum occurs more
than $W-13e\ge3W/4$ times, so [shifted guards](../common_deadline/shifted_guards.md)
applies. If $e-1$ triples qualify, the earlier theorem applies.

For $c<e$ we have $p\ge4$ and $2b>3p$, so $b\ge7$. Use the
[few-singles theorem](mixed_tail.md#few-singles) for $b\ge3e$
and the [shifted endpoint](mixed_tail.md#shifting-the-endpoint)
otherwise, with $e-2$ qualifying triples. Indeed $b\ge6$ and
$2(b-4)\le W-e+2$. If $c\ge e$ and $b\ge4$, use the
[split construction](extra_horizon.md#2-splitting-the-extra-dates-between-triples-and-pairs)
with $p,b\ge4$. Thus it suffices to handle $0\le b\le3$.

### Reserving two late dates

The last $e$ slacks dominate $\max(1,j-2)$ for $1\le j\le e$,
since at least $e$ are positive and $e-2$ qualify. Put these
triples on
$$
              (W+j-2,\ 2W+j-1,\ 3W+j).
$$
Put pairs on $(2i-1,2i)$ for $1\le i\le b$. The ordinary
columns are $p+e-1,\ldots,W-2$. These fit since $2b\le p+e-2$.
Row two has a vacancy at $W-1$, and row three has two at $W-1,W$.
Set
$$
      Y=\min(W,C_c-2W,C_{c-1}-2W+1),\qquad D=W-Y .
$$
By (2) and $3p+e\ge4b$, $Y\ge p+e$. We will move the two
third-row vacancies to $Y-1,Y$. Assign the last two singles
there and all other singles in order. Remaining third-row dates
are $2W+e-1+i$, $1\le i\le p-1$, with ranks $c-p-1+i$.
They fit since
$$
  2(T+c-p-1+i)-1-3(2W+e-1+i)=3p+e-4b+(p-i)\ge0.
$$
All earlier single dates fit. This works even for $p=1$.

If at least $D$ ordinary slacks are positive, place such labels
at $x=Y-1,\ldots,W-2$ and use
$$
                  (x,\ W+x+1,\ 2W+x+2).
$$
The row-two vacancy makes both moves possible at a cost of one
per gap. This includes $D=0$ with no moves.

Otherwise try the two-path theorem in row three only. All positive
ordinary slacks now fit among the top $D$. If the test fails, then
after discarding the largest ordinary slack the others sum to
less than $2D$. Indeed if they summed to at least $2D$, accumulate
slacks until reaching $D$. The overshoot is at most the largest
slack, leaving at least $D$ for the other group. This contradicts
(1), using uncapped slacks.

### Failure would violate density

Suppose both constructions failed. Put $x=D/W\in(0,1]$.
We have $C_{c-1}\le3W-D$. Use (2) with this bound on the
first $c-1$ singles and $3W+e-1$ on the last. Using
$W/B_i\ge1/2-(e-1)/(6W)$ gives
$$
 \Delta\ge \frac e3-\frac b6+
       \left(p+\frac{e-2b-1}{3}\right)\frac{x}{3-x}
       -\frac{11e}{18W}.                                     \tag{3}
$$

Since $e-1$ triples do not qualify and at least $e$ slacks are
positive, some $2\le t\le e-1$ has at most $e-1-t$ slacks at
least $t$. For $t=2$ all ordinary slacks are at most one. Fewer
than $D$ are positive, hence
$$
                  \Delta\le(e-3)H+3/W+x.                     \tag{4}
$$
For $t\ge3$ count the $e$ reserved triples and one largest ordinary
label together. The others contribute less than $2D/W$ by the
two-path test. Thus
$$
 \Delta\le(e-1-t)H+(t+2)(t-1)/W+2x
           \le(e-4)H+10/W+2x .                              \tag{5}
$$
The difference of the two polynomial numerators is
$(t-3)(t+4)$, and $t+4\le W/3$.

In comparing (3) with (4) or (5), the total error from replacing
$H$ by $1/3$, the explicit $1/W$ terms and the error in (3)
is bounded by
$$
       \frac{2e^2}{9W}+\frac{10}{W}+\frac{11e}{18W}
       \le\frac29+\frac{10}{208}+\frac{11}{936}<\frac3{10}.
$$
For $p\ge4$, the coefficient of $x/(3-x)$ in (3) is at least
three. Against (4) the margin before errors is at least $1-3/6$
since $3x/(3-x)\ge x$. Against (5) it is at least
$4/3-3/6-8/15=3/10$ since $3x/(3-x)-2x\ge-8/15$
by completing the square. For $b=0,p\ge1$ the coefficient is
at least two. Here $2x/(3-x)-x\ge-1/3$ and
$2x/(3-x)-2x\ge-1$ on $[0,1]$, giving margins at least $2/3$
and $1/3$ respectively. This contradicts failure. Finally
[restore the omitted visits](second_visit_exchange.md).

**Consequence for $e=4$.** For $W\ge400$ under the same count
condition, no qualification assumption is needed. After the reduction
to at least four positive slacks, a slack of two or more gives the two
qualifying triples. Otherwise the [adjacent-width theorem](adjacent_width.md)
applies. This still leaves other counts and smaller widths open here.

**Example.** Take
$(364^{90},368^{40},369^{230},732^3,800^{13})$. Its density is
$37674106781/37689069600$ and the mixed horizon is $1099$.
Here $p=4$, $e=7$ and the largest slack is five. The two holes
must move left by 292. Only 263 ordinary slacks are positive.
The two paths fit because the 223 fives and 40 fours easily
split into two groups of capacity at least 292 each.

## 5. Checks

Run from the repository root with Python 3.10 or later.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_vacancy_paths.py --size 7 --width 100 --trials 10000
~~~

* The recursion agrees with direct enumeration of bijections on
  25,736 instances with $1\le k\le4$, $1\le D\le7$ and all
  multisets of $D$ slacks in $[0,7]$. For two vacancies (1) agrees
  on all 6,434 inputs and constructs all 5,834 feasible movements.
  Of these, 548 fail the previous group test.
* A seeded loop removes collisions in 10,000 pairs of paths of
  distances through 100, checking the full jump multiset, and
  separately runs the subset construction on their capacities.
* The mixed tests audit 14,661 calendars at tight rank bounds,
  including 7,981 using both rows and 6,680 using the third row
  alone. These synthetic tests need not have density at most one.
  Three full inputs, including the example, check exact density,
  recompute the mixed horizon, and restore every omitted visit.

The finite checks support the constructions. The proofs do not
use these enumerations or a formalization of the new results.
