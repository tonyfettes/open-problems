# Why reserving a bounded number of arbitrary tasks cannot suffice

[Counterexamples](README.md) · [Prefix scaling](../density_bounds/prefix_scale.md) · [Independent tests](../../scripts/counterexamples/check_window_split.py)

All the examples here **have schedules**. They separate different ways
of proving feasibility by reserving dates. They do not disprove
density one.

Choose a nonempty proper subset of $s$ labels, reserve all three
visits of each chosen label on any legal dates, and write
$$
 W_d=\max_{t\ge0}\#\{\text{reservations in }(t,t+d]\},\qquad
 f(d)=d-W_d .
$$
The initial interval is included, and idle days are allowed. If the
other tasks can be scheduled with the **uniform** virtual deadlines
$f(d)$, they can be run on the free dates in order. We call this a
window split. A sufficient test for using minimality at density one
is $f(d)>0$ for each remaining task and $\sum 1/f(d)\le1$.

**Analytic results.**

* With $m$ tasks of deadline $2m$ and $m+1$ of deadline $2m+2$, the
  minimum size of a window split is **exactly $m$**. This holds
  even with an exact scheduler for the virtual instance, allowing
  density above one. The first subset need not be a sorted prefix.
* The density test still requires $(1/2-o(1))n$ reserved tasks on
  a family with unboundedly many distinct deadlines.
* On a different family every sorted prefix leaving at least two
  tasks fails the density test, yet a nonconsecutive choice of
  **four** tasks works. No smaller choice passes.

These statements concern the single bound $f(d)$ used for all three
waits. One can instead use the actual positions of the suffix visits,
or prove a joint construction. Even the [offset packet lemma](../offsets/offset_packet.md)
uses separate information about the beginning of the calendar.

## 1. Three facts about a reserved set

Suppose all $s$ reserved tasks have deadline at most $D$.

1. $W_D\ge s$, by first visits. If any deadline is strictly smaller
   than $D$, then $W_D\ge s+1$. Take its first visit $t$. If some
   task has already finished, the first $D$ days contain at least
   $s+2$ visits. Otherwise the task at $t$ returns by $t+D-1$.
   Every other label also occurs in $(t,t+D-1]$. Its previous
   date, if any, was at most $t-1$.
2. If $W_D=s$, the first three blocks of $D$ days repeat the
   same occupied columns. The first $D$ days have precisely $s$
   visits. Relative to the end of the first block, every task has
   another visit by the end of the second, and similarly for the
   third. The return columns of each label cannot increase. Nor
   can the number of occupied columns in any initial segment of a
   row increase, by applying $W_D=s$ to a window crossing the row
   boundary. Thus the columns repeat. In particular, for $0\le h<D$,
   $$
                         sh<D\ \Longrightarrow\ W_{D-h}\ge s.
   $$
   Average over starting columns of the repeated pattern. The
   average occupancy is $s-sh/D>s-1$.
3. If $D=a+2$ with $a=2m$ and $s\le m$, then $W_a\ge s$. Otherwise
   the first $D$ days have at most $s+1$ visits. No task has
   finished there since all must have started. For $t=0,2,\ldots,a-2$
   every label must then occur in $(t,t+D]$. Its first $a$ days
   have at most $s-1$ visits, so each pair $t+a+1,t+a+2$ contains a
   reservation. The disjoint pairs give at least $m$ visits in
   $(a,2a]$, a contradiction. With $D=a+1$ the same proof uses
   $t=0,1,\ldots,a-1$ and single days, giving $W_a\ge s$ for $s\le a$.

We will also use $W_{d-1}\ge W_d-1$. An instance on $N$ tasks with
all deadlines at most $N$ and one strictly smaller is infeasible.
First visits must occupy the first $N$ days, and second visits the
next $N$. The sum of the gaps is $N^2$, above the sum of the deadlines.

## 2. A sharp linear obstruction

Set $a=2m,\ B=a+2$, with $m\ge2$. Use
$$
                      (a^m,B^{m+1}),\qquad \rho=1,
$$
where exponents denote multiplicity. Reserve any $1\le s<m$ tasks.
Write $t=a-s$, so $t+1$ tasks remain. We have $W_a\ge s$ by
Section 1. If $W_B\ge s+1$, every virtual deadline is at most
$t+1$ and some are at most $t$. This is impossible.

The remaining case $W_B=s$ requires a pure set of deadline-$B$
tasks. Even the relaxed virtual vector
$$
                         (t^m,(t+2)^{m+1-s})
$$
is infeasible. Its density is $1+s/(t(t+2))$. To see why this
suffices here, apply the [exact two-class test](../few_classes/two_classes.md#exact-test)
with $A'=t\ge3$, $B'=t+2$, $N'=t+1$. Its early retirement
parameter $P$ is zero since $B'-N'=1$. At
$\ell=B'/\gcd(A',B')$, the necessary test reduces to
$A'(B'-(m+1-s))\ge B'm$, equivalent to density at most one.

Conversely, reserve the $m$ short tasks in three rounds on the even
columns of a period of length $a$. Every $B$-day window contains
at most $m+1$ reservations. The remaining $m+1$ tasks have a
round-robin schedule. This proves the exact minimum. A direct
calendar also uses the odd columns of a period of length $B$ for
the long tasks.

## 3. Growing numbers of deadline classes

Choose $h\ge1$, $P=h(h+1)/2$, $a=2m$, $B=a+2$ and
$$
 a\ge\max\{h+h(h+1)(h+2)/3,\ (P+1)(h+2),\ 2(h+P+2)\}.
$$
Replace the $m$ short tasks of Section 2 by
$$
            a-h,\ldots,a-1,\quad a^{m-h-P-1},\quad (a+1)^{P+1}.
$$
Keep $m+1$ copies of $B$. There are $h+3$ classes. The change in
density is
$$
            \frac{\sum_{j=1}^h j(j+1)/(a-j)-1}{a(a+1)}\le0
$$
by the first bound on $a$.

**Claim.** The density test requires at least $m-P-1$ reserved
tasks and works with $m$.

Suppose $s<m-P-1$. Some deadline at most $a$ remains. If
$W_B\ge s+1$, the same obstruction as in Section 2 applies.
Indeed $W_{a+1}\ge s$ and $W_{a-j}\ge s-j$ by Section 1.
If $W_B=s$, only longest tasks were chosen. With $t=a-s$,
an upper bound of $t$ on the virtual deadlines at or below $a$
and $t+1$ on those at $a+1$ gives a virtual density of at least
$$
              1+\frac{s}{t(t+2)}-\frac{P+1}{t(t+1)}.              \tag{1}
$$
For $s\ge P+2$ this exceeds one since $t>P$. Otherwise
$s(h+2)<B$, so the repeated-column bound in Section 1 gives
$f(a-j)\le t-j$. Improving (1) by the corresponding terms gives
$$
  1+\frac{s}{t(t+2)}+
        \frac{\sum_{j=1}^h j(j+1)/(t-j)-1}{t(t+1)}>1 .
$$
Even for $s=1$ the $j=1$ term suffices since $2/(t-1)>1/(t+2)$.
This part excludes a **density test**, without assuming a converse
to density one.

For the upper bound, reserve all $m$ tasks below $B$. With these
deadlines in increasing order let $g_i=B-d_i$ and
$c_i=1+\sum_{j=1}^i g_j$ starting at $c_0=1$.
We have $c_m=B-2$ and $c_i\le B-g_i$. Indeed when $g_i>2$
the next deficit is at least $g_i-2$, and otherwise the last
column already suffices. Use the [exact-pair chain](../anchors/tight_pairs.md#one-more-day-than-tasks)
on these $m+1$ columns. Give the first task dates
$c_0,c_1,B+c_0$. For $2\le i\le m$ use
$$
                          c_i,\quad B+c_{i-1},\quad 2B+c_{i-2}.
$$
The return gaps in the latter triples are $B-g_i,B-g_{i-1}$.
These reservations use at most $m+1$ positions per $B$ days.
Give all other columns to the long tasks. This proves the claim,
and $P=O(h^2)=o(m)$ as $h$ grows.

## 4. A sorted-prefix obstruction with a four-task escape

Let $a=2m+1$ with $m\ge3$, and consider
$$
             (a^m,(a+1)^{m+1},2a),\qquad \rho=1 .
$$
Call the last task $Z$. First reserve any $s<a$ core tasks, excluding
$Z$. If a deadline-$a$ task is chosen, $W_{a+1}\ge s+1$ and
$W_a\ge s$. All $a-s$ remaining core tasks have virtual deadlines
at most $a-s$, consuming the whole budget before counting $Z$.
In particular this excludes every nonempty sorted prefix that leaves
at least two labels.

For a pure choice of deadline-$(a+1)$ tasks, Section 1 gives
$W_a\ge s$. The residual density is at least
$$
                 \frac m{a-s}+\frac{m+1-s}{a+1-s}
                        +\frac1{2a-s}>1.
$$
After clearing the positive denominators the excess has numerator $ms$.

**Including $Z$ and at most two other labels cannot work.**
Write $s\in\{0,1,2\}$ for the number of reserved core labels here.
We claim $W_a\ge s+1$. This is immediate for $s=0$.
Otherwise suppose $W_a\le s$.

No visit of $Z$ can have every reserved core label both before and
after it. Indeed for such a date $y$ one preceding visit would be
at most $y-a$ by capacity. Its subsequent visit must be $y+1$,
by the bound $a+1$ on each core gap. Symmetrically another core
visit must be at $y-1$ by considering the following visits. This
puts three reservations on consecutive days, contradicting $W_a\le2$.

The first visit of $Z$ is by $2a$. If all $s$ core labels have
already started, none can have finished, since that would require
$s+3>2s$ reservations by $2a$. Hence its first visit comes before
some core first visit. The first $a+1$ days contain exactly $s+1$
reservations, one of each label, and both endpoints are occupied.
The first visit $y$ of $Z$ is at most 2. Indeed if $y>1$ then $s=2$
and $y$ is the middle of those three dates. The label at day 1
must return by $a+2$, but the fourth occupied date is at least $y+a$.

Consequently the second visit of $Z$ is after $a+1$ and by $2a+2$.
By then every label needs two visits and the capacity is at most
$2s+2$. No core label has finished, a contradiction. This proves
the claim. Thus all $a-s$ residual deadlines are at most $a-s$,
and an unreserved deadline-$a$ task has a strictly smaller one.

**Four suffice.** Use the following actual dates.

| Deadline | First | Second | Third |
| --- | ---: | ---: | ---: |
| $a$ | 1 | 2 | $a+2$ |
| $a+1$ | $a$ | $2a+1$ | $3a+1$ |
| $a+1$ | $a+1$ | $2a+2$ | $3a+2$ |
| $2a$ | $2a$ | $3a$ | $4a$ |

The dates occupy columns $1,2,a$ of four consecutive rows of
length $a$. Each $a$-day window has at most three reservations,
and each $(a+1)$-day window at most four. Run the $a-3$ others
on columns $3,\ldots,a-1$ of the first three rows. This proves
the exact minimum of four for the density test.

## 5. Independent finite checks

~~~sh
python3 -B 3-Visits/scripts/counterexamples/check_window_split.py --small 5 --calendars 250 --deficits 30
~~~

The [program](../../scripts/counterexamples/check_window_split.py)
checks the even small cases using an exact compact scheduler for the
remaining tasks and the odd cases using their virtual density. For
each subset type it enumerates possible integer window bounds,
allowing slack, and tests surviving bounds by chronological search
with **idle days permitted**. This search uses the actual deadlines
and the occupancy history, without the window lemmas or the
two-class formula. It is exhaustive since every outstanding visit
has a finite due date.

Through $m=5$ the run excluded 30 even and 45 odd choices,
considering 2,458 window bounds with 1,195 reservation searches
before caching. It also checked 249 even and 248 odd explicit
calendars. For $h=1,\ldots,30$ it checked 90 many-class schedules
and the arithmetic for 170,421 pure longest cuts. These tests are
separate from the proofs. An additional run with `--small 7 --calendars 50 --deficits 6` excluded 77 even and 75 odd choices using 5,273 window bounds and 2,453 reservation searches. The larger small-case search can use substantially more memory.
