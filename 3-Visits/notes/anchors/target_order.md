# Sorting three equally spaced targets

[Middle anchors](README.md) · [One extra day](../fixed_count/upper_deadline.md) · [Exact pairs](tight_pairs.md) · [Constructors](../../scripts/anchors/check_target_families.py) · [Order search](../../scripts/anchors/check_target_order.cpp)

**Open question.** For each task of deadline $d_i$ choose a real
$x_i$ in $[1-d_i,d_i]$. Can we always get a three-visit schedule at
density at most one by sorting the $3n$ targets
$$
                      x_i,\quad x_i+d_i,\quad x_i+2d_i
$$
and assigning their **ranks** as the physical visits? Ties may be
resolved individually. In the strict version all targets must be
distinct. The middle target lies in $[1,2d_i]$. The first target can
be negative. Every physical day is positive.

The answer to the strict question is yes for maximum deadline
$n+1$ or less. We give an explicit construction and also allow some
arbitrarily large deadlines under specified count conditions. These
are statements about a particular way to obtain schedules. The
underlying feasibility for maximum at most $n+2$ is already
[known](../fixed_count/maximum_plus_two.md).

## 1. How early the first target may have to be

For every $n\ge4$ consider
$$
      A:n-1,\qquad B_1,\ldots,B_{n-2}:n,\qquad C:n+2 .
$$
Its density is $1-(n-4)/(n(n-1)(n+2))$. The [fixed-count
note](../fixed_count/fixed_count_threshold.md) gives a calendar.
In fact **every** compact legal calendar gives $A$ the dates
$1,2,n+1$ and starts $C$ on $n+2$.

To see this, call $A,B_1,\ldots,B_{n-2}$ the short tasks. No short
task can finish by day $n$, since all $n-1$ must start by then.
Thus each window
$$
                       W_p=(p,p+n],\qquad 0\le p\le n
$$
contains every short task. If a window contains $C$ it has just
one date of each task. In two consecutive such windows the date of
$A$ must be identical. Otherwise it would move from the deleted
date to the added date, a gap of $n$.

Let $x$ be the first day of $C$. If $x\le n$, the common date of
$A$ in $W_0,\ldots,W_{x-1}$ lies in $[x,n]$ and differs from $x$.
Since it is at most $n-1$, we have $x\le n-2$. Hence $C$ returns
by $x+n+2\le2n$. Both $W_0$ and $W_n$ are permutations of the
tasks, and so is the last row of length $n$. Across each row
boundary $A$ must move left, while every $B$ can only stay or
move left. If $A$ starts a transition in column $r$, $C$ must
be to its left, since otherwise the first $r-1$ places remain
filled by the same $B$ tasks. After the transition those $r-2$
tasks and $A$ fill the first $r-1$ places, so $C$ is to its
right. This cannot happen twice in succession.

If $x=n+1$ the common date of $A$ in $W_1,\ldots,W_n$ would be
$n+1$, already taken. Thus $x=n+2$. The common date in
$W_2,\ldots,W_n$ is now $n+1$. It must be the last visit of $A$,
since another visit would be needed in $W_n$ otherwise. The first
two dates are outside $W_2$, so are 1 and 2, proving the assertion.

Consequently any target order with $x_C\le n+2$ must satisfy
$$
                x_A+2(n-1)\le x_C\le n+2,\qquad x_A\le4-n.
$$
This rules out even a fixed lower bound on all first targets,
including zero. The bound is attained. Take $x_A=4-n$,
$x_C=n+2$ and the $B$ starts in increasing order strictly between
$n-1/2$ and $n$. Put the last $A$ before the first $C$ at their
tie. For a strict order decrease $x_A$ by $1/2$.

### Arbitrarily long remaining deadlines

The strict construction just given also works when $n\ge3$,
$d_A=n-1$, all $d_{B_j}\ge n$ in increasing order, and
$d_C\ge\max(n+2,d_{B_{n-2}})$. Set $x_C=n+2$ as before.
There is no density assumption here. The first $n+2$ labels are
$A,A,B_1,\ldots,B_{n-2},A,C$. Both subsequent lists of the
$B$ tasks are in index order, and each $C$ follows the entire
corresponding list.

If a third $B$ target precedes the second target of $B_j$, then
$d_{B_j}\ge2n$ by the choice of starts. So the first return
of $B_j$ fits even with up to $n-3$ intervening third targets
in addition to the usual gap of $n$. Its second return takes
at most $n-1$ days by comparing ranks $n+2+j$ and $2n+j+1$.
The last $C$ is on day $3n$, with the second on or after $2n+1$.
When $d_C\ge2n-3$, the first return of $C$ fits even on day
$3n-1$. Otherwise the second target of $C$ precedes every third
$B$ target, so it takes day $2n+1$.

## 2. A strict construction with groups of deadline n+1

Suppose the short tasks $A_1,\ldots,A_r$ have deadlines $n-h_i$
with $h_1\ge\cdots\ge h_r>0$. Write
$$
               p_i=1+i+\sum_{j\le i}h_j,\qquad p=p_r .
$$
Assume $2h_1+1\le n$ and $p_i\le n-h_i$ for $i\ge2$.
Take one task $Z$ and disjoint groups $G_i$ of $h_i$ tasks
each, all of deadline $n+1$. The other $n-p$ tasks, called
extras, may have **any** deadlines at least $n$. These assumptions
suffice without a density test.

Use the following first targets. Each open interval is filled
with distinct increasing values, breaking equal deadlines
arbitrarily.

| Task | First target |
| --- | --- |
| $A_1$ | $p_1-(n-h_1)$ |
| $A_i,\ i\ge2$ | $p_i$ |
| $Z$ | $n+1$ |
| $G_i$ | $(p_i-2,p_i-2+1/3)$ |
| extras in deadline order | $(p+1/2,p+1)$ |

All the starts lie in the specified ranges. The first start
of $A_1$ is at most 1 by hypothesis. Its next targets are
$p_1,n+2$. For $i\ge2$ the second and third targets of $A_i$
are
$$
           n+p_{i-1}+1,\qquad 2n+p_{i-1}+1-h_i .
$$
Each group $G_i$ has its second targets just above $n+p_i-1$
and its third targets just above $2n+p_i$. All targets are
distinct. In particular extras have different fractional parts
from those of all other tasks, and their own fractional parts
are strictly increasing.

The first $n$ physical days and the next $p$ therefore read
$$
\begin{array}{l}
  A_1\ G_1\ A_1\ G_2\ A_2\ \cdots\ G_r\ A_r\ \text{extras}\\
  Z\ A_1\ G_1\ A_2\ G_2\ \cdots\ A_r\ G_r .
\end{array}
$$
For $r=1$ these are $A_1 G_1 A_1$ followed by the extras, then
$Z A_1 G_1$. These ranks give the first waits and first returns
of the short tasks and groups, with $A_1$ already complete.
More explicitly, $A_1$ takes days $1,h_1+2,n+2$, each further
$A_i$ moves $h_i$ places left, and the group members move one
place right.

Ignore the extras momentarily. The remaining target order is
$$
              Z\ A_2\ G_1\ A_3\ G_2\ \cdots\ A_r\ G_{r-1}\ G_r\ Z .
$$
Indeed the second $Z$ has target $2n+2$, and each $A_i$ in
this line precedes $G_{i-1}$ and follows $G_{i-2}$ when present,
by $h_{i-1}\ge h_i$. The last $Z$ has target $3n+3$.
This line starts with $Z G_1$ if $r=1$.
The first $p-1$ targets on this line are the second $Z$ and
all the remaining visits other than the last $Z$. Only second
targets of extras can precede any of these $p-1$; every third
target of an extra exceeds $2n+p+1/2$.

For the latest possible ranks of these $p-1$ visits put all
$n-p$ extra seconds ahead of them. They then start at day
$2n+1$. Compared with the previous line starting at $n+1$,
$A_1$ has disappeared and each $A_i$ for $i\ge2$ passes
$G_{i-1}$. Thus it moves left by $1+h_{i-1}\ge h_i$ and no
group member moves right. This proves the required gap upper
bounds even when fewer extra seconds precede a visit.
The first return of $Z$ takes at most $n$ days. Between its
second and third targets each extra occurs at most once. Indeed
its first target $x<n+1$ and $x+d>2n+2$ imply $x+2d>3n+3$.
Hence the last wait of $Z$ is at most $(p-1)+(n-p)=n-1$.

It remains to check the extras. Among the last line's $p$
targets the $k$-th is at least $2n+k$. For a group $G_i$
even its last rank in this line is at most $p_i$. For $A_2$
use $p_1+1-h_2\ge3$, and for $A_i$ with $i>2$ its rank is
$p_{i-2}+1\le p_{i-1}+1-h_i$. Both $Z$ targets also fit.
Consider an extra of deadline $n+g$, first target $x<n$.
Both later lists of extras retain the same order. Unless a third
extra target precedes this second target, the first return takes
at most
$$
                 n+\max(0,\lfloor x+g-n\rfloor)\le n+g
$$
days by the target bound on the last line. If a third extra
target precedes this second target then $g\ge n$, since starts
differ by less than one. Its wait is at most $2n$, counting the
$p$ visits of the second line, at most $p$ on the last line and
at most $2(n-p)$ extra visits. The second return always takes
at most $n$ days by comparing rank at least $n+p+j$ for extra
$j$ with rank at most $2n+p+j$. This proves the construction.

### Consequences

At density at most one and maximum deadline at most $n+1$ the
[one-extra-day argument](../fixed_count/upper_deadline.md#short-tasks-in-round-one)
supplies exactly the required number of long tasks and the
inequalities on $h_1,p_i$, except possibly with only two deadline
values. For clarity, the group requirement follows from
$$
  \#\{d=n+1\}\ \ge\ \sum_i h_i+\sum_i h_i(h_i+1)/(n-h_i)>\sum_i h_i .
$$
The cited argument shows that failure of a first-position bound
forces just two deadlines.

For at most two deadlines use a separate evenly spaced clock
for each class, visiting its $m$ tasks in cyclic order at multiples
of $d/m$. Displace one clock backwards by a sufficiently small
positive amount to remove ties, keeping the first event positive.
Each interval of length $d$ open on the left and closed on the
right contains at most $m+\lceil d m'/d'\rceil\le d$ events
by density, and similarly for the other deadline. The first
wait also fits by counting events through $d$. Keep the first
three visits of every label. Their target gaps are the individual
deadlines, as required.

## 3. A finite test for the order question

For a word of labels impose $1-d_i\le x_i\le d_i$.
If target $x_i+k d_i$ precedes $x_j+h d_j$ in the word, require
$$
                  x_j-x_i\ge k d_i-h d_j+\epsilon .
$$
Adjacent events suffice. In the weak case use $\epsilon=0$.
In the strict case one can use $\epsilon=1/(n+1)$. Indeed,
in the difference graph with one additional origin vertex,
feasibility is equivalent to absence of a positive cycle.
If any positive separation works, each simple cycle using
a strict edge has total at most $-1$ at separation zero by
integrality, and uses at most $n+1$ strict edges. This proves
the stated uniform separation. Longest paths from the origin
give coordinates once there is no positive cycle.

The [C++ search](../../scripts/anchors/check_target_order.cpp)
builds the physical word forward. It updates the longest-path
bounds after each adjacent edge. An edge $i\to j$ of weight
$w$ is impossible if the best return path has weight greater
than $-w$. Otherwise a longest path can use the new edge at
most once after deleting cycles. The code also checks the
last event against each unfinished label's next target, and
counts future visits due by each physical date using the
current last visits. Equal-deadline labels may be put in the same
order at each visit number by sorting the starts. For ties,
match equal ranks of the three columns. Sorting preserves
both the gap bounds and the strict chronological order within
each task. The search checks every reported witness afresh
using its coordinates and the physical word.

### Reproduction

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/anchors/check_target_families.py --limit 30 --trials 20000
c++ -O3 -std=c++17 3-Visits/scripts/anchors/check_target_order.cpp -o /tmp/target-order
/tmp/target-order word strict 4 5 5 5 7
/tmp/target-order all 9 strict
/tmp/target-order frontier 11 strict
~~~

**Finite results.** The first command checks all 48,450 nonempty
sorted lists through $n=30$ with maximum at most $n+1$ and
density at most one. There are 47,311 uses of the grouped
construction and 1,139 lists with at most two deadlines.
It also checks the sharp example for $4\le n\le150$ and
20,000 seeded examples apiece with arbitrary extra deadlines
and with one unit deficit.

The strict order search succeeds on **every** sorted list
with $2\le n\le9$, $2\le d_i\le3n-3$ and density at most one,
10,824,566 lists in total. There is no node cutoff. The command
with `frontier` checks only the componentwise minimal lists in
the same deadline box. Extending one of its words to larger
deadlines is valid for ordinary scheduling. Its target order
may change, so this does not establish the order question on
the larger deadlines.
On this frontier the strict search also succeeds for $n=10$
(355,945 lists) and $n=11$ (2,555,955 lists).
