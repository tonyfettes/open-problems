# Interleaving two prescribed visit orders

[Three visits](../../README.md) · [Moving a prefix](early_grid.md) · [Mixed reduction](second_visit_exchange.md) · [Implementation](../../scripts/mixed_horizon/check_word_merge.py)

**Results.** For two prescribed words on disjoint label sets,
a legal interleaving exists exactly when a finite implication
test succeeds. If it succeeds, one word can be made simultaneously
as early as possible at all of its positions. No density condition
is needed. Even at density one, however, fixing the triples and
pairs each to identical rounds can rule out **every** interleaving,
for every choice of both orders. Section 3 gives an infinite
family and a repair by finishing a single pair early.
With [three visits on both sides](../fixed_count/single_long.md#4-failure-of-two-cyclic-groups),
even choosing the partition freely may not suffice. Allowing a
retirement prefix on each side can still fail for every partition
by a deadline cut.

## 1. The implication test

Let the words $P,Q$ have lengths $n,m$ and one-based positions.
A word fixes only the order of its own labels. First check the
deadlines within each separate word. A violation cannot be fixed
by inserting more dates.

Write $X(i,j)$ for the assertion that $Q_j$ precedes $P_{i+1}$,
with $0\le i<n$, $1\le j\le m$. Treat assertions with $i\ge n$
or $j\le0$ as true and omit these conclusions from the propagation.
An occurrence at position $u$ with deadline $d$ gives the following
initial requirements if it is a first visit.

* In $Q$, require $X(d-u,u)$, since at most $d-u$ letters of
  $P$ can precede $Q_u$.
* In $P$, forbid $X(u-1,d-u+1)$ when $d-u+1\le m$.

Propagate the required assertions using these implications.

1. From $X(i,j)$ require $X(i+1,j)$ and $X(i,j-1)$.
2. For consecutive occurrences $s<t$ of one label of $P$ with
   deadline $d$, set $v=d-(t-s)$. From $X(t-1,j)$ require
   $X(s-1,j-v)$.
3. For consecutive occurrences $s<t$ of one label of $Q$ with
   deadline $d$, again set $v=d-(t-s)$. From $X(i,s)$ require
   $X(i+v,t)$.

The last two rules limit the number of intervening letters from
the other word to $v$. For example, in rule 3 if $Q_s$ precedes
$P_{i+1}$, then $Q_t$ has to precede $P_{i+v+1}$ when the latter
exists. Taking $i$ equal to the actual number of $P$ letters
before $Q_s$ proves sufficiency as well. A source beyond the
right boundary gives no further constraint.

Take the least closure. Meeting a forbidden assertion proves
failure. Otherwise let $y_i$ be the greatest $j$ required at
$i$, or zero. These values are nondecreasing. In order, place
each $P_{i+1}$ immediately after reaching $y_i$ letters of $Q$
and all its earlier $P$ letters. Append any remaining $Q$ letters.
The true assertions are exactly those propagated, so the word
is legal. Every interleaving has at least $y_i$ letters of $Q$
before $P_{i+1}$. This proves simultaneous minimality and the
test. A queue needs $O(nm+n+m)$ time and $O(nm+n+m)$ space,
since each assertion has a bounded number of implications. The
[implementation](../../scripts/mixed_horizon/check_word_merge.py)
keeps the maximum reached at each $i$ and applies rule 3 at
every newly reached level.

## 2. A bound along implication paths

A failed test has a path from a required to a forbidden assertion.
For $0<g<1$ put $\lambda=1-g$ and give $(i,j)$ value
$\lambda j-gi$. If the first rank of every $Q$ label is at most
$\lceil g d\rceil$ and its return gaps are at most $g d$, the
starting value is strictly below one and rule 3 cannot increase
it. Rule 1 can only decrease it. Rule 2 decreases it by
$\lambda d-(t-s)$, which may have either sign.

For example if every return in $P$ has $t-s\le\lambda d-\eta$
for $\eta>0$ and the first ranks exceed $\lambda d$ by at most
$H\ge0$, fewer than $H/\eta$ uses of rule 2 suffice on any
failure path. Indeed the forbidden endpoint for a first of
rank $u$ has value $1+\lambda d-u\ge1-H$. For $H=0$ there
can be no failure. These comparisons led to the
[early grid construction](early_grid.md), which instead gives
explicit physical dates for a whole range of mixed counts.

## 3. A failure for every pair of cyclic orders

Fix $r\ge3$ and put
$$
  W=4r,\qquad a=3r,\qquad b=2r+1,\qquad B=2W+2 .
$$
Use $2r$ tasks of deadline $W$, $r$ of deadline $W+1$ and $b$
of deadline $B$. Their density is exactly one, since
$$
                  \tfrac12+\frac r{4r+1}+\frac{2r+1}{8r+2}=1 .
$$
For $r\ge5$ one may also raise any one $B$ to $B+1$, giving
four classes and strict density slack.

At the mixed horizon the first $a$ tasks retain three visits,
the last $b$ retain two, and $T=3a+2b=13r+2$. Indeed the
retained bounds are below $T$ and even the smallest omitted
bound $2B+1$ is at least $T+b$.

Try making $P$ three copies of **any** permutation of the
triples and $Q$ two copies of **any** permutation of the pairs.
Let $\epsilon_j$ be zero or one according as the pair at first
rank $j$ has deadline $B$ or $B+1$. At most one value is one.
We start with the required assertion
$$
                       X(2a+1+\epsilon_b,b).
$$
Call a column $k$ short if $P_k$ has deadline $W$, $1\le k\le a$.
Select the first short column $k\ge2+\epsilon_b$. Advance the
first coordinate to $2a+k-1$ by rule 1. Twice applying rule 2
in this column costs $r$ each time in the second coordinate,
giving $X(k-1,1)$.

Whenever $X(k-1,j)$ is obtained for $1\le j\le r+1$, rule 3
gives $X(2a+k+\epsilon_j,j+b)$. Advance to the next short
column $k'\ge k+1+\epsilon_j$ in the third copy, and apply
rule 2 twice. This gives $X(k'-1,j+1)$. In all we need $r+2$
short columns. Of the $2r$ available, we can lose one at column
1 and at most one more from a nonzero $\epsilon$ (the indices
$b,1,\ldots,r+1$ are distinct). There are enough columns for
the stated ranges. We have forced at least $r+2$ letters of
$Q$ before a first-round $P$ letter, so the last first visit
of $P$ is after day $a+r+1=W+1$. This proves failure.

### A schedule with one early return

Give one pair days $1,2$. For the triples use columns
$3,\ldots,a+2$ in three rows of width $W$. For each $1\le i\le r$
use two more pairs at
$$
        (a+2+i,\ 2W+a+2+i),\qquad
        (W+a+2+i,\ 2W+a+2+r+i).
$$
The first waits are at most $2W+2$ and the gaps are $2W$ and
$W+r$. These dates fill the mixed calendar, so the omitted
visits can be restored. Both the triple order and the order
of the remaining pairs are arbitrary. Thus the obstruction
concerns only the simultaneous cyclic restriction.

## Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_word_merge.py --limit 120 --stride 5 --trials 10000
~~~

The [checker](../../scripts/mixed_horizon/check_word_merge.py) compares
the result with exhaustive interleaving in increasing order of
the $P$ positions. For two three-letter words each containing
both of two designated labels, it checks all 46,656 choices of
words and deadlines through six (14,332 feasible). It also tests
10,000 seeded random instances on two to four labels of demands
one to three. All comparisons agreed.

At the stated limit there are 234 profiles from Section 3.
Taking each permutation in forward or reverse order gives
936 cyclic failures and 936 successes after finishing one
pair early. The explicit schedules all passed, including full
restoration at every fifth profile starting at zero, 47 cases.
These checks sample the orders. The argument for all permutations
is analytic.
