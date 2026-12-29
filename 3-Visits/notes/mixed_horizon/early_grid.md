# Advancing a prefix on the triple dates

[Three visits](../../README.md) · [Splitting off pairs](splitting_pairs.md) · [Constructors and checks](../../scripts/mixed_horizon/check_early_grid.py)

The [shorter-return property can fail for three visits](../fixed_count/single_long.md#4-failure-of-two-cyclic-groups),
even when the last gap is allowed to increase by one.

**Theorem (analytic).** At density at most one, take the
[mixed horizon](second_visit_exchange.md) $T$ of an instance
of minimum deadline $W$. Write $A_1\le\cdots\le A_a$ for the
deadlines of the tasks retaining three visits, and $G$ for the
density of the tasks retaining one or two visits, counting each
such label just once. Suppose
$$
       a\ge5,\qquad G\le1/2,\qquad a-(1-G)W\le1/2 .
$$
Then the original instance is schedulable if
$$
                  A_{a-1}\ge W+1,\qquad A_a\ge W+2.           \tag{1}
$$
There is no restriction on the number of triple deadlines.
With $h=\#\{i:A_i>W\}\ge1$, one can replace (1) by
$$
           2(a-(1-G)W)\le\min(1-2G,\ G(h-1)).                 \tag{2}
$$

For example, if all retained triples have deadlines $W,W+1$,
the following counts suffice without any extra assumptions on
the pairs or singles. Let $r=W-a$. Suppose $r\ge4$, $h\ge2$
and at least $W/2$ triples have deadline $W$. Then
$G\le g=(r+h/(W+1))/W$. Use $g$ in the proof instead of $G$.
With $\delta=h/(W+1)$ we have $g+\delta=(r+h)/W\le1/2$
and $g(h-1)\ge 4(h-1)/W\ge2\delta$. Thus (2) holds with that
choice of rate, including when the number of retained singles
is below $T-3W$ and the pair deadlines exceed $2W$.

## 1. Moving just the opening dates

Use two lists of labels $P,Q$ with demands three on $P$ and
one or two on $Q$. For now this need not be a mixed reduction.
Write $a=|P|$, sort $P$ by its deadlines $A_i\ge W$ and take
$0<g<1$, $\lambda=1-g$. For $Q$ assume
$$
  f_i=\lceil g d_i\rceil,\qquad \sum_{i\in Q}1/f_i\le1 .
$$
If all $f_i=|Q|$ and all labels are pairs, also assume all
$g d_i=|Q|$. These hypotheses hold automatically when $g$
is at least the density of $Q$.

Use the [shorter-return theorem](../../../2-Visits/notes/constructions/shorter_returns.md)
on $Q$, dropping any extra visits and compacting. Its first
ranks are at most $f_i$, its return gaps in ranks at most
$g d_i$. In the equal case put the singles first if present,
then two identical rounds of the pairs, as in the
[ordinary split](splitting_pairs.md#1-splitting-the-dates).

The nominal $P$ dates are $u_j=\lceil j/\lambda\rceil$.
Their complement has dates $v_j=1+\lfloor(j-1)/g\rfloor$,
which support the specified $Q$ word. Indeed a first of rank
$f_i$ is through $d_i$ and advancing by $k\le g d_i$ indices
costs at most $\lceil k/g\rceil\le d_i$ days.

**Prefix rule.** For any $N\le\lambda\min_{Q}d_i$, replace
$u_1,\ldots,u_N$ by strictly increasing positive dates no
later than the originals, leaving the remaining $P$ dates
unchanged. The same word on the new complementary dates works.

To prove this, keep marking all nominal $P$ dates after $u_N$
even when some will be left idle. Every complementary date
moves weakly later, and any moved date ends no later than
$u_N\le\min_Q d_i$. Thus any wait ending on a moved date fits.
At an unmoved endpoint the wait can only decrease. At the end
we may discard all idle dates.

## 2. A sufficient test for any number of retirements

Let $t\ge1$ be an integer, $m=a-t>0$, $N=a+2t$, and
$\delta=a-\lambda W$. Choose an integer $E\in[0,m]$ such that
the last $E$ triples qualify, meaning
$$
                  A_{a-E+i}\ge W+i\quad(1\le i\le E).
$$
Use the following conditions.
$$
 \begin{aligned}
    &N\le\lambda\min_Q d_i,\qquad H=W+E-N\ge0,\qquad t\ge\delta,\\
    &\lambda E+gk+\lambda(A_{a-k}-W)\ge t+2\delta
                       \qquad (0\le k<m).                     \tag{3}
 \end{aligned}
$$
They suffice for the mixture. Put the first $N$ dates of $P$ at
$$
                        \min(u_j,j+H).
$$
Give the first $t$ labels consecutive groups of three positions
in this list. The last of their dates is at most
$3t+H=W+E-m\le W$. For the remaining $m$ labels make three
rounds in increasing deadline order, the first round using the
last $m$ positions of the modified list and the other rounds
using the next $2m$ nominal dates.

The label $a-k$ has first date at most $W+E-k$, so it starts
in time. Its final gap fits by $m\le\lambda W$. This also
handles its first gap if its first date stayed on the grid.
If advanced, the first date is $W+E-k$. Its second is
$\lceil(2a+t-k)/\lambda\rceil$. The first gap fits since
$$
              2a+t-k\le\lambda(W+E-k+A_{a-k}),
$$
exactly the last inequality of (3). This proves the test.

For $\lambda\ge1/2$ a particularly simple rule is
$$
           0<\delta,\qquad t=\lceil\delta\rceil,\qquad
           E=t+\lceil 2\delta\rceil.                            \tag{4}
$$
If $E\le m$, the last $E$ triples qualify, and
$N\le\lambda\min_Q d_i$, nothing else is required.
Indeed $H\ge0$ since $a-W\le\lfloor\delta\rfloor$
and $\lceil 2\delta\rceil\ge\lceil\delta\rceil+\lfloor\delta\rfloor$.
For $k\ge E$ the left side of (3) is at least $E$, and
for $k<E$ it is at least $2\lambda E+(g-\lambda)k\ge E$.

## 3. The mixed horizon

The [mixed horizon theorem](mixed_horizon.md) handles $T\le3W$.
Otherwise the minimum task retains three visits and
$\min_Q d_i\ge T/2$ by the ranks of the omitted visits.
If $Q$ is empty the hypothesis $a-W\le1/2$ gives $a\le W$,
so three identical rounds work. For nonempty $Q$ one may use
$g=G$ or any rate $G\le g\le1/2$ meeting the stated conditions
with $g$ in place of $G$.

If $\delta\le0$, the nominal grid alone suffices, since
$a\le\lambda W$. Otherwise take $t=1$ and $N=a+2$.
The assumptions give
$$
       \lambda\min_Q d_i\ge\lambda T/2
          \ge(3a-3\delta+\lambda)/2\ge (3a-1)/2\ge a+2 .
$$
Under (1) use (4) with $E=2$. Under (2) use $E=1$.
Here $W-a$ is a positive integer since $\lambda W=a-\delta$,
$2\delta\le g(h-1)$ and $h\le a-1$.
For $k<h$ the last inequality of (3) follows from
$2\lambda\ge1+2\delta$. For $k\ge h$ use
$\lambda+gh=1+g(h-1)\ge1+2\delta$. This proves both
claims by restoring the omitted visits. $\square$

More generally (4) applies at any $T>3W$ if $G\le1/2$,
$\delta=a-(1-G)W>0$, $a\ge7t$ and the last $E$ triples
qualify. Indeed $E\le3t$ and
$(1-G)T/2\ge3(a-\delta)/2\ge a+2t$.

## 4. Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_early_grid.py --trials 50000 --stride 200
~~~

The [checker](../../scripts/mixed_horizon/check_early_grid.py) uses
$g=G$. It also permits a later opening date when the actual
deadline allows it, retaining the upper bound $u_j$ and the
ordering. This variant only makes the first gap of an active
triple shorter. The checker directly verifies all physical first
dates and gaps, every complementary date used, and the compact
mixed calendars.

The first seeded loop uses (1) or (2) on mixed lists with
$10\le W\le120$. Of 50,000 proposals, 11,804 reached the
construction with (1), and 905 more with (2). There were
11,748 with at least four distinct triple deadlines. The second
loop uses (4) with $25\le W\le180$ and no singles. It tests
22,998 of 50,000 proposals, retiring between 2 and 24 triples.
Both loops filter by exact density and sufficient conditions for
the ranks of omitted visits. All calendars passed. Every 200th
accepted case starting at zero also passed recomputing the horizon
and restoring all visits, 64 and 115 replays respectively. These
tests are separate from the proof.
