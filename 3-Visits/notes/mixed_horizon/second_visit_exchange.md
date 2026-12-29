# Restoring a second visit and sorting the three bounds

[Anchor notes](../anchors/README.md) · [Third visits](last_visit_exchange.md) · [Constructor and tests](../../scripts/mixed_horizon/check_second_visit_exchange.py)

Tasks have positive integer deadlines and need one, two or three
visits each. Count the first wait from day zero. Let $X$ have deadline
$L$ and need two visits. Write $T$ for the sum of the demands **including**
both visits to $X$. Suppose we have a schedule missing just the second
visit of $X$. Remove idle days so the partial schedule fills $[1,T-1]$.

**Theorem.** One can complete the schedule if
$$
                         T\le\lceil 3L/2\rceil.
$$
Only $X$ and at most two other tasks need to change. For **every**
$L\ge3$ the implication can fail at $T=\lceil 3L/2\rceil+1$.
These are statements without any density hypothesis. The examples
in Section 3 have density above one.

## 1. One exchange

Write $x$ for the date of $X$ and $K=T-1-L$. If $x>K$, append
$X$ at $T$. Otherwise we need a replacement first date in $(K,L]$.
A terminal date is the last date of its task. Moving a terminal date
earlier into a vacancy is safe after sorting that task's dates, since
the new date splits a wait or shortens the last wait.

Let $h$ be the first terminal date strictly after $K$. It exists
since $T-1$ is terminal. If $h\le L$, move that terminal to $x$ and
give $X$ the dates $h,T$.

Now $h>L$. Put $c=\lfloor(h-1)/2\rfloor$. Then
$$
 K\le\lceil L/2\rceil-1\le c,\qquad L-c>T-h .
$$
For the second inequality, $h-c=\lceil(h+1)/2\rceil$
is at least $1+\lceil L/2\rceil$.
Every date in $(c,L]$ is nonterminal and its task ends in $[h,T-1]$.
By the strict inequality some label $B$ occurs twice in $(c,L]$.
Its dates are $f,g,z$ with $c<f<g\le L<h\le z$. In particular
$$
                       h-f\le f\le d_B .
$$

Give $X$ dates $g,T$. If $z=h$, give $B$ dates $x,f,h$.
Otherwise move the terminal at $h$ to $x$ and give $B$ dates
$f,h,z$. The last gap in the second case only decreased.
This proves the theorem's positive assertion. The same argument
works beyond the bound if the two inequalities for $K,c$ and the
available terminal dates still hold, namely $K\le c$ and $L-c>T-h$.

## 2. A single count for all three visits

For each task $i$ in an ordinary three-visit instance put the following
three numbers in one list, keeping their task and visit indices.
$$
             d_i,\qquad \lceil 3d_i/2\rceil,\qquad 2d_i+1.          \tag{1}
$$
Sort the list into $p_1\le\cdots\le p_{3n}$. Put
$$
        t=\max(\{0\}\cup\{j:p_j<j\}).
$$

**Corollary.** Feasibility is equivalent to feasibility of the
first $t$ visits on this list, as a mixed instance. There is no
requirement that its schedule respect the list order. Each task can
have zero, one, two or three visits left in the mixed instance.

Indeed the numbers of each task are strictly increasing. A full
schedule gives a mixed one by deletion. Conversely restore visits
$t+1,\ldots,3n$ in order. When adding visit $j$, the new total is
$j\le p_j$. For a first visit append it. For a second use Section 1.
For a third use the [third-visit exchange](last_visit_exchange.md)
at total at most $2d_i+1$, which needs no extra task count.
The order in (1) allows a third visit to be restored **before**
the first or second visit of a longer task. The separate
[third-visit reduction](last_visit_exchange.md#1-an-equivalent-mixed-instance-at-every-minimum)
also permits total $2d_i+2$ under its additional hypothesis.

Equivalently, with $N(u)=\#\{i:d_i\le u\}$, $t$ is the greatest
fixed point on $[0,3n]$ of
$$
 F(u)=N(u-1)+N(\lfloor(2u-2)/3\rfloor)+N(\lfloor(u-2)/2\rfloor).
$$
The right side counts entries of (1) strictly below $u$. At $t>0$
all first $t$ entries are below $t$ and every later one exceeds $t$.
Any positive fixed point $u$ has $p_u<u$, so it cannot exceed $t$.
Iteration from $3n$ decreases weakly to $t$ by monotonicity.

For example, $(8^5,11^2,17^2,50)$ has $t=21$. The mixed demands
are five triples, two pairs, two single visits and one omitted task.
One solution uses triples $(i,i+7,i+14)$ for $3\le i\le7$,
pairs $(8,15),(9,16)$ and singles on days 1 and 2.

In a globally fewest-task density-one counterexample all tasks must
survive this reduction. Otherwise one can schedule the survivors
with three visits by minimality, delete unneeded visits and restore
the tail of (1). Moreover some triple must survive by the
[two-visit theorem](../../../2-Visits/density_one.md). Thus
$$
 d_n<t=n+N(\lfloor(2t-2)/3\rfloor)+N(\lfloor(t-2)/2\rfloor),
 \qquad 2d_1+2\le t .
$$
If $t\le3d_1$, [three rows at the mixed horizon](mixed_horizon.md)
give a full schedule at any density. Thus $t>3d_1$ is
necessary for infeasibility even without minimality. The count can leave all $3n$ visits, for example for $n\ge2$
identical deadlines $n$. The general density-one problem remains open.

## 3. One day beyond the bound

In both families below $k\ge2$. Use $k-1$ fast tasks of deadline $k$
needing three visits each. The other tasks are pairs. In the partial
schedule give $X$ day 1 and give the fast tasks dates
$$
                    (i,i+k,i+2k),\qquad 2\le i\le k .
$$

In any compact full schedule at least $2(k-1)$ fast dates are due
by $2k$. If two other dates are required by then, there is no fast
terminal through $2k$. In that case **every** interval of $k$ days
starting at or before $2k+1$ within the calendar contains a visit
to each fast task. Indeed just before the interval each fast task
is still unfinished. Thus two nonfast dates whose earlier date is
at most $2k+1$ must be at distance at least $k$.

### Even deadline $L=2k$

Use one more pair $A$ of deadline $k+1$, at $k+1,2k+1$ in
the partial schedule. We have $T=3k+1$. The fast tasks end by
$3k$ and $A$ by $2k+2\le3k$. Thus $X$ must occupy $T$ and
its first date $s$ is at least $k+1$.

The two first dates of $A$ and $X$ are due by $2k$, so the
spacing argument applies. The first date of $A$ is at most
$k+1$, hence precedes $s$. Its return is after $2k$, hence
after $s$. The resulting gap of at least $2k$ exceeds $k+1$.

### Odd deadline $L=2k+1$

Use two more pairs of deadlines $2k$ and $2k+1$. Their dates
in the partial schedule are $(k+1,3k+1)$ and $(2k+1,3k+2)$.
We have $T=3k+3$. All three pairs must start by $2k+1$, so
two start by $2k$. By the spacing argument the three first
dates are $1,k+1,2k+1$. The task starting on day 1 must return
by $2k+2$. It cannot return earlier than $3k+1$, a contradiction.

For $L=3$ the same partial dates with $k=1$ work. In a full word
the three firsts would occupy days 1 through 3 and the three
seconds would sum to $4+5+6=15$. The first dates plus the
deadlines sum to only $6+2+3+3=14$.

Both families have density above one. The even family's excess
is $1/(k+1)-1/(2k)>0$. The odd family's excess is
$2/(2k+1)-1/(2k)>0$.

## 4. Verification

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_second_visit_exchange.py --days 12 --profiles 4 --trials 15000 --obstructions 13
~~~

The [program](../../scripts/mixed_horizon/check_second_visit_exchange.py)
uses the partitions, exact subset solver and third-visit constructor
from the [third-visit checks](../../scripts/mixed_horizon/check_last_visit_exchange.py).

* Up to renaming the other labels, there are 830,709 partial words
  through $T=12$. Checking every admissible $L<T$ in the theorem
  and the tightest other deadlines gives 2,837,140 exchanges.
  This includes 757 exchanges with $z=h$ and 1,494 with $z>h$.
* Independent subset searches before and after the reduction agree
  for all 1,554 sorted profiles with $1\le n\le4$, $1\le d_i\le3n$.
  Of the changed profiles 1,214 are feasible and 257 infeasible.
* The example in Section 2 and 15,000 seeded schedules with
  $1\le n\le35$ are shortened, restored and checked after each
  insertion. The exact solver separately checks the failures
  for $3\le L\le13$.

These are finite checks. Neither proof depends on their results.
