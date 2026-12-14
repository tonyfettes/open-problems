# Future demand at several horizons

[Three visits](../../README.md) · [Minimum counterexamples](README.md) · [Checker](../../scripts/counterexamples/check_future_demand.py)

This is a limitation of forward construction. There are prefixes that
satisfy the mandatory visit count at **every** future horizon, yet no
next visit preserves all of those counts. At density one the obstruction
can require changing a linear number of already chosen dates. Below
one it can be hidden for an arbitrarily long number of further steps.
The inputs themselves have explicit full schedules.

There is a [sharp limit on how late this can happen](terminal_demand.md).
With $b$ unfinished tasks the counts decide feasibility from day
$2b-3$ on. One additional pattern suffices a day earlier.

## One more day

At the end of a legal prefix write $k_i$ for the number of visits still
needed and $a_i$ for the age of an unfinished label, measured from its
last visit or from day zero. Thus $0\le a_i<d_i$. For each integer
$h\ge1$ let
$$
 q_i(h)=\min\{k_i,\lfloor(h+a_i)/d_i\rfloor\},\qquad
 L(h)=h-\sum_i q_i(h).
$$
Only unfinished labels are included. These $q_i$ visits are due within
the next $h$ days even if each wait is stretched as far as permitted.
Hence $L(h)\ge0$ is necessary. A horizon is tight if $L(h)=0$.

Suppose these tests pass and we serve $i$ next. Through the old
horizon $h$ its new requirement, counting that next visit, becomes
$\min(k_i,1+\lfloor(h-1)/d_i\rfloor)$. This exceeds the old one by
at most one. It increases precisely when
$$
                   q_i(h)<k_i,\qquad q_i(h)d_i<h. \tag{1}
$$
Thus $i$ is a legal next choice preserving all tests iff no tight
horizon satisfies (1) for it. The test at $h=1$ includes the case of
a different label due tomorrow.

At density at most one and with at least one unfinished task, **any
single tight horizon permits at least one choice** for its own test.
Otherwise $\sum_i q_i(h)<h\sum_i1/d_i\le h$. This argument cannot
choose a common label for several tight horizons.

## A simultaneous obstruction

Use labels $A,B,C,D,E,F$ of deadlines $(5,5,6,6,6,10)$, of density
one. After the prefix `CDA` the remaining due dates measured from
the cut, always delaying as far as possible, are
$$
 2,3,4,5,5,7,7,9,10,10,11,12,15,17,27 .
$$
Every date is at least its one-based rank. For two of the tight
horizons we get

| Label | $A$ | $B$ | $C$ | $D$ | $E$ | $F$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Age | 0 | 3 | 2 | 1 | 3 | 3 |
| Remaining | 2 | 3 | 2 | 2 | 3 | 3 |
| $q_i(7)$ | 1 | 2 | 1 | 1 | 1 | 1 |
| $q_i(11)$ | 2 | 2 | 2 | 2 | 2 | 1 |

Horizon 7 forbids $A,C,D,E$, and horizon 11 forbids $B,F$.
This is an obstruction to that prefix only. The full word
`AABCDEABCFDEBCDEFF` works for the original instance.

## A necessary condition over a longer interval

Fix an integer $u\ge1$ and a set of future horizons $h\ge u$.
If label $i$ receives $v_i$ visits in the first $u$ days then
$$
 \sum_i
 \left[\min\{k_i,v_i+\lfloor(h-u)/d_i\rfloor\}-q_i(h)\right]_+
 \le L(h). \tag{2}
$$
For $v_i>0$, after the last of those visits, each remaining return
is at most $d_i$ days later. This gives the requirement inside the
positive part independently of the old mandatory count. For $v_i=0$
the summand is zero. Take the maximum of the two lower bounds for
each label and add.

In particular when
$$
                   q_i(h)<k_i,\qquad q_i(h)d_i\le h-u, \tag{3}
$$
any positive $v_i$ uses at least one unit of slack at $h$. If each
label outside an exceptional set of size $r$ meets (3) at one of
the chosen horizons, at most $r+\sum_h L(h)$ distinct labels can
be used in the next $u$ days. A compact completion with at least
$u$ remaining visits therefore requires
$$
                      u\le3\left(r+\sum_h L(h)\right). \tag{4}
$$
Idle dates in a completion can be deleted after the cut.

## Dilation and distance from every successful prefix

Replace each task by $s$ distinct labels and each occurrence by
their ordered list. Multiply all deadlines by $s$. The full word
above still works since first waits and gaps grow by at most $s$.
Instead prescribe the dilated prefix of length $3s$ from `CDA`.
The density remains one and the minimum becomes $5s$.

The future due dates in each group of copies are either a block
$sh-s+1,\ldots,sh$ for an original due date $h$ of a served label,
or $s$ copies of $sh$ for an unvisited one. Since the original
ordered due dates are at least their ranks, all counts still pass.
At $7s$ and $11s$ the table counts per copy are unchanged.
Every copy meets (3) at one of these horizons with $u=s$.

Consider any different prefix of length $3s$ that admits a completion.
Let $r$ count labels whose state (remaining count or last date)
differs from that in the prescribed prefix. The original two
horizons had zero slack and no term $q_i$ above two. Thus the new
slack at each is at most $2r$. Condition (3) still holds for every
unchanged label. Inequality (4) yields $s\le15r$. Changing a date
can affect at most two labels. Consequently **at least $s/30$ dates
of the prefix must change**. This bound concerns chronological
prefix edits. It does not rule out a sequence of many local Hall
exchanges.

## An arbitrarily long delay before the tests can fail

Take $b\ge1$, $s>18b$ and add $b$ to every dilated deadline.
Density is now strictly below one. The prescribed prefix remains
legal. Every mandatory future date moves later by at least $b$.
Consequently $L(h)\ge b$ for $h\ge b$, and no unserved visit is due
within the next $b$ days. After **any** further $j\le b$ choices that
respect remaining multiplicities all count tests still pass. Indeed
the new future counts through old horizon $h\ge j$ are at most the
old counts, since a new visit can only move the origin of a remaining
wait later. For $h\ge b$ there are still $h-j$ slots, and for
$h<b$ there are no mandatory visits.

Nevertheless no completion exists. At $h=7s+3b,11s+3b$ every
table entry $q$ per copy still gives a lower bound, since the
$q$-th future deadline moved by $qb\le3b$. Hence the slack at
either horizon is at most $3b$. For each label choose the same
forbidding horizon as before. A visit within the next $s$ days
would force at least $q+1$ visits by that horizon, because
$$
                s+q(sd_i+b)\le s h_0+3b,\qquad h_0\in\{7,11\}.
$$
Here $d_i$ is the original six-task deadline, and $q<k_i$.
At most $3b$ such labels per horizon can be served by day $s$,
even if some original counts have increased. Thus $s\le18b$ would
be necessary. This proves the claim.

## Checks

~~~sh
python3 -B 3-Visits/scripts/counterexamples/check_future_demand.py --max-scale 200
~~~

The program constructs the two words, checks the exact mandatory
dates, compares the next-step test with actual updates, and checks
the dilations with and without the added delay. Only the arguments
above extend to all scales.
