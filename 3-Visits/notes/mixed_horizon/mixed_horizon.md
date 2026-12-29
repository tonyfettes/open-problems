# A sharp bound for the size of the mixed instance

[Anchor notes](../anchors/README.md) · [Three restoration rules](second_visit_exchange.md) · [Calendar and tests](../../scripts/mixed_horizon/check_mixed_horizon.py)

Let $W$ be the shortest deadline and $N(u)$ the number of tasks
of deadline at most $u$. For an integer $u\ge0$ write
$$
      P(u)=N(u)+N(\lfloor 2u/3\rfloor)+N(\lfloor(u-1)/2\rfloor).
$$
This counts how many entries in the sorted list of restoration
bounds $d_i,\lceil3d_i/2\rceil,2d_i+1$ are at most $u$.

**Theorem.** A three-visit schedule exists if
$$
                    P(u)\le u\qquad\text{for every }u\ge3W.     \tag{1}
$$
No density hypothesis is required. Equivalently, the size $t$ of
the [mixed instance](second_visit_exchange.md#2-a-single-count-for-all-three-visits)
is at most $3W$. Indeed $P(u)>u$ means the entry of rank $u+1$
is strictly below its rank. Only $3W\le u<3n$ need testing.

This bound without density is sharp. Take $W$ tasks of deadline
$W$ and one of deadline $2W+1$. Here $t=3W+1$, and the first
group uses every day through $3W$ since all its visits are due
then. The last task cannot start in time. The density is
$1+1/(2W+1)$.

In particular every hypothetical counterexample at density at most
one has some $u\ge3W$ with $P(u)>u$. No minimality is needed.
[One extra day](extra_horizon.md) is possible at density at most one.
The theorem does not cover every instance at density one.
For instance, $(5,6,6,6,7,7)$ has $P(15)=18$ and density $69/70$.

## 1. Which visits to keep

Keep the visits whose restoration bounds are at most $3W$. They
form a prefix, possibly longer than $t$. In order of increasing
deadline there are

* $a$ triples with $W\le d<3W/2$,
* $b$ pairs with $3W/2\le d\le2W$,
* single visits with $2W<d\le3W$, and
* no visits for the remaining tasks.

Pad with $z=3W-P(3W)$ dummy single visits of deadline $3W$.
Let $c$ count all singles, including the padding. Thus
$$
           3a+2b+c=3W,\qquad p=W-a,\qquad c=3p-2b.
$$
We construct a schedule through $3W$. On deleting the padding and
closing the gaps, the omitted visits can be restored in sorted
order. Indeed their bounds exceed $3W\ge t$, so each is at least
its rank by the definition of $t$.

## 2. Three rows of width W

In both cases a column $i$ means the dates $i,W+i,2W+i$.
Put $v=\lceil3W/2\rceil$.

### More pairs than free columns

First suppose $b>p$. Write $g=b-p$, so $2g+c=p$. Put
$s=\lceil W/2\rceil$, and take the column pairs
$$
                   (i,j)=(i,i+s),\quad 1\le i\le g+\lfloor c/2\rfloor .
$$
They are disjoint since the number is $\lfloor p/2\rfloor$.
For the first $g$ column pairs give three tasks the two visits
$$
              (i,W+j),\qquad(j,2W+i),\qquad(W+i,2W+j).
$$
All firsts and gaps are at most $v$. For every further column
pair split the first displayed pair into two single visits, both
through $2W$. If $c$ is odd, column $s$ is still free. Indeed
$\lfloor p/2\rfloor<s$ in that case. Give it one single visit
at $s$ and one pair at $W+s,2W+s$. There are now $3g+c=b$ pairs.
Use every other column for a triple.

### At most as many pairs as free columns

Let $q=p-b\ge0$, so $c=b+3q$. We will use the last $q$ singles
in deadline order on days $2W+1,\ldots,2W+q$. Here we use (1)
beyond $3W$. If the single for $2W+i$ is real, its rank among
the real singles is $j=b+2q+i$. Its omitted second visit has
rank at least $3W-z+j$ in the restoration list, using deadline
order to break ties. Since $i\le q-z$,
$$
        \lceil 3d/2\rceil\ge3W-z+j
                   =3W+b+2q+i-z\ge3W+2i .
$$
This implies $d\ge2W+i$. Dummy singles also fit.

Give each triple a column $p+1,\ldots,W$. Put the pair returns
at $2W+q+i$ for $1\le i\le b$. Choose their first dates in
increasing order among the unoccupied dates in
$$
                   (2W+q-v,\ 3W-v].                            \tag{2}
$$
This interval lies through $2W$, has length $W-q=a+b$ and
contains at most one date per triple. Hence $b$ dates are available.
Date $i$ in this selection is at least $2W+q-v+i$ and at most
$3W-v\le v$, so both waits fit. All remaining singleton dates are
through $2W$. This proves the theorem.

## 3. A separate mixed theorem using density

Suppose only $P(3W)\le3W$ and $\rho\le1$. The same **retained
visits** can still be scheduled. This does not assert that the
omitted ones can be restored in this case. The argument also works
for an input consisting just of the displayed groups of mixed
demands, charging $1/d$ once per real label.

The construction for $b>p$ is unchanged. When $b\le p$, there may
be too many single visits due early for the last $q$ to use their
dates from Section 2. For instance take one triple of deadline 30,
24 of deadline 34, and 15 singles of deadline 64. Here $W=30$
and $q=5$. The date 65 needs a different occupant.

### Free dates after day 2W

Mark the singles in reverse deadline order on the latest unmarked
dates no later than their deadlines through $2W+q$. This is possible
since $c\le2W+q$, the dummy dates allow $3W$, and at most $F$
real tasks have deadlines through $F$ by density. Equivalently
the increasing singleton deadlines are at least their ranks.

Let $t_1<\cdots<t_h$ be the unmarked dates in $(2W,2W+q]$.
For $F=t_i-1$, the marks through $F$ are exactly those of singles
due through $F$, since otherwise the free date $t_i$ was available.
The number of unmarked dates through $F$ is $2a+b-h+i-1$. Charging
the marked tasks at least $1/F$ each and the pairs at least
$1/(2W)\ge1/F$ each gives
$$
                     \sum_{d\text{ triple}}(2-F/d)\ge h-i+1.     \tag{3}
$$
Each summand is at most one. Consequently $h\le a$ and
$h\le q\le W-a$, so $2h\le W$.

Choose the $h$ largest triple deadlines $d_1\le\cdots\le d_h$
with local indexing. We claim
$$
                      t_i+j-i\le d_i+d_j \quad(i\le j).          \tag{4}
$$
Fix $i$ and use $F=t_i-1$. Equation (3) implies $z'=2d_i-F>0$,
as at most $h-i$ triples have larger deadlines. For $j\ge i$ put
$l=j-i+1$ and $\delta=d_j-d_i$. Drop the largest $h-j$ terms of
(3), each worth at most one. Up to the label indexed by $i$ the
numerator $2d-F$ is at most $z'$, and for the next $l-1$ labels
it is at most $z'+2\delta$. Hence
$$
        l\le \frac{a z'+2(l-1)\delta}{W}\le z'+\delta
$$
since $2l\le W$. This is (4).

### Using the dates as second visits

The $a-h$ unselected triples take columns $p+1,\ldots,W-h$.
For the selected triples use
$$
    (f_i,t_i,3W-h+i),\qquad
    f_0=W-h,\qquad f_i=\max(f_{i-1}+1,t_i-d_i).
$$
Inequality (4) gives $f_i\le d_i$ by expanding the recursion.
Also $W-h+i\le f_i\le W+q-h+i$ since $t_i\le2W+q-h+i$.
Thus the firsts are between the first two sets of unselected
dates. The middle visits lie before the last set, and the third
dates take the last $h$ positions. The final gap is at most $W$
since $t_i\ge2W+i$. All selected first dates are at most $2W$.

Keep the pair return dates and assign their firsts using (2) as
before. At most one date per triple lies in (2), because each
selected triple has just one date through $2W$. Give the free dates
in $(2W,2W+q]$ left after placing the triples to the singles
originally marked there. All other singles fit on the remaining
dates through $2W$. This proves the mixed theorem.

In the example the selected deadline is 34 and $f_1=31$.
The construction must allow a first visit after $W$ when the
second date is 65, since $65-30>34$.

## 4. Checks

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_mixed_horizon.py --tasks 7 --trials 50000 --width 60
~~~

The [checker](../../scripts/mixed_horizon/check_mixed_horizon.py) replays
the two layouts for all $2\le W\le60$, $1\le a\le W$ and
$0\le b\le\lfloor 3(W-a)/2\rfloor$ with tight pair limits and
singletons meeting the last-$q$ test. It also checks the example in
Section 3 and one with separated free dates.

For each sorted list with $n\le7$, $1\le W\le n$ and $d_n\le3n$,
it compares (1) with the fixed-point test. Whenever they hold,
it constructs the mixed calendar and restores all omitted visits,
checking every gap. There were 618,493 such profiles, including 228,366 above
density one. The runs restored 8,442,809 visits.

A separate seeded test checks 50,000 mixed calendars at density at
most one and restores the suffix when (1) holds. It
postponed second visits in 4,570 cases. In 23,522 cases (1) held
and all visits were restored.
These checks are independent of the proofs.
