# A fractional completion can certify a bad first visit

[Middle anchors](README.md) · [Offset induction](../offsets/offset_obstructions.md) · [Checker](../../scripts/anchors/check_fractional_prefix.py)

Consider the following forward strategy. Choose the next visit if,
after fixing the enlarged prefix, **all remaining visits** can still
be assigned fractionally. Each label must distribute unit mass over
legal triples of distinct dates, with the prescribed prefix for that
label. The total load on every day is at most one.

**Obstruction.** Even at density exactly one, with an arbitrarily large
minimum deadline and only four distinct deadlines, this rule can
permit a first visit admitting no integral completion. The fractional
certificate below uses only half-integral weights. The inputs have
full integral schedules with a different first day. This obstruction
is stronger than failure of the
[separate future counts](../counterexamples/future_demand.md), but does
not exclude a strategy that selects among fractional continuations.

## The family

Fix $n\ge5$ and $B=2n(n-1)$. Use the deadlines
$$
                    (n-1,\ n^{n-2},\ 2n,\ B^{n-3}).
$$
Their density is exactly one since the first $n$ tasks leave
$(n-3)/(2n(n-1))$. Label the shortest task $A$, the deadline-$n$
group $C$, and the deadline-$2n$ task $Y$. Prescribe a particular
deadline-$B$ label $Z$ on day one.

The [one-day offset obstruction](../offsets/offset_obstructions.md#a-single-unavailable-day)
makes this prescription impossible integrally. For completeness,
the $n-1$ short labels $A,C$ must fill days $2,\ldots,n$ with
their first visits. They all need second visits by $2n$, and $Y$
needs a first visit by then. These fill days $n+1,\ldots,2n$.
All $n-1$ short labels therefore have a visit on each side of $Y$'s
first date. Their gaps over that date sum to at least
$2(1+\cdots+(n-1))=n(n-1)$, but their deadlines sum to one less.

Without the prescription, use three rows of width $n$ beginning with
$AA,AY,YY$ respectively. Each row then contains the $n-2$ labels
of $C$ in identical order. The waits for $A$ are $1,1,n-1$ and
those for $Y$ are $n+2,n-1,1$. Append the remaining $n-3$ labels
in consecutive triples. Their latest first visit is on day
$6n-11\le B$.

## Half-integral witness

Start with $n=5$. Assign the following two alternatives to each of
the first five labels with weight $1/2$ each.

| Label | First alternative | Second alternative |
| --- | --- | --- |
| $A$ | $3,7,11$ | $4,8,12$ |
| $C_1$ | $2,6,11$ | $2,7,12$ |
| $C_2$ | $3,8,13$ | $4,9,13$ |
| $C_3$ | $5,10,14$ | $5,10,14$ |
| $Y$ | $6,15,16$ | $9,15,16$ |

Every alternative is a strict triple meeting its deadline. The
load is exactly one on days 2 through 16. The single prespecified
visit is $Z$ on day one. Use days 17 and 18 for its returns and
19 through 21 for the other deadline-20 label.

For general $n$, replace each of the first three five-day blocks by
a block of $n$ days, inserting $n-5$ new days just before the last
day of each block. Translate day 16 to day $3n+1$. Give each new
deadline-$n$ label the same new column in each block. Each interval
of at most five original days gains at most $n-5$ days, and each
interval of at most ten gains at most $2(n-5)$. Thus all first
waits and return bounds are preserved with the new deadlines,
including the bound $4+(n-5)=n-1$ for $A$.

With $Z$ on day one the calendar is now full fractionally through
$3n+1$. Use days $3n+2,3n+3$ for $Z$, and consecutive triples
for the other $n-4$ labels. Both $3n+1$ and the latest first day
$6n-11$ are at most $B$. This proves the obstruction. $\square$

In particular a cut derived solely by summing linear inequalities
valid for the individual labels and the day capacities cannot reject
this prefix. The integral crossing argument uses the existence of
a single first day of $Y$ common to all the other labels.

## Finite check

~~~sh
python3 -B 3-Visits/scripts/anchors/check_fractional_prefix.py --limit 500
~~~

The checker uses integer half-units, verifies the prescribed first
day, all triples and every day load, and verifies the alternative
full schedules. The impossibility proof uses no solver or search.
