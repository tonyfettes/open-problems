# The exact threshold with one long deadline

[Fixed counts](README.md) · [Earlier one-long construction](../single_band/one_fast_one_slow.md) · [Visit orders](../mixed_horizon/word_merge.md) · [Checker](../../scripts/fixed_count/check_single_long.py)

**Theorem (analytic, no density hypothesis).** There are $n\ge2$ tasks.
One task $C$ has deadline $M>n$. Among the other $n-1$ tasks, called
regular, let $A_1,\ldots,A_r$ have deadlines $n-q_i$ with
$n>q_1\ge\cdots\ge q_r>0$. The remaining deadlines are $n$.
Assume $r>0$ since otherwise three rounds suffice. Write
$S_i=\sum_{j\le i}q_j$ and $H=S_r$. The **least feasible $M$** is
given by this table.

| Condition | Least $M$ |
| --- | --- |
| $2q_1\le n$ and $S_i+q_i<n$ for $2\le i\le r$ | $n+1+H$ |
| $r\ge2$, all $q_i=q$ and $(r+1)q=n$ | $3(n-q)+1$ |
| Otherwise | No finite value |

The first line includes every density-one instance of this form.
Indeed $\sum q_i/(n-q_i)\le1-n/M<1$ gives $S_i<n-q_i$ for
every $i$, and $H/n<1-n/M$ implies $M>n+H$. The new assertions
are necessity at arbitrary density, the second line and the rigidity
at equality. The first-line construction and the single-deficit
threshold were already [known](../single_band/one_fast_one_slow.md).

## 1. A path across two rows

Compact the calendar and split it into three rows of width $n$.
Every regular task appears in row one. None can finish there,
since there is at most one date left after the $n-1$ required
starts. So every regular task also appears in row two.

The task $C$ cannot occur in both rows. Otherwise all three rows
are permutations. A regular column cannot increase at a transition
and each $A$ column must decrease. Consider the leftmost $A$
at the start of a transition, in column $p$. Task $C$ must be to
its left, since otherwise the preceding $p-1$ regular tasks and
this $A$ would all have to fit in $p-1$ columns. But then those
$p-2$ preceding regular tasks and this $A$ fill the first $p-1$
columns, so $C$ is now to the right of at least one $A$. This
prevents the next transition.

For each regular task let $p$ be its **last** column in row one
and $b$ its **first** in row two. Draw the edge $b\to p$ on the
set of column numbers. Its length $p-b$ is at least the deficit
of the label, counting a deadline $n$ as deficit zero.
Let $y$ be the one unused $p$ column and $z$ the one unused $b$
column. These $n-1$ edges form a single increasing path from
$y$ to $z$ and stationary loops elsewhere. Indeed every vertex
has one incoming and one outgoing edge except for the missing
incoming edge at $y$ and missing outgoing edge at $z$, and the
only possible cycles are loops. In particular
$$
                          z-y\ge H.                              \tag{1}
$$

If $C$ starts in row one, it starts at $y$ and returns after
day $2n$, so $M\ge 2n+1-y\ge n+1+H$. Equality is impossible in
this case. It would force $z=n$, every edge to have exactly
its deficit as length, and column $n$ in row one to belong to
a regular task with deadline $n$. This needs a loop at $n$,
incompatible with $z=n$.

If $C$ starts in row two, its first day is $n+z\ge n+1+H$.
A start in row three also gives the bound since $H\le n-1$.

## 2. The exceptional path

Take the last edge along the path among the first $i$ labels
$A_1,\ldots,A_i$, and let its label be $X$. Its endpoint is
at least $y+S_i$. If it is a first visit, it is at most
$n-q_i$. The only other possibility is that $X$ takes both
day $y$ and this endpoint in row one. Then the endpoint is at
most $y+n-q_i$. Thus
$$
              S_i+q_i\le n .
$$
In particular $2q_1\le n$. Unless we are in the first line
of the theorem, equality must hold for some $i\ge2$.

In that case the segment from $y$ to the endpoint of $X$
consists exactly of the $i$ selected edges, all of exact length.
The last has deficit $q_i$, and $X$ uses day $y$ too.
Since the endpoint is at most $n$, $y\le q_i$. The **first**
edge has a different label $Y$ of deficit $h\ge q_i$. Its second
date $n+y$ forces its third by $2n+y-h\le2n$. This must be the
extra date $n+z$ in row two. Consequently $C$ starts in row
three and
$$
           H\le z-y\le n-h\le n-q_i=S_i\le H .
$$
Thus $i=r$ and $h=q_i$. To see why *all* deficits must be
equal, consider any permutation along the path, with successive
lengths $a_1,\ldots,a_r$ and columns
$c_0=y,\ c_j=y+a_1+\cdots+a_j$. We already have
$a_1=a_r=q_i$, the minimum. For $2\le j<r$ the label on edge
$j$ needs a third visit in row three by column $c_{j-1}-a_j$.
The tasks with loops at columns $v$ need their third visits by
column $v$. If $a_j>a_{j-1}$, the labels of edges $2,\ldots,j$
all need their final visits strictly before $c_{j-2}$. This
is impossible since the loop deadlines leave only $j-2$ places
there. Hence $a_1\ge\cdots\ge a_{r-1}$ and all lengths equal $q_i$.

Now $n=(r+1)q$ and $c_j=y+jq$. The loop deadlines and the
final visits of edges $2,\ldots,r-1$ fill row three strictly
before $c_{r-2}$. Indeed the latter deadlines are precisely
$c_0,\ldots,c_{r-3}$. The first day of $C$ is at least
$2n+1+(r-2)q=3(n-q)+1$.

## 3. Attainment and rigidity

For both lines use columns $c_0=1$ and $c_i=1+S_i$.
Every other column holds one deadline-$n$ label in all three
rows. In the first line the selected columns have orders
$$
 \begin{array}{l}
 A_1,A_1,A_2,\ldots,A_r\\
 A_1,A_2,\ldots,A_r,C\\
 A_2,\ldots,A_r,C,C .
 \end{array}
$$
Task $A_1$ has gaps $q_1,n-q_1$. Later $A_i$ start by their
deadlines and have gaps $n-q_i,n-q_{i-1}$. Task $C$ starts on
day $n+1+H$ and its remaining waits are at most $n$.

For the second line use
$$
 \begin{array}{l}
 A_r,A_1,\ldots,A_r\\
 A_1,\ldots,A_r,A_1\\
 A_2,\ldots,A_{r-1},C,C,C .
 \end{array}
$$
Every gap on the $A$ labels is $n-q$ and their first dates
are at most $1+(r-1)q\le n-q$. The three $C$ dates start at
the asserted bound and differ by $q$.

**Rigidity in the first line.** At $M=n+1+H$, Section 1 forces
$C$ to start in row two, $y=1$, $z=1+H$ and all edges to have
their exact lengths. The first edge must carry the duplicated
task in row one, as a visit on day $n+1$ by a positive-deficit
label must be its last if row two has no extra date. For the
rest of the path, apply the row-three count of Section 2 for
$2\le j\le r$, now including $j=r$. It forces weakly decreasing
deficits. Thus the **first two rows are forced** up to choices
of names among equal deadlines. This does not prescribe all
third-row orders.

## 4. Failure of two cyclic groups

For $r\ge2$, $n\ge(r+1)^2$ take
$$
                   ((n-1)^r,n^{n-r-1},n+r+1).
$$
Its density is $1+((r+1)^2-n)/(n(n-1)(n+r+1))$. All tasks
retain three visits at the [mixed cut](../mixed_horizon/second_visit_exchange.md)
since $2(n+r+1)+1<3n$. By rigidity the calendar starts
$$
        A_1,A_1,A_2,\ldots,A_r,B_1,\ldots,B_{n-r-1},
        A_1,A_2,\ldots,A_r,C,
$$
where the $B$ labels have deadline $n$.

It follows that no [interleaving](../mixed_horizon/word_merge.md) of
two groups, each restricted to three repetitions of its own
permutation, can work, **even with arbitrary partition and
arbitrary orders**. The group of $A_1$ must be a singleton
since it has the first two dates. In the other group $A_2$
recurs before $C$ starts.

Even if each group may begin by finishing any number of its
labels in consecutive triples in its own word, no cut into a
shorter prefix and longer suffix of the sorted list works.
The group of $A_1$ either is a singleton or starts with three
copies of $A_1$. It can contain no other label starting before
day $n+1$, and hence cannot contain $C$ under a deadline cut.
The other group starts with two distinct labels, so cannot
use a retirement prefix. Again $A_2$ recurs too soon. The cut
qualification matters here. With arbitrary groups one can
take the word $A_1^3 C^3$ on one side and the remaining labels
in three identical rounds on the other, as in Section 3.

This family also prevents shortening all first return gaps
by one day (the $B$ labels), or all final return gaps by one
day ($A_1$). Even allowing limits $d,d-1,d+1$ for the first
wait and the two gaps can fail. Take $(3,4,5,5)$, of density
$59/60$. By day 5 every label must start and the 3 must occur
twice. Each of these four labels needs another date by day 9,
so the 4 cannot start before 3 and neither 5 can start before
2. Thus the first date goes to the 3, which must return by day
3. A 5 also starts by day 3. The third date of the 3, second
date of the 4 and second date of this 5 must all lie on days
6 and 7. The ordinary instance admits the schedule
$(1,4,7),(2,6,9),(3,8,11),(5,10,12)$.

## 5. Independent finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_single_long.py --limit 12
~~~

For sorted regular lists in $[1,n]^{n-1}$ with at least one
strict deficit, the [checker](../../scripts/fixed_count/check_single_long.py)
uses daily recursion with remaining waits and pending gap limits.
It tests a predicted threshold and its predecessor, or $3n-2$
when no threshold is predicted. No compact schedule can start
a label later than $3n-2$. The test also reconstructs all the
positive witnesses and checks both versions of $(3,4,5,5)$.
Through $n=12$ the comparisons all agreed. There were 956,373
negative tests and 337 positive ones, including 17 starts in
row three. The proof above does not use these computations.
