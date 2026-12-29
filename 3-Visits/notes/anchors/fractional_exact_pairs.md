# Fractional exact pairs and averages of disjoint placements

[Middle anchors](README.md) · [Tight pairs](tight_pairs.md) · [Averaged Hall tests](fractional_pair_obstruction.md) · [Checks](../../scripts/anchors/check_fractional_exact_pairs.py)

A **pattern** for deadline $d$ uses three distinct days, two of which
are $q,q+d$ for some $1\le q\le d$. The other day is at most $q+2d$.
Every such pattern is a legal triple after sorting. Consider fractional
patterns of total weight one per label and total weight at most one per
day. At density at most one they always exist by the uniform phases
$q=1,\ldots,d$ with third day $q+2d$.

There is a separate relaxation that keeps the first two reservations
disjoint within each placement. It allows the second date $m$ to be
earlier than $q+d$, requiring only
$$
                     1\le q\le d<m\le q+d.
$$
A placement consists of one such pair per label with all $2n$ days
distinct. We test a probability distribution on placements by
$$
   \mathbb E\sum_i\big({\bf1}_{d_i\le t}+{\bf1}_{m_i\le t}
                       +{\bf1}_{m_i+d_i\le t}\big)\le t
                    \qquad(t=1,2,\ldots).                      \tag{1}
$$
The bound uses the first deadline $d_i$ instead of the actual $q_i$,
as in the [unordered criterion](../mixed_horizon/unordered_reservations.md).
Replacing $d_i$ by $q_i$ strengthens the test.

**Results.** A family of infeasible instances of density tending to
one from above admits fractional patterns, even on the compact calendar
with all days exactly filled. The same family admits no distribution
satisfying (1). The latter follows from an obstruction for arbitrary
multiplicities. Neither conclusion disproves schedulability at density
at most one.

## 1. Half-integral exact pairs

For every $n\ge10$ use the deadlines
$$
               (n-3,n^{n-4},(n+1)^3),\qquad
               \rho=1+\frac{12}{n(n-3)(n+1)} .
$$
Their sum is $n^2$, so the [active-cut lemma](../fixed_count/critical_horizon.md#all-tasks-active-at-a-cut)
rules out any integral calendar. Indeed the maximum deadline $n+1$
does not leave time for one label to finish before the last starts.

For $n=10$ take each of the following patterns with weight $1/2$,
counting repetitions. Pair the patterns of each class arbitrarily
to give each label total weight one.

| Deadline | Patterns |
|---|---|
| $7$ | $(1,2,9),(7,14,21)$ |
| $10$ | $(2,12,19),(4,14,24),(5,15,25),(6,16,24),(7,17,27),(9,19,28)$ |
| $10$ | two copies each of $(3,13,23),(8,18,26),(10,20,30)$ |
| $11$ | $(1,12,21),(4,15,25),(5,16,27),(6,17,28)$ |
| $11$ | two copies of $(11,22,29)$ |

Counting both copies, each day through 30 occurs twice. The exact
pair uses the first two dates except on $(1,2,9)$, where it uses
$2,9$.

For $n=10+h$ insert $h$ columns after column two in each of three
rows of length ten. Each displayed day $t$ becomes
$t+h\lfloor(t+7)/10\rfloor$. Every exact gap crosses one insertion,
every other gap and first wait at most one, as seen in the table.
Thus all the patterns remain valid with deadlines increased by $h$.
Give each inserted column to a neutral label of deadline $n$,
using its three dates with weight one. This proves the fractional
claim at every size.

## 2. An averaged obstruction at total deadline at most the square

**Proposition.** If $\max d_i\le n+1$, $\sum d_i\le n^2$ and some
$d_i<n$, no distribution on placements satisfies (1).

Proof. First examine any placement containing a first date $q_X=n+1$.
Then $d_X=n+1$. Let $r$ be the unique missing first date among
$1,\ldots,n$. Put $S=n(n+1)/2$. The other second dates satisfy
$$
           \sum_{i\ne X}m_i
                 \le S-r+n^2-(n+1).
$$
If they all exceeded $n+1$ their sum would be at least
$\sum_{t=n+2}^{2n}t=S+n^2-(n+1)$. Consequently one is $r$.
The minimum possible sum with this one present is
$$
             r+\sum_{t=n+2}^{2n-1}t
             =r+S+n^2-(n+1)-2n .
$$
There are at most $2(n-r)$ units to spare. Leaving a vacancy
$v\in[n+2,2n-1]$ among these other dates costs at least $2n-v$
by replacing that element of the minimum set. Thus the first and
second dates together fill every day through $2r-1$. The owner
of the second date $r$ has deadline at most $r-1$, so its last
job is due by $2r-1$.

For $r=1$ a second date $r$ is impossible. For any $r$, put
$u=\max(n+1,2r-1)$. All first deadlines are through $u$ and
all days through $u$ are filled by the first two dates. Hence
this placement contributes at least $u+1$ to (1) at $u$.

In a placement with all first dates through $n$, their set is
$[1,n]$. The second dates have sum at most $S+n^2$ and are above
$n$, so they occupy exactly $[n+1,2n]$. Moreover $\sum d_i=n^2$
and $m_i=q_i+d_i$ throughout. Such placements also contribute
at least $u$ at every $n+1\le u\le2n-1$. If any placement of
the previous type receives positive probability, take the **least**
$r$ among them. At the corresponding $u$ all placements fill the
prefix and at least one contributing placement exceeds it, contrary
to (1).

We are left with the two consecutive permutations. Put $s_i=d_i-n$.
Both $(q_i)$ and $(q_i+s_i)$ are permutations of $1,\ldots,n$.
The final bounds are $2n+q_i+2s_i$. Their sum equals
$\sum_{j=1}^n(2n+j)$. By (1) their expected cumulative counts
are at most the cumulative counts of the dates $2n+1,\ldots,3n$,
with no mass through $2n$. Equality of sums forces equality in
every such count, by summing the differences over all prefixes.
In particular the expected sums of squares of the relative final
bounds and the final columns must agree. But in every placement
$$
         \sum_i(q_i+2s_i)^2-\sum_{j=1}^n j^2
            =2\sum_i s_i^2>0 ,
$$
by the second difference of the three sums of squares.
This proves the proposition.

The obstruction uses the positive phase $m_i>d_i$ to force a
last job by $2r-1$. It does not apply to general chronological
middle dates in the [earlier averaged example](fractional_pair_obstruction.md).
Whether one can always produce a distribution as in (1) at density
at most one, or round such a distribution under that hypothesis,
remains open.

## Finite checks

~~~sh
python3 -B 3-Visits/scripts/anchors/check_fractional_exact_pairs.py --max-n 250 --size 7
~~~

The program checks the pattern family on the compact calendar for
$10\le n\le250$. Separately, it enumerates placements for all 4,624
eligible sorted profiles with $2\le n\le7$, identifying permutations
of identical deadlines by sorting their first dates. It checks
57,915 placements with a late first date and 39 with two consecutive
permutations. These are finite verifications of the two individual
placement arguments.
