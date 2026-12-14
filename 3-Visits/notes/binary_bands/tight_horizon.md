# A cut at any horizon with at most one spare day

[Binary bands](README.md) · [Two chains](one_spare_day.md) · [Counterexamples](../counterexamples/README.md) · [Replay](../../scripts/binary_bands/check_tight_horizon.py)

For a finite list of positive integer deadlines write $N(t)$ for the
number at most $t$.

**Theorem.** At density $\rho\le1$, three visits can be scheduled if
there exists an integer $D\ge2$ such that
$$
                     N(D)+N(\lfloor D/2\rfloor)\ge D-1.          \tag{1}
$$
The cut may occur before arbitrarily many later deadlines, and $D$
need not itself be a deadline. The proof is constructive.

Equivalently, if $b_1\le\cdots\le b_{2n}$ lists the numbers
$d_i,2d_i$ with multiplicities, a counterexample must have
$$
                            b_j\ge j+2\quad\text{for all }j .
$$
Indeed a deadline 1 forces a singleton by density. Otherwise use
$D=b_j$. This comparison still leaves open the case with at least
two days of slack at every horizon. [Counting three visits of the shortest tasks](third_cut.md) covers another family of cuts. No conclusion about a prescribed
prefix follows from it.

## 1. The core and the later tasks

Write $n=N(D)$, $m=N(\lfloor D/2\rfloor)$ in this proof, so $n$
counts only the **core**. Put $D=2a+\epsilon$, $\epsilon\in\{0,1\}$.
At density at most one we have $n+m\le D$. Equality forces every
deadline to equal $D$ or $D/2$ and there are no later tasks. Use
opposite columns for the latter tasks. Assume $n+m=D-1$.

We may use the [two-chain construction](one_spare_day.md) on the
core, with the following boundary details if there is no deadline $D$.

* For odd $D$, the count at $D-1$ is already at least $D-1$.
  This is the equality case just considered.
* For even $D$ with $m=0$, all $D-1$ tasks must have deadline $D-1$,
  with no later tasks. For $m=1$ we have $n=D-2$, and $D\ge4$ since
  $m\le n$. Use the count at $D-1$. Either there is equality there
  or the core has maximum $D-1$ and no short task at that cut.
  Indeed maximum at most $D-2$ would force all $D-2$ deadlines to
  equal $D-2$ by density, hence equality already at the earlier cut
  when $D=4$, and $m=0$ otherwise.
* For even $D$ and $m\ge2$ the two-chain proof works as written
  with an upper bound $D$ in place of an attained maximum. The only
  use of an attained maximum for even $D$ is when $p=a-2$ in
  Section 3 there. Here $p\le a-m-1\le a-3$.

Thus the empty-tail case is settled. For the rest there is a nonempty
list $D<e_1\le e_2\le\cdots$ of later deadlines. Let
$$
 E=D\rho_{\rm core}-(D-1),\qquad
                0\le E<1,\qquad e_j\ge \frac{jD}{1-E}.             \tag{2}
$$
In the notation of the two chains,
$E=\sigma+\sum h_i/(D-h_i)$. If $E>0$ then $DE>1$,
since any positive term has integer numerator and denominator less
than $D$. Hence
$$
        e_1>D+DE,\qquad e_j>jD+j\quad(j\ge1).                     \tag{3}
$$

We will use the following simple completions for $E>0$.
A pair of empty days $D+x,2D+x$ with $1\le x\le D$ and
$D+x\le e_1$ covers the first two visits of the first later task.
Finish it on day $3D+1$. A second such pair with a different $y$
covers the next task, finishing on day $3D+2$, since
$e_2>2D+2$. Missing tasks need no dates. Append the remaining
tasks in consecutive triples starting on day $3D+3$. In fact even
starting on day $3D+4$ works by (3), since
$3D+4+3(j-3)\le jD+j+1$ for $j\ge3$, $D\ge2$.
When $E\ge1/2$ just one pair suffices. Then $e_j\ge2jD$, and we
can append every task after the first in triples starting at $3D+2$.

## 2. No short task or just one

Assume $E>0$. First suppose $m=0$. List the positive deficits
$h_i=D-d_i$ in decreasing order, allowing ties. Write $\ell$ for
their number, and
$$
           S_i=\sum_{j\le i}h_j,\qquad c_i=1+S_i
                     \quad (0\le i\le\ell).
$$
We have $\ell>0$ and $S_i/(D-h_i)\le E<1$, so $c_i\le D-h_i$.
As in [the one-day chain](../anchors/tight_pairs.md#one-more-day-than-tasks),
give label $i$ dates $c_i,D+c_{i-1}$ and the additional date 1
for $i=1$ or $2D+c_{i-2}$ for $i\ge2$. All gaps are legal since
$h_{i-1}\ge h_i$. Each untouched column supplies a task of deadline
$D$ by three repeats.

Use the pair with $x=c_\ell\le1+DE$ and the completion of Section 1.
For the second later task one date $2D+c_{\ell-1}$ is free before
the end of the third row. This date is timely since
$e_2\ge2D/(1-E)>2D+2DE$ and $DE>1$. Give it $3D+2,3D+3$ as well,
and start any remaining tasks at $3D+4$.

Now let $m=1$ and $0<E<1/2$. Finish the short task on days 1,2,3.
Use the same chain for the other positive deficits, starting at
$c_0=3$, so $c_i=3+S_i$. The additional visit for label 1, if
present, goes at $D+c_\ell$ instead of day 1. Its last gap is
$S_\ell<D/2$. Fill the untouched columns greater than 3 with the
deadline-$D$ tasks. This leaves pairs for $x=1,2$ as required.

To check $3+S_\ell+h_1\le D$ when $\ell>0$, use
$$
       S_\ell+h_1\le DE+h_1-h_1^2/(D-h_1)<3D/4,
$$
since $z-z^2/(1-z)\le1/4$ on $[0,1)$. This suffices by integrality
for $D\ge8$. At $D=7$ the short task costs at least $1/3$ in $E$,
so $S_\ell\le1$. At 6, $h_1\le1$ and $S_\ell\le2$. At 5 the
short task costs at least $1/2$. At 4, after the reductions in
Section 1 the only long task has deadline 4.

## 3. Later tasks on the two-chain calendar

Suppose $m\ge1$ and $E>0$, omitting the preceding special case.
Use the six rows of [the two chains](one_spare_day.md#4-the-calendar).
The uniform case there is impossible since it has $E=1$.
Use the same $c,u,v,p,s,Q,K_p,h_1,B$.

There are at least $m$ free positions in row four. Every ordinary
column vacant there is also vacant in row six. This follows from
the two prefixes of the $v$ list, since the fixed $Y$ tasks occupy
the same columns and the last column for odd $D$ is already taken.
For $E\ge1/2$ choose any such column. This gives the required pair
by $2D\le e_1$.

Assume $E<1/2$, so now $m\ge2$. Move the third visit of $B$ from
row three to column $v_p$ of row four. This column is free by the
construction. Let $x$ be the vacated column. We claim that
$$
       x\le1+DE,\qquad\text{column }x\text{ in row five is free}.  \tag{4}
$$
For $s>0$ we have $x=u_p=1+Q+\epsilon m+K_p$.
Since $DE\ge2Q+\epsilon m+\sum h_i$, the bound holds.
The new last gap of $B$ is at most $a+K_p$ if $p>0$, and at most
$a+q_s+\epsilon$ if $p=0$. Both fit since
$h_1+K_p\le\sum h_i\le DE<D/2$ and $h_1+q_s\le DE<D/2$.

For $s=0$ we have $x=u_p$ if $p>0$ and $x=2$ otherwise.
Thus $x\le1+DE$, even in the case of a one-unit increase of $u_p$,
since $K_p+1\le\sum h_i$ for $p>0$.
The new gap is at most $a+K_p$ if $p>0$, or $a$ otherwise.
In all cases $x$ avoids the fixed $X$ columns, the prefix of $u$
in row five and the possible visit of $Y_1$ at $J$, proving (4).

Use this pair for the first later task, by (3). At least $m-1$
positions in row four are still vacant. Choose one along with its
copy in row six for the second later task. Section 1 completes the
calendar.

## 4. Zero excess

Let $E=0$. When $m=0$ this is exactly the
[one unoccupied column theorem](../common_deadline/deficiency_reduction.md#one-unoccupied-column).
Otherwise $D=2a$, the $m$ short deadlines are all $a$ and the
$2(a-m)-1$ long deadlines are all $D$.
Give the short tasks columns $2,\ldots,m+1$ in the first three
rows of length $a$. The long tasks repeat every $D$ days in all
remaining columns of the first $D$ days except column 1.

If at least three later tasks are present and $e_3=3D$, then
there are just three, all of deadline $3D$. Append three rounds
of them to the compact core of length $3(D-1-m)$. Otherwise give
the first two later tasks, when present, pairs as in Section 1
with $x=1$ and $y=a+2$ respectively. These fit since $e_1>D$
and $e_2\ge2D$. Give them the same final dates $3D+1,3D+2$.
After compaction the next first visit is by $3(D-1-m)+7\le3D+1$,
in time for $e_3$ if present. For $j\ge4$, use
$3(D-1-m)+3(j-1)+1\le jD\le e_j$, since $D\ge4$ and $m\ge1$.
This proves the theorem. $\square$

## 5. Finite tests

~~~sh
python3 -B 3-Visits/scripts/binary_bands/check_tight_horizon.py --limit 23 --trials 5000
~~~

The [checker](../../scripts/binary_bands/check_tight_horizon.py) tested
45,268 pairs of a horizon $6\le D\le23$ and a sorted core satisfying
$n+m=D-1$ with density strictly below one. Each received tails of
1, 2, 3 and 7 equal deadlines, as small as possible for that length
subject to the density bound and being later than $D$. The resulting
181,072 schedules included 35,304 at equality and 9,828 where no
deadline equalled $D$. A further 5,000 seeded examples used mixed
tails. These are finite tests of the construction. The proof covers
all tails by (2), (3) and the separate zero-excess argument.
