# Counting three visits of the shortest tasks at a cut

[Three visits](../../README.md) · [First and second deadlines](tight_horizon.md) · [Checks](../../scripts/binary_bands/check_third_cut.py)

Let $N(t)$ count the positive integer deadlines at most $t$.

**Theorem.** There is a three-visit schedule at density at most one
if for any integer $D\ge2$,
$$
                      N(D)+2N(\lfloor D/3\rfloor)\ge D-1.          \tag{1}
$$
Equivalently, every counterexample would have at least two spare
days under this count at every horizon. This restriction and
[the first-and-second count](tight_horizon.md) are complementary.
They leave a mixed case when tasks requiring one, two and three
visits by $D$ occur together. [Six rows](six_rows.md) handle this
case under divisibility conditions on the group sizes and horizon.

The main construction uses three rows per period and triples of
long tasks. Finishing one short task in two rows frees an early
position for the third row. Two long tasks use that position and
the start of a chain whose step sizes are every third long deficit.

## 1. Reduction

Write $D=3a+\epsilon$, $0\le\epsilon\le2$, $n=N(D)$ and $m=N(a)$.
There are $m$ short tasks with deadlines at most $a$. Each other
task due by $D$ contributes at least $1/D$ to the density.
Thus $n+2m\le D$. Equality forces only periods $D$ and $D/3$
when present, and no later tasks. This is the two-class case.

Assume $n+2m=D-1$. If any deadline lies in $(D/3,D/2]$, its extra
cost above $1/D$ already exhausts the remaining $1/D$. The periods
are among $D/3,D/2,D$, covered by the [three-class theorem](../few_classes/three_classes.md).
For $m=0$ use [the earlier cut](tight_horizon.md).
For $m=1$ with no deadline $D$, apply that cut at $D-1$ instead.
Indeed $N(D-1)=D-3$ and the short task is due by $(D-1)/2$.
So assume the $n-m$ other tasks of the core have deadlines above
$D/2$, with $m\ge1$ and either $m\ge2$ or the maximum of the core
equal to $D$. If $m=a$, density forces all tasks to have deadline
$a$, so take $r=a-m\ge1$ and $a\ge2$.

Write $q_i=a-d_i$ for the $m$ short tasks in nondecreasing deadline
order. The long tasks in the core number $3r-1+\epsilon$, with
deficits $h=D-d$. The excess satisfies
$$
 E=D\rho_{\rm core}-(D-1)
     =\sigma+\sum_{\rm long}\frac h{D-h}\le1,\qquad
 \sigma=\sum_{i=1}^m\frac{3q_i+\epsilon}{a-q_i}.                   \tag{2}
$$
We may set aside $\epsilon$ long tasks of deficit zero. For
$\epsilon=1$, if all $3r$ deficits are positive then
$E\ge m/a+3r/(3a)=1$, so all short deadlines equal $a$ and
all long deadlines equal $3a$. This is a two-class instance with
no tail. For $\epsilon=2$, even $3r$ positive deficits would give
$E\ge2m/a+3r/(3a+1)>1$.

Order the remaining deficits as $h_1\ge\cdots\ge h_{3r-1}$.
Call the first two tasks $B,C$ and group indices $3i,3i+1,3i+2$
into triples $X_i,Y_i,Z_i$. Put $s=\#\{j:q_j>0\}$,
$p=\#\{i:h_{3i}>0\}$ and
$$
 Q=\sum q_i,\quad c_j=1+\sum_{i=1}^j q_i\ (0\le j\le s),\quad
 U=c_s,\quad K_j=\sum_{i=1}^j h_{3i},\quad
 u_j=U+K_j\ (0\le j\le p).
$$

## 2. The spacings

Draw nine rows, repeating lengths $a,a,a+\epsilon$ three times.
The last $\epsilon$ columns of rows 3, 6 and 9 give the set-aside
tasks all three visits.

We check that the columns fit, including the first visits in row 3.
For $0\le i\le p$ and $h=h_{3i+2}$,
$$
               3(K_i+h)\le D-(D-h)\sigma.                         \tag{3}
$$
The prefix of $3i+2$ long deficits has sum at least $3K_i+2h$
and denominators at most $D-h$ in (2). For $Q>0$ we have
$(D-h)\sigma>3Q$ since $h<D/2$. Thus $K_i+h\le a-Q$
for $\epsilon>0$, and $K_i+h\le a-Q-1$ for $\epsilon=0$.
The same conclusions hold for $Q=0$ when $\epsilon>0$.
In particular $u_i+h\le a+\epsilon$.
For the width bound use
$3K_p\le\sum h_j\le D(1-\sigma)$. For $Q>0$ this yields
$K_p\le a-3Q$. If $Q=0$ and $\epsilon>0$ then
$D\sigma\ge D\epsilon m/a>\epsilon$, giving $K_p<a$.
For $Q=\epsilon=0$ we have $\sum h_j<D$.

In this last case the first-visit bound can fail only when
$K_i+h=a$. Then (3) is tight, all first $3i+2$ deficits are the
same $b>0$ and all later deficits vanish. Thus $i=p$ and
$(p+1)b=a$. Cycle through these $3p+2$ tasks on multiples of $b$,
giving wait $(3p+2)b=D-b$. In the remaining $a-p-1$ columns
use one per short task and one per remaining triple, repeating
on rows 1 through 3 for a short task and every third row for
each member of a triple. This case has $E=1$.

Otherwise we have $u_p\le a$ and $u_i+h_{3i+2}\le a+\epsilon$.
For $s=0$ we will need column 2. If $p>0$ and $h_3=1$, increase
$u_i$ to $i+2$ for $1\le i\le p$, retaining $u_0=1$.
We still have the two bounds since $p\le a-2$, the later deficits
are at most one, and in the only delicate case $p=a-2,\epsilon=0$
we have $m=1$ and $h_{3p+2}=0$ by Section 1. All spacings are
at least $h_{3i}$.

The first visit of $B$ at $a+U$ fits. Indeed
$2h_1\le D-(D-h_1)\sigma\le D-3Q$ by (2), so $h_1+U\le2a+\epsilon$.
Also $h_2\le a$ and $h_5\le a-1$ when present, since
$j h_j/(D-h_j)\le1$ for every $j$.

## 3. Nine rows

Use $(j,x)$ for column $x$ of row $j$. For $s>0$, the first short
task takes $(1,1),(1,c_1),(2,1)$, and short task $j$ for $2\le j\le s$
takes
$$
                  (1,c_j),\quad (2,c_{j-1}),\quad(3,c_{j-2}).
$$
Indeed $3\sum_{i\le j}q_i\le a-q_j$ by (2), so $c_j\le a-q_j$.
Each return fits by the nonincreasing $q_i$. Set $R=c_{s-1}$.
For $s=0$ the first short task takes $(1,1),(1,2),(2,2)$ and
$R=2$. In either case the first short task finishes in row 2.

The assignments for $B,C$ and the moving triples are
$$
\begin{array}{c|ccc}
 B &(2,U)&(3,\max(R,U))&(4,R)\\
 C &(3,\min(R,U))&(4,u_p)&(5,u_p)\\
 X_1 &(1,u_1)&(4,U)&(5,R)\\
 Y_1 &(2,u_1)&(5,U)&(6,R)\\
 Z_1 &(3,u_1)&(6,U)&(7,R)\\
 X_i,\ i\ge2 &(1,u_i)&(4,u_{i-1})&(7,u_{i-2})\\
 Y_i,\ i\ge2 &(2,u_i)&(5,u_{i-1})&(8,u_{i-2})\\
 Z_i,\ i\ge2 &(3,u_i)&(6,u_{i-1})&(9,u_{i-2})
\end{array}
$$
Use triple rows only for $1\le i\le p$. The first visits of $C,Z_i$
fit by (3) and Section 2. Those of $X_i,Y_i$ fit since $h_3\le D/4$
when present. A move of three rows shortens $D$ by at least
$h_{3i}$. The first return of $C$ is at most
$2a+\epsilon-1$ and $h_2\le a$. For $B$ the gaps are at most
$a+1,a+\epsilon$ respectively. For $X_1,Y_1$ the last gaps are
at most $a+1$, and for $Z_1$ at most $a+\epsilon+1$.

In each of the first three rows, the columns used are exactly
$$
        \{c_0,\ldots,c_s\}\cup\{u_1,\ldots,u_p\}\cup\{R\}.
$$
Here and below ignore the set-aside end columns. The later rows
use only those columns, with no coincidence because $R$ is
outside the $u$ list and $u_p$ follows the last return at
$u_{p-1}$ if $p>0$. Give the other $m-\max(1,s)$ short tasks
identical columns in rows 1 to 3. Each of the remaining $r-1-p$
triples receives one further column, with first visits on rows
1, 2 and 3 and returns every three rows. These fixed tasks and
triples fill the complement exactly. This schedules the core.

## 4. Later deadlines

Suppose a nonempty tail follows the core, so $E<1$. Its $j$-th
deadline satisfies $e_j\ge jD/(1-E)$. For $E>0$ we use the
[completion by one or two pairs](tight_horizon.md#1-the-core-and-the-later-tasks).
We need empty pairs $D+x,2D+x$ for $e_1$ and $D+y,2D+y$ for $e_2$
if present, with $D+x\le e_1$, $1\le x\le D$ and $2\le y\le D$.
Here $DE>1$ as before. For $E\ge1/2$ a single pair suffices.

**Zero excess.** Here $D=3a$. Give the $m$ short tasks columns
$2,\ldots,m+1$ in the first three rows. Use all other dates
through $D$ except 1 as starts for exact-period long tasks and
repeat them every $D$ days. Pairs with $x=1,y=2$ are free.
Use them and the final dates $3D+1,3D+2$. After deleting idle
dates, append all further tasks in triples. For $j\ge3$ their
first dates are $3(D-1-2m)+3(j-1)+1\le jD$.

**One short task.** For $E\ge1/2$ there is a vacancy in row 6,
since at most $r$ ordinary columns there are occupied. Its copy
in row 9 is free as well. For $0<E<1/2$ finish the short task
on days 1,2,3. Use the [single chain](tight_horizon.md#2-no-short-task-or-just-one)
for all positive long deficits with starting column 4 instead of 1.
The first long task in that chain also gets day 4. The untouched
columns above 4 supply the exact long tasks. This leaves pairs
with $x=1,y=2$.

For this chain we need $4+H+h_1\le D$ when $H=\sum h_i>0$.
For $D\ge12$ use $H+h_1<3D/4$ as in the cited proof. More
sharply $H+h_1\le DE+D(3-2\sqrt2)<0.672D$ by maximizing
$z-z^2/(1-z)$ on $[0,1)$, which suffices for $D\ge10$.
At $D=9$, $h_1\le2$ and $H\le4$. Equality in both would cost
at least $2/7+2/8>1/2$. At 7 and 8 the short task alone costs
at least $1/2$ in (2). At 6 there are two long tasks, one exact
and the other with deficit at most one.

**At least two short tasks and positive excess.** There is a column
$w$ of a short task used in all three first rows, distinct from
$R$ and all $u_i$. Take column 1 when $s\ge2$, or a fixed short
column otherwise. This column is free after row 3, giving pairs
with $x=w,y=a+w$. They suffice for $E>1/3$, since $D+a\le3D/2$.

For $0<E\le1/3$ make the following changes.

* Move the last visit of $B$ to $(5,u_p)$ and that of $C$ to
  $(6,u_p)$. The new gaps are at most $2a+\epsilon+K_p$ and
  $2a$. They fit since $h_1+K_p\le H\le DE\le D/3$ and $h_2\le a$.
  For the enlarged first step we used $\max(R,U)=2$.
* If present move the last visit of $Z_1$ to $(8,R)$.
  Its new gap is at most $2a+\epsilon+1$, legal by $h_5\le a-1$.

The table shows these dates are available. This frees the pair
$x=R$ on rows 4 and 7. We have $R\le1+DE$ by (2) and $DE>1$.
Use this pair and $y=a+w$ as required. This proves (1). $\square$

## 5. Checks

~~~sh
python3 -B 3-Visits/scripts/binary_bands/check_third_cut.py --limit 25 --trials 5000
~~~

The [checker](../../scripts/binary_bands/check_third_cut.py) replayed
23,547 mixed cores in the construction range of Section 1 through
$D=25$, including 220 at density one and 21,459 with at least four
distinct deadlines. The 23,327 cores of density below one received
four tails each, of lengths 1, 2, 3 and 7 at the smallest possible
common deadlines strictly above $D$. These 93,308 replays and
5,000 further seeded trials are finite checks, independent of the
proof. The checker skips the initial reductions to earlier results.
