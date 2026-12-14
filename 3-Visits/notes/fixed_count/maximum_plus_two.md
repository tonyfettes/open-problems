# Three visits with maximum deadline at most n+2

[Fixed-count overview](README.md) · [Threshold and obstruction](fixed_count_threshold.md) · [Constructor and checks](../../scripts/fixed_count/check_maximum_plus_two.py)

**Theorem.** Let $n\ge3$ and let $d_1\le\cdots\le d_n\le n+2$ be positive
integers. Suppose
$$
 \rho=\sum_i\frac1{d_i}\le \beta_n=1+\frac{2}{n^3-n}.
$$
Every such instance admits three visits except
$E_n=(n-1,n^{n-2},n+1)$, where exponents denote multiplicities.
In particular the inclusive density-one guarantee holds throughout
this range, with no assumption on the minimum deadline.

The [previous proof](fixed_count_threshold.md#3-a-matching-lower-bound-when-the-largest-deadline-is-at-most-n1)
handles maximum at most $n+1$. Its Section 4 handles minimum at least
$n-1$ and Section 2 proves the obstruction. We prove the remaining case
$d_n=n+2,\ d_1\le n-2$. The proof does not use any finite enumeration.

The construction completes one task in the first row of a three-row
calendar. Its three columns start three chains. Each subsequent step
on a chain uses a new column for the first visit and the previous
column in row two for the second. We use some tasks of deficit one
to control the number of skipped columns. To keep early vacancies
in row two, it may be necessary to stop two chains and continue on
the third. A prefix count then suffices to schedule all the remaining
visits. The earlier [two-long-task construction](two_deadlines_above_n.md)
also uses chains, with a different frame and different constraints
on their ends. Here the number of tasks above $n$ is arbitrary.

## 1. Integer consequences of density

Put $D=n+2$, $g_i=D-d_i$, $G=g_1\ge4$. Let $r,u,v$ count deficits
at least two, equal to one, and equal to zero respectively. Thus
$r+u+v=D-2$ and $v\ge1$. Set $H=\sum_{i=1}^r(g_i-2)$. We have
$$
 u+2v\ge H+1. \tag{1}
$$
Indeed with $s_i=d_i-n$, the identity
$$
 n^2(\rho-1)=-\sum_i s_i+\sum_i\frac{s_i^2}{n+s_i}
$$
gives $\sum s_i>0$ since the summand for task 1 is at least
$4/(n-2)>2n/(n^2-1)$.

If $g_2\le2$, finish task 1 on days 1,2,3, then repeat tasks $2,\ldots,n$
three times in order. By (1), $u+v\ge2$, so the last two first visits
on days $n+1,n+2$ are timely. All earlier first dates for the other
tasks are at most $n$, and their return gaps are $n-1$.

Henceforth $g_2\ge3$. This forces $n\ge5$ since at $n=3,4$ the first
two bounds $d_1\le n-2,\ d_2\le n-1$ and the maximum $n+2$ alone
give density above $\beta_n$. Define
$$
 S_j=\sum_{k\le j}g_k,\qquad
 \eta=\frac{2D}{n^3-n},\qquad
 \sum_i\frac{g_i}{D-g_i}=D\rho-n\le2+\eta .
$$
Here $\eta D<1$ for $n\ge5$. At each positive deficit $g_j$,
$S_j\le (2+\eta)(D-g_j)$, hence $S_j\le2(D-g_j)$ by integrality.
Equality requires all positive deficits to coincide and $j=n-v$.
Indeed the slack charged for a later positive term is at least
$(D-g_j)/(D-1)>\eta(D-g_j)$. If $G>g_j$, the charge for the first
term alone is
$$
 \frac{G(G-g_j)}{D-G}\ge\frac4{n-2}>\eta D.
$$
The last inequality follows from $2n(n^2-1)>(n+2)^2(n-2)$.

If all positive deficits coincide, $(n-v)G\le2(D-G)$ gives
$(n-v)/(D-G)+v/D\le1$. Use a two-class calendar. On day $t$, choose
the short class if $\lfloor t(n-v)/(D-G)\rfloor$ increases, and the
long class otherwise. Cycle through each class in order. Every $D-G$
successive days contain $n-v$ short visits and every $D$ successive
days contain at least $v$ long visits. Keep the first three visits
to each task and delete unused days.

In all remaining cases
$$
 S_j\le 2(D-g_j)-1\quad(1\le j\le n-v),\qquad
 2g_2<D,\qquad G+g_2\le D. \tag{2}
$$
The middle inequality follows at $j=2$. For the last, convexity
bounds the two leading contributions below by
$2(G+g_2)/(2D-G-g_2)$, which would exceed $2+\eta$ if $G+g_2\ge D+1$.

One sharpened estimate will be used only when stopping two chains.
If $S_i>D$ and $i\le j\le n-v$, then
$$
 S_j\le 2D-g_i-g_j-1. \tag{3}
$$
For $g_i=g_j$ this is (2). Otherwise, on multiplying the density
estimate by $D-g_j$, the charge in excess of $S_j$ is at least
$$
 (g_i-g_j)\frac{S_i}{D-g_i}
  +\frac{G(G-g_i)}{D-G}.
$$
Indeed the charge for each $k\le i$ is
$g_k(g_k-g_j)/(D-g_k)$, and one can separate $g_i-g_j$ from
$g_k-g_i$. The displayed bound beats $g_i-g_j+\eta(D-g_j)$.
When $G>g_i$ use $4/(n-2)>\eta D$ as before. When $G=g_i$ use
$S_i\ge D+1$ and $(g_i+1)/(D-g_i)\ge5/(n-2)$. This proves (3)
by integrality.

## 2. Calendar and algorithm

Columns $1,\ldots,D$ have dates $p,D+p,2D+p$. Write
$$
 B=\max(3,g_4),\qquad L=D+1-g_2,\qquad R=D+2-\max(2,g_3).
$$
Task 1 takes all three dates $1,2,B$ **in row one**. This is legal
since $3\le B\le g_2\le D-G$. Mark these columns used and active.
Write the three active columns in increasing order $a<b<c$.

A step for a task of deficit $h$ takes an active column $q$, creates
a new, unused column $p$, and replaces $q$ by $p$ in the active set.
Give the task dates $p,D+q$. The required bounds are
$$
 q+h\le p\le D-h. \tag{4}
$$
In particular their gap $D+q-p$ is legal.
All columns that cease to be active stay used. At the end, each of
the $v$ untouched columns gives one deadline-$D$ task the pair
$p,D+p$. We will prove that the three remaining active columns,
exactly the vacancies in row two, satisfy
$$
 a\le L,\qquad b\le R,\qquad c\le D-1. \tag{5}
$$

Call tasks $2,\ldots,r$ the main tasks. Process them in this order.
Tasks of deficit one are available as needed. In the ordinary part
of the algorithm, always take $q=a$, so previously popped columns
are below $a$ and the only used columns at or above $a$ are $a,b,c$.
Let $\ell$ count the unused columns below $a$ and put $m=v-\ell$.
Initially $\ell=0$ and $m=v$. For the next main task $i$ put
$h=g_i$ and use the following rules in order.

1. If $b>L$, stop the ordinary part and apply the single-chain rule below.
2. If $\min(b-a,h)>m$, advance $a$ by $b-a-m$ unit steps. Each uses
   one deficit-one task and $p=a+1$. In particular $b-a=m$ afterwards.
3. Tentatively put $p$ at the least unused column at least $a+h$.
   If $p>R$, stop the ordinary part and apply the single-chain rule
   starting with task $i$. Otherwise perform the main step with this $p$.

Also test $b>L$ once after the main tasks. If a stopping test fires,
**freeze** $a,b$, and process all remaining positive deficits in order
on column $c$ only, each time with $q=c,\ p=c+h$ for the current $h$.
This includes all remaining ones. The proof will show that no unit
step can precede a stopping test that fires.

If neither test ever fires, use the remaining ones to advance the
smallest column up to $b-1$, then the middle column up to $c-1$,
then the largest column with no further restriction. Stop when no
ones remain. All these steps have $p=q+1$.

## 3. Invariants and availability of ones

For an ordinary main step define its excess $\delta=p-a-h$ using
the current $a$ after any inserted ones. Only $b,c$ can block the
proposed column, so $\delta\in\{0,1,2\}$. Write $K$ for the sum of
these excesses. Write $w$ for the number of inserted ones. Just
before task $i$ (including any insertions before it), or at
$i=r+1$ after the main steps,
$$
 a=i+w+\ell,\qquad
 a+b+c=3+B-G+S_{i-1}+K+w. \tag{6}
$$
The first identity counts popped and skipped columns. The second
adds the increments. In particular, with
$F=\sum_{j=i}^r(g_j-1)$, we have
$$
 D-c\ge F+b-K+G-B-m. \tag{7}
$$
In fact substitute $S_{i-1}=H+2(i-1)-\sum_{j=i}^r(g_j-2)$ in (6),
use $D=r+u+v+2$ and $a=i+w+v-m$. The difference between the left
and right sides of (7) is exactly $u+2v-H-1$.

The first main step uses $a=1,\ p=1+g_2$ without a collision or
an insertion. It meets (4) by (2) and $p\le R$. The active triple
becomes $2,B,1+g_2$. At all subsequent ordinary steps,
$$
 a-K\ge2,\qquad b-K\ge B,\qquad c-K\ge h+1 \tag{8}
$$
where the last bound refers to a pending main task. Furthermore
$a-K\ge B-1$ after the second main step.

To verify these inequalities, $a-K$ never decreases. The change in
$a$ is at least one, and for $\delta=2$ the old $b=a+h$, so the
change is at least two. For the second main step we have $b=B$ and
$h=g_3\ge B$ or $(B,h)=(3,2)$. Its proposal $a+h$ exceeds $B$, even
if ones have just been inserted. Hence $\delta\le1$ and the new
$a-K\ge B-1$, giving $b-K\ge B$ thereafter. Finally, each new
main column minus the new $K$ equals the preceding $a-K$ plus the
deficit just used. The maximum can only be larger, and intervening
unit steps leave the maximum unchanged. This gives the last bound.

A main step increases $\ell$ by $\min(b-a,h)-1$. Unit insertions
leave $\ell$ unchanged. Thus the rule preserves $m\ge1$ and any
first insertion makes $m=1$ just after its main step. It remains
one thereafter in the ordinary part. To see there are enough ones,
put $x=b-a,\ y=c-b$. Since
$D-c=(r-i+1)+(u-w)+m+2-x-y$, (7) gives
$$
 u-w\ge \sum_{j=i}^r(g_j-2)+x+y+b-K+G-B-2m-2.
$$
At an insertion, $x>m$ and $b-K\ge x+2$ by (8), so this supplies
at least $x-m$ ones. They fit strictly below $b$.

## 4. First visits and the stopping tests

**Before any insertions.** For $i\ge3$ the following estimate holds
for the tentative column, including collisions:
$$
 2a+h+2\delta\le S_{i-1}+1. \tag{9}
$$
By (6) with $w=0$ it suffices that
$c-K+(b-a)+G-B\ge h+2+2\delta$. This follows from (8) if $\delta=0$.
For $\delta=1$, $c\ge a+h$ gives a lower bound
$h+b-K+G-B\ge h+G\ge h+4$. For $\delta=2$ we have $b=a+h$ and
$c=b+1$. This cannot be the second main step. Thus
$b-K\ge B-1+h\ge B+1$, and the lower bound becomes
$h+1+b-K+G-B\ge h+6$.
Combining (9) and (2) gives $2p\le S_i+1\le2(D-h)$.

**After insertions.** From the first step with insertions onwards,
immediately before each main step $b-a=m<h$. Indeed the first
insertion enforces it, and when $m=1$ the rule closes any gap
larger than one. Thus $\delta\le1$ and
$$
 D-a\ \ge\ h-1+c-K+G-B\ \ge\ 2h
$$
by (7) and (8). If $\delta=1$, then $c=a+h$, so $c-K\ge h+2$,
giving the extra unit in $D-a$ needed for (4).
After this main step, $m=1$ gives $D-c\ge G-1$ by (7) and (8).
These same estimates can be applied to the tentative update before
testing $p>R$, since they only count columns and do not presume its
success. Thus $c\le L<R$ at every such update. Neither stopping
test can fire after a unit insertion.

**Stopping with $b>L$.** Throughout the ordinary part, $a\le L$
and $c\le R$ at the beginning of each iteration. The preceding
iteration, if there was one, had $b\le L$ and put $p\le R$.
At a stop with $b>L$ we have $a-K\ge B-1$. Indeed the first update
left $b=B\le L$. Consequently
$$
 a+b-K\ge D+1+B-G .
$$
There have been no insertions. By (6), the new column for every
remaining task $j$ in the single-chain part, including any ones, is
$$
 c+\sum_{k=i}^j g_k=3+B-G+S_j-(a+b-K)\le D+1-2g_j\le D-g_j, \tag{10}
$$
using (2). Both frozen columns meet (5).

**Stopping before crossing $R$.** Here $p=a+h+\delta\ge D+3-g_3$
and $p>c$. Since $b-K\ge B$ and $b-K\ge B+1$ if $\delta=2$,
$$
 a+b-K\ge D-h+2+B-G. \tag{11}
$$
We have $S_i>D$. To see this, in the tentative update the new
maximum is $p$, the new minimum minus the new $K$ is at least
$B-1$, and the new middle column is at least two. The first main
step cannot trigger this test. Hence (6) gives
$S_i\ge p+G-2\ge D+1$.
Use (3) in place of (2) in the formula in (10). By (11) each new
column is at most
$$
 3+B-G+(2D-h-g_j-1)-(D-h+2+B-G)=D-g_j.
$$
Again (5) holds for the two frozen columns. In both single-chain
cases (4) gives the last inequality in (5) for the largest column
if any step remains. Otherwise it already holds since $1+g_2$
and all ordinary main columns are at most $D-2$.

**No stop.** The final ordinary state has $b\le L,\ c\le R$. At
the end of the unit steps the two smaller columns are at most the
old $b-1,c-1$, respectively. With $a,b,c,w,m$ measured just before
these unit steps, the final maximum is
$$
 \max(c,a+u-w+2)=\max(c,D-m)\le D-1 .
$$
This proves (4) for the unit steps and completes (5). Every column
created in the entire algorithm was new. In particular there are
exactly $D-(3+r-1+u)=v$ untouched columns as required.

## 5. Matching the third visits

All tasks other than task 1 have so far received dates $p,D+q$
satisfying (4), or a pair with $p=q$ for deficit zero. Write
$e=2D+q-h$ for the due date of the last visit of a task of deficit
$h$. Match the remaining visits in increasing order of $e$ to
the unused dates in increasing order. A match earlier than $D+q$
just splits a legal gap. All of row one is already occupied.

Before $2D$, the only possible demands come from tasks 2 and 3.
Task 2 has $q=1$ and task 3, if it is a main task, has $q\ge2$.
After these two main steps the smallest active column is at least
$B\ge g_4$. Later main steps have $q\ge B$ even after a switch to
one chain. A deficit of at most one gives $q\ge h$ anyway.
By (5) the vacancies $D+a,D+b$ are early enough for those two
demands. For $t\ge0$ all three vacancies and $t$ more dates in
the third row are available by $2D+t$ (up to the end of that row).
At most $t$ jobs have $q\le t$. We prove that at most three further
jobs satisfy
$$
 q>t,\qquad q-h\le t. \tag{12}
$$

First, at most three **main** tasks can satisfy (12). On any one
of the three chains the next main task uses a column at least
$q+h$ after a main step from $q$ of deficit $h$, and its deficit
is at most $h$. Thus only one main task per chain can satisfy (12).

The only other possible crossing is a deficit-one task at $q=t+1$.
All positive-deficit steps use strictly increasing $q$ throughout.
If there is a main step after this unit step, the unit was inserted
in the ordinary part. Let $j$ be the first subsequent main task and
write $p_j,q_j$ for its columns. We have $q_j\ge t+2$ and
$p_j\ge q_j+g_j$. After that step $m=1$ permanently and no switch
can occur. If there are at least two more main tasks, write
$\alpha<\gamma<\lambda$ for the active columns just after step $j$.
The rule gives
$$
 q_{j+1}=\gamma-1,\qquad
 q_{j+2}=\min(\lambda,p_{j+1})-1.
$$
Here $p_{j+1}\ge\gamma-1+g_{j+1}>\gamma$.
Since $\lambda\ge p_j$ and $\gamma\ge q_j+2$ we obtain
$q_{j+2}\ge t+1+g_{j+2}$. Neither this nor any later main task
satisfies (12). Thus even with the extra crossing at $t+1$ there
are at most three. This proves every matching prefix bound.
Deleting idle days now gives the desired $3n$-day word.

## 6. Finite checks and a failed simplification

Dropping the stopping rules can cause late vacancies. For example, take
$$
 D=229,\qquad (210,210,217,219,227^{195},229^{28}).
$$
Its density is $4117313078/4117313515<1$. Without either stop, the
three final active columns are $212,213,214$. The first vacancy on
day 441 is too late for task 2, due on day 440. The single-chain
rule succeeds. This is a failure of that particular construction.

The [checker](../../scripts/fixed_count/check_maximum_plus_two.py)
runs the construction, checks the arithmetic invariants, then calls
the [shared day-by-day verifier](../../scripts/calendars/verify_theorems.py)
on the compacted word. The finite tests have no role in the preceding
proof. From the repository root run

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_maximum_plus_two.py --max-D 27 --trials 20000
~~~

The exact enumeration generates every sorted profile with $5\le D\le27$,
$n=D-2$, maximum exactly $D$, $G\ge4$ and $\rho\le\beta_n$, using
integer weights. Among the seeded trials the generator retains only
inputs with $G\ge4$.

| Sample | Direct | Two classes | Ordinary | Inserted ones | Frozen chains | Total |
|---|---:|---:|---:|---:|---:|---:|
| Exhaustive | 19,161 | 330 | 723,063 | 16,100 | 0 | 758,654 |
| Seeded | 444 | 1,264 | 15,586 | 311 | 1 | 17,606 |

Separate regressions force both stopping tests and a stop just
before the final unit steps. The exact-ceiling profile
$(5,5,7,8,9,9,9)$ has density $841/840$ and exercises the
construction above one.
