# Mixed reduction followed by simultaneous Hall displacements

[Common deadlines](README.md) · [Two retained pairs](two_retained_init.md) · [Mixed reduction](../mixed_horizon/second_visit_exchange.md) · [Replay](../../scripts/common_deadline/check_outer_horizon.py)

**Theorem.** Suppose $D\ge4r$, $r\ge1$. Take $D-r$ common tasks
of deadline $D$, then $r$ middle tasks of deadlines $D+s_i$ with
$1\le s_1\le\cdots\le s_r\le D/2$, then any number of outer tasks
of deadlines $E_1\le E_2\le\cdots$ with $E_1\ge2D$ if present.
Density at most one suffices for three visits.

There is no bound on the number $b$ of outer pairs retained by the
compressed two-visit algorithm. Sections 2 and 4 give more general
sufficient conditions allowing middle deadlines up to $3D$.
Section 6 gives examples with $b=r$ even after round peeling.
The general mixed problem of [the earlier construction](two_retained_init.md)
with arbitrary $b$ remains open.

## 1. Reduce the number of outer tasks first

Sort the restoration bounds $d_i,\lceil3d_i/2\rceil,2d_i+1$.
Let $T$ be the last rank whose bound is less than its rank, or zero.
For $T\le3D$ use the [mixed horizon theorem](../mixed_horizon/mixed_horizon.md).
Otherwise the surviving tasks are the common and middle groups and
the first $n$ outer tasks, exactly the labels with deadline below $T$.
In particular $T\le3(D+n)$ and $n>0$.

We construct a full word for these survivors. The Hall path below is
for this word of length $3(D+n)$. To recover the original instance,
keep each survivor's visits up to its mixed demand, close gaps and
[restore omitted visits](../mixed_horizon/second_visit_exchange.md#2-a-single-count-for-all-three-visits)
in sorted order. The later restorations may change the anchors.

Set
$$
 t=\max_{1\le j\le n}\{j-(E_j-3D)_+\},\qquad R=n-t.
$$
For the main theorem $t\ge1$. Otherwise $E_j\ge3D+j$ for all $j$, so $T>3D$
would require some outer second or third bound below $T$.
For the main theorem this is impossible by the size estimate below.
For the general rank tests we simply require $t\ge1$.

Choose a maximizing rank $t+v$. Thus $0\le v\le R$,
$E_{t+v}\le3D+v$ and $E_j\ge3D+j-t$ for $j>t$.
At least $t$ outer tasks must start by $3D$.

## 2. An explicit rank test

For this construction allow $s_r\le D$. Define
$$
\begin{aligned}
 c&=\max\bigl(\{0\}\cup\{j-\lceil(E_j-2D)/2\rceil:1\le j\le t\}\bigr),\\
 u&=\min(c,\lfloor t/2\rfloor),\quad x=c-u,\quad g=t-2u,\\
 a&=t+x,\quad d=r-a,\quad z=(R-g)_+ .
\end{aligned}
$$
The test is
$$
\begin{gathered}
 1\le t,\quad a\le r,\quad 2n\le D,\qquad s_d\le D-2r\ \text{if }d>0,\\
 s_{d+i}\ge\max(i,R)\quad(1\le i\le a),\qquad
 s_{d+i}\ge R+u\quad(a-u<i\le a).                              \tag{1}
\end{gathered}
$$
The first $d$ middle tasks use common triples. The remaining $a$
are active. The first $x$ outer tasks start in row one, the next
$u$ in row two. The rounding in $c$ is important. An outer deadline
$2D+1$ can use the first date of row three.
For $j>c$ through $t$ we have $E_j\ge2D+2(j-c)-1$.

**Why density implies (1) for the theorem.** Put
$W=\sum_i3s_i/(D+s_i)$. Then
$$
 r\ge W\ge\sum_{j=1}^n 3D/E_j\ge nD/(D+n).
$$
Thus $n\le4r/3$ and $T\le3D+3n\le4D$. If $t\le0$ then
$E_1>3D$, so all outer second bounds exceed $T$, proving the
earlier claim. The first $t+v$ outer terms contribute at least
$t+v(3D-t)/(3D+v)\ge t+3v/4$, since $4t+3v\le4n\le3D$.
Every remaining term contributes at least $3/4$. Hence $t\le r$.
If $c>0$ choose a witnessing rank $j\le t$. The first $j$ terms
each cost at least $3D/(2D+2(j-c))$ instead of at most one in
the preceding lower estimate. The gain is at least $c/2$, since
$(j-c)(D-2j-c)\ge0$. Consequently
$$
                  W\ge t+c/2+3R/4.
$$
As $x\le\lceil c/2\rceil$, integrality gives $a\le r$.
Bounding the first $d+i$ weights by $3s_{d+i}/D$ and the others
by one gives
$$
 s_{d+i}\ge \tfrac43(i+c/2-x)+R\ge \tfrac43(i-1/2)+R .
$$
Rounding up gives both rank inequalities, since $a-u\ge u$.
Also $D/2\le D-2r$. This finishes the density argument.

## 3. The calendar

Number the rows of width $D$ starting on days $1,D+1,2D+1$.
All ranks below start at one. Reserve the following common-style
triples in the displayed order.

* Finish $u$ tasks consecutively in the first $3u$ days.
* For $1\le i\le g$ use $(3u+x+i,3u+x+g+i,D+a+i)$.
  The last gap is at most $D$ since $a\le3u+x+g$.

For active middle rank $i$ use
$$
 (D+i,\ 2D+i+\min(i,t-u)+z\mathbf1_{i>a-u},\ 3D+R+i).
$$
The extra part of the first gap is at most $i$ unless $z>0$
and $i>a-u$. Then it is at most $t-u+R-g=R+u$.
The last gap is at most $D+R$.

For the outer tasks use these dates.

* Ranks $1,\ldots,x$ start at $3u+j$ for rank $j$.
  Ranks $x+j$ for $1\le j\le u$ start at $D+a+g+z+j$.
* Give the odd offsets $1,3,\ldots,2(t-u)-1$ of row three
  first to ranks $c+1,\ldots,t$ as firsts, then to ranks
  $1,\ldots,x$ as seconds. The former fit by the definition
  of $c$. If $x>0$ then $g\le1$ and the largest offset is at
  most $3u+1$, so the latter gaps are at most $2D$.
* Rank $j>t$ starts at $3D+j-t$. Give rank $j>x$ its
  second visit at $3D+n+j$ and every rank $j$ its third at
  $3D+2n+j$.

Indeed $R+a=n+x$, so the tail consists of consecutive blocks.
Row-two outer firsts reach their seconds because $g+z\ge R$.
Firsts in row three or later reach them since $2n\le D$.
For rank $j\le x$ the row-three second offset
$2(t-c+j)-1$ is at least $j$, so the last gap is at most $D+2n$.

To check the filling, put $B=a+t-u$. The used row-one offsets
are exactly $1,\ldots,B$. In both later rows they are
$$
       [1,B-u]\ \cup\ [B-u+z+1,B+z].
$$
For row three use $a-u\ge t-u$ and the odd offsets above.
These blocks fit since $B+z+t\le a+t+n\le D$.
Give the remaining common-style tasks the free dates in each
row by increasing rank. Their column numbers weakly decrease.
There are $u+g+D-B=D-a$ common-style triples. Assign the
first $d$ to the inactive middle tasks and the rest to the
true common tasks. This completes the word.

## 4. A second layout with later middle returns

Here is a separate sufficient test for $s_r\le D$.
Choose integers $h,u$ with $1\le h\le a=t-h\le r$, $u\ge0$.
Put $\ell=a-h$, $d=r-a$, $g=a-2u$. Require $2n\le D$, $R\le g$,
$s_d\le D-2r$ if $d>0$, and
$$
\begin{aligned}
 E_{u+i}&\ge2D+\min(2i-1,\ell+i) &&(1\le i\le t-u),\\
 s_{d+i}&\ge\max(i,R-i) &&(1\le i\le\ell),\\
 s_{r-h+1}&\ge D+R-g .
\end{aligned}
$$
Finish $u$ common-style tasks in the first $3u$ dates, then use
$$
 (3u+i,3u+g+i,D+\ell+i)\quad(1\le i\le g),\qquad
 (j,D+j,2D+j)\quad(2a-u<j\le D).
$$
Here $\ell\le3u+g$. Again give the first $d$ such tasks to the
inactive middle group. The first $\ell$ active tasks take
$(D+i,2D+i+\min(i,t-u),3D+R+i)$. Their last gaps fit since
$R\le g\le t-u$. The last $h$ take
$$
           (D+\ell+g+i,3D+R+\ell+i,3D+2n-h+i).
$$
Their first dates fit since $2a\le D$ and $D-g\ge 2a$.
Their next gaps are $2D+R-g$ and at most $2n$, respectively.

For outer rank $j$ take the first date
$$
\begin{cases}
 D+a+g+j & j\le u,\\
 2D+\min(2i-1,\ell+i) & j=u+i,\ 1\le i\le t-u,\\
 3D+j-t & j>t .
\end{cases}
$$
Take the second and third dates $3D+R+a+j,3D+2n+j$.
Row-two firsts reach their seconds by $R\le g$. All other gaps
are at most $D+2n$. Each row uses offsets through $2a-u$ before
the fixed columns. Row three alternates outer firsts and middle
seconds until one group runs out, then finishes the other.
Keeping every middle second at even offset would leave holes
when $u>2h$. The tail blocks are consecutive since $R+a=n-h$.

## 5. Exact Hall deficiency

In Section 3 take donors $x+1,\ldots,t$, and in Section 4 take
$1,\ldots,t$. Call their number $k$. Move their second visits
in order to the last $k$ common thirds through $3D$, temporarily
omitting those thirds. These dates are consecutive and belong to
true common tasks by the rank filling and $D\ge4r$.
Every new anchor is later than its first, and the last gap is at
most $2n+t\le2D$. Restore the anchors and displaced thirds one
donor at a time in any order.

With $j$ unreleased donors the displayed visits match all but $j$
[Hall windows](two_retained_init.md#6-initialization-and-exact-deficiency-at-every-release).
For equality count windows contained through $P=3D+v$.

* All $3(D-a)$ common-style windows fit. Each inactive middle
  anchor is at most $D+2r$ since the first $d$ triples are used
  and the rank filling skips at most $2a$ offsets. Its deadline
  is at most $2D-2r$.
* The active tasks contribute $2a$ in Section 3 or $a+\ell=t$
  in Section 4, counting first windows and row-three anchors.
* The first $t+v$ outer first windows fit by the witnessing
  deadline. Include the $x$ row-three outer seconds in Section 3
  and the $j$ unreleased anchors in either layout.

The sum is $P+j$ in both cases. Thus each relocation decreases
deficiency by exactly one. This certifies a chosen start, not an
arbitrary initial state. When $k=0$ the word is already complete.

**Larger middle deadlines.** Both rank tests also apply to ordered
inputs with $D+s_r\le\min(3D,E_1)$. Compute $T$ on the original
input. When $T>3D$ every middle task survives. For the tests and
calendar only, replace $s_i$ by $\min(s_i,D)$. Neither test uses
density after this change. The word stays valid at the original
deadlines and the forced count still holds. Inactive deadlines did
not change and every active first window still ends by $3D$.
Use the original bounds for restoration.

## 6. Unbounded retained count and a failed rank test

**Inside the main theorem.** Take any $b\ge72$, $r=2b$, $D=7r$,
all $s_i=D/2$, and $r+1$ outer deadlines
$
 E_j=\begin{cases}
 3D-r-2 & j\le b,\\
 3D+3(j-1)&j>b .
 \end{cases}
$
In units of $3D/E_j$ the first $b$ cost at most $20/19$ each
and the remaining $b+1$ at most $14/15$ each. Their sum is
at most $2b=W$. No suffix starting at a middle label can start
by its deadline since $3(D-r)+1>3D/2$. No outer suffix can
start in time since $E_j<3D+3(j-1)+1$. The compressed deletion
threshold is $3D-2r+2j-1$, so deletion stops at exactly $b$.
The mixed reduction discards all $b+1$ later labels and gives
$T=3D+b$. Indeed all $D$ inner triples and the first $b$ outer
firsts have bounds at most $3D+1$. The remaining firsts begin
above $3D+r+1$, and all outer second bounds exceed the full
length $3(D+r+1)$. Thus $n=t=b$, $c=0$, and the path on the
surviving labels starts with deficiency $b$.

**Beyond the middle cutoff.** Take $r\ge22$, $4r\le D\le7r$, and
$$
 s=(1,2,D^{r-2}),\qquad E=((2D+2r)^r,3D+1).
$$
The notation uses multiplicities. The outer cost is at most
$21r/16+1\le3(r-2)/2$, covered by the large middle slacks alone.
No round suffix peels. A suffix containing a middle label starts
after $2D$. A suffix of at least two outer labels starts after
$3D$, and the final label alone would start at $3(D+r)+1$.
The compressed terminal-pair loop removes the last outer pair
at equality and stops at $b=r$. The mixed size is $3D+3$.
Indeed there are $D-r+2$ triples, $r-2$ pairs and $r+1$ singles.
All later bounds begin at $3D+3r$ or higher. To exclude a later
violation, outer thirds exceed $3(D+r+1)$, and before those
thirds there are at most $3D+2r+2$ entries.

Here $t=r$, $v=1$, $c=0$, $R=1$. Section 3 gives $r$ releases.
Changing the second slack to 1 preserves density and all counts.
It breaks (1) at $i=2$, since two middle firsts cannot both
use day $D+1$. Section 4 works with $h=1$ and again gives $r$
releases. Thus failure of the first layout is not infeasibility.

For $r\ge23$ we can also lower $E_1$ to $2D$ in the modified
example. The outer cost is at most $3/2+21(r-1)/16+1$, still
within $3(r-2)/2$. The extra second bound at $3D$ raises $T$
by one. Use $h=u=1$ in Section 4.

**A limitation of both tests.** For $r$ a positive multiple of ten,
take $D=8r$, all $s_i=3D/4$ and $t=4r/5$ copies of $2D+1$.
Even tightening those copies to $2D$ costs at most
$(4/7+2/5)r$ in units of $D/e$ for all exceptions, so the
[slower pairs theorem](slow_pairs.md) already gives feasibility.
Yet $T=3D-r+2t>3D$ since all middle and outer pairs fit below
that rank and their third bounds exceed the full length.
Here $c=t-1$, hence $t+x=3t/2-1>r$. Section 4 would require
a slack of at least $D-r>3D/4$. Neither test is necessary.

## 7. Checks and remaining scope

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_outer_horizon.py --limit 3 --trials 3000
~~~

For $1\le r\le3$, $D=4r$, the checker enumerates the theorem's
middle lists and $1\le n\le\lfloor4r/3\rfloor$ outer deadlines
in $[2D,3D+2n-1]$ at density at most one. It replays 3,025
instances including 2,022 Hall paths. Another 3,000 seeded
instances include 200 path checks. The first family of Section 6 is checked at $b=72,100,200$
with path replay at 72. Both slack lists beyond the cutoff
are replayed for $22\le r\le50$ at $D=4r,7r$, including all
intermediate maximum matchings. The lowered first deadline is tested
from $r=23$ on. The two-test limitation is checked through $r=100$. Further layout tests in Section 4
use the rank conditions alone, without a density filter.

The tests are finite. The larger-deadline observation above is proved analytically only.
The remaining problem includes profiles for which $t+x>r$ and
the longer middle deadlines do not permit the second layout.
