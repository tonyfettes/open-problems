# A frequent minimum and deadlines up to twice the minimum

[Common deadlines](README.md) · [Constructor and replay](../../scripts/common_deadline/check_slow_pairs.py) · [Fixing a frequent maximum](longest_chains.md)

**Theorem.** Write $D$ for the minimum deadline. Suppose there
are $D-r_0$ tasks of deadline $D$, all other deadlines are at
most $2D$, and the density is at most one. If $4r_0\le D$
there is a three-visit schedule. In particular the number of
other deadlines and their multiplicities can grow with $D$.

The construction finishes a few minimum-deadline tasks in
consecutive triples. All other tasks of that class can keep
fixed columns modulo $D$. Some movement is needed in general.
For example, at $D=60w$ take $D-3$ copies of $D$, one $84w$
and four $105w$. These meet the theorem at density one.
The [fixed-residue obstruction](../single_band/fixed_residue_limits.md)
rules out keeping the whole minimum class fixed by a finite
check after normalization. Here just one such task retires
early. The proof below is independent of that computation.

## 1. Selecting the tasks that start after day D

There are $k_0$ other tasks with deadlines $D+q_i$, where
$1\le q_1\le\cdots\le q_{k_0}\le D$. Write
$$
         n=D+g,\qquad g=k_0-r_0,\qquad
         F(q)=\frac{D-q}{D+q}.
$$
If $g\le0$ use three rounds. Otherwise density gives
$$
      \sum F(q_i)\le 2r_0-k_0=r_0-g,\qquad 0<g\le r_0 .          \tag{1}
$$
Take the longest suffix of length $k\le3g$ whose $j$th
entry is at least $j$ for all $j$. Shorten the preceding
$b=k_0-k$ deadlines to $D$. Put $r=r_0-b=k-g$, so we now
have $D-r$ common tasks. Renumber the remaining offsets
$q_1,\ldots,q_k$. We will bound the cost of this shortening
directly, without assuming the new density is at most one.

If $k=3g$, retire $g$ common tasks on the first $3g$ days
using three consecutive days each. The $D$ remaining tasks
then receive three identical rounds, in order of deadline.
The common tasks start by $D$, and suffix task $j$ starts on
day $D+j\le D+q_j$. This is the same opening as for a
[band of slower tasks](../single_band/single_band_slow_chains.md#slow-tasks-with-average-reciprocal-ratio-above-two-thirds).

Suppose henceforth $k<3g$. Define
$$
   P=r-g,\quad G=3P,\quad m=2g-r=3g-k>0,\quad
   R=G+m=r+P,\qquad k=G+2m .
$$
We will use the following consequences of (1).
With $h=\#\{i:q_i<4r/3\}$, they are
$$
\begin{aligned}
   P&\ge0,\qquad \#\{i:q_i<G\}\le 11P/5,\\
   \sum_{i=1}^k\min(F(q_i),1/3)+h/6&\le P .                    \tag{2}
\end{aligned}
$$

### Paying for the shortened prefix

If $b>0$, prepending the previous entry would violate the
suffix test. Thus for some $1\le j\le k$ we have $q_j\le j$,
since the prepended entry itself is positive. All $b$ deleted
offsets were at most $j$. By (1),
$$
        \sum_{i=1}^k F(q_i)\le P+2bj/(D+j).
$$
Subtract $2b/(D+j)$ from each of the first $j$ costs for
purposes of (2). For $b=0$ set $j=0$ and make no change.
The resulting costs sum to at most $P$.

We claim $3b+2j\le D$. Indeed $j\le k_0\le2r_0\le D/2$.
For $j\le D/3$ the deleted costs in (1) are at least $1/2$
each. For $j>D/3$, the $b+j$ original offsets through this
witness each cost at least $1/3$, and $j>r_0-g$. In either
case $b\le2(r_0-g)$, so
$$
         3b+2j\le b+2k_0\le4r_0\le D .
$$
Thus each adjusted cost in the first $j$ is at least
$(D-j-2b)/(D+j)\ge1/3$. This proves $P\ge0$, $j\le G$,
and the second line of (2) without $h/6$. In particular
$$
     g\le r,\qquad 0\le P<r/2,\qquad R\le3r/2\le3D/8 .
$$

All first $j$ entries and those with $q_i<G$ have adjusted
cost at least
$$
      (D-G-2b)/(D+G)\ge5/11 ,
$$
since $G\le3r/2$ and $D\ge4(r+b)$. This proves the count in
(2) and gives $j\le11P/5<4r/3$. Hence every entry with
$q_i<4r/3$ has adjusted cost at least
$(D-4r/3-2b)/(D+4r/3)\ge1/2$, leaving the extra $h/6$
in (2).

## 2. Calendar of pairs

Retire $P$ common tasks in the first $G$ days. A column
$p\in[1,D]$ consists of dates $p,D+p,2D+p$. We will use
$R$ columns including $1,\ldots,G$, leaving the other
$D-R=D-r-P$ columns for the remaining common tasks.

Call the first $G$ suffix tasks guards. Pair the remaining
$2m$ consecutively. All paired offsets are at least $D/2$
since every smaller offset contributes $1/3$ to (2).
For pair $i$ write its two deadlines as
$2D-A_i,2D-B_i$, with $A_i\ge B_i\ge0$. Thus
$$
           D/2\ge A_1\ge B_1\ge A_2\ge B_2\ge\cdots.
$$
Put $f(z)=z/(2-z)$, so $F(q)=f(1-q/D)$.
The first $G+2i-1$ terms in the sum in (2) each contribute
at least $f(A_i/D)$. Solving this inequality gives
$$
        \frac D2-A_i
        \ \ge\ \frac{D(2i-1+h/2)}{2(4P+2i-1-h/6)}
        \ \ge\ i+h/2 ,                                          \tag{3}
$$
since $4P+2m=2r$ and $D\ge4r$.

A guard of offset $q$ starts at $D+x$ for its own source
$x\in[1,G]$ with $x\le q$. Call it available for a path
if $q\ge D/2$. We give the first $h$ guards their sources
in order, then place the first $\min(m,\#\text{ available})$
available guards, then the rest in order. Indeed $h\le G$
by (2) and the first $h$ are unavailable. The promoted guards
can use any source since $G\le3D/8$. Any guard pushed back
with $q<G$ has new position at most
$11P/5+m=r+P/5<4r/3\le q$ by (2). The other guards meet
the bound by $q_i\ge i$ or $q_i\ge G$.

A path begins at a source $x$. For each pair $i$ along it,
write $y$ for the preceding column (initially $x$) and
choose a fresh column $p$ with
$$
                   y+A_i\le p\le D-B_i .                        \tag{4}
$$
Use the two calendar rows below, where the unspecified visits
will be after $3D$. Replace $y$ by $p$.
The last column $v$ of the path must satisfy $v\le x+q$.
With no pairs put $v=x$. A pair with $A_i=0$ can just use
its own fresh column $p=y$ independent of any path.

| Task | First visit | Second visit | Third visit |
|---|---|---|---|
| Guard | $D+x$ | $2D+v$ | tail |
| $2D-A_i$ | $p$ | $2D+y$ | tail |
| $2D-B_i$ | $D+p$ | tail | tail |

Each pair adds one column. In row three the path uses each
of its columns once, including the source. The first two
rows are disjoint within each row by construction. All first
waits and gaps shown meet the deadlines by (4), the choice
of the source and $v\le x+q$.

For a used column $w$, let $a(w)$ be its increasing rank
among the $R$ columns. On days $3D+1,\ldots,3D+R$ put each
guard at rank $a(v)$ and each second member of a pair at
rank $a(y)$. These are exactly the row-three columns, each
used once. Since $a(w)\le w$, the guard has gap at most $D$
and the second member has gap at most $2D+y-p\le2D-B_i$.
On day $3D+R+i$ finish the first member of pair $i$.
Its last gap is at most $D+k\le3D/2$ since $k\le2r\le D/2$.
On day $3D+k+i$ finish the second member. The entire tail
has length $k+m=3g\le3D/4$.

## 3. Choosing paths without collisions

Set aside the pairs with $A_i=0$ until the end. Read the
others in order, using a new available guard of offset $q$
for each path. Take the longest prefix satisfying
$$
                        \sum A_i\le q-R .                        \tag{5}
$$
If even the first pair fails (5), make it a special path
of length one. No more than $m$ paths are needed, so all
guards used for paths have the promoted sources.

Place all special paths first. For path number $l$ among
**all** paths, its source is $x=h+l$ and its sole pair has
index $i\ge l$. Set
$$
                        p=\lfloor(D+h)/2\rfloor+l .
$$
These columns are distinct and exceed $G$. By (3),
$p-x=\lfloor(D-h)/2\rfloor\ge A_i$ and $p\le D-B_i$.
Also $p-x\le D/2\le q$, so this is a legal path even
when $A_i$ is almost $D/2$.

Next place each ordinary path. Take the least unused
column $p\ge y+A_i$ at every step. Each blocked column
can delay this strictly increasing path at most once and
the $x$ initial columns $1,\ldots,x$ never delay it.
By provisionally allowing unbounded columns, its last point
is at most
$$
                   x+\sum A_i+(R-x)\le q .
$$
Here $q\le D-A_i\le D-B_i$ for every pair by the order.
So (4) holds and the guard meets its last-column bound.
Any set-aside pair fits an arbitrary unused column.

### There are enough guards

On failure, all available guards have a path closed by a
further pair of positive $A_i$. We show that every such guard
and the pairs on its own path together cost more than $1/3$
in the sum in (2). Every unavailable guard already costs
$1/3$. Thus failure contradicts $G/3=P$, including when
there are no available guards, since the unplaced positive
pair has positive cost.

For the closed path put $z=1-q/D\in[0,1/2]$. Denote its
normalized displacements $A_i/D,B_i/D$ by $a_i,b_i$,
renumbering from 1. Write $a_*$ for the first displacement
of the next pair. Each $b_i$ is at least the next $a$.
By (5) and $R\le3D/8$, even for a special path,
$$
                  z+\sum a_i+a_*>5/8 .                         \tag{6}
$$
The charge is $f(z)+\sum(f(a_i)+f(b_i))$.

* If there is just one pair, convexity and (6) give a charge
  greater than $3f(5/24)=15/43>1/3$.
* On longer paths write $C=5/8-z$. The paired displacements
  sum to more than $C$ by (6), since the last $b_i$ covers
  $a_*$. For $z\ge3/10$ the charge is therefore greater than
  $5/16+z^2/4>1/3$ by $f(v)\ge v/2+v^2/4$.
* If $z\le3/10$, the $a_i$ after the first sum to more than
  $(C-z)/2$, since $a_1\le z$ and $a_*$ is at most that sum.
  The $b_i$ cover these $a_i$ as well as $a_*$. Thus the
  paired displacements sum to more than $C+(C-z)/2$.
  The charge exceeds $15/32-z/2+z^2/4$, decreasing on
  this interval and still greater than $1/3$ at $3/10$.

This completes the construction. $\square$

## 4. Independent replay of the dates

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_slow_pairs.py --limit 19 --boundary 80 --trials 30000
~~~

The [checker](../../scripts/common_deadline/check_slow_pairs.py)
constructs every visit, including the fixed columns, then checks
the deadline multiset, waits, and distinctness of the full date
set. For $4\le D\le19$ it enumerated all lists of periods in
$(D,2D]$ with least integral $r_0=\lceil\sum D/d_i\rceil$
at most $D/4$ and more than $r_0$ entries, giving 312,151
calendars. Only that least $r_0$ was used per list.

There were also 1,591 boundary cases and 30,000 seeded trials.
The former include the following scaled examples for $1\le w\le80$.

* $D=36w$, $r_0=9w$, with $w$ deadlines $37w$ and $13w$
  deadlines $59w$. The $w$ earliest sources are unavailable
  and the algorithm places $w$ special pairs.
* $D=28w$, $r_0=7w$, with $7w$ deadlines $44w$ and $5w$
  deadlines $55w$. A special path and an ordinary path of
  length greater than one occur together at $w=1$.

These finite regressions are separate from the theorem.
