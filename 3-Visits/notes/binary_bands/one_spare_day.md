# Two chains when at most one day is spare

[Three visits](../../README.md) · [Binary bands](README.md) · [Constructor and verifier](../../scripts/binary_bands/check_one_spare_day.py)

**Theorem (analytic).** Let $D$ be the largest of $n$ positive integer
deadlines and $m$ the number at most $D/2$. If
$$
                 \rho=\sum_j 1/d_j\le1,\qquad n+m\ge D-1,         \tag{1}
$$
then three visits can be scheduled. There is no bound on the minimum
deadline, the multiplicities or the number of distinct deadlines.

By day $D$ every task needs a visit and the first $m$ need at least
two. Condition (1) leaves at most one day after this count. It is
important that we count **at most two** per task here. For example,
the theorem covers arbitrarily many short deadlines below $D/2$ and
long deadlines below $D$ varying at the same time. It leaves open
instances with $n+m\le D-2$. [An arbitrary cut](tight_horizon.md) extends the result to a count made before the last deadline.

One way to see the range of (1) is to take $D=2a$, $m$ short tasks
of deadlines $a-q_i$ and $2(a-m)-1$ long tasks of deadlines
$2a-h_j$. It suffices that
$$
       \sum_i\frac{2q_i}{a-q_i}+\sum_j\frac{h_j}{2a-h_j}\le1,
$$
where $0\le q_i,h_j<a$ and some $h_j=0$. For fixed positive $k$,
take $a=10k^2$, $m=5k^2$, and use deficits $1,\ldots,k$ once
each in **both** groups, all others zero. The sum is at most
$2k^2/(a-k)+k^2/(2a-k)<1$.

## 1. Bookkeeping and the two lists of columns

Since $D\rho\ge n+m$, equality $n+m=D$ forces deadlines $D$ or
$D/2$. Repeat columns of length $D$, using two opposite columns
for each deadline $D/2$ and one column for every other task. Keep
the first three occurrences. If $m=0$ and $n=D-1$, use the
[maximum $n+1$ construction](../anchors/tight_pairs.md#one-more-day-than-tasks).
Henceforth $m>0$ and $n+m=D-1$.

Write $D=2a+\epsilon$ with $\epsilon\in\{0,1\}$. There are $m$
short tasks, in nondecreasing deadline order, with deadlines
$a-q_i$, and $2r-1+\epsilon$ long tasks, with $r=a-m\ge1$.
Draw six rows of lengths $a,a+\epsilon,a,a+\epsilon,a,a+\epsilon$.
If $\epsilon=1$ use the extra last column in the even rows for
one task of deadline $D$. The other long tasks have deadlines
$D-h_j$ with
$$
 a+\epsilon>h_1\ge\cdots\ge h_{2r-1}\ge0 .
$$
Call the first one $B$ and name the pairs of ranks $2i,2i+1$
respectively $X_i,Y_i$. The density condition reads
$$
 \sigma+\sum_j\frac{h_j}{D-h_j}\le1,\qquad
 \sigma=\sum_i\frac{2q_i+\epsilon}{a-q_i}.                       \tag{2}
$$

Let $s$ count positive $q_i+\epsilon$ and $p$ count positive
$h_{2i}$. Define the following columns, using one-based indices
within each row.
$$
 \begin{aligned}
 Q&=\sum_i q_i,\qquad c_j=1+\sum_{i=1}^j(q_i+\epsilon)
                         &&(0\le j\le s),\\
 K_j&=\sum_{i=1}^j h_{2i},\qquad u_j=c_s+K_j
                         &&(0\le j\le p).
 \end{aligned}                                                   \tag{3}
$$
In particular $c_0=1$, $u_0=c_s=1+Q+\epsilon m$. These increasing
columns fit within $a$. Indeed (2) gives
$$
      2K_p\le\sum h_j\le D(1-\sigma),\qquad
      \sigma\ge (2Q+\epsilon m)/a .
$$
For even $D$ and $Q>0$ this gives $K_p\le a-2Q$. For $Q=0$
we have $2K_p<D$ when any term in the sum has positive
deficit, and otherwise $K_p=0$. For odd $D$ we get
$K_p\le a-2Q-m$. If $Q=0$, equality $K_p=a-m=r$ would give
$\sum h_j\ge2r$ and the long part of (2) at least $2r/(2a)=1-\sigma$.
Equality would require $2r$ positive unit deficits among $2r-1$
tasks. Thus $u_p\le a$ throughout.

We will move $X$ tasks from $u_i$ towards preceding columns on
successive odd rows. For the $Y$ tasks on even rows we need a
second list $v_0,\ldots,v_p$. In particular the **first** visits
of $B,Y_1,\ldots,Y_p$ already cost $a$ days before their columns.
The following inequality controls them. For $0\le i\le p$ and
$h=h_{2i+1}$,
$$
                  2(K_i+h)\le D-(D-h)\sigma.                     \tag{4}
$$
In fact the first $2i+1$ deficits have sum at least $2K_i+h$,
and each denominator in (2) is at most $D-h$ on this prefix.

## 2. Allowing the even rows to start earlier

Suppose $s>0$. For even $D$, (4) gives $K_i+h<a-Q$ since
$(D-h)\sigma>2Q$. Set $v_i=u_i$. For odd $D$ define
$$
 \lambda=\max\big(\{0\}\cup
       \{u_i+h_{2i+1}-a-1:1\le i\le p\}\big),\qquad
 v_0=\min(u_0-\lambda,a+1-h_1),\qquad
 v_i=u_i-\lambda\quad (1\le i\le p).
$$
Both choices satisfy
$$
 \begin{gathered}
       v_i+h_{2i+1}\le a+\epsilon,\qquad
       2\le v_0\le u_0,\qquad u_0-v_0\le a-h_1,\\
       v_i>u_0,\qquad v_i-v_{i-1}\ge h_{2i}\quad(1\le i\le p).
                                                               \tag{5}
 \end{gathered}
$$
For odd $D$ the first bound holds by construction. Also
$(D-h)\sigma>m+2Q\ge1$, so (4) implies $K_i+h\le a-1$.
This gives $v_0\ge2$. For the return of $B$ use
$$
   2h_1\le2a-m-2Q,\qquad
   h_1+K_i+h_{2i+1}\le\sum_j h_j\le2a-m-2Q\quad(i\ge1).
$$
The first follows from (4) at zero and integrality, the second
from (2). They imply $u_0-v_0\le a-h_1$. Finally $\lambda<h_2$
when $p>0$, since every $u_i\le a$ and $h_{2i+1}\le h_2$. This
gives the strict separation from $u_0$. The spacings follow
directly from (3).

## 3. When every short deadline equals the half period

Now $s=0$, so $\epsilon=0$, $u_0=1$ and $m\ge1$. If
$u_i+h_{2i+1}>a$ for some $i$, (4) is an equality with
$K_i+h_{2i+1}=a$. Thus all the first $2i+1$ deficits equal the
same $b>0$, and the later ones vanish. We have $i=p$ and
$(p+1)b=a$. Cycle through these $2p+1$ long tasks on the multiples
of $b$, with wait $(2p+1)b=D-b$. Of the $a-(p+1)$ other columns
in a row, use $m$ for the short tasks and the remaining $r-1-p$
for pairs of tasks of deadline $D$, one on odd rows and the other
on even rows. This completes the equality case.

Otherwise make one adjustment if $p>0$ and $h_2=1$. Increase
every $u_i$ for $i\ge1$ by one, so $u_i=i+2$. Still
$u_i+h_{2i+1}\le a$ since $p\le a-2$, all these deficits
are at most one, and $p=a-2$ forces $r=a-1$ and
$h_{2p+1}=0$ (the last deadline is $D$). Use $v_i=u_i$.
Now column 2 is outside both lists and their spacings are at
least $h_{2i}$. This column will allow a short task to finish
one row early.

## 4. The calendar

Write $(j,x)$ for column $x$ of row $j$. All dates are listed
in chronological order. There are two cases for entering the
long chains.

**If $s>0$**, put the first short task at
$(1,c_0),(1,c_1),(2,c_0)$ and short task $j=2,\ldots,s$ at
$$
                    (1,c_j),\quad (2,c_{j-1}),\quad(3,c_{j-2}).
$$
The first task's first gap is $q_1+\epsilon\le a-q_1$ by (2).
For $j\ge2$ put $Q_j=\sum_{i\le j}q_i$. Inequality (2) gives
$2Q_j+j\epsilon\le a-q_j$, hence $c_j\le a-q_j$ if $Q_j>0$.
For $Q_j=0$ use $c_j\le a$. The gaps between rows are
$a-q_j-\epsilon$ and $a-q_{j-1}$, both legal. The first of these
formulas also applies to the first task's last gap.

If column $v_0$ is occupied in row two, shift the consecutive run
of occupied cells starting there one column to the right, up to
the first vacancy. This occurs only for odd $D$, so the first gap
between rows can grow by one. The last gap of every affected
three-row task decreases. The first vacancy is at or before $u_0$.
Column 1 stays occupied since $v_0\ge2$. If $s<m$, place the other
$m-s$ short tasks in identical columns of rows one to three outside
the two lists $c,u$. Here $D$ is even, so $v=u$ and there is no
shift. There are enough columns since $m+p+1\le a$.

Set $R=c_{s-1}$ and $J=1$. Give task $B$ the following dates.
$$
\begin{array}{c|ccc}
 p>0 &(2,v_0)&(3,u_0)&(3,u_p)\\
 p=0 &(2,v_0)&(3,R)&(3,u_0)
\end{array}
$$
Its first visit and next gap follow from (5), since the gap is at
most $a+\epsilon+u_0-v_0$. Its last gap is within one row.

**If $s=0$**, use $(1,1),(1,2),(2,2)$ for the first short task.
Put the other $m-1$ short tasks in identical columns of rows one
to three outside $2,u_0,\ldots,u_p$. This is possible since
$m+p+1\le a$. Set $R=1$, $J=2$ and give $B$ the dates
$$
\begin{array}{c|ccc}
 p>0 &(2,1)&(3,2)&(3,u_p)\\
 p=0 &(2,1)&(3,1)&(3,2).
\end{array}
$$
The waits are at most $a+1$, as is legal for every long task
in this even case.

**In both cases** use the following dates for the moving pairs.
$$
\begin{array}{c|ccc}
 X_1 &(1,u_1)&(3,R)&(4,J)\\
 Y_1 &(2,v_1)&(4,v_0)&(5,J)\\
 X_i,\ i\ge2 &(1,u_i)&(3,u_{i-1})&(5,u_{i-2})\\
 Y_i,\ i\ge2 &(2,v_i)&(4,v_{i-1})&(6,v_{i-2})
\end{array}
$$
Use only indices $1\le i\le p$. The first visits of $Y_i$
were checked in Sections 2 and 3. The $X_i$ first visits are
within the first row. Every jump of two rows shortens the period
$D$ by at least $h_{2i}$ by the column spacings, their monotonic
lower bounds, and $R\le u_0$. Jumps of one row at $J$ are at most
$a+1$ since $J=1$ for odd $D$ and $J\le2$ otherwise.

To see disjointness, in row three the short chain for $s>0$
occupies $c_0,\ldots,c_{s-2}$, leaving $R,u_0$ free. For $s=0$
the first short task has finished, leaving 1 and 2 free.
The second visits of moving $X$ tasks use $R$ and
$u_1,\ldots,u_{p-1}$, disjoint from $B$. In row two the shifted
short visits avoid $v_0,\ldots,v_p$ and the cell $J$ is used by
a short task. Row four uses $J$ and a prefix of $v$. Row five
uses $J$ and a prefix of $u$, and row six only a prefix of $v$
apart from the possible extra column.

Finally, pairs $i>p$ have both deadlines $D$. Assign the remaining
$r-1-p$ columns of row one to those $X_i$, repeating in rows three
and five. Assign the remaining $r-1-p$ ordinary columns of row two
to those $Y_i$, repeating in rows four and six. These two sets
can differ. The preceding lists show that both repeats are free.
Delete idle dates to obtain the required word. $\square$

## 5. Checks and a failed simplification

A common list $v=u$ can make first visits late for odd $D$.
For example with $(4,4,6,9,9,9)$ it starts the deadline-6
label at $a+u_0=7$. Moving it to $a+v_0=6$ shifts one short visit.
The shift in Section 2 is important. Also, for $(3,4,4,6)$ a
tentative construction that moves the task of deadline 6 to the
front of the long list and then uses $u_1=3$ in row two puts a
deadline-4 task on day 6. Section 3 instead leaves the two tasks
of deadline 4 first in the list and uses column 2 for the early
completion. These failures concern the proposed calendars.

~~~sh
python3 -B 3-Visits/scripts/binary_bands/check_one_spare_day.py --limit 34 --trials 5000
~~~

The [program](../../scripts/binary_bands/check_one_spare_day.py) checked
all 1,198,000 sorted lists at $D\le34$ in the mixed case
$m>0$, $n+m=D-1$ of (1), including 1,950 cases of density one.
Of these inputs, 1,184,354 had at least four distinct deadlines.
On 437 lists $v_0<u_0$, and on 26 lists $\lambda>0$.
It also replayed 5,000 seeded schedules through $D=900$.
These checks exercise the construction independently of the proof.
