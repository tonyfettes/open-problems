# Filling the late dates of a short three-visit prefix

[Anchor notes](../anchors/README.md) · [Restoring third visits](last_visit_exchange.md) · [Calendar checker](../../scripts/mixed_horizon/check_late_slots.py)

Let $d_1\le\cdots\le d_n$ and $\sum 1/d_i\le1$. As in the
[exchange reduction](last_visit_exchange.md), put
$$
 r=\max\left(\{0\}\cup\{i:2d_i+2<2n+i\}\right).
$$
Call tasks $1,\ldots,r$ fast and the others slow. Thus
$d_j\ge n+\lfloor(j-1)/2\rfloor$ for $j>r$.

[Using both ends of the late dates](spread_late_slots.md) extends
the theorem below to $8r+12\le3n$.

**Theorem.** Suppose $3r+4\le n$. Then the original instance is
feasible if and only if its first $r$ tasks are feasible. Moreover,
if $d_j<j+2r$ for any $j>r$, the original instance is feasible
unconditionally.

The main result of the proof is analytic. In the latter case it
reduces the instance to fewer than $r$ tasks of density strictly
below $19/20$. The unconditional conclusion uses the
[computer-assisted bound](../density_bounds/prefix_scale.md).
The construction returns all three visits of every slow task
directly, so the exchange theorem motivates the choice of $r$ but
is not a dependency.

**Consequence without any computation.** In a density-one
counterexample with globally fewest tasks one must have
$3r+4>n$. In the proof one can use minimality for the smaller
instance instead of the computer-assisted bound. The condition
says that some rank $i>(n-4)/3$ has $2d_i+2<2n+i$.
There is no hypothesis on the minimum deadline. With $r$ smaller,
a hard prefix could still be padded by arbitrarily long deadlines,
so the distinction between the two conclusions matters.

## 1. The last free dates

Use a calendar of length $M=n+2r$ for all fast visits and one
visit per slow task. We will append the other two rounds. Set
$$
 q=\max(0,\max_{j>r}(j+2r-d_j)),\qquad B=3r-q.
$$
If $q=0$, complete the first $r$ tasks and use three identical
rounds of the rest. Their first dates are $j+2r$ and their return
gaps are $n-r$. The converse follows by deletion. Assume $q>0$.

Temporarily mark one date per slow task, processing them from
largest to smallest on the latest available date no later than
its deadline. The marks are increasing with rank. The first mark
is $B+1$ by the backward minimum formula. The $3r$ free dates
consist of $1,\ldots,B$ and
$$
                    t_1<\cdots<t_q .
$$
We keep the late dates $t_i$ but will be free to change the marks.

Let $D=t_1-1$. For **each** $t_i$, the marks before it are
exactly the slow tasks due before it. Otherwise the mark of a task
due at or after $t_i$ could have used $t_i$, still available at its
turn. Thus for $F=t_i-1$ the number of slow tasks due through $F$
is $F-(B+i-1)$. Charging each of them at least $1/F$ in the
density bound gives
$$
          \sum_{\ell\le r}(3-F/d_\ell)\ \ge\ q-i+1 .             \tag{1}
$$
In particular the fast density $R$ is at most $B/D$.

Write $n=3r+b$, $b\ge4$. The slow lower bounds give
$q\le 2r-\lfloor(n-1)/2\rfloor$, hence $2q\le r-b+2$.
Let $u$ be the last slow rank attaining $q$. Then
$D=d_u=u+2r-q$. Indeed the first block of consecutive marks
ends at $d_u$ since each rank through $u$ has its leftmost
allowed position from the backward minimum, and the next rank
has strict slack. Using $d_u\ge n+u/2-1$ gives
$$
 D\ge 2n-2r+q-2=4r+2b+q-2,\qquad M=5r+b.
$$
We use the consequences
$$
 D>d_r,\qquad D\ge9q,\qquad
 D/2-M/3>q,\qquad 2D/3-M/2>q.                                  \tag{2}
$$
For the last two inequalities subtract $q$ and use the lower
bound for $D$. The remainders are at least
$(r+2b)/3-q/2-1$ and $(r+5b-8-2q)/6$, both positive.

## 2. Which tasks to postpone

Order the $3r$ fast jobs $(\ell,k)$, $1\le k\le3$, by increasing
$\min(kd_\ell,M)$, breaking ties by increasing $(d_\ell,\ell,k)$.
Match the last $q$ jobs in this order to $t_1,\ldots,t_q$.
Each matched job satisfies $kd_\ell\ge t_i$. Otherwise at
$F=t_i-1$ at least $B+i$ fast jobs have $kd_\ell\le F$.
Adding the slow first visits due then gives at least $F+1$
jobs. This contradicts $\sum_\ell\lfloor F/d_\ell\rfloor\le F$.

For each matched task, a suffix of its visits has been matched.
No first visit is matched by (2). Write $G_k$ for those whose
first matched visit is number $k$, for $k=2,3$. Let
$m_k=|G_k|$, $m=m_2+m_3$, and $f=r-m$. Then
$$
         q=2m_2+m_3,\qquad m_2=q-m,\qquad m_3=2m-q.
$$
The matched tasks are precisely the last $m$ fast tasks, by the
order of third jobs. For $G_2$ the gap between the two matched
dates is at most $M-D<D/2<d_\ell$, by (2).

### Separating the earlier visits

Fix one group $G_k$ and enumerate it by its first matched date.
Write $w_i$ for this date and $c_i$ for the task deadline in that
order. Deadlines are nondecreasing. We claim
$$
             w_i+j-i\ \le\ (k-1)c_i+c_j
                 \qquad(1\le i\le j\le m_k).                    \tag{3}
$$
The case $i=j$ follows from the matching. Suppose the inequality
fails, set $F=w_i-1$, and put
$$
     s=j-i+1,\qquad z=kc_i-F,\qquad \Delta=c_j-c_i.
$$
Then $1\le z$, $z+\Delta\le s-1$ by integrality, and
$kc_i<M$ because $w_i+j-i\le M$.

For a fast task of deadline $d$, distribute the positive part
of $3-F/d$ over its three jobs with weights
$$
                  \min(1,\max(0,h-F/d)),\qquad h=1,2,3 .
$$
The total weight is at least the right side of (1), namely
the number of matches from $w_i$ onward. Remove from these
weights every job matched from $w_i$ onward **except** the
$s$ first matched jobs of group members $i,\ldots,j$. This
removes at most one per job, leaving total weight at least $s$.

All remaining jobs except those $s$ have $hd\le kc_i$ by the
ordering and $kc_i<M$. The $s$ exceptions have $hd\le kc_j$.
In particular every positive remaining weight comes from
$$
             F<hd\le F+z+k\Delta\le F+3(s-1).
$$
Its task has $d>F/3\ge D/3\ge3q$. Hence at most one job per
task contributes. The total is at most
$$
 zR+k\Delta\sum_{h=i}^j 1/c_h
 \ \le\ z+ k\Delta\cdot 3q/D
 \ \le\ z+\Delta<s ,
$$
a contradiction. This proves (3) even if jobs of the other
group occur between the two chosen dates.

### Placing the separated dates

Set $e_i=\min(c_i,\lceil M/k\rceil)$. In (3) we may replace
$c_i$ on the right in the term $(k-1)c_i$ by $e_i$. When
capping occurs $c_j\ge c_i$ and $w_i+j-i\le M$ suffice.
Take
$$
 p_0=\lfloor D/k\rfloor+1-m_k,\qquad
 p_i=\max(p_{i-1}+1,w_i-(k-1)e_i).
$$
The recurrence and (3) give $p_i\le c_i$. The contribution from
$p_0$ is legal since $c_i\ge\lceil(D+1)/k\rceil$.
Use $p_i$ as the first visit, and for $k=3$ use $p_i+e_i$
as the second. Both lists increase strictly. The final wait to
$w_i$ is at most $e_i$.

The first visits lie in $(D/k+1-m_k,M/k+m_k)$ since
$w_i-(k-1)e_i\le M/k$. For $k=3$ the second visits lie in
$(2D/3+1-m_3,2M/3+m_3)$, using
$\lfloor M/3\rfloor+\lceil M/3\rceil < 2M/3+1$ for the
upper bound. By (2) these three intervals are disjoint in
the order $G_3$ firsts, $G_2$ firsts, $G_3$ seconds. They
end before $D$, so all the placed visits are distinct and legal.

## 3. The remaining fast tasks

Keep only the visits prescribed in Section 2, releasing the
temporary slow marks. Use the earliest $3f$ other dates for
the remaining fast tasks. These end by $B$, since even deleting
all $2m_3+m_2$ early visits leaves
$B-2m_3-m_2=3f$ dates by then. Set
$$
 H=\left\lfloor\frac{\lfloor D/3\rfloor+1-m}{3}\right\rfloor,
 \qquad E=\lceil M/3\rceil .
$$
Here $9H\ge D-3m-5\ge4r+q-3m>0$ and $E-m\ge 2H$.
For the latter, $3H\le\lfloor D/3\rfloor+1-m\le E-m$
since $D<M$. No prescribed date is at or before $3H$.

For each remaining task of deadline $d$ use the shortened deadline
$$
             d'=\max(\min(d,H),\ \min(d,E)-m,\ d-2m).            \tag{4}
$$
A compact schedule on the shortened deadlines lifts to the chosen
dates. To see this, at the first value in the maximum, all three
visits finish by $3H$ with no interruptions. At the second
value, any interval of $\min(d,E)$ days through $B$ contains
at most one prescribed early visit per selected task. Indeed a
$G_3$ pair has separation $\min(c_i,E)\ge\min(d,E)$.
The third value simply charges all the interruptions.
In the two window arguments one can continue the available dates
past $B$ without further deletions. The first $3f$ are unchanged.

### The density cost

In all cases $d/d'\le1+m/H$. For $d\le E$ split at $H+m$
using the first two terms in (4). For $d>E$ use
$d'\ge\max(E-m,d-2m)$ and
$1+2m/(E-m)\le1+m/H$.

The original density of the $f$ tasks is at most
$$
             \frac{15r-2q-11m}{5(4r+q)} .                       \tag{5}
$$
Indeed the $m_2$ tasks each remove at least $1/D$ from $R$.
All but at most one of the $m_3$ tasks have $2d_\ell<M$.
If a task with $2d_\ell\ge M$ has its third job selected but
its second unselected, both have capped key $M$, consecutive
under our tie rule. Only one such pair can straddle the selection
boundary. The other $G_3$ tasks each remove at least
$2/M\ge 8/(5D)$, using $4M\le5D$. Charge the possible exception
at $1/D$. Thus with
$U=3r-(2q+11m)/5$ the remaining density is at most
$$
     \frac{B-m_2-8m_3/5+3/5}{D}
     =\frac{U+3/5}{D}\le\frac{U}{4r+q}.
$$
The last inequality follows from $D\ge4r+q+6$ and
$U/(4r+q)\ge 17/45$ since $m\le q\le r/2$.

Combining (4) and (5), the shortened density is at most
$$
 \frac{15r-2q-11m}{5(4r+q)}
       \left(1+\frac{9m}{4r+q-3m}\right)
 \ \le\
 \frac{(15r-13m)(4r+7m)}{5(4r+m)(4r-2m)}
 \ <\ \frac{19}{20}.
$$
For the second expression decrease $q$ to $m$ in both factors.
The last comparison reduces to
$64r^2-288rm+326m^2>0$, whose discriminant in $r$ is
$-512m^2$. This proves the claimed reduction.

## 4. Releasing the slow marks

Assign the slow tasks in order to the $n-r$ remaining dates
through $M$. The first dates are timely. The fast dates are the
same $q$ late dates as in Section 1, together with $B$ dates
at or before $D$ replacing $1,\ldots,B$. This can only reduce
the number of fast dates in any prefix. It therefore moves the
ordered slow firsts weakly earlier than their temporary marks.

In the opposite direction, the first $3f$ dates are all fast,
since the remaining fast tasks get the earliest $3f$ positions
outside the prescribed ones. Append two copies of the slow list.
For its $j$-th task the first return gap is at most
$$
 M+j-(3f+j)=n+2r-3f\le n+\lfloor r/2\rfloor\le d_{r+j},
$$
using $f\ge r-q\ge\lceil r/2\rceil$. The last gap is $n-r$.
This finishes the construction.

## 5. Checks

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_late_slots.py --limit 14 --trials 50000
~~~

The [program](../../scripts/mixed_horizon/check_late_slots.py) implements
the reduction, checks (3) for every pair of indices in each group
and directly compares all possible waits on the shortened calendar
with their images after lifting. For full replays it tries a simpler
residual schedule of consecutive triples or rounds on a prefix and
three rounds on the rest. It reports any test for which it only
checked the lifting. The recorded run replayed every schedule with
the [shared verifier](../../scripts/calendars/verify_theorems.py).

* Two tests have $q=0$. Another 123,777 cases use $4\le r\le14$,
  $n=3r+4$, any possible positive $q$, all slow deadlines $M-q$,
  and all choices of at most two fast deadlines and their
  multiplicities satisfying the hypotheses.
* The 50,000 seeded trials have $4\le r\le120$ and $3r+4\le n\le4r$.
  Both groups were nonempty in 19,675 trials. The late dates had
  gaps in 11,706 trials.

These runs test the construction. The use of computation for the
unconditional theorem is the separate density bound in Section 3.
