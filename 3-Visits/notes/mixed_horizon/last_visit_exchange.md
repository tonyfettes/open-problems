# Restoring a third visit by moving the last two dates

[Anchor notes](../anchors/README.md) · [Two visits](../../../2-Visits/density_one.md) · [Constructor and checks](../../scripts/mixed_horizon/check_last_visit_exchange.py)

Each task $i$ has positive integer deadline $d_i$ and demand
$v_i\in\{1,2,3\}$. As usual, measure the first wait from day zero.
Let $T=\sum_i v_i$ and fix one task $X$ with deadline $L$ and demand
three. A partial schedule meets all demands except that $X$ occurs
only twice. We can delete idle dates, so the partial schedule occupies
$1,\ldots,T-1$.

**Exchange theorem.** Given a partial schedule, a full schedule
exists in either of the following cases. There is no density assumption.

1. $T\le 2L+1$.
2. $T=2L+2$ and, writing $a=\lceil T/3\rceil$, at least $a$ tasks
   (counting $X$) satisfy $d_i<a$ or $v_i d_i\ge T$.

In particular the second condition on the tasks is automatic if they
all need three visits, or if the only other demands are for two visits
with deadlines at least $L+1$. The constant 2 in this application
cannot increase to 3, even if all demands are three. Section 5 gives
an obstruction above density one.

## 1. An equivalent mixed instance at every minimum

Sort $d_1\le\cdots\le d_n$ in a three-visit instance. Define
$$
 r=\max\left(\{0\}\cup\{i:2d_i+2<2n+i\}\right).
$$

**Corollary.** Feasibility is equivalent to giving three visits to
the first $r$ tasks and two to every other task.

Delete the last visits in one direction. In the other, restore the
visits in order $r+1,\ldots,n$. At step $i$ the total is $T=2n+i$
and $L=d_i$. If $T=2L+2$, any remaining two-visit task $j>i$
has $2d_j+2\ge2n+j>2L+2$, so $d_j\ge L+1$. There are at
least $\lceil T/3\rceil$ tasks. The exchange theorem applies.

Consequently it would suffice for density one to prove the following
mixed statement at every minimum. Only the cases $r>0$ are needed
by the [two-visit theorem](../../../2-Visits/density_one.md).

* Give three visits to an initial segment of $r$ tasks with
  $2d_r+2<2n+r$, and two to the rest, whose deadlines satisfy
  $2d_j+2\ge2n+j$ for $j>r$.

This statement at density at most one is **open**. If $8r+12\le3n$,
[placing the late visits](spread_late_slots.md) gives a further reduction
to the first $r$ tasks alone at density at most one. The reduction above also
works above one. It permits changes to all visits during restoration.

## 2. Exchanges with the second date at most $L$

Write $x<y$ for the dates of $X$. If $y+L\ge T$, append $X$ at $T$.
Otherwise $y\le L+1$. We will either finish or increase $(y,x)$
lexicographically while retaining a partial schedule. This terminates
since $y\le 2L$ and $x\le L$.

Call the last date of any other task a terminal date. Moving such a
date to any earlier vacant position is safe. After sorting, the new
date splits a legal wait or replaces the last wait by a shorter one.

Assume $y\le L$. If there is a terminal date $t$ in $(y,y+L]$,
move it to $x$ and give $X$ the dates $y,t$. Hence suppose there
are none. In particular day $T-1$ lies beyond $y+L$.

If dates $s<t$ in $(y,L]$ have the same label, its dates must be
$s,t,z$ for $z>y+L$. Write $d$ for its deadline.

* For $d\ge L$, replace $s$ by $x$ and give $X$ dates $y,s$.
* For $d<L$, give the label $x,y,s$ and give $X$ dates $t,z$.
  Here $s\le d$ and $z-t\le d$.

Thus we can assume the $L-y$ labels in $(y,L]$ are distinct.
Each needs a terminal date in the tail $(y+L,T-1]$. This forces
$$
                 L-y\le T-1-y-L,\qquad T\ge2L+1.
$$
There is at most one extra tail date.

If $y=L$, the $L$ dates immediately following $y$ are all
nonterminal with at most one tail date. They belong to a single
task, so $L=2$ since $y\ge2$. This forces $T=6$, $X$ at $1,2$ and
the other task at $3,4,5$. Exchange days 2 and 3.

Now $y<L$. Write $A$ for the label at $L$.

* If $A$ next occurs at $j\le y+L$, it has dates $L,j,z$ since
  $j$ is nonterminal. Replace $L$ by $y$ and give $X$ dates $x,L$.
  The first date $L$ gave $d_A\ge L$, so $j-y\le d_A$.
* If $A$ has exactly one visit after $L$, at $z>y+L$, any visit
  preceding $L$ is before $y$. For $z\le2L$, replace $L,z$ by
  $x,y$ and give $X$ the dates $L,z$. All new dates of $A$ are
  at most $y<z-L\le d_A$.

This proves the first part of the theorem. Indeed for $T\le2L+1$
there is no extra tail date for a second return of $A$ in the tail,
and $z\le T-1\le2L$.

## 3. One extra tail date

Continue with $y<L$ and $T=2L+2$. Two possibilities remain.

**One return at $2L+1$.** Here $d_A\ge L+1$. Let $B$ occupy
$L+1$. If this is its first date and its second date is at most
$y+L$, move its first date to $y$ and give $X$ dates $x,L+1$.
Otherwise $B$ has just one later date $p$, in the tail. Indeed if
$L+1$ is a first visit, $B$ is absent from $(y,L]$ and there is
only one extra tail date. If it is a middle visit its next date
is terminal. In both cases $p\le2L$ and $d_B\ge p-L-1\ge y$.

Move $A$ from $L$ to $L+1$. Replace $L+1,p$ of $B$ by $x,y$,
keeping any earlier first visit of $B$. All three dates then lie
at or below $d_B$. Give $X$ dates $L,p$.

**Both returns of $A$ in the tail.** Every tail date is now
accounted for. Each date in $(L,L+y]$ has to be a middle visit
of a different task with first visit in $(y,L)$. Otherwise that
task would need another tail date. Hence $L\ge2y+1$ and in
particular $L-2>y$.

Let $B$ occupy $L-1$. List the two returns of $A$ and the terminal
date of $B$ as $p<q<s$. Thus $p\le2L-1$ and $q\le2L$.

* If $B$ has only one visit after $L-1$, give $B$ dates $x,y$
  and retain any earlier visit. This works since the latter date
  is before $y$ and $d_B>y$. Give $A$ dates $L-1,p,s$ and $X$
  dates $L,q$. Both gaps of $A$ are at most $L$.
* Otherwise $B$ has dates $L-1,j,z$ for $L<j\le L+y$ and
  $d_B\ge L-1$. If $p\le2L-2$, use
  $$
     B:(x,L-1,p),\qquad A:(y,j,s),\qquad X:(L,q).
  $$
  The two gaps of $B$ are at most $L-1$. Those of $A$ are at
  most $L$ since $j\le L+y$ and $j\ge L+1$.
* Finally take $p=2L-1$. The task $C$ at $L-2$ ends at
  $h\le2L-2$. If this is its only date after $L-2$, replace
  $L-2,h$ of $C$ by $x,y$ and give $X$ dates $L-2,h$, just
  as for a single return above. Otherwise $C$ starts at $L-2$
  and its middle date is at least $L+1$. It can take $p$ in
  place of $h$, since $p-(L+1)=L-2\le d_C$. Use the preceding
  display with $h$ in place of $p$.

All these changes increase the second date of $X$.

## 4. The second visit on day $L+1$

This is the only step using the extra task count. If $L=1$,
then $T=4$. The other task is a singleton whose deadline must
be at least 4 by the count and feasibility of the partial word.
Use $1,2,3$ for $X$.

For $L\ge2$ put $a=\lceil T/3\rceil$ and $P=2a$. Then $a\le L$,
$y=L+1<P<T$ and $T-P\le a$. If any date $u\ge P$ is nonterminal,
its task has deadline at least $a$ since $u$ is a first or second
date. Its last visit can move to $T$ because its penultimate visit
is at least $P$. Put the third $X$ at the vacated date, which lies
between $y+1$ and $T-1=y+L$.

So every date from $P$ on is terminal. If $x\ge a$, move the
terminal visit at $P$ to $y$ and give $X$ dates $x,P$.
Otherwise, among the $a$ tasks counted in the theorem, some
task $B\ne X$ first occurs at $f\ge a$. It must have
$v_B d_B\ge T$. Write $z$ for its final date.

If $f>y$, move $z$ to $T$ and put the last $X$ at $z$.
A singleton has $d_B\ge T$. For a repeated task its previous
date and deadline are both at least $f>T/2$.
If $z<y$, move $z$ to $x$ and give $X$ dates $z,y$.
Thus assume $f<y<z$.

* If $B$ has two dates, $d_B\ge T/2=y$. Move $f$ to $y$,
  then the terminal visit at $P$ to $x$. Give $X$ dates $f,P$.
* If $B$ has middle date $j<y$, move $j$ to $y$, then the
  terminal visit at $P$ to $x$. Give $X$ dates $j,P$.
  Here $y-f\le a\le d_B$.

In each case $P$ may itself have been the last date of $B$.
Perform the terminal move second. The new return gap of $X$ is
at most $P-a=a$.

The remaining case is $B:(f,j,z)$ with $y<j<P$. Give $B$ dates
$f,P,T$, legal since $P-f\le a$ and $T-P\le a$. If $z=P$, finish
$X$ at $j$. Otherwise move the terminal visit from $P$ to $j$ and
finish $X$ at $z$. This proves the theorem.

## 5. Sharpness and two failed strengthenings

All the infeasible examples below have density **above one**.
They do not refute the density-one conjecture.

### Five tasks, each needing three visits

Take $L=6$ and $(4,4,5,6,6)$, with $X$ the last task.
Here $T=15=2L+3$ and the density is $31/30$. A partial schedule is
$$
 (3,7,9),\quad (4,8,11),\quad (5,10,13),\quad
 (6,12,14),\quad (1,2).
$$

In a full schedule the last three positions must be the last
visits of the three slower tasks. Indeed both deadline-four tasks
finish by 12 and the other tasks must have their second visits by
12. Thus each slower task has its second visit in $[7,12]$.
All first visits are in $[1,6]$, leaving one extra visit there,
necessarily a second visit of a deadline-four task.

Write $b,c$ for the first dates of the two deadline-four tasks
and $s$ for this extra visit, assigned to the task starting at $b$.
The slower tasks' second visits sum to at most
$21-b-c-s+5+6+6$. The three remaining visits of the faster tasks
sum to at most $(s+4)+(c+4)+(c+8)$. Together they occupy $7,\ldots,12$.
Thus
$$
             57\le54+c-b\le57 .
$$
Equality gives $b=1$, $c=4$, and all the bounds are attained.
In particular $s+4\ge7$, so day 2 starts a slower task.
It cannot have deadline five since it would then finish by 12.
But with deadline six its second date must be 8, already used
by the task starting at $c=4$. This proves infeasibility.

### A family for unrestricted demands

For every $L\ge3$, use $X$, one singleton of deadline 1, one
singleton of deadline $L+3$ and $L-1$ pairs of deadline $L+1$.
Again $T=2L+3$. Use the singleton dates $1,L+3$, give $X$ dates
$2,L+2$ and give the pairs first dates $3,\ldots,L+1$ and gaps $L+1$.

In a full word $X$ must occupy $T$, so its second date is at
least $L+3$ and its first date $s$ is at least 3. Days $1,\ldots,L+1$
are filled by the first singleton, the first $X$ and all the firsts
of the pairs. In the next row of $L+1$ days, both the other singleton
and the second $X$ occur by column $s-1$. This leaves only $s-3$
slots for the returns from columns $2,\ldots,s-1$ of the first row.
All $s-2$ such returns are due.

At $L=1$, the extra count cannot simply be dropped for $T=2L+2$.
Use $X$ at 1 and 2 and a singleton of deadline 3 at 3. A full
schedule forces that singleton to miss its deadline.

### From one visit to two

The [second-visit exchange](second_visit_exchange.md) works through
$T=\lceil3L/2\rceil$. Even $T=2L$ does not work for this variant. Give $X$ deadline
three and give the other two tasks deadlines two and three,
with two visits each. A partial schedule has $X$ at 1 and the
other tasks at $(2,4)$ and $(3,5)$. In a full schedule with two
visits each, the first dates would sum to at most $2+3+3=8$.
In fact all three first dates must be distinct and at most 3,
so their sum is 6. The second dates
would then sum to at most $6+8=14$, short of the total
$1+\cdots+6=21$ after adding the first dates.

## 6. Finite checks and a local obstruction

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_last_visit_exchange.py --days 12 --trials 30000 --obstructions 9
~~~

The [checker](../../scripts/mixed_horizon/check_last_visit_exchange.py)
generates all 849,882 partial words up to renaming for $3\le T\le12$,
including the choice of the two dates of $X$. It checks one exchange
per word at one admissible set of deadlines. It takes the smallest
$L$ allowed by the dates and $T\le2L+2$, starting other deadlines
at the largest actual wait and increasing some when the count in
the theorem requires this. It verifies the changed calendar day by
day, the gaps and the strict progress of the two dates. A separate
30,000 seeded trials with $2\le L\le120$ iterate to completion.
Exact subset search checks the failures in Section 5 through $L=9$
for the family. None of these tests is needed for the theorem.

For the case $L\ge2$, $T=2L+2$ **without** the extra count, it
remains open here whether a partial word always implies feasibility.
The following obstruction limits one exchange strategy. Use $L=13$,
$X:(2,14)$ and the other tasks
$$
\begin{gathered}
 (7,15,23),\ (5,13,21),\ (6,12,18),\ (3,11,19),\
 (4,10,16),\ (9,20),\ (8,17,24),\\
 (27),\ (26),\ (25),\ (22),\ (1)
\end{gathered}
$$
with deadlines equal to their largest actual waits. Only eight
tasks satisfy the count test out of the ten required. Exhausting
all partitions of the released dates for $X$ and any two other
tasks gives no improvement of $(y,x)$ and no completion with day
28 added. Releasing the second, fifth and seventh displayed tasks
together permits completion. This check does not exclude sequences
involving neutral steps.

A tempting shortcut in Section 4 is to move any first visit from
$[a,L]$ to $y$ if its next visit is later than $y$. For $L=3$
and dates $(1,4),(2,6),(3,5,7)$ with deadlines $3,4,3$,
moving day 3 to day 4 violates the first deadline of the last
task. Using $2a$ and the position of its middle visit avoids
the shortcut.
