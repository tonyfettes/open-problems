# A sharp point at which counting all future deadlines suffices

[Counterexamples](README.md) · [Early failures](future_demand.md) · [Checker](../../scripts/counterexamples/check_terminal_demand.py)

Take any valid prefix through day $t$, including any unavailable
initial dates. Write $b$ for the number of unfinished labels, $r_i$
for their remaining counts and
$$
 e_i=d_i+\operatorname{last}_i-t
$$
for the time left to the next visit. Use last date zero if unvisited.
We require $1\le e_i\le d_i$. All new dates below are relative to
the cut. The **count test** asks whether the sorted list
$$
             e_i+j d_i,\qquad 0\le j<r_i
$$
dominates its one-based ranks. Necessity follows by stretching each
remaining wait to its maximum.

**Theorem.** No density hypothesis is needed.

* If $t\ge 2b-3$, the count test is necessary and sufficient.
* If $t=2b-4$, the test is still exact after excluding the following
  pattern. We have $b\ge3$, all $2\le e_i\le b$, and two different
  labels with $e_i=2$ need at least two visits each, one with gap
  bound $b-1$ and the other with gap bound $b$.

For every $b\ge6$ there is a feasible instance of density below one
with a prefix realizing this exception and passing all counts.

We give a more general exact rule with one short gap bound first.
In particular, the date test above also applies when $b$ has
decreased due to early retirements.

## 1. An exact test with one short gap

Call $e_i$ alone the next dates. If $d_i\ge b$ whenever $r_i\ge2$,
it suffices to test the ranks of the next dates. Serve in increasing
order of next dates, then repeat the order on survivors until done.
Every return gap is at most $b$.

Now allow one exception $X$ with $r_X=2$, $d_X=b-1$, $e_X=x$.
All other labels still satisfy $r_i=1$ or $d_i\ge b$.
This rule works for arbitrary initial states, even when the next
dates do not come from an actual prefix.

Test the ranks of all next dates. If they pass, cap the next dates
at $b$ for the purpose of defining tight ranks only. A rank $s$ is
tight if exactly $s$ capped dates are at most $s$. Include $0,b$.
Define
$$
     q=\max\{s<x:s\text{ tight}\},\qquad
     k=\min\{s\ge x:s\text{ tight}\}.
$$
Call the $q$ labels with $e_i\le q$ early. **A continuation exists
iff at least one of these three conditions holds.**

1. Some early $i$ has $r_i=1$ or $e_i+d_i>b+q$.
2. Some $Y$ has $e_Y>b+q$.
3. $x\ge q+2$ and some $i\ne X$ with $q<\min(e_i,b)\le k$
   has $r_i=1$ or $d_i>b$.

### Construction

Unless specified otherwise, assign the unplaced next visits in order
of their next dates. Putting $X$ at $q+1$ in the first round preserves
all rank constraints. At horizons $q+1,\ldots,x-1$ there was at least
one unit of slack and from $x$ onward $X$ was already counted.

A useful observation for checking the constructions is that after
$X$ finishes, if the last visits of all survivors are distinct and
within the last $b$ days, they can be repeated in chronological order.
Indeed the $j$-th last visit is at least $j-b$ relative to that cut,
so the next gap is at most $b$. We only apply this to labels that
originally needed at least two visits and have $d_i\ge b$.

**Case 1.** Put $i$ at $e_i$ within the first $q$ days, $X$ at $q+1$,
and finish the first round. Fixing $i$ at its deadline preserves
all earlier rank tests. Starting at $b+1$, repeat the early labels
in order except $i$, then give $X$ its last visit at $b+q$.
Throughout the proof unused places of labels already finished may
be left idle and deleted at the end. If $i$ is still active, serve
it at $b+q+1$, allowed by the condition. All survivors now have
distinct last visits within the last $b$ days. In particular the
later part of the first round started at $q+2$.

**Case 2.** We can assume Case 1 failed. Leave out $Y$, put $X$ at
$q+1$, and end the shortened first round at $b-1$. Here $q+1\le b-1$
since $x\le b-1$. The next dates other than $Y$ still fit.
Repeat the early labels at $b,\ldots,b+q-1$, then give $X$ its last
visit at $b+q$ and $Y$ its first at $b+q+1$. All remaining labels
have last dates at least $q+2$ and the observation applies.

**Case 3.** Put $i,X$ consecutively at $p,p+1$ where
$p=\min(e_i,x-1)$. This preserves the ranks. Before $p$ neither is
due. At $p$ at most one job is moved before its deadline. At every
horizon from $p+1$ until both capped dates have been reached at
least one is due. Any extra unit used this way is at a horizon
strictly between $q$ and $k$.

Finish the first round. Repeat the labels in positions $1,\ldots,p-1$
in order at $b+1,\ldots,b+p-1$, omitting finished labels.
Finish $X$ at $b+p$. If $i$ is still active serve it at $b+p+1$,
allowed since $d_i>b$. The same observation now applies.

It matters where the consecutive pair is placed. For example take
$(r,e,d)=(2,3,3),(1,3,4),(1,4,4),(2,2,4)$. Putting the second
label and $X$ at positions $1,2$ misses the last label's date.
The construction puts them at $2,3$.

### Necessity

If Cases 1 and 2 fail, by $b+q$ every label needs a next visit
and the $q$ early labels also need their returns. This consumes
all $b+q$ dates. As the first $q$ dates are forced to be early
labels, the position $u$ of $X$ must be at least $q+2$. Otherwise
it too would have to return by $b+q$. Hence $x\ge q+2$.

If Case 3 also fails, every label except $X$ in the ranks from
$q+1$ to $k$ needs a return and has gap bound exactly $b$.
Here all $k$ next visits are truly due by $k$, even if $k=b$,
since $e_i\le d_i$. In particular the $u-q-1$ positions between
$q$ and $u$ are distinct next visits with gap bound $b$. They and
$X$ must all return by $b+u-1$. Together with the visits already
counted by $b+q$ this requires $b+u$ visits, a contradiction.
This proves the rule.

## 2. The terminal dates

If $b\le1$ there is nothing to prove. For $t\ge2b-3$ an unstarted
label has $d_i>t$ and hence $d_i\ge b$. A label with two visits
remaining has $t<2d_i$. The only possible violation of $d_i\ge b$
is $t=2b-3,\ d_i=b-1$, with previous date $b-1$ and $e_i=1$.
There is at most one such label. The count test at $b$ now forces
some other $e_Y>b$, since the exceptional label must return by $b$.
This is Case 2 with $q=0$. Thus the whole test can even be reduced
to the next dates and horizon $b$.

Suppose $t=2b-4$. If a label has $e_i=1$, serve it immediately.
It is unique when the count test passes. This removes precisely
the first mandatory date and subtracts one from every other date,
so the preceding theorem applies. If all $e_i\ge2$, the case $b=2$
is already covered by the basic round construction. For $b\ge3$
an unstarted label has $d_i\ge t+2\ge b$. A label with two visits
remaining has $2d_i\ge t+2$, so the only possible short gap is
$d_X=b-1$, $e_X=2$, with previous date $b-1$. Again this is unique.

Here $q=0$. Failure requires every $e_i\le b$ and all $k-1$ other
labels due by $k$ to need returns with $d_i=b$. Among these labels
no two can have the same $e_i$. They have already started since
$b-t=4-b<2$, and their last dates are distinct. They must therefore
use all values $2,\ldots,k$, forcing $k=2$. Conversely the stated
pattern gives $k=2$ when ranks pass and violates all three conditions.
This proves the theorem.

## 3. Sharpness even at density below one

For $n\ge6$ take $n$ labels
$$
  A,B,X,Y,S_1,S_2,\ldots,S_{n-4}
$$
with respective deadlines $n-1,n,n+1,n+1,n+2$, then $n$ for
the rest. Density is below one because $1/(n-1)+2/(n+1)<3/n$.
A full schedule uses three rows beginning with $XYA$, $XAY$, $AXY$
respectively, each followed by $B,S_1,\ldots,S_{n-4}$. The positions
of $A$ shift left one step at each return, and those of $X,Y$
move right by at most one.

Instead use the valid prefix
$$
 S_1,\ldots,S_{n-4},\ S_1,B,A,X,Y,\ S_2,\ldots,S_{n-4}.
$$
All $b=n$ labels are unfinished at $t=2n-4$. Next dates for
$A,B,S_1,X,Y$ are $2,2,3,5,6$ and for $S_j$ with $j\ge2$ they
are $j+4$. The other mandatory dates are $n+1,n+2,n+6,n+7$.
These pass every count. But $A,B$ must take the first two places.
Serving $A$ first forces its last visit by $n$, when all $n$ next
visits are due. Serving $B$ first forces both returns by $n+1$.
Thus the prefix cannot be extended.

## 4. Finite checks

~~~sh
python3 -B 3-Visits/scripts/counterexamples/check_terminal_demand.py --tasks 4 --exception 5 --examples 1000 --trials 2500
~~~

The [program](../../scripts/counterexamples/check_terminal_demand.py)
compares the rules with direct day-by-day search that uses neither
rank pruning nor the rules. It also replays every successful
construction. The run checked 65,041 distinct states at or beyond
the earlier cut among compact prefixes on up to four tasks with
deadlines from 1 to twice the task count. It encountered six
instances of the exception.

Separately it checked 678,940 one-exception states through $b=5$.
For labels with returns the ordinary gap bounds range from $b$ to
$b+2$, with all possible positive next dates. Single visits range
over next dates through $b+2$. Of these states 30,143 passed the
next-date ranks but failed all three conditions. A further 2,500
seeded trials used $3\le b\le8$. The sharpness prefixes and the
corresponding full schedules were verified for $6\le n\le1000$.
These checks are separate from the proofs.
