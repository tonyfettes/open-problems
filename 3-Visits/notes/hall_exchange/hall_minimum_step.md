# One missing visit at the first infeasible tightening

[Middle anchors](../anchors/README.md) · [Deficiency one](hall_deficiency_one.md) · [Prefix normal form](hall_prefix_normal_form.md)

**Proved reduction.** It suffices to solve the unrestricted deficiency-one
problem to establish density one for three visits. No initialization
theorem for supported anchors and no descent from higher deficiency are
needed for this implication. The reduction alone does not show how to
recover the missing visit.

## Crossing the boundary

Let $a$ be the shortest deadline, $n$ the number of tasks and $T=3n$.
If $a\ge n$, repeat the same order three times. Otherwise raise one
shortest deadline by one and repeat. The nonnegative integer
$\sum_i(n-d_i)_+$ decreases by one each time, and density does not
increase. Starting at any infeasible instance of density at most one, there
must be an infeasible vector with a feasible immediate successor along
this path. The task count stays constant and the minimum never decreases.
The same reasoning applies to any fixed upper bound on density at most one.

Focus on such a step. Write $X$ for the chosen task with deadline $a$.
We have $2\le a<n$, and at most $a-2$ **other** tasks have deadline
$a$, since $a$ copies would use the full density with further tasks
still present. The next lemma only needs these multiplicity and minimum
bounds.

## A one-step lemma

Take **any** compact legal schedule in which $X$ has deadline $a+1$,
all other deadlines are unchanged, and $X$ occupies $x<y<z$. Then for
the original deadlines there are distinct legal middle anchors and a
matching of $T-1$ visits. Only one of $X$'s three jobs is omitted, and
the only unused date is $z$. The matching here is in the
[ordinary interval model](hall_exchange_progress.md#1-hall-deficiency-on-compact-calendars).
When the middle job is omitted, its anchor may be used by an outer job
of another task. The other tasks' anchors must still be different from it.

* If $x\le a$ and $y-x\le a$, keep those two visits as first and
  middle.
* If $x=a+1$ and $y-x\le a$, use them as middle and third.
* If $x\le a$ and $y-x=a+1$, use them as first and third. All $a$
  internal dates are legal choices for the omitted middle. They cannot
  all be anchors of other tasks. Otherwise their $a$ first visits must
  precede the block, but there are only $x-1<a$ available positions.

It remains to handle $x=a+1,\ y=2a+2$. The following argument uses the
original positions of all other tasks until a move is specified.

**A longer task in the middle block.** Suppose a task $B$ of deadline
$b>a$ has visits $f<m<l$ with $m\in[a+2,2a]$.

* If $l<y$, move $l$ to $y$. The new gap is $y-m\le a$. Give $X$
  the middle and third dates $x,l$, whose difference is at most $a$.
* If $l>y$, replace $B$'s visits by $x,y,l$. The first wait and first
  gap are $a+1\le b$, and the last gap decreases. If $f<x$, give $X$
  first and third dates $f,m$ with omitted middle at $x$. This conflicts
  only with the **first** visit of $B$. We have $x-f\le a$ and
  $m-x\le a$. If $f>x$, use $f,m$ as middle and third of $X$, since
  $f< m\le 2a$ and $m-f\le a$.

**Otherwise all anchors in $[a+2,2a]$ have deadline $a$.**
Among positions $1,\ldots,a$, take the latest position $t$ that is
not a first visit of a deadline-$a$ task. There are at least two such
positions, so $t\ge2$. Move its visit to $x$. It is the last visit
of that task in the prefix, by the choice of $t$. For a first visit
the deadline is at least $a+1$. For a later visit the new gap is at
most $x-1=a$. A subsequent gap can only decrease.

There is now a vacant date $t$. All positions $t+1,\ldots,a$ are first
visits of deadline-$a$ tasks. While one of these positions $s$ has
middle date at most $a+t$, move that first visit from $s$ to $t$,
then set $t=s$. Its new first gap is legal, and the invariant about
the positions after $t$ is preserved. The index strictly increases.

At termination the $a-t$ later first visits have middle dates above
$a+t$. Hence among $[a+2,a+t]$, of length $t-1$, at most
$(a-2)-(a-t)=t-2$ dates can be middle visits. Here we used the absence
of a longer-task anchor in the block, which the moves preserved.
Choose a nonanchor there as the omitted middle of $X$, with first and
third dates $t,y$. Both gaps are at most $a$. This finishes the proof.

## Consequences and remaining question

At the infeasible boundary the resulting Hall deficiency is exactly one.
The proof also gives a one-unit capacity certificate. If the omitted job
is a singleton, add a copy of that date. Otherwise add a copy of any
date in its window. The extra copy lies in the minimum Hall core.
In particular the omitted job belongs to a shortest task and the
hole is the last visit of that task in the relaxed schedule.

Thus the conjecture would follow from a nonincreasing exchange theorem
even just for these starting states. One can also apply the unconditional
[leftward normalization](hall_prefix_normal_form.md) before seeking an
escape. That normalization can change which task is deficient. A proof
for supported anchors alone would require a further argument, since the
new middle dates need not lie in the compact phase support.

The reduction does not say that an arbitrary density-one input already
has a known matching of size at least $T-1$. It constructs such a matching
given a schedule of the one-step relaxation. For a constructive induction,
one would reverse the relaxation path starting with round robin and repair
each one-unit loss as it arises.

One limitation is now explicit. Without the density hypothesis,
[a pair of states reachable from this starting rule](../anchors/fractional_pair_obstruction.md)
can satisfy all Hall inequalities in expectation even inside one
span-local component of an infeasible instance.

## Reproduction

Run from the repository root with assertions enabled.

```sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_minimum_step.py --max-n 5
python3 -B 3-Visits/scripts/hall_exchange/check_hall_minimum_step.py --max-n 5 --tight-only
```

The [checker](../../scripts/hall_exchange/check_hall_minimum_step.py) enumerates
compact schedules up to permuting the other labels. For each task other
than $X$ it tries deadline $a$ whenever legal, or the least legal
deadline strictly above $a$. These two possibilities suffice since the
rule only tests the distinction between them and increasing a longer
deadline preserves the resulting matching. It imposes the lemma's
multiplicity bound, allowing even instances of density above one. Every
output is checked against the three job windows, the distinctness of
anchors, the exact hole and an independent EDF matching.

| Tasks | All cases | Cases with $x=a+1$ and $y=2a+2$ |
|---:|---:|---:|
| 3 | 270 | 30 |
| 4 | 29,230 | 2,430 |
| 5 | 4,192,070 | 252,660 |

The four-task run hits every branch, including both orders of $f,x$.
The checker also replays chains of 1 through 100 first-visit moves.
For arbitrary $r\ge1$, put $a=r+2$, $n=a+1$, take $X$ at
$(a+1,2a+2,3a+3)$, and for $i=0,\ldots,r-1$ put a deadline-$a$ task at
$(3+i,a+2+i,2a+i+\mathbf1_{i\ge2})$. Give the remaining six dates
to two tasks of deadline $3n$, one starting at 1 and one at 2. Their
middle dates are above $2a$. The original density is
$(a-1)/a+2/(3n)<1$. The procedure starts at $t=2$ and at each step
only $s=t+1$ qualifies, giving exactly $r$ moves. This shows the
procedure can take linearly many steps. It gives no lower bound on
the length of other repair paths.
