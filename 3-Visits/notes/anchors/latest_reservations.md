# Sharp displacement from the latest reservation set

[Anchor notes](README.md) · [Two-visit construction](../../../2-Visits/density_one.md) · [Checks](../../scripts/anchors/check_latest_reservations.py)

The two-visit construction reserves one distinct date per task as late
as possible subject to first deadlines. For three visits even the
following relaxation can be expensive. Keep the set of reserved days
and allow arbitrary reassignment, including a second or third visit
as a task's representative, with no requirement that its representative
be by its first deadline.

**Proposition.** Fix $b\ge1$ and put $a=3b$. Take $2b$ tasks with
deadline $a$ and $2b$ with deadline $2a$, of density one.
The latest set obtained by the backward recursion
$p_i=\min(d_i,p_{i+1}-1)$ starting at $p_n=d_n$ is
$$
                     P=[b+1,a]\cup[a+b+1,2a].
$$
Let $R$ consist of one arbitrary representative per task in any legal
three-visit schedule, possibly with idle days. Match $P$ bijectively
to $R$ by any permutation. Then

* $|P\setminus R|\ge b$,
* the maximum absolute displacement is at least $\lceil b/2\rceil$,
* the sum of absolute displacements is at least $\lceil b^2/2\rceil$.

A single calendar attains all three minima. Thus this family obstructs
the initialization rule even with reassignment. It is feasible for the
original problem.

## Forced positions

Use rows of length $a$. By day $2a$ the two required short visits per
task and the one required long visit per task already fill both rows.
No short task can occur twice in row one since its third visit would
then be due by $2a$. Hence each occurs once in each row. All labels in
row one are distinct. Each of them needs a visit in row three, in a
column at most its row-one column. For a short task this follows by
two nonincreasing column steps. For a long task it follows by the
single gap bound $2a$. Thus row three is a permutation of row one
with no column increasing, so every column is unchanged. Each short
task also keeps its column in row two.

The $b$ tasks in the first $b$ positions of row one have no visit in
$P$. For position $j$ their possible dates through row three are
among $j,a+j,2a+j$, and any later date is farther from $P$.
The distance to $P$ is at least $\min(j,b+1-j)$. This proves the
first two lower bounds.

## Adding the distances

In minimizing total distance, common dates of $P,R$ can be matched
to themselves. Simply shortcut the two edges at a common date by
the triangle inequality. For $p\in P\setminus R$ assigned to
$t\in R\setminus P$, we have
$$
    |p-t|\ge \operatorname{dist}(p,\mathbb Z\setminus P)-1
                  +\operatorname{dist}(t,P).
$$
Indeed the path leaves the component of $p$ and has a final step
from $P$ towards $t$.

At least $b$ short tasks have their column $x$ in $[b+1,a]$.
Both of their first two visits belong to $P$, so for each such
**distinct** $x$ at least one date is in $P\setminus R$. For either
date the first term on the right is $\min(x-b-1,a-x)$.
There are at most two columns of each such weight. The $b$ first
positions of row one give the earlier lower bound for the other term.
We obtain
$$
 \sum_{j=1}^b\left(\lfloor(j-1)/2\rfloor+\min(j,b+1-j)\right)
 =\lceil b^2/2\rceil .
$$

## Attaining the bounds

Write $r=\lfloor b/2\rfloor$. Use short columns
$[1,2b-r]\cup[a-r+1,a]$, each once in rows one through three.
In each remaining column place one long task in odd rows and
another in even rows through row six. These visits are legal, and
deleting empty days after row three preserves all representatives.

Keep all of $P$ in row two. In row one keep the long columns and
replace the first $b-r$ dates of $P$ by $r+1,\ldots,b$, and the
last $r$ dates by $a+1,\ldots,a+r$. This gives one representative
per label. The two translations have lengths $b-r$ and $r$ and
act on that many dates respectively, attaining the stated bounds.
$\square$

~~~sh
python3 -B 3-Visits/scripts/anchors/check_latest_reservations.py --limit 2 --witness 500
~~~

The [script](../../scripts/anchors/check_latest_reservations.py)
replayed the witnesses through $b=500$. After the forced-position
argument it also enumerated a relaxation for $b=1,2$, allowing
arbitrary late representatives of long tasks beyond row three.
The 162 and 43,740 choices respectively gave the same three minima.
For a fixed choice one can use the earliest distinct late dates and
match sorted lists. Swapping two crossed edges cannot increase either
the maximum or the sum of their lengths. The computations are separate
from the proof.
