# A universal bound from a fixed number of scaled tasks

[Three visits](../../README.md) · [Density bounds](README.md) · [Tree generator](../../scripts/density_bounds/generate_prefix_scale.cpp) · [Independent verifier](../../scripts/density_bounds/verify_prefix_scale.py)

**Computer-assisted theorem.** Every instance of 3-Visits with
$\rho\le 19/20$ is schedulable. This includes equality. There is no
restriction on the minimum deadline, multiplicities, number of
deadlines or task count. This settles the [earlier $9/10$
target](density_09_reduction.md). The full density-one question remains
open.

The reduction below is mathematical. To prove a bound $c$ it needs
two **finite** checks. For example $c=9/10$ needs at most 18 tasks
and deadlines at most 51. For $19/20$ the limits are 38 and 111.
There is no dependency on the large-minimum estimates, earlier
certificate files, a perpetual scheduling theorem or the conjectured
fixed-count thresholds.

## 1. Finite criterion

Write $d_1\le\cdots\le d_n$ for sorted positive integer deadlines,
and $R_j=\sum_{i=1}^j1/d_i$. Fix $0<c<1$ and an integer $N\ge2$
such that
$$
 \frac1c-\frac1N\ge1,\qquad
 \left(3(N-1)+\frac1c\right)\left(1-\frac1{3N}\right)<3N-2.
 \tag{1}
$$

**Scaling theorem.** The following two hypotheses imply schedulability
for all $n$ whenever $R_n\le c$.

1. For $2\le n<N$, all instances with $d_n\le3n-3$ and $R_n\le c$
   are schedulable.
2. All sorted lists of $N$ integers $1\le b_1\le\cdots\le b_N\le3N-3$
   satisfying
   $$
     \sum_{i=1}^{N-1}\frac1{b_i+1}+
       \frac{1-c}{b_N+1}<c \tag{2}
   $$
   are schedulable with their actual deadlines $b_i$.

Only the **test for inclusion** in the second hypothesis uses $b_i+1$.
The schedules must meet $b_i$ and can have density above one.
The different strictness of the two tests matters.

**Proof.** Suppose a counterexample has the fewest tasks over all
minima at cap $c$. A single task is trivial. We have $d_n\le3n-3$,
since otherwise we could append three consecutive visits to a
schedule of the other tasks. Hypothesis 1 excludes $n<N$. For $n=N$
use $b_i=d_i$ in hypothesis 2, since the left side of (2) is strictly
less than $R_n$. Thus $n>N$.

For every $1\le j<n$ we must have
$$
 d_{j+1} R_j < 3cj. \tag{3}
$$
Otherwise put $D=d_{j+1}$. Since $R_j<c$ we have $D>3j$. After
decreasing the deadlines of the suffix by $3j$, its density is at most
$$
 (c-R_j)\frac{D}{D-3j}\le c.
$$
Both smaller instances have schedules by minimality. The suffix can
follow the first $3j$ visits of the calendar, which finish the prefix.
The decrease pays for the first waits of the suffix.

Now put
$$
 r=\frac{R_N}c-\frac1{d_{N+1}},\qquad
 b_i=\lfloor r d_i\rfloor \quad (i\le N).
$$
Since $1/d_{N+1}\le R_N/N$, (1) gives $r\ge R_N\ge1/d_1$.
Also $r<1$. The upper bound follows by applying (3) at $N$ and $N-1$:
$$
 r d_N <
 \frac{R_N d_N}c\left(1-\frac1{3N}\right)
 <\left(3(N-1)+\frac1c\right)\left(1-\frac1{3N}\right)
 <3N-2.
$$
Thus $1\le b_1\le b_N\le3N-3$. Further,
$$
 \sum_{i=1}^{N-1}\frac1{b_i+1}+\frac{1-c}{b_N+1}
 <\frac{R_N-c/d_N}{r}\le
 \frac{R_N-c/d_{N+1}}{r}=c. \tag{4}
$$
Hypothesis 2 supplies a schedule for the first $N$ tasks at these
scaled deadlines.

For $i>N$ put $f_i=\lfloor(1-r)d_i\rfloor$. These are positive as
$$
 f_i>(1-r)d_i-1
 =\left(1-\frac{R_N}c\right)d_i+
   \frac{d_i}{d_{N+1}}-1
 \ \ge\ \left(1-\frac{R_N}c\right)d_i>0.
$$
Consequently
$$
 \sum_{i>N}\frac1{f_i}\le\frac{c-R_N}{1-R_N/c}=c.
$$
The suffix at these deadlines is feasible by minimality.

Finally, give the prefix the dates when $\lfloor tr\rfloor$ increases
and the suffix all other dates. Every $d$ consecutive days contain
at least $\lfloor dr\rfloor$ prefix slots and at least
$\lfloor d(1-r)\rfloor$ suffix slots by taking differences of floors
and ceilings. Use each of the two schedules on its own slots in
order. The window starting on day one checks the first visit, and
the window immediately after each visit checks the next. Delete
unused dates. This contradicts infeasibility and proves the theorem.
$\square$

The argument is also constructive. At $n>N$ try (3) for $j=N-1,N$.
If either inequality fails, split and concatenate. Otherwise scale
the prefix and recurse on the suffix. At $n\le N$ remove and append
a longest task when $d_n\ge3n-2$, or use the finite certificates.

## 2. An exact limitation of this criterion

For $N\ge3$, the [fixed-count obstruction](../fixed_count/fixed_count_threshold.md#2-a-sharpness-family-for-all-task-counts)
$E_N=(N-1,N^{N-2},N+1)$ is infeasible. Substituting it in (2) shows
that hypothesis 2 fails for every
$$
 c>c_N=
 \frac{\displaystyle\frac1N+\frac{N-2}{N+1}+\frac1{N+2}}
      {\displaystyle1+\frac1{N+2}}
 =\frac{N^2(N+2)+2}{N(N+1)(N+3)}.
$$
At $c=c_N$ this vector is excluded by strictness. A successful check
there attains the largest cap for that fixed $N$ under this criterion.
This upper limit is specific to requiring **all** lists satisfying (2).
For example, a list in that region need not arise from any actual
split satisfying (3). The [worst-window obstruction](../counterexamples/window_split.md) gives a different limitation at density one. Even arbitrary reservation dates and an exact virtual scheduler can require a first group of half the tasks, up to rounding. This restriction concerns the uniform virtual deadlines for the other tasks.

The sequence $c_N$ tends to one. No verification
for arbitrarily large $N$ is implied.

## 3. Certificates and trust boundary

A box covers sorted integer vectors between coordinatewise lower
and upper endpoints $l,u$. For each $n$ start with the entire range
$[1,3n-3]^n$ restricted to sorted inputs. A binary tree in preorder
gives one record per node. Ranks and references in the file start
at zero.

| Record | Meaning |
| --- | --- |
| `s j m` | Split into $d_j\le m$ and $d_j\ge m+1$, in that order, propagating sortedness in both children. |
| `-` | The upper corner already exceeds the budget, so the box is empty under this test. |
| `w word` | Supply $3n$ consecutive dates, with one character per task label starting at A. |
| `r i` | Reuse an earlier word by its index among supplied words at this $n$. |

The [verifier](../../scripts/density_bounds/verify_prefix_scale.py)
has no imports from the search program. It checks (1), reconstructs the
trees and requires the entire stream to be consumed. For a word it
checks the alphabet and multiplicities and computes the sorted list
$g$ of required deadlines. For dates $t_1<t_2<t_3$ the requirement
is $\max(t_1,t_2-t_1,t_3-t_2)$. The word can be relabelled to serve
any sorted list $d$ with $d_j\ge g_j$ for every rank.

To check coverage, consider a potential failure at rank $j$. If
$l_j\ge g_j$, the failure is impossible. Otherwise the largest vector
in the box with $d_j<g_j$ is obtained from $u$ by capping **every
rank through $j$** at $g_j-1$. Sortedness of $l$ ensures the result
still lies above $l$. Its cost is minimal among all such failures,
since every coefficient is positive. Therefore checking that this
vector misses the budget for each rank proves coverage. This check
does not rely on how the generator tightens box endpoints.

For $c=A/B$ multiply all costs and bounds by $B$ times the least
common multiple of the possible denominators. For (2) subtract one
from the resulting integral budget to implement strictness. The verifier
uses arbitrary-precision integers. An incomplete stream, invalid split,
bad reference, incomplete word or uncovered rank is an error.

The [generator](../../scripts/density_bounds/generate_prefix_scale.cpp)
proposes words from exact pairs, chains in rows of variable width,
cached nearby words and deterministic local swaps. Its fixed-point
pruning and heuristic choices have no role in the verification.
A failed proposal gives no evidence of mathematical infeasibility.

## 4. Computer-assisted results

The following are separate complete replays. Each row checks both
hypotheses in Section 1, for its own cap. Counts are for the entire
stream, including the smaller task counts. The last column counts
word definitions, including any repeated definitions. Word references
also count as scheduled leaves.

| $N$ | $c$ | Nodes | Empty leaves | Scheduled leaves | Words |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 18 | $9/10$ | 51,225 | 0 | 25,621 | 2,990 |
| 22 | $5809/6325=c_{22}$ | 306,759 | 1 | 153,389 | 12,618 |
| 25 | $37/40$ | 793,322 | 0 | 396,673 | 30,099 |
| 27 | $93/100$ | 1,722,270 | 0 | 861,148 | 53,607 |
| 31 | $47/50$ | 8,240,546 | 0 | 4,120,288 | 213,738 |
| 38 | $19/20$ | 85,995,737 | 0 | 42,997,887 | 1,511,106 |

Thus (1)–(4) extend the last finite verification to arbitrary task
counts. In the second row the single empty leaf is necessary because
the unschedulable $E_{22}$ is exactly on the excluded boundary.
The validator checks the strict inequality independently of this fact.

Run from the repository root in Bash. The streams can be generated
and consumed directly. The final line for each successful replay
begins with `verified`. Both commands in each pipeline must succeed.

~~~sh
set -eo pipefail
cd 3-Visits/scripts/density_bounds
c++ -std=c++17 -O3 -Wall -Wextra generate_prefix_scale.cpp -o /tmp/v3scale
for params in "18 9 10" "22 5809 6325" "25 37 40" "27 93 100" "31 47 50" "38 19 20"
do
  /tmp/v3scale $params | python3 -B verify_prefix_scale.py $params
done
~~~

The search is deterministic on the tested build. Different tie orders
during sorting may change the trees. The verifier does not use the
reported node counts as acceptance conditions.

## 5. Independent regression tests

The [test program](../../scripts/density_bounds/check_prefix_scale.py)
exercises invalid words, missing branches, invalid references, ordinary
equality and scaled equality. It also reads just the word definitions
to build a schedule library. For the constructive check a prefix
slot of rank $h$ is on day $\lceil h/r\rceil$. A suffix slot of rank
$h$ is on day $\lfloor(h-1)/(1-r)\rfloor+1$. Merge these event dates
in sorted order to skip any large unused portions of the calendar.

~~~sh
cd 3-Visits/scripts/density_bounds
/tmp/v3scale 18 9 10 | python3 -B check_prefix_scale.py --tree 18 9 10 --trials 1000
~~~

With seed 382, this constructed and independently checked 7,424
compact schedules, including exhaustive small cases and tests with
very large deadlines. It performed 1,998 proportional splits and two
concatenations. This exercises the implementation of the lift.
The universal statement uses the proof in Section 1 and the exact
replays in Section 4.
