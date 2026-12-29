# Middle-anchor repair for three visits

Research route motivated by Fetik's auxiliary calendar; not a proof of the
unrestricted fixed-count or density-one conjecture.
See the [fixed-count note](../fixed_count/fixed_count_threshold.md), the
[external proof comparison](../../../2-Visits/README.md#full-density-one-results)
and [retiring-column reinsertion](../counterexamples/retiring_column_reduction.md).

## 1. Exact completion after fixing middle visits

For a calendar of length $T=3n$, fix a distinct second-visit date $m_i$
for each label with deadline $d_i$. Its first and third visits are now
independent unit jobs with allowed integer intervals
$$
 I_i^-=[\max(1,m_i-d_i),\min(d_i,m_i-1)],\qquad
 I_i^+=[m_i+1,\min(T,m_i+d_i)].
$$
An empty interval is an immediate rejection. Let $F$ be the dates not
reserved for middle visits. A matching of the $2n$ interval jobs to
distinct dates in $F$ gives exactly a legal three-visit calendar, and
conversely. In particular, there is no chronological ambiguity because
the two intervals lie strictly on opposite sides of the fixed middle date.

The same assertion holds when a distinguished label $X$ has all three
dates fixed and legal, and the middle dates of the remaining labels are
fixed. Delete these additional reserved dates from $F$ and omit the two
interval jobs for $X$.

The matching can be decided and constructed in $O(n\log n)$ operations:
sweep free dates in increasing order, add jobs as their lower endpoints
are reached and choose an available job with earliest upper endpoint.
Reject an expired job or a free date with no available job. The latter
rejection is valid since the numbers of jobs and free dates are equal.
The exchange proof is the standard one: if a feasible matching uses a
different available job at the current date, exchange it with the
earliest-due available job's assigned date. Release times and upper
endpoints make both assignments legal.

An exact interval form of Hall's condition is, for every integer
interval $J\subseteq[1,T]$,
$$
 \#\{i:m_i\in J\}
 +\sum_i\bigl({\bf1}_{I_i^-\subseteq J}
                  +{\bf1}_{I_i^+\subseteq J}\bigr)
 +|J\cap X_{\rm fixed}|\ \le |J|.
\tag{H}
$$
Here the sums exclude the completely fixed label, if present.
In the case without a distinguished label take $X_{\rm fixed}=\emptyset$.
Necessity is immediate. For sufficiency, if Hall fails for a set of
interval jobs, take the union of their full integer windows (not only
their eligible free dates). Decompose the union into its disjoint
consecutive components. Every window belongs to one component, and the
number of jobs exceeds the number of free dates in the union. At least
one component violates (H). This also detects windows containing no
free date.

This is the analogue of the prefix-capacity condition in the
two-visit [proportional-block proof](../../../2-Visits/density_one.md).
Unlike that proof it has both left and right endpoints and genuinely
requires interval rather than just prefix capacities.

## 2. Repair after deletion

Choose a distinguished deadline $D\ge2$, delete one such label and use
the standard tightened deadlines
$$
 e'=e-\min(3,\lfloor e/D\rfloor).
$$
When the tightened density is strictly below the smaller task-count
ceiling $\beta_{n-1}$, the fixed-count induction hypothesis would supply
a virtual schedule. In particular for $n\ge4$, the density identity in
the [reinsertion note](../counterexamples/retiring_column_reduction.md) implies this strict
bound whenever $\rho\le\beta_n$ and $3D>n+1$. This follows from
$$
 \rho'-1\le\frac D{D-1}(\rho-1),\qquad
 \frac{\beta_{n-1}-1}{\beta_n-1}=\frac{n+1}{n-2}.
$$
The tightening has positive integer deadlines for $D\ge2$.

Instead of demanding that the original virtual word survive the
insertion unchanged, try the following increasing families of repairs.

1. Enumerate all legal triples of actual dates for $X$ in $[1,3n]$.
   Embed the entire virtual word in the complement and check its gaps.
2. Fix only the images of the virtual second visits. Use the matching
   in Section 1 to reassign every first and third visit of the other
   tasks, without preserving their old relative order.
3. If needed, change one middle anchor to another virtual position not
   occupied by a middle anchor, and rematch all outer visits.

The matching in steps 2--3 uses the **original** deadlines, not the
tightened deadlines. The tightened word supplies candidate middle
anchors; the repaired word need not itself restrict to a schedule
satisfying the tightened deadlines. This is sufficient for a lifting
argument but must not be confused with a proof that every original
word has a compatible tightened restriction.

For a supplied word and distinguished label, each repair search is
polynomial in $n$ (at most $O(n^3)$ root triples, $O(n^2)$ one-anchor
changes per triple and $O(n\log n)$ matching). There is no QE. The
missing induction lemma is that some allowed choice of root and
anchors must succeed. The finite experiments below do not prove it.

## 3. Strict improvement over insertion of an unchanged word

For the choice of a supplied word there is now a
[linear obstruction](../counterexamples/inserting_one_task.md#3-linearly-many-positions-for-arbitrary-tightening).
Every deletion and every density-preserving tightening in that
family admits a bad word requiring a linear number of middle
changes, even with arbitrary outer rematching. It remains possible
to choose a better word in an induction.

Take the five-task profile $(4,4,5,6,7)$. Delete one deadline-four
label $X$. Name the remaining labels $A,B,C,D$, with true deadlines
$(4,5,6,7)$ and tightened deadlines $(3,4,5,6)$. A deterministic
earliest-due-first backtracking search gives the valid virtual word
~~~
A A B A C D B C B D C D
~~~
Fix the actual $X$ dates to $(4,8,9)$. Simple insertion gives $B$
dates $(3,10,12)$, with an illegal gap of seven. The fixed middle
dates of $A,B,C,D$ are $(2,10,11,13)$. Outer-visit matching produces
~~~
A A A X B C D X X B C B D C D
~~~
The original middle dates are preserved and all five labels meet
their true deadlines. The visits of $B$ are $(5,10,12)$, while $A$'s
third visit moves to day three. The complete arbitrary-triple check
fails for every eligible deletion on the particular deterministic
virtual words used in the experiment; middle rematching succeeds.

The example is not an obstruction to *all* possible virtual words.
It demonstrates that rematching can add genuinely new repair power
without having to enumerate another virtual word.

## 4. Exact small-boundary diagnostic

Use [check_adaptive_middle_repair.py](../../scripts/anchors/check_adaptive_middle_repair.py).
The reference Python experiment enumerated the componentwise minimal
sorted profiles in the box $1\le d_i\le3n-3$ at density at most
$\beta_n$, with $d_1<n$ and excluding the known endpoint $E_n$.
The enumeration is the same integer-weight minimal-boundary method as
[the fixed-count checker](../../scripts/fixed_count/check_fixed_count_threshold.py).
For each profile, try every distinct $D\ge2$ for which the tightened
density is strictly below $\beta_{n-1}$. The first stage is the
existing sufficient phase union bound. For the rest, generate one
deterministic legal tightened word per eligible deletion by exact
backtracking, then test all root triples with the repair families
above. Each constructed word is checked independently against its
original deadlines. Counts are mutually exclusive increments.

| n | Profiles | Union bound | Arbitrary insertion | Additional middle matching | Additional one-anchor move | Missed |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 2 | 3 | 0 | 1 | 0 |
| 5 | 43 | 19 | 22 | 1 | 1 | 0 |
| 6 | 212 | 79 | 127 | 2 | 3 | 1 |
| 7 | 1225 | 415 | 798 | 3 | 7 | 2 |
| 8 | 7744 | 2442 | 5273 | 7 | 16 | 6 |
| Total | 9230 | 2957 | 6223 | 13 | 28 | 9 |

The union-bound stage uses the already established smaller-count
feasibility results. The other stages use physical word witnesses.
The backtracking search for the initial words is not claimed to
be polynomial; the polynomial bounds above apply to the repair
for a supplied word.

The nine misses of the restricted repair are:
~~~
(5,5,6,7,7,7)
(6,6,6,8,8,8,8)
(6,6,7,7,8,8,8)
(6,6,6,10,10,10,10,10)
(6,7,8,8,9,9,9,9)
(7,7,7,7,8,10,10,10)
(7,7,7,8,8,8,10,10)
(7,7,7,8,9,9,9,9)
(7,7,8,8,8,9,9,9)
~~~
Eight are covered by the fixed-count theorem's near-count regimes
($\min d_i\ge n-1$ or $\max d_i\le n+1$), and the remaining one
$(6,6,6,10,10,10,10,10)$ is a two-deadline instance of density one,
covered by the two-clock construction. Thus none is a counterexample
to the original conjecture or to repair combined with these existing
special cases in the tested range. There are 9141 tested profiles outside
those special cases, but the result is only finite evidence. In particular
a miss does not mean that no different tightened word or more extensive
anchor adjustment would succeed.

Reproduce:
~~~
python3 -B 3-Visits/scripts/anchors/check_adaptive_middle_repair.py 8
~~~
The table is from the reference experiment on 2026-12-12. The committed
script consolidates its boundary generator, matching and single-anchor
tests and includes the expected counts as regressions.

## 5. What a general proof would need

Equation (H) provides a concrete obstruction certificate: an overloaded
calendar interval, with a computable deficit. Moving one middle anchor
changes only its own contribution (and the availability of its old and
new dates). A Fetik-style proof could exploit this structure by
constructing middle anchors with suitable ordered displacement or
exchange properties, using the reciprocal budget to rule out a
terminal overload.

An alternative objective is the number of unmatched outer jobs in a
maximum interval matching; an earliest-upper-endpoint sweep that skips
empty dates and expired jobs computes that cardinality. Moving or
swapping middle anchors can be guided by this objective, but arbitrary
local descent is not known to reach zero. A deficient interval can
require coordinated changes involving more than one anchor. In fact
the single-anchor test above already has misses. We do not have a
potential function or exchange theorem proving termination at a
feasible calendar.

A useful first theorem would be a repair invariant for near-count
profiles with both short and long offsets of magnitude two, beyond
the two existing structural regimes. More generally one wants an
inductive family of middle-anchor configurations with an interval
capacity invariant strong enough to survive deletion and restoration.
The exact matching reduction is unconditional; the existence of
a suitable configuration and a universal repair guarantee remain open.

## 6. Hall exchange follow-up

See [Hall exchange progress](../hall_exchange/hall_exchange_progress.md) and
[deficiency-one Hall spans](../hall_exchange/hall_deficiency_one.md) for exact deficiency,
uncrossing and rank lemmas, counterexamples to strict local descent, and
finite diagnostics of nonincreasing-deficiency and span-local repair.
The general exchange conjectures remain open.
