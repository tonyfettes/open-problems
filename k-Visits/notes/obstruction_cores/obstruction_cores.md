# Irreducible local insertion obstructions

This note isolates a permutation problem suggested by the four-task obstruction
in [the sharp threshold proof](../sharp_threshold/k_visits_sharp.md). It also records improved
upper bounds for four and five visits. The proposed extremal theorem for
arbitrary core size remains a conjecture.

## The local problem

Let $D=(d_1,\ldots,d_m)$ be a sorted list of positive integer deadlines. Consider
a day 0 assigned to an outside task, and assume that each of the $m$ core
tasks has a visit before day 0 and still owes a visit after it. The local
insertion condition asks whether the visits immediately surrounding day 0
can be assigned distinct dates with their gaps at most the corresponding
deadlines. Compress the preceding $m$ visits toward 0, and independently
compress the following $m$ visits toward 0; neither operation increases any
of these gaps.

Consequently the condition is equivalent to the existence of two permutations
$p,q$ of $1,\ldots,m$ with $p_i+q_i\le d_i$ for every $i$. This is only a
local condition: it does not assert that the resulting dates extend to a
complete calendar or satisfy the initial waits. Call $D$ a local obstruction
if the permutations do not exist, and **irreducible** if deleting any one
deadline makes them exist. Monotonicity under relaxation shows that it is
enough to test deletion of the largest deadline: every other deletion
produces a sorted list componentwise at least as large.

For $m\ge2$ irreducibility implies $d_1\ge2$ (otherwise a singleton already
obstructs insertion). Also $d_m\le2m-1$: if $d_m\ge2m$, extend a successful
pair of permutations for the first $m-1$ tasks by assigning the last task
positions $m,m$. Thus every fixed size has a finite exact search.

## The extremal conjecture

Put $C_m=(m,m+1,\ldots,m+1)$ with $m-1$ copies of $m+1$. This is irreducible:
the total deadline sum is $m(m+1)-1$, so the two permutations cannot fit;
after deleting a largest entry, a reversal pairing has every sum equal to
$m$. Its density is

$$
c_m=\frac1m+\frac{m-1}{m+1}=1-\frac{m-1}{m(m+1)}.
$$

**Conjecture.** Every irreducible local obstruction of size $m\ge2$ has density
at least $c_m$, and equality holds only for $C_m$.

Without irreducibility a smaller obstruction can be extended with
arbitrarily large deadlines, so the restriction matters. The conjecture
is a statement about local insertion, not a classification of all
finite scheduling counterexamples.

### Case 1: a deficient total

Every pair of permutations has total sum $m(m+1)$. If $\sum_i d_i$ is
strictly smaller, insertion is impossible. The reciprocal sum for positive
integer deadlines with $\sum_i d_i\le m(m+1)-1$ is minimized by taking that
largest total and balancing its entries. Indeed replacing $u,v$ with
$u+1,v-1$ for $v\ge u+2$ strictly decreases the reciprocal sum.
This proves the conjectured bound and uniqueness for this entire case.

### Case 2: all deadlines at least $m$

If the total is at least $m(m+1)$, tighten some deadlines (without decreasing
any below $m$) to make it exactly $m(m+1)$. Set $x_i=d_i-(m+1)$ for the
tightened list. Then $\sum_i x_i=0$ and each negative entry is $-1$.
For each positive entry $r$, allocate $r+1$ consecutive integers and
cyclically permute them with displacements $r,-1,\ldots,-1$. The required
number of integers across these disjoint blocks is the number of nonzero
entries, at most $m$; the remaining positions are fixed points.

If a permutation $\pi$ of $1,\ldots,m$ has displacements $\pi(j)-j$ equal
to the multiset of the $x_i$, pair $m+1-j$ with $\pi(j)$ to obtain the
required deadline sums (then relabel by the corresponding ranks).
This realizes the tightened list and therefore the original one.
Thus under this minimum-deadline hypothesis insertion is possible
if and only if the total is at least $m(m+1)$.

### Case 3: an exactly balanced total at low density

Suppose $\sum_i d_i=m(m+1)$ and $\rho(D)\le c_m$. Again set
$x_i=d_i-(m+1)$, and put $P=\sum_{x_i>0}x_i=-\sum_{x_i<0}x_i$.
The reciprocal identity (using $\sum x_i=0$) gives

$$
\sum_i\frac{x_i^2}{m+1+x_i}
=(m+1)^2\left(\rho(D)-\frac{m}{m+1}\right)
\le\frac{m+1}{m}.
$$

For positive integer $x$, $x^2/(m+1+x)\ge x/(m+2)$.
For negative $x=-y$, $y\ge1$, the contribution is at least $y/m$.
Hence

$$
P\left(\frac1m+\frac1{m+2}\right)\le\frac{m+1}{m},
\qquad 2P\le m+2.
$$

When $m$ is even, equality would require all nonzero entries to be
$\pm1$, and their number would then be $2P=m+2$, impossible. Thus
$P\le m/2$ for even $m$ and $P\le(m+1)/2$ for odd $m$.

Partition the nonzero entries into inclusion-minimal zero-sum groups.
Within any one group, order its displacements arbitrarily and form
partial sums from zero. The partial sums before the final step are
distinct, since a repetition would exhibit a proper nonempty zero-sum
subgroup. Their range is at most the sum $P_j$ of the positive entries
in that group: the difference of any two partial sums is a contiguous
sum whose absolute value is at most $P_j$. After translation, these
partial sums occupy positions in a block of length $P_j+1$; mapping each
partial sum to the next cyclically realizes the prescribed displacements.
Any unused positions of the block are fixed points.

If there are $g$ groups, their disjoint blocks require at most $P+g$
positions, with $g\le P$. For even $m$ this is at most $m$. For odd $m$
the only possible excess occurs when $P=(m+1)/2$ and $g=P$. Then each group
has positive mass 1, hence consists of $+1,-1$, so there would be $m+1$
nonzero entries, impossible. In all cases $P+g\le m$, giving a permutation
on $m$ positions (all remaining positions are fixed points).
Its complementary pairing realizes $D$ exactly, as above.

Thus every exactly balanced list of density at most $c_m$ permits local
insertion. The unresolved case of the conjecture is a surplus total
$\sum_i d_i>m(m+1)$ with at least one deadline less than $m$.

## Lexicographic enumeration

Fix one permutation to be $1,\ldots,m$ by relabeling. Enumerate the other
permutation and sort the sums. A sorted deadline list admits insertion
if and only if it dominates one of these sorted profiles componentwise:
necessity and sufficiency follow by matching sorted sums to sorted
deadlines. Enumerate the sorted lists in $[2,2m-1]^m$ lexicographically,
check density at most one with exact integer reciprocal weights, and
require that the list fails the profile test while the list without
its last entry passes.

The following full searches were replayed using the
[enumerator](../../scripts/obstruction_cores/enumerate_obstruction_cores.py). The restriction
to density at most one is enough to check the proposed minimum and its
uniqueness, since $c_m<1$.

| $m$ | Irreducible obstructions of density at most one | Minimum density |
|---:|---:|---:|
| 2 | 2 | 5/6 |
| 3 | 6 | 5/6 |
| 4 | 15 | 17/20 |
| 5 | 50 | 13/15 |
| 6 | 147 | 37/42 |
| 7 | 472 | 25/28 |
| 8 | 1442 | 65/72 |

In each row $C_m$ is the unique minimizer. These checks do not establish
the claim for unbounded $m$. No counts beyond eight are needed for or
claimed by this replay.

There exist irreducible obstructions not explained by deficient totals.
For $(5,5,5,9,9,9)$ the total is exactly 42; a successful pairing would
have to realize all six sums exactly. The left positions 1 and 5
would both require right position 4, impossible. Deletion of the
largest deadline is insertable. A surplus-total example is
$(6,6,6,6,11,11,11)$, with total 57 rather than 56.
Both examples pass the irreducibility test; their densities are above
the conjectured minimum.

## Finiteness below density one

The [finite-size theorem and partial $37/42$ bound](local_core_37_42.md) prove that every fixed density ceiling below one admits only finitely many irreducible local insertion obstructions, with size $O((1-c)^{-4})$. At density strictly below $37/42$, a possible obstruction of size at least six must have $45\le m\le3304$ and $10\le d_1\le635$. This is a partial result toward the extremal conjecture and does not establish a complete scheduling obstruction classification.

## Finite-visit consequences and open questions

The family $C_m$ suggests a candidate generalization of the exact four-task
criterion. For $k=2q+r$, $r\in\{0,1\}$, put $b_{m,k}=(m+1)q+r$.
The instance $C_m$ with an additional deadline $M$ is feasible whenever
$M>b_{m,k}$. To construct it, name the shortest label $A$, the remaining
core labels $B_1,\ldots,B_{m-1}$ and the outside label $X$. Start with
$q$ copies of $AB_1\cdots B_{m-1}A$ when $r=0$; when $r=1$ instead
start with $q$ copies of $AAB_1\cdots B_{m-1}$ followed by $A$.
Then append $X$, followed by $k-q$ copies of $B_1\cdots B_{m-1}X$,
and finish with $q-1$ further copies of $X$.
All core labels meet their initial waits and return gaps; $X$ first
appears on day $b_{m,k}+1$ and has return gaps at most $m$.
Each label occurs exactly $k$ times.

The converse for general $m,k\ge2$ is a separate **conjecture** here. The
local obstruction alone does not rule out early visits to $X$ before the
core has started, nor does it control which core label finishes first.
For **$k=3$ and every $m\ge2$**, the converse is now proved by counting
first and second visits before days $m+1$ and $2(m+1)$; the local obstruction
then forbids the second outside visit. This gives an all-size fixed-count
upper bound of $1+2/(n^3-n)$ for $n=m+1$, with a matching lower bound
in two structural regimes and exact checks through nine tasks.
[Proof and fixed-count conjecture](../../../3-Visits/notes/fixed_count/fixed_count_threshold.md).
For $m=2,3$ the converse is already covered by the
[three-task criterion](../sharp_threshold/k_visits_theta.md#1-upper-bound-and-exact-threshold-for-23m)
and the [four-task criterion](../sharp_threshold/k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks).
It was also tested at the two boundary deadlines $M=b_{m,k},b_{m,k}+1$
for $2\le m\le7$ and $2\le k\le6$.

In particular, a separate [exhaustive compact-calendar checker](../../scripts/obstruction_cores/check_core_tail.py)
certifies these four cases, including feasibility after increasing the
last deadline by one:

| $k$ | Infeasible multiset | Density |
|---:|---|---:|
| 4 | $(4,5,5,5,10)$ | $19/20$ |
| 4 | $(5,6,6,6,6,12)$ | $19/20$ |
| 5 | $(4,5,5,5,11)$ | $207/220$ |
| 6 | $(4,5,5,5,15)$ | $11/12$ |

It suffices to consider compact calendars of length $kn$: deletion of
idle days preserves all deadline bounds. A state records the deadline,
remaining visit count and relative time to the next required visit for
each unfinished task. The checker tries every legal next label, merging
only identical states. If a label has relative deadline $s$, by relative
time $t\ge s$ it needs at least
$\min(c,1+\lfloor(t-s)/d\rfloor)$ visits, where $c$ is its remaining
count and $d$ its deadline. A sum exceeding $t$ is therefore a safe
rejection. This is a finite exhaustive decision, not a search with
a timeout or a heuristic failure.

The first two cases give $\theta_4\le19/20<23/24$, and the third gives
$\theta_5\le207/220<17/18$. In particular the original conjecture
$\theta_k=\min(1,5/6+1/b_k)$ fails for $k=4,5$.
The last case does not improve $\theta_6\le11/12$, but shows that if
that upper bound is tight then the endpoint obstruction is not unique.
None of these cases proves the corresponding lower bound.

If the proposed converse for all core sizes holds, their lower envelope
would furnish the upper bound

$$
\theta_k\le\inf_{m\ge2}\left(c_m+\frac1{b_{m,k}}\right).
$$

This envelope is not a proven general bound in this note. Even the
extremal conjecture for local obstructions would not imply its sharpness:
a denser core could have a longer blocking time, and some finite
obstructions may not arise from a single local core at all.

## Reproduction

From the repository root, run:

~~~sh
python3 -B k-Visits/scripts/obstruction_cores/enumerate_obstruction_cores.py --max-size 8
python3 -B k-Visits/scripts/obstruction_cores/check_core_tail.py
~~~

The first script uses only exact integer and rational arithmetic.
Both scripts use the Python standard library. Larger enumeration
sizes grow quickly; the displayed table is the independently replayed
range, not a claim of termination at any practically useful unbounded
cutoff. The conjectures are not Agda-formalized.
