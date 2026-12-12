# Finiteness of low-density irreducible local insertion obstructions

This note develops the local permutation problem in
[obstruction_cores.md](obstruction_cores.md). It proves finiteness for every
fixed density ceiling below one, and partially verifies the conjecture that
every irreducible local obstruction of size at least six has density at least
$37/42$. It does not prove the full weak conjecture, the exact extremal
conjecture, or a density lower bound for full eleven-visit scheduling.

## Two elementary reductions

Write $D=(d_1,\ldots,d_m)$ in nondecreasing order. An insertion certificate
consists of permutations $p,q$ of $1,\ldots,m$ with $p_j+q_j\le d_j$.
Irreducibility means all proper submultisets have insertion certificates.

If a proper prefix of length $i$ is insertable, and the suffix with
deadlines $d_j-2i$ ($j>i$) is also insertable, concatenate the two
permutation pairs, adding $i$ to each position of the suffix. This
certifies the entire list. The same assertion holds for the empty prefix.

In particular, an irreducible obstruction of size $m\ge2$ satisfies

$$
2\le d_j\le m+j-1\qquad(1\le j\le m).
$$

The lower bound excludes a singleton obstruction of deadline one. If
$d_j\ge m+j$, insert the prefix of length $j-1$ and pair the remaining
positions $j,\ldots,m$ in reverse order, giving every suffix label gap
$m+j$. This contradicts irreducibility.

## From perpetual schedules to local insertion

If a list has density strictly below a valid sufficient perpetual
pinwheel bound at its minimum deadline, adjoin one extra task with
sufficiently large deadline so that the augmented density still satisfies
that bound. Choose a visit to the extra task sufficiently late that each
original task has a previous visit. Perpetuity also provides a subsequent
visit to every original task. Compress the closest preceding and succeeding
visits independently toward the extra visit; the sums of the two resulting
permutations are no larger than the original gaps. Thus the list is
locally insertable. Strict inequality leaves room for the extra task.

We use the following external perpetual bounds:

- $5/6$ without a minimum restriction
  ([Kawamura](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf));
- $17/20$ with minimum at least four
  ([Fujiwara et al.](https://arxiv.org/abs/2611.10624));
- $1-3/\sqrt a$ with minimum at least $a$
  ([Perpetual maintenance of machines, Corollary 1](https://hal.science/hal-04242338v1/document#page=19)).

## A finite bound for every fixed density ceiling

**Theorem.** For each fixed $0<c<1$, every irreducible local obstruction
of density at most $c$ has bounded size. An explicit bound is
$O((1-c)^{-4})$. In particular, a rational density ceiling gives an
effectively enumerable finite collection of obstructions.

Put $\delta=(1-c)/2$, $c'=c+\delta<1$, and choose a positive integer
$A>(3/\delta)^2$. Every list of minimum at least $A$ and density at most
$c'$ is locally insertable, by the strict perpetual bound.

For an irreducible obstruction let $R_i=\sum_{j\le i}1/d_j$ and
$r_i=\delta+R_i$ (including $R_0=0$). At a cut $i<m$, write $v=d_{i+1}$.
If $v\ge A+2i$ and $v r_i\ge2ic'$, the shifted suffix has minimum at
least $A$ and density at most

$$
\sum_{j>i}\frac1{d_j-2i}
\le(c-R_i)\frac{v}{v-2i}\le c'.
$$

It can therefore be inserted after the proper prefix, a contradiction.
Consequently $v<A+2i$ or $v r_i<2ic'$. Since $0<r_i\le c'<1$, either
case implies $v<(A+2i)/r_i$. Thus

$$
r_{i+1}>r_i\left(1+\frac1{A+2i}\right).
$$

Squaring each factor and using $(1+1/x)^2\ge1+2/x$ gives

$$
(c')^2\ge r_m^2>
\delta^2\prod_{i=0}^{m-1}\frac{A+2i+2}{A+2i}
=\delta^2\frac{A+2m}{A}.
$$

It follows that

$$
m<\frac A2\left(\frac{(c')^2}{\delta^2}-1\right).
$$

Taking $A=\lfloor(3/\delta)^2\rfloor+1$ proves the stated fourth-power
bound. Together with $d_j\le m+j-1$, this proves finiteness. Given an
arbitrary real ceiling $c<1$, a rational ceiling strictly between $c$
and one suffices for enumeration.

If $f(m)$ denotes the smallest density of any irreducible obstruction of
size $m$, finiteness gives $\liminf_{m\to\infty}f(m)\ge1$. The explicit
core $(m,m+1,\ldots,m+1)$ gives
$f(m)\le1-(m-1)/(m(m+1))$, so

$$
\lim_{m\to\infty}f(m)=1.
$$

This does not settle the conjectured exact value of $f(m)$.

## Numerical reduction at density strictly below 37/42

For $a\ge636$ the large-minimum perpetual bound is strictly greater than
$37/42$, so no such local obstruction has minimum at least 636.
For an upper bound $a$ on the actual minimum, start with
$L_1=\lfloor Q/a\rfloor/Q$, $Q=10^{12}$. At step $i$, $L_i\le R_i$.
For a trial next deadline $v>2i$ put $h=v-2i$. If

$$
\left(\frac{37}{42}-L_i\right)\frac{v}{h}
$$

is strictly below any of the perpetual bounds applicable at $h$, the
shifted suffix is locally insertable. This remains true for every
larger $v$, since the displayed upper bound decreases and the available
perpetual bounds increase with the shifted minimum. Binary search
therefore yields an upper deadline $u_i$ one less than the first
successful trial. Add $\lfloor Q/u_i\rfloor/Q$ to $L_i$. If
$L_i\ge37/42$, no obstruction of density strictly below $37/42$ can
have at least $i$ entries.

The [integer recurrence](../../scripts/obstruction_cores/bound_local_cores_37_42.py) uses
arbitrary precision integers, including a squared comparison for the
large-minimum guarantee after first checking positivity. It yields
the following [recorded bounds](../../data/local_core_37_42_bounds.log).

| Upper bound on minimum | Upper bound on size |
|---:|---:|
| 2 | 2 |
| 3 | 4 |
| 4 | 7 |
| 5 | 12 |
| 6 | 17 |
| 7 | 24 |
| 8 | 33 |
| 9 | 43 |
| 10 | 56 |
| 15 | 175 |
| 20 | 519 |
| 50 | 2107 |
| 100 | 2669 |
| 635 | 3304 |

Consequently it suffices to consider sizes 6 through 3304 to settle the
weak conjecture.

## Finite box verification through size 44

The [native checker](../../scripts/obstruction_cores/check_local_cores_37_42.cpp) starts
with the coordinate bounds above. For sorted deadline boxes it
discards boxes whose upper endpoints already have density at least
$37/42$ or whose proper prefix cannot satisfy the necessary total-sum
bound. It tightens lower endpoints by sortedness and exact reciprocal
density. This search only addresses density strictly below $37/42$.

For a cut after $i$ tasks use $s=2i$. On the suffix reciprocal
intervals $[1/u_j,1/l_j]$ the convex function $x/(1-sx)$ is bounded
above by its chords, of slope
$l_j u_j/((l_j-s)(u_j-s))$. The slopes are nonincreasing with rank
since both endpoints are nondecreasing. The available extra reciprocal
mass above the upper deadline corner is allocated greedily in rank
order. The final partial contribution is rounded upward. If the upper
bound is strictly below $5/6$ (or $17/20$ when the shifted minimum is at
least four), the prefix-suffix reduction rules out irreducibility.

The remaining tests construct permutations with sums below the lower
endpoint, then reuse their sorted sum profiles by dominance. In the
cycle construction, a positive displacement $r$ can cancel negative
displacements summing to $-r$ or the reverse, by a cycle through their
partial sums; disjoint translations of these sets of positions give
disjoint permutation cycles. Unused positions are fixed points.
The following simple sufficient test is also used: relative to $m+1$,
let $N$ be the sum of negative displacement magnitudes, $s_-$ the
number of negative entries and $s_+$ the number of positive capacities.
If the positive capacity is at least $N$ and
$N+\min(s_-,s_+)\le m$, tighten positive entries to balance the total.
Decompose the nonzero displacements into minimal zero-sum groups.
A group with positive mass $P$ fits within $P+1$ consecutive positions,
and the number of groups is at most $\min(s_-,s_+)$. This is the
cycle argument in [the extremal note](obstruction_cores.md#case-3-an-exactly-balanced-total-at-low-density).
The unit-negative-displacement special case there also applies.

Other proposals use greedy matching or bounded exact backtracking.
Successful proposals alone may close boxes. A negative backtracking
result for a proper prefix, when available, rules out irreducibility;
a budget exhaustion does not. Every other non-singleton box is split
into complementary subboxes, propagating sortedness in the children.
A singleton lacking a certificate is reported as unknown.

Reciprocal units use $\operatorname{lcm}(42,1,\ldots,2m)$ and fixed
256-bit signed arithmetic. The supported sizes are at most 60
(and the exact bitmask search is limited to 31). At $m=60$, the
LCM has 170 bits; the conservative product $42\cdot60\cdot120^2$
times that LCM has 195 bits, leaving ample room for the integer
density and chord computations. The constructive bitsets use
positions at most 60.

The [coverage ledger](../../data/local_core_37_42_verified.log) records
39 complete sizes, 6 through 44, visiting 322,843 boxes. Every row
has zero unknown nodes and satisfies
$\text{boxes}=2(\text{density}+\text{cuts}+\text{words}+\text{proper})-1$.
Here the words counter includes analytic displacement certificates and
cached profiles. No size above 44 is claimed by this finite replay.

The combined result leaves only

$$
45\le m\le3304,\qquad 10\le d_1\le635
$$

for possible irreducible obstructions of size at least six and density
strictly below $37/42$. The lower minimum follows from the computed
size bound 43 for minimum at most nine. Neither the weak conjecture nor
the global finite-scheduling obstruction classification is complete.

## Reproduction

From the repository root (Python 3, C++17 compiler and Boost.Multiprecision
headers; keep assertions enabled):

~~~sh
python3 -B k-Visits/scripts/obstruction_cores/bound_local_cores_37_42.py
c++ -O3 -std=c++17 k-Visits/scripts/obstruction_cores/check_local_cores_37_42.cpp -o /tmp/check-local-cores
/tmp/check-local-cores 6 30 2000000
/tmp/check-local-cores 31 38 2000000
/tmp/check-local-cores 39 42 2000000
/tmp/check-local-cores 43 44 2000000
~~~

These four process ranges reproduce the recorded ledger exactly. The
pseudorandom proposal generator is seeded per process; running different
ranges can change the counts without changing a complete result. The
bounds and all four ranges were replayed before committing. The ledger
has also been checked for complete size coverage, zero unknowns and
binary-tree accounting. This is a native computer-assisted verification,
not an Agda formalization or an independent proof trace of every box.
