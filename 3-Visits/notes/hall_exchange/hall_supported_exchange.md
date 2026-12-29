# Supported-anchor plateaus and canonical defect transport

Base: `68a0dc789f9330d5a6a9776a1b90d4544e554cb7` (the phase-stratum
construction was introduced in `f91d6e9ab328e46fe582fe74bace520dcf0d80e5`).
Follow-up to [phase-stratum rounding](hall_stratified_initialization.md)
and [deficiency-one exchange](hall_deficiency_one.md).

**Status.** Sections 1--3 are proved for fixed interval windows. Sections
4--6 are exact finite diagnostics. The supported initialization exchange
conjecture (descent to D<=1) is still open. In particular, the two-step
version of the conjecture is false even with pair swaps. No new bound on
the density threshold is claimed.

## 1. Exact multi-pivot certificates

Let E=[1,T], T=3n, with windows and overload h(J) as in
[Hall exchange progress](hall_exchange_progress.md). A pivot is an
extra unit of slot capacity, not necessarily a free slot of an ordinary
matching. Repetitions of a pivot date are allowed. Write c(J) for the
sum of nonnegative integral capacities c_t over J.

**Theorem.** D<=k iff there are integral c_t>=0 with sum c_t=k and
h(J)<=c(J) for every interval J.

Necessity can be made constructive with the ordinary prefix Hall DP:

    f(0)=0
    f(b)=max(f(b-1), max_{1<=a<=b}(f(a-1)+h([a,b]))).

The interval-family Hall formula gives f(T)=D. Set c_b=f(b)-f(b-1).
These are nonnegative integers; telescoping the DP inequality gives
c([a,b])>=h([a,b]), with sum D. Add arbitrary extra units if k>D.
Conversely, any disjoint interval family has total overload at most
its total added capacity, at most k. The Hall formula gives D<=k.
Equivalently, the original jobs have a full matching in the calendar
whose capacities are 1+c_t. Interval constraints suffice for all
subsets of E by consecutive-component additivity.

This proof requires no density premise and specializes to the original
single-pivot characterization for D<=1. It is O(T^2) including overload
calculation by a two-dimensional cumulative sum of window endpoint
counts. Repeated dates cannot be excluded merely from this theorem.

## 2. Two canonical extremal certificates; fixed-anchor transport

Define the suffix DP g(a) analogously on [a,T], with g(T+1)=0.
For any minimum-size pivot certificate define x_b=sum_{t<=b}c_t.
Its exact constraints are

    x_0=0, x_T=D, x_b>=x_(b-1),
    x_b-x_(a-1)>=h([a,b]).

By summing over disjoint interval families in a prefix or suffix,

    f(b) <= x_b <= D-g(b+1).

Both extremes are feasible: the first is the construction above; for
the second use g(a)>=h([a,b])+g(b+1). Thus these are pointwise minimal
and maximal cumulative certificates, or equivalently the rightmost and
leftmost ordered D-tuples of pivot dates (componentwise).

**Transport lemma.** With anchors fixed, all minimum-size pivot
certificates are connected by unit left/right shifts of individual
pivots, preserving feasibility at every step. In fact the shortest
number of such shifts from x to y equals sum_b |x_b-y_b|.

Proof: pointwise min and max preserve every forward difference
constraint above. For feasible x<=y, choose the largest internal index
b with x_b<y_b and increment x_b by one. All inequalities ending at b
are relaxed. In every inequality starting at b and ending at j>b,
x_j=y_j and y_j>=y_b+the required difference, so the increment is safe.
This includes the monotonicity constraint x_(b+1)>=x_b. The increment
moves one pivot from b+1 to b. Iterate to y. For incomparable x,y,
use their pointwise minimum and reverse the corresponding path to x.
The path length is the stated L1 distance, which is also a lower bound
because each unit shift changes only one cumulative coordinate by one.

This is a transport lemma for *capacity certificates*, not for anchors.
It means one need not track a particular pivot placement as a rigid
invariant when trying anchor exchanges. It does not give an anchor
chain of comparable length.

## 3. Core localization and noncore preparations

Use K and H for the minimum and maximum maximizing Hall sets, as in
[Hall exchange progress](hall_exchange_progress.md). For every maximum
witness S, the capacity inequality c(S)>=g_Hall(S)=D forces all D
pivot units to be in S. Hence all minimum certificates are supported
in K. Every consecutive component I of K has positive overload, and
c(I)=h(I): the component inequalities sum to D. In particular, the
number of pivots in each core component is fixed even when their exact
positions are flexible.

Call a label core if it has a window wholly contained in K. If a move
changes no core label, the old core witness cannot lose any contained
job. Consequently it cannot strictly decrease D. If the move is safe
(new deficiency <=D), then K is still maximizing, every old core
component retains exactly its overload, and K_new is contained in K.
All new minimum certificates therefore stay within the old K and
retain the old component masses. For swaps the same statement applies
when neither participating label is core. This is a necessary filter
for strict moves, not a restriction on which preparatory moves to allow.

Together with the old seven-rank test, this gives a useful search
separation: examine all safe preparations but prioritize core labels
for the final strict move. Neither shrinking K nor transporting pivots
in a fixed direction is a sufficient progress measure (Section 6).

## 4. Recovered original stalls and shorter explicit witnesses

The original generator uses profile seed 621933 and plateau seed
283473; batch indices are zero-based. Replaying the 320 profiles
(n=10,20,40,80, 80 each) reproduces the original 12 strict stalls,
including the 1647-attempt maximum. Here and below 'supported' means
membership in the class-wide compact-phase domain
[floor F(d)+1, ceil F(2d)], not the narrower stratum domain.
Equal-deadline labels are quotiented after replaying the upstream
strict repair, not during the original seeded walk.

| n | index | initial D | stall D | explicit chain to D<=1 | reduced n |
|---:|---:|---:|---:|---:|---:|
| 20 | 48 | 2 | 2 | 2 | 10 |
| 40 | 6 | 3 | 3 | 4 | 13 |
| 40 | 21 | 4 | 3 | 4 | 19 |
| 40 | 42 | 2 | 2 | 2 | 8 |
| 40 | 46 | 4 | 2 | 2 | 9 |
| 40 | 72 | 3 | 2 | 2 | 11 |
| 40 | 73 | 4 | 2 | 2 | 21 |
| 80 | 0 | 4 | 2 | 3 | 9 |
| 80 | 23 | 4 | 2 | 6 | 8 |
| 80 | 37 | 6 | 2 | 2 | 18 |
| 80 | 56 | 5 | 2 | 4 | 8 |
| 80 | 71 | 4 | 2 | 4 | 13 |

All entries are witnessed upper bounds, not shortest-path claims.
The shorter chains were found by local two-step searches, and for
larger cases by restoring original anchor/class pairs from a known
lower-deficiency state and searching towards the resulting target.
Each step is one relocation or a pair swap, keeps supported anchors
distinct and does not increase D. The JSON fixture stores exact initial
and stalled states, original attempt counts, extreme pivots and move
certificates as removed/added (deadline,date) pairs.

Reduction heuristic: remove a label and its three dates (matched dates
plus unmatched holes if needed), compress all remaining dates, and
try rounded uniform scalings of remaining deadlines. Accept only exact
density<=1, supported distinct anchors, the same D and no improving
relocation or swap. Recompute F and the Hall matching each time.
This is not a logically sound reduction of the general conjecture;
it is a search for smaller analogues. It succeeds for all 12 cases,
and the fixture records the sequence of deleted labels, dates and new
integer deadlines. All 12 reduced endpoints admit a two-step strict
decrease, including the two D=3 endpoints. No global minimality is
asserted. Pure deletion with deadlines unchanged did not reduce the
first seven cases in the tested greedy procedure.

An independent random search of supported states (rather than just
stratum-initialized states) found a strict stall already at n=7:

    d=(6,7,7,7,9,9,9), m=(6,7,8,9,11,12,13), D=2.

It has 21 equal-D neighbors with relocations and swaps; it has a
two-step escape, but neither |K| nor the sum of leftmost pivots can
strictly decrease in one nonincreasing-D move (Section 6).

## 5. Counterexample to universal two-step descent

A state reached from batch (40,21) by two legal relocations from its
D=3 stall has D=2. Its actual deadlines and anchors are stored in
`barrier` in the fixture. The state is not the original D=3 stall.
After identifying equal-deadline labels, its complete supported
neighborhood has 949 states, of which 382 have D=2 and none have D<2.
Exhausting the full neighborhood of each of those 382 states gives
no state with D<2. This includes arbitrary supported relocations and
pair swaps, not just unit moves or core-local moves. Thus at least
three moves are required, with no intermediate increase of D.

A seeded walk gives a legal escape to D=1; the fixture includes a
shortcut of that walk. This counterexample refutes a uniform bound of
two on the number of moves to decrease D>1. It does NOT refute finite
nonincreasing escape, nor a bound depending on q, n, or core geometry.
It does not show that a barrier is unavoidable on the way from the
particular stratum initialization: alternate paths for batch (40,21)
reach D<=1 in four moves.

## 6. Secondary potentials: exact finite failures

At D=2, strict lexicographic descent of (D,phi) fails for each of the
following choices of phi, even with pair swaps. The fixture records
an explicit witness and its number of same-D neighbors for each.
Here L/R are sums of the leftmost/rightmost pivot coordinates.

| phi (minimize) | n | phi at stall | equal-D neighbors |
|---|---:|---:|---:|
| core size | 7 | 9 | 21 |
| L | 7 | 2 | 21 |
| -L | 10 | -33 | 36 |
| R | 10 | 38 | 36 |
| -R | 15 | -38 | 66 |
| R-L | 10 | 5 | 36 |
| L-R | 20 | -44 | 120 |
| sum of anchors | 20 | 570 | 120 |

The n=10 witness has actual deadline 66; it must not be clipped to
3n-2 in a supported-domain experiment, since F depends on the actual
deadlines. Each row rules out that scalar as a universal strict
secondary potential, not all lexicographic combinations, and does
not imply that the corresponding plateau is closed. The older
counterexample to positive-overload area at D=1 does not directly
settle that potential for D>1; no D>1 area counterexample is claimed
here.

## 7. Reproduction and next target

From repository root (assertions enabled):

    python3 -B 3-Visits/scripts/hall_exchange/check_hall_supported_exchange.py --fast --reproduce

Omit --fast for Python-only exact checking; --fast compiles the optional
C++ EDF scorer into a temporary directory (Linux-style shared library).
Default checks all original and reduced endpoint neighborhoods, each
chain, both canonical pivot certificates, the secondary-potential
failures and both layers of the two-step barrier. --reproduce regenerates
the original seeded batches using the existing upstream generator.
--all-reductions additionally enumerates all intermediate reduction
neighborhoods (slower). --quick skips the second layer of the barrier.
The fixture is [here](../../data/hall_exchange/hall_supported_exchange_cases.json).
The small exact checks compare Hall DP with the independent Python EDF
and, when enabled, the C++ EDF scorer. The large neighbor enumerations
use EDF; the chain endpoints are checked against the Python version.

The next target should be a variable-length augmenting chain, not a
universal two-step move. A potential approach is to work in the joint
(anchor configuration, minimal pivot certificate) graph, using Section
2 to freely redistribute fixed-anchor capacity and Section 3 to identify
where an actual strict anchor move must act. To prove termination, one
still needs a density-based exclusion of closed plateaus (or a bound
on a chain to a core exit). Finite search and the fixed-anchor transport
lemma alone do not supply that exclusion. In particular D<=2q does not
bound the number of equal-D preparations.
