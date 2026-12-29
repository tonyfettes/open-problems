# Canonical Hall obstructions and middle-anchor augmenting chains

Research note for `3-Visits/notes/anchors/adaptive_middle_repair.md`. The interval
identities, uncrossing, and single-window expansion lemma below are proved.
The anchor-chain conjecture is not proved; the exhaustive check covers at
most four tasks.

## 1. Hall deficiency on compact calendars

Write T=3n, and let each middle date m_i be distinct and satisfy
2 <= m_i <= min(2d_i,T-1). Represent each task by three interval jobs:

- W_i^- = [max(1,m_i-d_i), min(d_i,m_i-1)]
- W_i^0 = [m_i,m_i]
- W_i^+ = [m_i+1,min(T,m_i+d_i)].

These windows are nonempty. Let F(S) count the windows wholly contained in
S, for a subset S of {1,...,T}, and let g(S)=F(S)-|S|. A full matching of
these jobs is exactly a three-visit schedule with the chosen anchors.
A maximum matching can be chosen to match every singleton anchor: replace
any job using an unmatched anchor's date by the anchor job. Thus the number
D of unmatched jobs also equals the deficiency of the outer-job matching
with all anchors reserved.

By the deficiency version of Hall's theorem,

    D = max_{S subset of [1,T]} g(S).

Indeed, for any job subset U with neighborhood N(U),
|U|-|N(U)| <= g(N(U)); conversely the neighborhood of all jobs contained
in S is contained in S. The maxima are equal. Every interval job contained
in a set belongs to a single consecutive component, so g is additive over
these components. Consequently, if h(a,b)=g([a,b]),

    D = max sum_j h(a_j,b_j), over disjoint intervals (including none).

This is the weighted interval scheduling DP

    f(0)=0,
    f(b)=max(f(b-1), max_{1<=a<=b} (f(a-1)+h(a,b))).

The reference checker also obtains D independently by earliest-deadline
maximum-cardinality interval matching. Skipping empty dates and expired
jobs is valid by the usual exchange argument: match the available job with
smallest right endpoint, swapping it into the current date from any later
matched date (or replacing the current job if it was unmatched).

## 2. Uncrossing and canonical obstructions (proved)

For every A,B subset of [1,T],

    g(A union B)+g(A intersection B) >= g(A)+g(B).

For each window W, its containment indicator satisfies the inequality;
cardinality is modular. Therefore all sets maximizing g form a lattice
under union and intersection. Write K for their intersection and H for
their union. Both satisfy g(K)=g(H)=D. Every maximum Hall witness S has
K subset S subset H.

**Strict internal expansion.** For each nonempty Q subset K, let c_K(Q)
count windows wholly in K which intersect Q. Then

    c_K(Q) >= |Q|+1.

Proof: g(K minus Q)=D+|Q|-c_K(Q). Minimality of K among maximizing sets
implies the left side is at most D-1.

In particular, each date of K belongs to at least two windows wholly in K.
At the left/right endpoint of each consecutive component, at least two
contained windows begin/end there. Those windows belong to different
labels, since the three windows of one label are disjoint. Every component
of K has strictly positive overload: a nonpositive component could be
removed without decreasing the maximum.

**Strict external slack.** For nonempty Q subset [1,T] minus H, let
c_H(Q) count windows newly contained in H union Q. Then

    c_H(Q) <= |Q|-1.

This follows from g(H union Q)=D+c_H(Q)-|Q| and maximality of H among
maximizers.

**Deficiency one.** If D=1, all positively overloaded intervals have
h=1 and pairwise intersect, since two disjoint ones give deficiency >=2.
Uncrossing makes their intersection and union positively overloaded. Their
intersection equals K: every maximizing set has a positive component
containing this intersection, and that intersection itself is maximizing.
The union of positive intervals need not be H, because H may also contain
zero-overload components.

## 3. Exact single-window augmenting lemma (proved)

Replace just one window W by a superset W'. All other windows stay fixed.
Then D decreases by one if and only if

    W subset K and W' is not a subset of H.

Otherwise D is unchanged. Proof: no g(S) increases and each can decrease
by at most one. If W subset K and W' not subset H, every old maximizing
set S contains W and excludes some point of W', so its g decreases by
one; all other sets already have g<=D-1. Conversely, if W is not contained
in K, K is unchanged; if W' is contained in H, H is unchanged.

This is an exact augmenting certificate for a *window expansion*, not yet
an anchor exchange lemma. An anchor move changes three coupled windows,
including its singleton, so it can create other bottlenecks. A successful
anchor chain should simulate the beneficial expansion from K towards the
outside of H while keeping total deficiency nonincreasing.

## 4. Exact local endpoint rule (proved)

Move one anchor one day to the right, keeping all anchors distinct and
windows nonempty. Each of that label's windows [l,r] becomes
[l+u,r+v] with u,v in {0,1}. For J=[a,b], the containment indicator:

- gains one iff u=1, l=a-1, and r+v<=b;
- loses one iff v=1, r=b, and l>=a.

Otherwise it does not change. Because the three left endpoints are
pairwise distinct, and so are the three right endpoints, the change in
h(J) belongs to {-1,0,1}. In particular every prefix overload is
nonincreasing and every suffix overload is nondecreasing. The reverse
holds for a left move.

If D=1, a unit right move can eliminate all overloads only if the right
endpoints of all positive intervals are among the three old right
endpoints of the moved label (only endpoints that actually advance
qualify). Thus a positive-interval family with more than three right
endpoints cannot be eliminated by one right move. This is a necessary
condition, not a sufficient one; new overloads must also be excluded.

## 5. Counterexamples to naive exchange potentials

Allow any one anchor to relocate to any legal unoccupied date, and also
allow swapping any pair of anchors when both new anchors are legal.
All outer visits are optimally rematched after every move.

### 5.1 Strict deficiency descent fails

For d=(2,3,6), density=1, m=(2,4,6) has D=1 and precisely the positive
intervals [1,4],[1,5],[1,6],[1,7], each of overload one. The complete
neighbor list, with deficiencies, is:

| new anchors | D |
|---|---:|
| (2,3,6) | 2 |
| (2,4,3) | 3 |
| (2,4,5) | 2 |
| (2,4,7) | 1 |
| (2,4,8) | 1 |
| (2,5,6) | 1 |
| (2,6,4) | 2 |
| (3,4,6) | 1 |
| (4,2,6) | 2 |

No strict descent exists, yet (2,4,6) -> (2,4,7) -> (2,5,7) has D=1,1,0.
A valid final word is AABABCCBC, with dates A=(1,2,4), B=(3,5,8),
C=(6,7,9).

### 5.2 Sum of positive overloads is not a second-level potential

Let P=sum_{a<=b} max(0,h(a,b)). For d=(3,4,4,6), density=1, and
m=(4,6,8,9), the only positive interval is [4,4]. Thus (D,P)=(1,1).
Exhausting the same full neighbor set shows every neighbor either has
D>1 or D=1 and P>1. No lexicographic descent of (D,P) exists.
Nevertheless the chain (4,6,8,9) -> (2,6,8,9) -> (2,7,8,9) has
(D,P)=(1,1),(1,2),(0,0). Thus temporary increases of aggregate interval
overload are necessary for some nonincreasing-deficiency chains.

The same profile admits a state (4,5,6,8) requiring at least four moves
before D decreases, even with arbitrary relocations and pair swaps.
A shortest chain is

    (4,5,6,8) -> (4,5,6,9) -> (4,5,7,9)
              -> (2,5,7,9) -> (2,7,8,9),

with deficiency sequence 1,1,1,1,0. Equal-deadline labels are identified
up to relabeling throughout.

## 6. Exhaustive finite diagnostic

The checker `hall_exchange_check.py` enumerates *all effective deadline
profiles* for each tested n, with density <=1 realizable. The effective
cap is C=3n-2, because all deadlines >=C induce identical windows and
identical legal anchor domains: the largest possible first date or gap
in a compact three-visit calendar is C. If an effective profile contains
C, the uncapped deadlines contribute a fixed density r; some actual
deadlines >=C realize total density <=1 iff r<1. Without any capped
entries, test the reciprocal density directly in rational arithmetic.
This includes profiles with arbitrarily large actual deadlines.

For every profile, enumerate all legal distinct anchor assignments,
quotienting permutations of equal effective deadlines. Compute D. Form
an undirected graph of legal single-anchor moves and swaps. Seed a reverse
BFS at each positive state with a strictly lower-D neighbor, assigning
escape distance 1. Propagate only along same-D edges. An unreached positive
state lies in a constant-D component with no lower-D exit. Repeat with
relocations alone (no swaps).

| n | effective profiles | states | positive D | no strict one-step exit | no nonincreasing escape | max shortest escape | move-only traps |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 45 | 20 | 0 | 0 | 1 | 0 |
| 3 | 47 | 4490 | 2554 | 13 | 0 | 2 | 0 |
| 4 | 373 | 578487 | 347831 | 1861 | 0 | 4 | 0 |

Total states: 583022. The checker cross-checks matching deficiency against
the interval DP for every state at n<=3 and includes the explicit examples
above as regressions. Reproduce with:

    python3 3-Visits/scripts/hall_exchange/hall_exchange_check.py 4

This is exhaustive for the stated task counts only; it is not an
asymptotic proof. A separate exploratory sample for n=5..8 found escape
chains of up to five moves; one n=8 search exceeded its 3000-state
plateau-search limit, so no conclusion is drawn for that case.

## 7. A precise next conjecture

For density <=1, every positive-deficiency connected component of the
constant-D anchor graph has a state adjacent to a lower-D state.
Equivalently, every valid anchor assignment admits a finite chain of
nonincreasing-D moves leading to deficiency zero. Even the move-only
variant survives the n<=4 exhaustive check.

A valid initial anchor assignment always exists: sorted deadlines obey
d_i>=i by the density bound, so choose m_i=i+1 for n>=2. Thus the
conjecture would imply density-one feasibility without a QE cutoff.
It is a stronger target than mere existence of some feasible anchors and
may be false in larger instances. Do not treat the finite evidence as a
proof. In particular, the fixed-count density ceiling beta_n >1 and
endpoint uniqueness have not been established by this approach.

The next proof target is to use the canonical pair (K,H) and the strict
internal/external expansion inequalities to derive an anchor chain
simulating a single-window expansion. Begin with D=1, then treat several
positive components of K. A chain need not reduce the number or total
size of positive intervals at intermediate steps. A bounded-length
universal chain is not assumed; existing examples already rule out
bounds of one, two, or three moves.
