# Deficiency-one Hall spans and exchange certificates

Follow-up to [Hall exchange progress](hall_exchange_progress.md) and the repository's
[middle-anchor repair note](../anchors/adaptive_middle_repair.md). The simultaneous-flexibility,
boundary-shift, singleton-span and seven-rank lemmas below are proved.
The span-local chain conjecture remains open. No change is made to the conjectured density threshold.

## 1. Notation

Let E=[1,T], T=3n. Distinct anchors satisfy 2 <= m_i <= min(2d_i,T-1).
The three job windows of label i are

    W_i^- = [max(1,m_i-d_i), min(d_i,m_i-1)],
    W_i^0 = {m_i},
    W_i^+ = [m_i+1,min(T,m_i+d_i)].

For S subset E define g(S)=#{W: W subset S}-|S|. Matching deficiency
D=max_S g(S). The minimum and maximum maximizing sets are K and H,
respectively. In this note a move changes just one anchor to any legal
unoccupied date; pair swaps are NOT permitted in the experiments below.

When D=1 every positive interval has overload exactly one, and any two
such intervals intersect (otherwise their union has overload >=2).
Uncrossing shows their union P and intersection K are both positive
intervals, with K subset P subset H. Each maximizing set has precisely
one positive consecutive component and all remaining components have
zero overload. Indeed the component overloads sum to one, no component
can be negative (remove it to improve the witness), and no two are
positive. Its positive component contains K. Conversely any positive
interval is a maximizing set and is contained in P and H.
In particular P is exactly the positive component of H: H contains P,
and its positive component cannot be larger than P.

**Boundary slack.** If P=[a,b], then a-1 (when a>1) and b+1 (when b<T)
are outside H. Otherwise the positive component of H containing P
would extend beyond P. This conclusion is stronger than just saying
that neither date is in a positive interval.

## 2. Simultaneous job/slot flexibility (proved, arbitrary deficiency)

For any maximum matching M, all D unmatched jobs have windows contained
in every maximizing set S. Moreover every slot of S is matched to a job
wholly contained in S. To see this, S contains the windows of |S|+D jobs,
of which at most |S| can be matched; the total number unmatched is D.
Both inequalities must be equalities.

Start alternating reachability at all unmatched jobs: from a reached
job traverse its allowed slots and from a reached matched slot traverse
its matched job. No free slot is reachable (or M could be augmented).
Write R for the reachable slots. Exactly |R|+D jobs are reached, and
all their windows are contained in R. Hence g(R)>=D, and R is maximizing.
The preceding saturation argument shows the search stays inside every
maximizing set. Thus R=K. Every job whose window is contained in K is
reachable, because either it is already unmatched or its matched slot
lies in K. By flipping an alternating path ending at such a matched job,
we can make that job unmatched while preserving the set of occupied slots.

A slot q can be left unmatched in some maximum matching iff q is outside
H. Necessity follows from saturation. For sufficiency, deleting q from
all windows gives deficiency

    D_deleted = 1 + max_{S subset E, q in S} g(S).

This follows by writing a subset of remaining slots as S\{q}; a reduced
window lies in S\{q} iff the original window lies in S. If q is outside H,
the maximum in this expression is at most D-1. Deleting a slot cannot
reduce deficiency, so the deficiency is unchanged. The argument permits
empty reduced windows, as does the Hall deficiency formula.

**Simultaneous flexibility lemma.** For any window W contained in K and
any q outside H, there is a maximum matching leaving both that job and
that slot unmatched. Choose a maximum matching with q free, then flip
the alternating path above to leave W unmatched without changing the
set of occupied slots. This statement applies to any bipartite graph,
not only to interval windows.

## 3. Safe unit shifts of critical middle anchors (proved)

Suppose D=1, A has deadline d and anchor m in K. If m-1 is a legal
unoccupied anchor and some q outside H satisfies

    m+1 <= q <= min(T,m-1+d),

then the move m -> m-1 is safe (new deficiency <=1).

By the simultaneous flexibility lemma, choose a matching of all jobs
except A's middle job with q free. Reassign A's third visit to q, which
lies in both its old and new third windows. Let f be its matched first
visit. If f<m-1 then f remains legal in the new first window and leave
A's new middle job unmatched. If f=m-1, reclassify that matched slot
as the new middle visit and leave the first job unmatched. All other
labels retain their matches, so T-1 jobs are still matched. If the
middle job is left unmatched, the standard exchange that replaces any
job occupying its singleton slot by that middle job can be used to
reserve all anchors without changing cardinality.

The symmetric right-shift lemma: if m+1 is a legal unoccupied anchor
and some q outside H satisfies

    max(1,m+1-d) <= q <= min(d,m-1),

then m -> m+1 is safe. Reassign the first visit to q and retain the
third if its date exceeds m+1, or reclassify it as the new middle job
if its date equals m+1.

These lemmas do not require reciprocal density. They give explicit
boundary certificates for moves, for example using q=b+1 or a-1 from
Section 1 if the relevant gap inequalities hold. The legal-unoccupied
anchor hypothesis is essential.

## 4. Singleton positive span (proved)

Assume n>=2, density <=1, D=1 and P={t}. Then all deadlines are at
least two. A singleton overloaded interval contains exactly two
singleton jobs. With these deadlines:

- the only first-window singleton at date 1 is from anchor 2;
- a first-window singleton at t>=2 must come from d=t, m=2t;
- a third-window singleton is possible only at T, from anchor T-1;
- the distinct middle anchors contribute at most one singleton per date.

Hence t is neither 1 nor T, and the two jobs are A's middle job at t
and B's first job, where d_B=t and m_B=2t. If t=2, A's first window
would be {1}, making [1,2] positively overloaded, contrary to P={t}.
Thus t>=3. Date t-1 cannot be another middle anchor, because it would
make [t-1,t] positively overloaded. It is a legal new anchor for A.
By boundary slack, q=t+1 is outside H. Since d_A>=2, q satisfies the
left-shift lemma. Therefore A can move from t to t-1 with D<=1.

This proves that any D=1 state with singleton P has an outgoing
span-local nonincreasing-deficiency move that strictly decreases the
sum of anchor dates. It does NOT prove that a singleton P state always
escapes to D=0 by itself; the next state may have a longer P. In any
hypothetical closed positive-deficiency component under span-local
moves, a state minimizing the sum of anchors cannot have singleton P.

## 5. Exact seven-rank test for moving one label (proved)

Delete all three jobs of a chosen label i, keeping every other window
fixed. Let B be the background set of T-3 jobs, r_i(U) the maximum
number of background jobs matchable into the date set U, and

    r_i = r_i(E),     delta_i = T-3-r_i.

For U subset E put

    R_i(U) = |U|-r_i+r_i(E\U).

This is the maximum number of dates in U that can be left unused by a
*maximum* background matching. Indeed any such matching uses at least
r_i-r_i(E\U) dates of U. For equality, start with a maximum background
matching into E\U, then augment to maximum cardinality on E. Each
augmenting path preserves all previously occupied dates, so the maximum
number of occupied dates outside U is retained. Equivalently R_i is the
rank of the dual of the background transversal matroid on dates.

For a new legal anchor m' of label i let U_C be the union of its new
windows indexed by C subset {-,0,+}. Its new exact deficiency is

    D_i(m') = delta_i + max_C (|C|-R_i(U_C)).            (1)

Proof: in the Hall deficiency formula for job subsets, partition a
subset into A subset B and C subset {-,0,+}. Its deficiency is

    |A|+|C|-|N(A) union U_C|
    = |C|-|U_C| + |A|-|N(A)\U_C|.

Maximizing over A gives |C|-|U_C|+|B|-r_i(E\U_C), then maximizing over C
gives (1). There are only seven nonempty subsets C. All ranks can be
computed by ordinary interval EDF on the permitted date subset, so a
candidate needs no general subset enumeration.

For D=1, delta_i is zero exactly when i owns a window wholly inside K.
If such a window exists, use simultaneous flexibility (or the job-only
part) to leave that job unmatched, then delete the whole label. If no
such window exists, K retains its overload upon deleting the label,
and deleting jobs cannot increase deficiency.

Consequently:

* Core label (delta_i=0): a move is safe iff all three pair-union ranks
  are at least one and the triple-union rank is at least two. It gives
  D=0 iff R_i(U_C)>=|C| for every C (including singleton tests).
* Noncore label (delta_i=1): a move is safe iff R_i(U_C)>=|C| for every C.
  It cannot immediately solve the instance, because the background
  already has deficiency one. It must prepare a future core move.

If a noncore label moves safely, K remains a maximum witness: no old
window of that label was contained in K, so its load cannot decrease,
and D<=1 forces its load to stay one. Thus the new minimal core is a
subset of the old K. Likewise, if a label with no window contained in
P moves safely, the old P remains a positive interval, and the new P
contains the old P. The latter move cannot directly decrease D or
shrink P; this motivates restricting preparatory moves to P-local labels.
It does not prove such a restriction is complete.

## 6. Counterexamples and exact experiment

Core-only relocations fail already at d=(2,3,6), m=(3,6,4). Here
K={3}, P=H=[1,6]. The only core labels are A (anchor 3) and B (first
window {3}, anchor 6). The legal core moves A->2, B->2, B->5 have
new deficiencies 2,3,2. Yet moving C->7 gives D=1, K=P={3}; then
A->2 gives D=0. Thus the P-local preparatory move is necessary when
only one anchor may move at a time. Note H after the preparation is
{3,6,7,8,9}, not a strict subset of the old H.

Even a rule allowing any core move or strict shrinkage of P fails.
For d=(3,4,4,6), m=(6,7,8,2), K=[3,4], P=H=[1,9]. The only legal
single relocation with new D<=1 is the deadline-six anchor 2->5. The
new K is still [3,4], while P=H=[3,12]. Thus neither P nor H shrinks
(inclusion or cardinality). This is a preparatory P-local move that
expands and shifts the positive span. Equal-deadline labels are
quotiented by relabeling.

The C++ checker enumerates all effective profiles for n<=4 (effective
cap C=3n-2, with capped profiles admitted iff the uncapped reciprocal
sum is strictly less than one). For n=5 it enumerates the 61 componentwise
minimal effective profiles only. As in the previous note, cap means an
arbitrarily large actual deadline, not an assertion that the capped
reciprocal sum is <=1. Minimal effective profiles need not exhaust
larger anchor domains: the n=5 experiment is not exhaustive over all
five-task instances. It is exhaustive over the legal anchor states of
the listed effective profiles.

For each profile all legal anchor configurations are enumerated and
symmetry-quotiented within equal effective deadlines. Every D=1 state is
scored by EDF and independently checked by the interval deficiency DP.
K and P are computed by intersection and union of positive intervals.
H is the union of intervals occurring in some maximum-weight disjoint
interval family, tested with prefix and suffix DPs. Reverse BFS from
D=0 edges computes exact escape distances in the directed D=1 graph
for each restricted move rule. At n<=3 every outgoing candidate of a
D=1 state is cross-checked with (1). The checker asserts the boundary
slack and singleton-span shift results for every applicable state.

| n | profiles | all anchor states | D=1 states | unit-only misses | K-only misses | P-only misses | max P-only escape | singleton P |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 45 | 20 | 0 | 0 | 0 | 1 | 0 |
| 3 | 47 | 4490 | 2012 | 59 | 2 | 0 | 2 | 45 |
| 4 | 373 | 578487 | 234386 | 4507 | 127 | 0 | 4 | 5434 |
| 5 (minimal only) | 61 | 624364 | 190924 | 15711 | 415 | 0 | 5 | 2284 |

Total D=1 states: 427342; singleton spans: 7763. No P-local barrier
found. Strict-H-shrink-or-core rules have 2,115,257 misses at n=3,4,5;
strict-P-shrink-or-core rules have 0,2,20 misses respectively. The
conjecture is about arbitrary-size instances, not established by these
finite results.

Reproduction (assertions must remain enabled):

    c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/hall_d1_check.cpp -o /tmp/hall_d1_check
    /tmp/hall_d1_check 4
    /tmp/hall_d1_check 5 minimal

## 7. Refined proof target

**Span-local deficiency-one conjecture.** For any density <=1 instance
and D=1 configuration, there is a chain of legal single-anchor
relocations to D=0, never increasing D, in which every moved label owns
a window wholly contained in the current positive span P.

An equivalent obstruction is a nonempty sink strongly connected
component in the directed D=1 span-local graph with no edge to D=0.
(Edges are directed because P changes after moving.) Choose in such a
component a state minimizing sum_i m_i. Section 4 excludes singleton P
at that state; Section 3 excludes the corresponding safe left-shift
boundary certificates. The rank formula gives exact inequalities for
all remaining legal anchors of all P-local labels. To complete a proof,
one needs to exploit these inequalities, the geometry of P, and the
reciprocal density bound to exclude such a component. An inequality
about just the minimal core, or monotone decrease of P/H, is insufficient
as the explicit counterexamples show. No such exclusion has been proved.

The subsequent [minimum-step lemma](hall_minimum_step.md) supplies
D<=1 at a hypothetical transition from infeasibility to feasibility.
Consequently the D=1 conjecture alone **would** settle density-one
3-Visits. The stronger fixed-count ceiling beta_n and endpoint
uniqueness remain open for general n.

## 8. Prefix normal form (follow-up)

[Left-hole rotation and prefix normal form](hall_prefix_normal_form.md)
prove safe leftward relocations for nonprefix positive spans and late
anchors at a prefix boundary. They reduce the remaining D=1 exchange
problem to explicit prefix-normal-form states without a density estimate.
The checker now includes those regression assertions.
