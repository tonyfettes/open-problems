# Fixed-capacity alternating closures and escape diagnostics

Follow-up to [pivot coupling](hall_pivot_coupling.md).
The alternating-closure, pivot-locality and path-packing results below
are proved. The fixed-capacity escape conjecture remains open.

## 1. Alternating graph and individual pivot cores

Fix distinct supported anchors, let A be their interval jobs and c a
minimum capacity certificate, of size D>0. Expand each date t into
1+c_t slot copies. Choose any complete matching of A on these slots.
Draw an arc from every matched slot s to every slot allowed for its
matched job. Free slots have no outgoing arcs.

A subset of copies is tight (contains the entire neighborhoods of
exactly as many jobs as copies) iff every copy in it is matched and
all its outgoing arcs stay in the set. This follows directly by
counting the jobs matched to those copies. In particular a slot can
be freed iff a directed path from it reaches a free slot: move the
jobs along the path, or, in the absence of such a path, observe that
its reachable closure is tight. This is independent of the selected
complete matching.

Every extra copy at a pivot date p is essential by minimality of c.
Its reachable closure is therefore tight. It contains all copies
of every date it meets: a matched job can use every copy of its
matched date. Its date projection is an interval, since each arc
joins two dates in the interval of the job matched to the source,
and all dates between those endpoints are also reached.

Write K_p for this interval. It is exactly the intersection of all
tight date sets containing p, where tight means g(S)=c(S).
Indeed any tight date set containing p is closed under reachability,
and the reachable closure is itself tight. Equivalently K_p is the
minimum Hall core on the residual calendar with just one copy of p
removed: its deficiency is one, and its maximizing sets are precisely
the augmented tight sets containing p. Multiplicities of a pivot
do not affect this definition; copies at the same date have the same
closure.

Consequences:

* If q is another pivot date in K_p, then K_q is a subset of K_p.
* Ordinary maximum Hall witnesses are exactly the augmented tight
  date sets containing every pivot. Tight sets are closed under
  union and intersection by supermodularity and feasibility. Thus
  the ordinary minimum Hall core satisfies K = union_p K_p: each
  K_p is contained in K, and their union is an ordinary maximum
  witness.
* The largest augmented tight date set equals the ordinary maximum
  Hall witness H. Indeed H is tight, and the union of H with any
  augmented tight set is tight and contains every pivot, so is an
  ordinary maximum witness.

In particular all individual cores can be read from one matching
on the expanded calendar, without solving a separate matching
problem for each pivot. The directed graph can be compressed to
dates by taking the union of outgoing arcs of copies at a date;
reachability to a free copy is equivalent to reachability to a date
with unused capacity.

## 2. Exact locality under deleting and replacing labels

Delete any collection of labels from A to form a background B.
The matching restricted to the remaining jobs is complete for B.
For a pivot p call the deletion active at p if some deleted window
is wholly contained in K_p.

**Background release lemma.** B admits a full matching after removing
one copy of p iff the deletion is active at p.

If no deleted window is contained in K_p, that set remains tight in B,
so the copy is still essential. Otherwise a deleted job was matched
inside the reachable closure. On a path from p to such a matched copy,
stop at the first deleted job's copy. All earlier arcs are still
present and the last copy is now free. Rotate along that path, freeing
p. This proves both directions even for deletion of several labels.

**Invariance lemma.** Replace the deleted labels by new windows and
suppose the new state A' has a complete matching on the same augmented
calendar. If the deletion was not active at p, the pivot is still
essential and its new core equals K_p.

To prove this, work on the residual calendar with one p copy removed.
The background has deficiency one and the same minimum core K_p,
because the original reachable closure was unchanged by deleting
jobs outside it. By core nesting under addition of jobs (see
[pivot coupling](hall_pivot_coupling.md)), the new residual minimum
core contains K_p. The overload of K_p is at least one in the new
residual graph, but its deficiency is at most one by augmented
feasibility, so K_p is itself maximizing and the reverse inclusion
holds.

The result is per pivot, not merely per whole core. For any
fixed-capacity safe move, individual cores at which it is inactive
are unchanged even if other pivots are released. A move active at
no pivot is exactly a noncore move. Such preparations may still
change future exchange possibilities; core invariance does not
justify deleting those moves from a general search.

## 3. Exact disjoint-path test for an exchange and a release

Keep the same augmented slots and restrict an old complete matching
to the background B after removing r labels. Construct the directed
slot graph of that restricted matching. Add 3r sources, one for
each new job of the proposed move, with outgoing edges to its allowed
slots. To ask for release of a set P of extra copies, add one dummy
job source for each copy, with its only edge to that specific copy.

**Path-packing lemma.** The exchange has a complete matching after
deleting P iff every new-job and dummy source can be linked to a
distinct free background slot by mutually vertex-disjoint directed
paths (slot vertices may not be shared).

One direction rotates matched background jobs along the paths and
assigns each source to the first slot of its path. The dummies
reserve the specified copies; discard them to release P. Conversely,
a complete matching of the background and new jobs avoiding P can
be extended by matching each dummy to its reserved copy. Its
symmetric difference with the old restricted matching decomposes
into alternating cycles and augmenting paths from all new-job and
dummy sources to distinct free slots. Orient the latter paths in
the slot graph. This proves the equivalence, including repeated pivot
dates and swaps.

For an ordinary relocation with one requested release there are
only four sources; for a swap there are seven. The test is a
single-commodity vertex-capacitated flow feasibility problem.
The background release lemma rules out any single requested
pivot not touched by a deleted job before running the packing test.
It does not ensure that the remaining sources can be routed
simultaneously. That coupling is the outstanding issue.

## 4. Exhaustive D=2 evidence

Enumerate every literal integer profile with n=2..5, all deadlines
in [1,3n-2] and reciprocal density <=1. Enumerate all distinct
supported anchors, quotienting permutations within equal deadline
classes. For each D=2 state, enumerate every size-two pivot
multiset (including repeated dates).

For a profile, store a bitset F(x) of all such multisets feasible for
state x, determined by the interval overload tests. Seed G(x)=F(x)
for D<=1, and G(x)=empty for D=2. On every admissible reverse edge
x<-y, update G(y) by union with G(x) intersect F(y).
Iterate to a fixed point. A bit in G(y) is exactly a certificate
under which y reaches D<=1 without changing capacities: this follows
by induction on path length, and termination follows from finiteness.
States with D>2 cannot be visited. In the active-only version, a
forward move is allowed iff at least one removed label has a window
contained in the current ordinary minimum core (equivalently active
at some pivot). Test this condition at the predecessor in the
reverse traversal.

| n | profiles | anchor states | D=2 states | size-two certificates at D=2 |
|---:|---:|---:|---:|---:|
| 2 | 6 | 21 | 0 | 0 |
| 3 | 47 | 798 | 5 | 43 |
| 4 | 366 | 34665 | 592 | 11407 |
| 5 | 2933 | 1842667 | 32830 | 1042158 |
| total | 3352 | 1878151 | 33427 | 1053608 |

With relocations and swaps, all 1053608 certificates reach D<=1.
The same is true with the active-only restriction. With relocations
alone, exactly three certificates fail, all at one state (below);
every state still has at least one successful certificate. Counts
are state/certificate pairs, not counts of different pivot dates
across profiles. The test is exhaustive only in this literal
deadline box, not over all instances with n<=5, since compact-phase
support depends on actual, not capped, deadlines.

The core regression uses explicit slot-copy EDF independently of
interval inequalities. In 500 seeded trials at n=3..9, it verifies
the tight-intersection, union, nesting and background deletion tests
on 284 positive-deficiency configurations, and the invariance test
on 2134 safe-edge occurrences (479 inactive pivot checks).

## 5. Relocation-only fixed-capacity obstruction

Use d=(4,5,5,6,6), m=(5,6,9,7,8). Its support domains are
[4,8], [5,10], [5,10], [6,12], [6,12], and D=2. For each of the
fixed certificates (1,9), (2,9), (3,9), exhaustive neighbor
checking gives no feasible single-anchor relocation. Yet with any
one of these fixed certificates the following chain is feasible:

    (5,6,9,7,8) -> (5,6,7,8,9) -> (5,6,7,8,10)
    D:               2             2               1

The first edge swaps the deadline-five anchor at 9 with the
deadline-six anchor at 7, followed by equal-class canonicalization.
The second is a relocation. This refutes the claim that every
minimum capacity certificate admits an escape using only relocations.
It does not refute existence of some successful relocation-only
certificate: for (4,9), relocating the deadline-six anchor from 8
to 10 gives D=1 immediately.

## 6. Next proof target

For D>=2, ask whether every minimum certificate has a fixed-capacity
escape consisting of moves active at at least one pivot, allowing
both relocations and swaps. This is stronger than the preceding
existential fixed-capacity conjecture and not proved; even the
active restriction may fail outside the tested box.

The locality and packing lemmas make a possible proof strategy
precise. In a hypothetical closed active component, a move can
change only the cores of pivots touched by its old windows; a
successful release needs disjoint paths for new windows plus the
marked copy. One must exploit the phase support and density
conditions to show that some active relocation or swap opens a
link to a free copy, or find a genuine closed component. There is
as yet no argument ruling out all such components. No threshold
or asymptotic bound on chain length is improved.

Reproduce from repository root (assertions enabled):

    python3 -B 3-Visits/scripts/hall_exchange/check_hall_fixed_capacity.py
    python3 -B 3-Visits/scripts/hall_exchange/check_hall_fixed_capacity.py --active --samples 0
    python3 -B 3-Visits/scripts/hall_exchange/check_hall_fixed_capacity.py --moves --samples 0

The exhaustive counts were obtained with the same bitset search in
a local prototype; the integrated checker was rerun through n=4 in
all three modes, with its 500-trial regression and the five-task
obstruction. Local tests use reconstructed upstream helper
functions rather than a full repository checkout.
