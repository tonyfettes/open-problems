# Pivot coupling and fixed-capacity anchor chains

Follow-up to [canonical defect transport](hall_supported_exchange.md).
The extraction, persistence, mixed-cover, and local turnover lemmas
below are proved. The fixed-capacity escape conjecture remains open.

## 1. Extraction and background persistence

For a collection A of interval jobs on the same T dates, write D_A(c)
for its deficiency with capacities 1+c_t and K_A(c) for its inclusion-
minimal maximizing Hall set. The ordinary case is c=0. Background
collections may have fewer than T jobs.

**Extraction.** If c permits a complete matching of A, there is a
submultiset of c of size D_A(0) that also permits a complete matching.
Start with an ordinary maximum matching, then augment on the enlarged
calendar, treating each added unit as a separate copy of its date.
Augmentation preserves occupancy of every originally occupied slot.
At most the ordinary maximum number of jobs can occupy original
slots, so exactly D_A(0) extra copies are used when all jobs are
matched. Retain just those copies.

**Core nesting.** If B is a subcollection of A, then K_B(c) is a subset
of K_A(c) for every c. To see this, write g_B(S) for the number of
background windows contained in S minus its capacity, and
g_A(S)=g_B(S)+e(S), where e is the monotone count of additional jobs.
Supermodularity gives

    g_B(X)+g_A(Y) <= g_B(X intersect Y)+g_A(X union Y).

Use X=K_B(c), Y=K_A(c). Both terms on the right are bounded by the
corresponding maximum, so the intersection maximizes g_B. Minimality
of X proves the claim.

Adding one capacity unit at p decreases deficiency by one iff p is
in the minimum core: it decreases all maximizing witnesses exactly
in that case, and cannot decrease deficiency by more than one.
Let delta=D_B(0). Any minimum background certificate of size delta
can be added in any order, reducing background deficiency at each
step (the total reduction is delta). Core nesting gives the same
reduction in A, one per added unit. Use the Hall DP on the remaining
deficiency to extend the background certificate to a minimum
certificate of A. This argument also applies to A' containing B.

**Persistence theorem.** Given any minimum certificate of A, extract
a minimum background certificate from it, and extend that submultiset
to a minimum certificate of A'. Thus at least delta units can be
retained. In particular, if D_A=D_A'=D, at most D-delta units need
replacement. A relocation removes three jobs and a swap removes six,
so these give upper bounds of three and six, respectively.

If a safe move changes no label owning a window contained in K_A(0),
deleting those labels leaves the overload of K_A unchanged, so
delta=D. The safe move has D_A'=D. Extraction and extension then show

    C(A)=C(B)=C(A'),    K_A=K_B=K_A',

where C denotes the entire family of minimum certificates. For core
equality, any background maximizing set also maximizes the larger
collection when their deficiencies coincide; combine this with core
nesting. This strengthens the inclusion-only conclusion in Section 3
of the preceding note. It separates preparations changing background
matchings from moves changing defect geometry.

## 2. Exact mixed cover and minimum turnover

Let A,A' be any two interval-job collections on the same dates,
of deficiencies D,D'. Put

    H(J)=max(h_A(J),h_A'(J)).

Use the same prefix DP on H instead of h and call its final value M.
The telescoping construction proves that M is the minimum size of a
single capacity multiset feasible for both collections. No
supermodularity of H is needed: all demands are on intervals.

For two minimum certificates C,C', their multiset union is a common
certificate, so their overlap is at most D+D'-M. Conversely, extract
minimum certificates of the two collections from a size-M common
certificate. Their union is again common and is a submultiset of
size M, hence it has size M. This proves the exact formula

    max |C intersect C'| = D+D'-M.

In particular for equal D the minimum number of replaced pivot units
is r=M-D. For unequal deficiencies M-max(D,D') counts unavoidable
replacements in excess of the units added or dropped due to the
change of D. These costs optimize over both certificates; they are
not bounds for keeping an arbitrarily prescribed certificate.

For any finite chain the pointwise maximum of all its overload
tables likewise gives the minimum size of a capacity multiset fixed
throughout the chain. Pairwise common certificates alone do not imply
one certificate for the entire chain.

## 3. One- and two-unit turnover bounds for relocations

The mixed value has an equivalent expression as the maximum
g_A(S)+g_A'(U) over disjoint date sets S,U: split each into consecutive
components for one direction; color a maximizing mixed interval
family by the state attaining each interval demand for the other.

Suppose a single label of deadline d moves from m to t>m with
t-m<=d, and both anchors are legal. Write B for the common background,
a for the number of old windows contained in S and b for the number
of new windows contained in U. Supermodularity and disjointness give

    g_B(S union U) >= g_B(S)+g_B(U).

By counting either collection's windows in S union U we obtain

    g_A(S)+g_A'(U) - max(D,D') <= min(a,b).

Thus a turnover of at least two needs a,b>=2. The following
case analysis shows that a,b cannot exceed two in this situation.

* If S contains the old third window, it contains the new middle
  date. For t-m<d it also intersects the new third window; hence at
  most one new window can be in U. For t-m=d, the only possible two
  new windows are first and third. The new first window contains m
  (legal t<=2d implies m<=d), so the old middle cannot be in S. If
  the old first and third are in S, all three old windows are in
  S union U. This gives turnover at most one since a=b=2.
* Otherwise the two old windows must be first and middle. The new
  first intersects their union: if m<=d that union is [1,m] and the
  new first starts at most at m; if m>d the new first is a nonempty
  subset of the old first. Thus the two new windows must be middle
  and third. In this case a=b=2, so turnover is at most two.
  If m>=d, the new first is contained in the old first and middle
  union. If t=m+1, the old third is contained in the new middle and
  third union. In either case one collection contributes all three
  windows to S union U, strengthening the bound to one.

Consequently for a relocation of length at most d,

    M <= max(D,D')+2,

and the +2 improves to +1 for a unit relocation or when both
anchors are at least d. The remaining possible two-unit case
requires m<d, t-m>=2, S containing [1,m] and U containing
[t,min(T,t+d)], with neither missing window contained in S union U.
No existence of such a two-unit edge is asserted.

The compact-phase support has diameter at most d by the
rho-Lipschitz bound on F and integer rounding. Hence the +2 bound
applies to every supported relocation. If F(d)>=d-1, all supported
anchors are at least d, so the +1 bound applies to the whole class.
At density one this includes every d<=3*d_min, since F(d)=d
before any task's three-visit mass is truncated.

## 4. Exact finite evidence and a sharper search target

A common minimum certificate need not exist even for a unit move.
Use d=(4,6,6,6,7), m=(8,9,10,11,12), m'=(7,9,10,11,12).
Both configurations are supported and have D=2. In the new state
[3,7] has overload one, and in the old state [8,15] has overload two.
These disjoint mixed witnesses require three pivots. The DP gives
M=3 with pivots (7,12,15), so exactly one replacement is necessary;
for example (9,10) and (7,10) are minimum certificates. The checker
independently enumerates all size-two certificates of both states.

For the reduced stalls and potential witnesses in the previous
fixture, scan all equal-D supported relocation and swap neighbors
(1071 edge occurrences). Add 2500 seeded trials, n=4..9, generating
profiles with the upstream sampler, greedily choosing random
distinct supported anchors and scanning every neighbor for valid
states with D=2 or 3. Counts include repeated occurrences:

| quantity | count |
|---|---:|
| equal-D edges | 6417 |
| relocation edges | 4745 |
| swap edges | 1672 |
| turnover zero | 6271 |
| turnover one | 146 |
| turnover at least two | 0 |
| background delta=D | 436 |

The scan verifies the proved turnover bounds, mixed DP certificates,
and core equality when delta=D. Absence of turnover two in this
sample is not a proof of a better general bound.

**Fixed-capacity escape witnesses.** Each of the twelve original
stalled-state chains to D<=1 from the previous fixture admits a
single capacity certificate of size equal to its starting D.
The same holds for a chain to strictly smaller D for each of the
twelve reduced stalls. Eleven use the old chain; reduced batch
(40,73) uses instead the swap (17,27)<->(21,21) in deadline/date
notation followed by relocating the deadline-17 label from 21
to 25, with fixed pivots (22,29). These claims are checked by the
mixed DP on the entire chain, not by pairwise compatibility.

Even the n=40 counterexample to universal two-step descent has a
fixed-capacity escape. Keep both pivots at date 58; with seed 874331,
accept random supported moves iff the augmented calendar admits a
perfect matching. Stop at the first strict decrease. At attempt
417 (156 accepted moves), the ordinary deficiency is one. EDF with
duplicate-date capacities checks each acceptance, and the entire
path is independently certified by interval inequalities. The
older saved barrier path is not asserted to have fixed pivots.

The following more restrictive conjecture is therefore worth
testing: for each supported state with D>1 there exists a size-D
capacity certificate c such that the component of that state in
the graph of supported relocations and swaps admitting full
matchings with *fixed* capacities 1+c_t contains a state of smaller
ordinary deficiency. It is not required to work for every c.
A proof would give iterative descent to D<=1 without transporting
pivots during each individual descent phase. One could try to
extract a single removable copy from alternating paths in the
augmented calendar. The proved lemmas do not establish that a
component has an exit; no finite sample rules out a closed component.

Reproduce (assertions enabled):

    python3 -B 3-Visits/scripts/hall_exchange/check_hall_pivot_coupling.py

No density threshold is improved by this note.
