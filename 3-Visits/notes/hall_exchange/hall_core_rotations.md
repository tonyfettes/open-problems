# Core rotations at deficiency one

Follow-up to [prefix normal form](hall_prefix_normal_form.md).
The following two elementary rotation certificates hold at arbitrary
task count. They do not prove the D=1 exchange conjecture.

## 1. A left-stable core contains at most one third job

Suppose D=1 and a label i has its third window wholly contained in K,
the minimum maximizing Hall set. If its anchor m>2, there exists a
strictly leftward single-anchor relocation with new D<=1.

Choose a maximum matching leaving this third job unmatched, possible
by the simultaneous flexibility lemma. All other jobs, including all
middle jobs, are matched. Let f<m be its matched first date. If f>=2,
use f as new anchor and m as its matched third, leaving first unmatched.
The new anchor is legal because f<=d and the third gap m-f<=d. No
other anchor occupies f. If f=1, date 2 cannot be another anchor (its
first job would also have to occupy 1), and m>2. Move the anchor to 2,
keep 1 as first and m as third (m-2<=d), and leave the middle job
unmatched. In either case the same T-1 dates remain occupied by legal
matches. Thus the move is safe, and it is core-local.

Consequently in any left-stable state, even for core-local moves, a
core-contained third job must have anchor 2. Distinct anchors imply
there is at most one such third job. The other core jobs concern
first and middle visits.

## 2. Direct repair of an early first job at a prefix boundary

Suppose D=1, P=[1,b] and a label has its first window contained in K,
with anchor m<=d and m+d>=b. By boundary slack q=b+1 is outside H.
Choose a matching leaving this first job and q unmatched. Its matched
middle and third are m,l. If l<q, then l-m<=d and
q-l<=b-m<=d; if q<l, both gaps of (m,q,l) are <=l-m<=d.
Since m<=d, the three sorted dates m,l,q are a legal complete triple.
Their middle date is greater than m, distinct from all other anchors,
and legal. All other matched visits are unchanged. This single
rightward relocation achieves D=0.

Hence any unsolved left-stable prefix state lacking a direct repair
must satisfy m+d<=b-1 for every core-contained first job with m<=d.

A further corollary: in an unrestricted left-stable state of density
<=1 with n>=2, if K=[a,b] has the same right endpoint as P=[1,b] and
a<=2, there is a direct repair. Minimality of K implies at least two
contained windows end at b. All anchors are <=b; first windows end
before their anchors. Thus one ending window is a middle job at b
and another is a third job. By Section 1 its anchor is 2, so d=b-2.
The density premise gives d>=2. If a=1 its first window {1} is in K
and the preceding theorem applies with m+d=b. If a=2 its middle
job is in K; leave that job and q=b+1 unmatched. Its first is 1 and
its third l lies in [3,b-1] (the other anchor at b is matched).
The triple (1,l,q) has both gaps <=b-2=d, giving a direct repair.
In particular K=P cannot be the obstruction in a closed D=1 component
at its minimum-anchor-sum state.

## 3. Regressions and a limit on hole potentials

The extended [checker](../../scripts/hall_exchange/hall_d1_check.cpp) verifies the
left move for every applicable D=1 state and the direct certificates
above for all unrestricted left-stable states. The same 427342 D=1
states as in the preceding note were checked; all assertions passed.

| n | stable third-core labels | early core-first labels in stable states | direct certificates from Section 2 |
|---:|---:|---:|---:|
| 2 | 0 | 15 | 14 |
| 3 | 11 | 352 | 259 |
| 4 | 363 | 11372 | 6805 |
| 5 (minimal) | 624 | 3427 | 901 |

Counts in the table are label occurrences, not distinct states.
No left-stable state had K and P sharing the right endpoint with
K starting at 1 or 2 in these samples. The checker still tests that
implication whenever applicable.

A tempting alternative is to require the earliest possible free date
q_min=min(E\H) to be nonincreasing throughout the chain. This is false:
d=(3,4,4,6), m=(6,7,8,2) has q_min=10 and its only safe move goes to
(6,7,8,5), with q_min=1. The latter state's safe neighbors have
anchor configurations (3,7,8,5), (4,7,8,5), (6,3,8,5), (6,4,8,5),
(6,4,7,5), and the original state (equal-deadline labels quotiented).
All six have D=1 and q_min>1 (respectively 9,9,10,10,12,10).
Thus all paths to D=0 must eventually move the earliest hole right.
This is a negative finite result about a potential, not about the
unrestricted exchange conjecture.

See also [compact fractional phase calendars](hall_compressed_phases.md)
for a density-derived fractional Hall witness and a separate possible
route to a D<=1 initialization.
