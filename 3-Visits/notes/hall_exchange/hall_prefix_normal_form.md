# Prefix normal form for deficiency-one Hall exchange

Follow-up to [deficiency-one Hall spans](hall_deficiency_one.md).
This is an unconditional reduction of the D=1 exchange conjecture to a
prefix-normal-form problem, not a proof of that conjecture or density one.
No density assumption is needed for the lemmas in this note.

## 1. Left-hole rotation

Use the windows, deficiency D, minimum and maximum Hall witnesses K,H,
and positive span P from the preceding notes. A full label has three
matched visits f<m<l at its legal first, middle and third dates.

**Lemma.** Suppose a maximum matching leaves date q free, matches every
middle anchor, and contains a full label i with q<m_i. Replace that
label's visits by the three dates q,f,m in increasing order. Its new
anchor is max(q,f)<m, and the old date l becomes free. The new anchor
configuration has deficiency at most D.

Proof: q and f are distinct because q is free. If q<f, the first date
q is at most f<=d, the first gap f-q is less than d, and the second
gap m-f is unchanged. If f<q<m, both new gaps are bounded by m-f<=d.
The new anchor is not another label's anchor: q was free and f was
matched to this label, whereas every other anchor was matched to its
own singleton job. All other matches remain unchanged. This is a
single-anchor relocation with exactly as many matched visits as before.

The lemma also applies at D>1: choose any q outside H, so some maximum
matching leaves q free, and reserve all anchors by the usual singleton
exchange. At most D labels are not full. If more than D anchors are
after q, at least one full label can rotate left. This is a necessary
condition on any unrestricted left-stable state at arbitrary D, not
yet a higher-deficiency normal form.

## 2. Nonprefix positive spans always admit left descent

**Theorem.** If D=1 and P=[a,b] with a>1, there is a span-local
single-anchor relocation that strictly decreases the sum of anchors
and does not increase D.

Proof: q=a-1 is outside H by boundary slack. K contains at least one
outer job, because the distinct singleton anchors alone cannot overload
any set. Use simultaneous flexibility to leave that outer job and q
unmatched. Every anchor is now matched and just one label is not full.
P contains jobs of at least two different labels: the three windows
of one label are disjoint and cannot overload P by themselves. Select
a P-local label other than the deficient one. Its anchor m is at least
a-1: if its third window is contained in P, that window starts at
m+1>=a; if its first or middle window is contained in P, m>=a.
Moreover m cannot equal q, since all anchors are matched and q is free.
Thus m>q, and left-hole rotation applies to the selected full label.
The move is P-local by construction.

## 3. Late anchors at a prefix boundary

**Theorem.** Suppose D=1 and P=[1,b]. Every label with anchor m>b
has some legal strictly leftward relocation with new deficiency <=1.
For a P-local label this is a span-local move.

Proof: P is a proper prefix, since the total number of jobs equals T.
Set q=b+1, outside H by boundary slack. There is a maximum matching
leaving q free with every anchor matched (choose an outer core job
unmatched). Hence no anchor equals q, and a late anchor satisfies m>q.
If there is an outer core job of a different label, leave that job
and q unmatched. The selected late label is full, so left-hole rotation
applies.

Otherwise all outer jobs contained in K belong to the late label.
At least one such job exists, and it can only be its first job:
the middle and third windows lie strictly after P. Thus its first
window is contained in K subset [1,b]. Since m-1>b, its right
endpoint min(d,m-1)<=b implies d<=b. Choose a maximum matching
leaving this first job and q unmatched. The selected label's old
middle and third jobs are matched. Move its anchor from m to q,
use the old middle date m as its new third visit, and leave its first
job unmatched. The new anchor is legal since 2<=q<m<=min(2d,T-1).
The third gap satisfies m-q<=2d-q<d because q>b>=d. All other
labels retain their matches; the old third date is now free. This
again preserves at least T-1 matched visits.

This proof covers even late nonlocal labels: they cannot own any
core jobs, so the first case applies.

## 4. Consequences for both exchange conjectures

Starting from any D=1 state, repeatedly take a safe strictly leftward
relocation while possible, either in the unrestricted graph or in the
span-local graph. Each step strictly decreases the integer sum of
anchors, so at most n(T-3) steps are needed. Either D=0 is reached,
or the following necessary normal form holds. In particular any sink
strongly connected component with no D=0 exit contains such a state.
One can therefore restrict the remaining D=1 chain problem to these
normal forms.

**Span-local normal form.** P=[1,b]. Every P-local label has its anchor
inside P. Let r count anchors in P and let s count such labels with
m_i+d_i<=b. Every anchor in P is P-local; its first and middle windows
are contained in P, and its third window is contained iff m_i+d_i<=b.
No later label contributes a window to P. Consequently

    2r+s=b+1,  0<=s<=r.

Every later anchor is at least b+2 and its deadline exceeds b (otherwise
its first window would be contained in P). This is a structural
restriction independent of the density promise.

**Unrestricted normal form.** All n anchors lie inside P, by the
late-anchor theorem. Thus r=n and

    b=2n+s-1=3n-t-1,  t=n-s.

Here t is the number of third windows not contained in P. In fact
H=P. Otherwise a further component of H, separated from P by q=b+1,
would have to have overload zero. It contains no entire window:
all first and middle windows are in P and all third windows start
at most b+1. A nonempty such component would have negative overload,
contradicting maximality of H. Hence every slot outside P can be left
free in a maximum matching. The suffix has t+1 slots for exactly t
third jobs, with their lower endpoints at most b+1. In particular
with q=b+1 free the t third jobs can be scheduled in increasing
order of their upper endpoints into b+2,...,T. If those endpoints are
e_1<=...<=e_t, then e_j>=b+1+j.

The unrestricted D=1 chain conjecture is thus equivalent to existence
of nonincreasing-deficiency escape chains from these left-stable
prefix states. The analogous reduction holds for span-local moves
with their less restrictive normal form. Neither statement implies
that monotone left descent itself solves the problem: e.g.
d=(2,3,6), m=(2,4,6) is a left-stable positive-deficiency state and
requires rightward preparation. The reciprocal density bound still
has to be used to escape the prefix normal form.

## 5. Independent finite regression

Extend the exact checker from the previous note to record every
strictly leftward legal relocation with D<=1. For each nonprefix
D=1 state assert a span-local such move exists. For each prefix state
assert a safe leftward move exists for EACH late label. For each
left-stable state assert the corresponding prefix normal form,
including H=P for unrestricted moves.

| n | D=1 states | nonprefix states | late-label occurrences in prefix states | span-local left-stable | unrestricted left-stable |
|---:|---:|---:|---:|---:|---:|
| 2 | 20 | 6 | 2 | 9 | 9 |
| 3 | 2012 | 670 | 598 | 388 | 207 |
| 4 | 234386 | 78521 | 131699 | 30008 | 6080 |
| 5 (minimal only) | 190924 | 30844 | 222856 | 12347 | 2817 |

All assertions passed. Counts of late labels are occurrences, not
distinct states. As in the earlier checker, n<=4 covers every
effective deadline type realizable at density <=1, while n=5 covers
only the 61 minimal effective profiles, not all five-task instances.
The proof does not rely on the enumeration.

From the repository root (assertions enabled):

    c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/hall_d1_check.cpp -o /tmp/hall_d1_check
    /tmp/hall_d1_check 4
    /tmp/hall_d1_check 5 minimal

## 6. Next target

The remaining unrestricted prefix obstruction is a partially scheduled
calendar with all anchors in the prefix and exactly one missing
visit there; its suffix is a third-visit EDF problem with one free slot.
A promising direction is to exploit the reciprocal density budget in
that prefix to find a rightward rotation or a coordinated exchange
that escapes its positive-deficiency component. A rightward rotation
of a full label using q>m can replace its first visit by q and reclassify
the sorted triple (m,l,q), provided m<=d and q-l<=d when q>l.
It moves the hole to the old first date and increases the anchor.
Not every left-stable state admits this particular right rotation;
no general escape theorem has been established. The [minimum-step lemma](hall_minimum_step.md)
now supplies D<=1 at the infeasibility boundary, so a general escape
from these normal forms would suffice for density one.

## 7. Follow-up: core rotations and fractional initialization

[Core rotations](hall_core_rotations.md) restrict the third jobs in
left-stable cores and give direct repair certificates. [Compact fractional
phase calendars](hall_compressed_phases.md) give a density-derived fractional
Hall witness and a conjectural D<=1 initialization target.
