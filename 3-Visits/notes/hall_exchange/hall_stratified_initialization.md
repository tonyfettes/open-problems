# Phase-stratum rounding: a uniform bound in the number of deadline classes

Follow-up to [compact phase initialization](hall_compressed_phases.md).
The counterexamples in [anchor order obstructions](hall_anchor_order_obstructions.md),
[anchor inversions](hall_anchor_inversions.md), and [anchor blocks](hall_anchor_blocks.md)
rule out imposing global deadline order or contiguous deadline classes.
The result here allows arbitrary interleaving. It does not prove the
remaining conjecture D<=1.

## 1. A constructive bound D<=2q

**Theorem.** For every 3-Visits instance of reciprocal density at most one,
with q distinct deadlines, a polynomial-time construction selects distinct
supported middle anchors whose Hall matching deficiency is at most 2q.

Use T=3n and F(t)=sum_i min(3,t/d_i). For a deadline class d of multiplicity
c, partition its phases into c open intervals

    A_j=((j-1)d/c,jd/c),  j=1,...,c.

A label j corresponds to one such stratum, with uniform phase on A_j.
For visit index k=0,1,2 and A_j=(a,b), define the date support

    S_{j,k}=[floor F(a+kd)+1, ceil F(b+kd)].

This is exactly the positive-mass support of ceil F(x+kd) for x uniform
in A_j. The function F is strictly increasing throughout the relevant
interval. Each stratum has weight one, and the sum of the marginal
distributions of all three visits of all strata is the same unit load on
every day as in the original compact fractional calendar. Hence the T
independent interval jobs S_{j,k} have a fractional perfect matching.
The integral interval matching algorithm (earliest upper endpoint first)
gives a perfect matching, in polynomial time with exact rational
endpoints. Denote the resulting dates in each class by f_j,m_j,l_j.

All m_j are distinct supported anchors. Within each class, strata are
ordered, and adjacent strata of one visit index have ordered integer
supports overlapping in at most one date. Distinct matched dates
therefore preserve the stratum order. Moreover every first date of
the class is at most ceil F(d), every middle date is at least
floor F(d)+1 and at most ceil F(2d), and every third date is at least
floor F(2d)+1. The perfect matching makes all dates distinct, so every
first date is strictly earlier than every middle date, and every third
strictly later.

For j<c, reassign f_{j+1} to be the first visit of anchor m_j.
Choose a phase x in A_j realizing m_j. Every phase in A_{j+1} is
later than x, and f_{j+1} belongs to its first-visit support. Thus
f_{j+1}>=ceil F(x). Since the original phase triple was legal,

    1<=m_j-f_{j+1}<=m_j-ceil F(x)<=d.

The first date f_{j+1} is itself at most d. Similarly for j>1, reassign
l_{j-1} as the third visit of anchor m_j. It is at most ceil F(x+2d)
for a phase x in A_j realizing m_j, so

    1<=l_{j-1}-m_j<=d.

All reassigned dates remain distinct, since we have only permuted
or dropped dates from the original perfect matching. In each class
only the first visit of its last anchor and the third visit of its
first anchor are missing. This explicitly matches at least T-2q
jobs in the anchor Hall graph, proving the bound. The independent
outer-job rematching may recover some or all of these losses.

If the original same-stratum first matches already satisfy all gaps
for a class, keep that side instead of shifting it. Likewise for the
third side. Thus the deficiency is at most the number of class/side
pairs for which a same-stratum gap fails in the chosen independent
perfect matching. This gives a directly computable stronger certificate.

The bound is independent of n for fixed q, even on the replicated
three-class examples in which deadline order forces linear deficiency.
It does not assert that 2q is sharp.

## 2. A sufficient slack condition for unshifted sides

Let h=d/c. By concavity of F, a sufficient condition for every
same-stratum first gap of class d to be legal under ANY independent
perfect matching is F(d+h)<=d. Indeed for a=(j-1)h and b=a+h,

    F(b+d)-F(a)<=F(d+h)-F(0)<=d.

Integer supports satisfy ceil F(b+d)-(floor F(a)+1)<=d. The
analogous sufficient condition for the third gap is

    F(2d+h)-F(d)<=d.

The latter follows from the former by concavity. In particular both
hold if rho*(d+h)<=d, equivalently rho<=c/(c+1), using F's
rho-Lipschitz bound. If at most one class/side pair fails the sufficient
slack conditions, the stratum construction achieves D<=1; if none
fails, it gives a full schedule. These are sufficient conditions only.

## 3. Single-pivot characterization of deficiency one

For fixed anchors write h_m(J) for the overload on interval J. The
exact interval-family Hall formula gives

    D(m)<=1 iff there is a date p such that
       h_m(J)<=1_{p in J} for every integer interval J.

If D=1, every positive interval has overload one, and any two positive
intervals intersect (otherwise their disjoint union has overload two).
Intervals have the finite Helly property, hence a common p. If D=0,
any p works. Conversely any disjoint interval family contains at
most one interval containing p, so its sum of overloads is at most
one. Equivalently, one can duplicate capacity at a single date p and
find a perfect matching of the original interval jobs on T+1 slots.

This gives an exact O(T^2)-cut integer formulation of the remaining
unordered initialization question: choose one supported anchor
per label, at most one per date, choose a single pivot p, and impose
the displayed inequalities. The constraints are linear in the
anchor-choice indicators and pivot-choice indicators. No deadline
order is imposed. This is a reformulation, not an integrality proof.

## 4. Exact finite diagnostics of the stratum construction

The independent stratum matching, shifted partial witness, and final
unrestricted outer-job matching are checked by
[check_hall_stratified_initialization.py](../../scripts/hall_exchange/check_hall_stratified_initialization.py).
The following counts use the same deadline box as the compact-phase
note (all density<=1 profiles through n=5 and minimal profiles for
n=6,7). They concern one deterministic construction, not the minimum
deficiency over all supported anchors.

| n | profiles | D=0 | D=1 | D=2 |
|---:|---:|---:|---:|---:|
| 2 | 6 | 6 | 0 | 0 |
| 3 | 47 | 47 | 0 | 0 |
| 4 | 366 | 363 | 3 | 0 |
| 5 | 2933 | 2903 | 30 | 0 |
| 6 (minimal) | 266 | 231 | 32 | 3 |
| 7 (minimal) | 1547 | 1367 | 158 | 22 |
| Total | 5165 | 4917 | 223 | 25 |

All 25 initial D=2 cases were repaired by one strict-improvement
supported relocation. Four additional deterministic pseudorandom
batches of 80 profiles each, at n=10,20,40,80, gave initial
maximum deficiencies 2,2,4,8. Of these 320 profiles, 269 already
had D<=1. Strict-improvement relocation (with pair swaps as fallback)
repaired 39 of the remaining 51, leaving 12 stuck states (one at n=20,
six at n=40, five at n=80). Allowing equal-deficiency preparatory
moves in a seeded random walk repaired all 12, within 1647 attempted
moves per stuck state. The checker replays the constructive witnesses;
there is no claim of exhaustive search at these sizes, or of a bound
on plateau escape time.

In particular, merely choosing an arbitrary independent perfect
matching of strata is not enough for a D<=1 guarantee. The remaining
task is to choose the matching and coordinate the class-side shifts
so that their defects cancel, or prove that supported-anchor
exchange chains can reduce the bounded initial deficiency to one.
The global D=1 escape conjecture is also still open.

Reproduce from the repository root:

    python3 -B 3-Visits/scripts/hall_exchange/check_hall_stratified_initialization.py --max-n 5
    python3 -B 3-Visits/scripts/hall_exchange/check_hall_stratified_initialization.py --min-n 6 --max-n 7 --minimal --repair
    python3 -B 3-Visits/scripts/hall_exchange/check_hall_stratified_initialization.py --max-n 1 --random 80 --repair

The random profile generator is heuristic; all density tests, supports,
matchings, and deficiencies of the generated profiles use exact arithmetic.
