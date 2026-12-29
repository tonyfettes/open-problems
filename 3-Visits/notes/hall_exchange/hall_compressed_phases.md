# Compact fractional phase calendars and middle-anchor initialization

Follow-up to [prefix normal form](hall_prefix_normal_form.md). The compact
fractional construction, its exact anchor support, and the weighted Hall
consequence below are proved. The ordered deficiency-one initialization
conjecture is false. Unordered supported initialization at deficiency at most
one and the exchange conjecture are both open.

## 1. An explicit compact fractional calendar, for every k

For n positive integer deadlines with rho=sum_i 1/d_i <=1 and k visits,
put T=kn. On continuous time define

    w(t)=sum_i (1/d_i) 1_{0<t<=k*d_i},
    F(t)=integral_0^t w(s) ds = sum_i min(k,t/d_i).

For label i choose a phase x uniformly on (0,d_i), and give it the k dates

    ceil F(x), ceil F(x+d_i), ..., ceil F(x+(k-1)d_i).

The first date is positive and <=d_i since F(x)<=x. Every consecutive
difference before rounding belongs to [1,d_i]: the label's own contribution
over that interval of length d_i is exactly 1, and w<=rho<=1 gives the
upper bound. Taking ceilings preserves both integer difference bounds.
All dates lie in [1,T], and are distinct within each pattern.

The sum over all labels and visits of the continuous visit measures is
w(t)dt. For each integer s in [1,T], the raw times mapped into day s are
precisely F^{-1}((s-1,s]); their total mass is 1. Thus every day receives
exactly unit fractional load, and each label has total pattern weight 1.
This proves fractional feasibility on the compact calendar with **strict**
legal visit patterns, without weak repeated dates or an expanded LCM
calendar. It is related to the earlier fractional clock construction in
[2-Visits cycle rounding](../../../2-Visits/notes/special_cases/cycle_rounding.md#5-return-to-2-visits)
and the uniform phases in [phase prices](../anchors/phase_prices.md), but makes the
compact phase-support domain explicit.

Let t_s=F^{-1}(s), s=0,...,T, taking t_T=k*max d_i. The function is
strictly increasing up to t_T. Split at its rational linear breakpoints
to compute t_s exactly. For label i the only phase cuts are 0,d_i and
t_s mod d_i for 0<t_s<k*d_i. Each resulting open phase interval has a
constant pattern, with weight equal to its length divided by d_i. There
are at most T-1 interior cuts and hence at most T positive-weight
patterns per label. This is a polynomial-size rational certificate;
no denominator-many copies are needed.

## 2. Exact supported middle-anchor domains (k=3)

The positive-weight support of the middle date of label i is exactly the
integer interval

    M_i=[floor F(d_i)+1, ceil F(2*d_i)].

Indeed x runs through the whole open interval (0,d_i), and F is
continuous and strictly increasing there after translation by d_i.
The fractional middle-date masses form a fractional bipartite matching
from labels to dates (each label has mass one, each date has mass at
most one). By integrality, distinct supported anchors exist.

Moreover, after sorting deadlines the interval endpoints are both
nondecreasing. If two chosen dates are inverted, exchanging them
preserves membership of both domains. Therefore there always exist
distinct supported anchors with m_1<...<m_n in sorted deadline order.
This statement only ensures legal anchors, not small matching deficiency.

## 3. Density witness for the Hall exchange model

For a fixed anchor m define c_i(m,S) to count the three windows of
label i wholly contained in S, for any date set S. Each actual triple
with that anchor occupies at least c_i(m,S) dates of S.

Let x_{i,m} be the fractional middle-date weights from Section 1.
Since each slot has total fractional load one, for every S,

    sum_{i,m} x_{i,m} c_i(m,S) <= |S|.

These inequalities hold simultaneously, including disconnected Hall
sets. The anchor weights decompose into a convex combination of
integral distinct-anchor configurations supported on M_i. Consequently,
for any nonnegative collection of weights lambda_S on Hall sets there
exists a distinct supported-anchor configuration m satisfying

    sum_S lambda_S (sum_i c_i(m_i,S)-|S|) <= 0.

This is an exact global fractional escape certificate for any linear
combination of Hall overloads, not an integral exchange theorem. In
particular an individual currently overloaded set cannot be unavoidable:
at least one label has an alternative supported anchor reducing its own
contribution. That anchor may collide with another anchor or create
other overloads. The matching decomposition gives no nonincreasing-D
path between its integral configurations, nor does a weighted sum bound
give simultaneous integral Hall feasibility. For k>=4 fractional
feasibility is known not to imply integral feasibility at density one.

## 4. Selecting a complete phase pattern is too restrictive

At d=(2,3,6), the density is one and the support is:

    d=2: (1,3,5), (2,4,6), each weight 1/2.
    d=3: (1,4,7), (2,5,7), (3,6,8), each weight 1/3.
    d=6: (1,7,9), (2,7,9), (3,8,9), (4,8,9),
         (5,8,9), (6,8,9), each weight 1/6.

The first short pattern intersects every medium pattern. The second
short pattern likewise intersects every medium pattern. Hence selecting
one complete phase pattern per label is impossible, even though the
original instance is feasible. Selecting only a supported middle
anchor and rematching both outer visits succeeds for this example.

Even the supported-anchor restriction is not sufficient for D=0:
d=(3,4,4,6) has supported domains [4,6], [5,8], [5,8], [7,11].
Exact enumeration gives minimum D=1; (4,5,6,8) is a witness.
This is not a counterexample to 3-Visits. It identifies the need for
an exchange outside the restricted domains or a different initialization.

## 5. Exact finite experiments

The [checker](../../scripts/hall_exchange/check_hall_compressed_phases.py) verifies
every pattern, exact rational weights, per-day unit load, and the
middle support interval formula. It exhausts exact covers of the phase
patterns and minimizes D over distinct supported anchors using the
existing interval EDF deficiency routine. The ordered column imposes
strictly increasing anchors in sorted deadline order. Equal deadlines
are quotiented by relabeling.

| n | profiles | no full phase cover | minimum D=1 | ordered minimum D=1 |
|---:|---:|---:|---:|---:|
| 2 | 6 | 0 | 0 | 0 |
| 3 | 47 | 1 | 0 | 0 |
| 4 | 366 | 2 | 1 | 1 |
| 5 | 2933 | 20 | 3 | 4 |
| 6 (minimal) | 266 | 21 | 2 | 8 |
| 7 (minimal) | 1547 | 57 | 7 | 34 |

All other profiles have minimum zero in the respective column. No
minimum >=2 was found in either column, across 5165 profiles.
For n<=5 these are all sorted actual integer profiles satisfying
rho<=1 and d_i<=3n-2. For n=6,7 only componentwise minimal density<=1
profiles in that same box are enumerated. These are not all effective
deadline profiles: unlike the ordinary Hall windows, the compressed
phase domains depend on the actual untruncated deadlines. Minimality
does not prove monotonicity of the supported-anchor property either.
No larger or unbounded enumeration is claimed.

Reproduce from the repository root:

    python3 -B 3-Visits/scripts/hall_exchange/check_hall_compressed_phases.py
    python3 -B 3-Visits/scripts/hall_exchange/check_hall_compressed_phases.py --min-n 6 --max-n 7 --minimal

## 6. Ordered initialization fails; the unordered question is open

The ordered compact-phase initialization conjecture is false. For
`(9,9,9,9,10,11,11,11,11,11)` at density `989/990`, every supported
anchor choice sorted by deadline has deficiency at least two. An
unordered choice for this very instance has deficiency zero.
[The Hall counterexample and blow-up](hall_anchor_order_obstructions.md)
show that ordered deficiency can grow without bound at this fixed density.

Even admitting a subquadratic number of cross-deadline inversions is
not enough on this family; see [the inversion bound](hall_anchor_inversions.md).
Nor is it enough to reorder or rotate contiguous deadline blocks; see
[the block obstruction](hall_anchor_blocks.md).

The original finite scan in Section 5 is unchanged; it did not extend to
this ten-label example. What remains open is whether **unordered**
distinct supported anchors with deficiency at most one always exist.
That claim, together with the separate deficiency-one exchange
conjecture, would give the density-one result. None of the order
obstructions is a counterexample to unrestricted 3-Visits.

## 7. Unordered phase-stratum rounding

[Phase-stratum rounding](hall_stratified_initialization.md) gives a
constructive D<=2q bound for q distinct deadline classes, a sufficient
slack test, and the exact single-pivot characterization of D<=1. It
uses arbitrary interleavings and leaves the D<=1 conjecture open.
The [minimum-step lemma](hall_minimum_step.md) bypasses that
initialization question if unrestricted D=1 exchange can be proved.
