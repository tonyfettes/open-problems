# Section 7.1: mixed-column first crossing (candidate repair)

Base: `3a21ac9747c255f93aa100fc6f28a790904334d8` (also the inspected `main`).
This note replaces the donor allocation and date estimates in Case 7.1 of
[`wide_horizon.md`](wide_horizon.md). It uses the transformed density budget
as corrected in Section 9, and the existing cumulative insertion and
restoration lemmas. It is not a new independent audit of those lemmas or of
Cases 5, 6, 7.2 and 7.3. The wide-horizon theorem should remain marked as
pending independent review.

## 1. Reuse the calendar, not the donor restriction

Use `h` for the converted width `h'`, `k` for `k'`, `w=h-k`, `z=3k`,
`H=floor(h/2)`. Keep all the terminal and opening choices of the original
construction, including the `ell` block in Test 2. Put `A=3k+1` in the
strong case and `A=2` in the weaker case. Let `O=I+L+z` be the first
opening length, where `I` counts the remaining N labels and `L` counts
late singles. The active days in the three rows are exactly

    O+1,...,w;  w+O+1,...,2w;  2w+O+1,...,3w.

Let `q_t=max(ceil((2w-B(X_t))_+/2),A+1)` and give block t `2q_t`
base columns plus one inserted date in each row. Keep the split at H:

    left reserve | left free | block 1 | ell | blocks 2..v | right free | right reserve

The ordinary raw allowance is `min(d-h,clip)+k` and an original virtual
column `(X,Y)` has raw allowance `min(floor((B_X-2h)/2),clip)+k`.
Here `clip=2k+1`, or 1 for the weaker test. These are upper bounds on
rightward movements; the baseline is w. Any three permutations of a
virtual column with adjacent date gaps at most `w+a` yield an X gap at
most `2(w+a)<=B_X`. Its Y date is the middle position and its return is
in the tail. Therefore virtual columns can serve as positive capacities
or negative demands in cumulative insertion, exactly like ordinary
columns, provided their middle dates are safe. This is the change in
construction, rather than a proof that ordinary-only donors suffice.

## 2. Pay all virtual date guards at the global endpoints

If original free virtuals exist let `Bmin` be the smallest of their Y
deadlines and reserve nonnegative ordinary columns of counts

    gL=max(0,T-Bmin-w-O-1),
    gR=max((w-W)_+,2w-Bmin,0).

Otherwise take `gL=0`, `gR=(w-W)_+`. Choose the cheapest nonnegative
ordinary allowances, and place the reserves stationary in the first and
last positions of the entire active interval. These positions are not
part of any moving region. Every free virtual middle date lies between
`w+O+gL+1` and `2w-gR`; consequently its first wait and its tail gap
(even to day T) are both <=B_Y. Its X first date is <=w<B_X.
Every nonreserved ordinary first date is <=w-gR<=W. Reserved ordinary
columns have d>=w and stationary gap w, so their first dates also fit.
This makes all four free regions interchangeable as regards label type.
There is no need to zero positive virtual capacities.

For a converted block group, subtract 1 from *every* column's raw
allowance before cumulative insertion, including virtual columns. To
see why this is enough, let N1(x), N2(x), N3(x) count the inserted block
slots strictly before old rank x in each respective row. A block's
slots are inserted after the last old entry, after the midpoint, and
before its first old entry. For y<=x+A, we have

    N2(y)<=N1(x)+1,    N3(y)<=N2(x)+1.

For example, exceeding the first bound would require moving from at or
before the end of a block to beyond the midpoint of the next block;
the next half-block is >A. Exceeding the second requires passing a
remaining half-block. For leftward movement use monotonicity instead.
All ranks stay within one of the four regions, so they never cross the
ell block. Each actual transition adds at most one day to the base
movement. The X/Y date interpretation above therefore still applies
inside converted blocks. The converted pair's own dates depend only
on block size and position, not on its donor identities.

## 3. Fixed-cardinality first-crossing lemma

Let a multiset of integer allowances have `low<=a<=A`, A>=1. Let
nonempty regions have sizes n_j, shifts s_j in {0,1} in nonincreasing
order, and let Q=max(1,max(s_j)-low). Empty regions can be skipped.
Define `t=2*A*Q`, `omega=A-low`. If the sizes sum to the number of
items and

    sum(a) >= sum_j (n_j*s_j + t + omega),                  (FC)

then the items can be partitioned so each region is either stationary
(all `a-s_j>=0`) or has shifted net allowance >=t.

Proof. Start with the n_j smallest remaining items. If their shifted
sum is already >=t, their maximum is >=s_j, hence every outside item
is >=s_j. If the smallest item is >=s_j, the same conclusion holds.
In either case solve the current region (insertion or stationary) and
partition the entire outside arbitrarily into the later regions, all
stationary since shifts are nonincreasing. This covers even an
arbitrarily expensive stationary minimum subset.

Otherwise swap a smallest remaining selected item for a largest
unselected item, stopping when the selected set is stationary or when
its raw sum first reaches `n_j*s_j+t`. Before crossing there must be
an outside item >=s_j whenever the selected minimum is <s_j: if all
outside items were <s_j, their integer allowances would be <=0, so
the total remaining raw sum would be smaller than the current target,
contrary to the maintained budget. The swaps thus either remove all
negative shifted items or reach the target. The last swap increases
the raw sum by at most omega. The removed budget is at most the j-th
summand of (FC), so the remaining budget suffices inductively.

For a nonstationary group let its actual largest negative magnitude
be q<=Q. The insertion lemma's exact offset is at most
`A(2q-1)-q+1<=2*A*Q`. Net allowance >=t also implies at least 2q
positive capacities (otherwise total positive allowance <=(2q-1)A).
Consequently plain cumulative insertion applies to both shifted and
unshifted groups. Q is common only for accounting; the implementation
uses each group's actual q. Q can overestimate the true deficits.

This proof is valid with arbitrary mixtures of virtual/ordinary labels
and does not require the left or right free region to contain any fixed
number of virtuals. It pays expensive stationary donors by terminating
the crossing argument, not by charging their full cost to a scalar
budget. The order of regions is essential (blocks first, outer regions
second); it need not be their order in the calendar.

## 4. Quantitative application of (FC)

Assume the hypotheses of the target theorem and the converted branch,
including `Fpath<.30`. Write F=e+p_+, theta=17/2000, and retain the
existing notation of the original derivation. As in its long-triple
reduction we may assume fewer than e triples have deadline >=W+e;
otherwise e triples qualify and the long-triple construction finishes.
From `3h=T-d-V-v`, `V+v=b/2`, and `d<e`, we get
`W-F/2<=h<=W+F/2`, `F/h<1/17999`. The transformed strong tests give
`k<=.75F`: for Test 1 use either 3k<e or h+2k<W+e, and for Tests 2--4
use the count bounds. The weaker k=1 also satisfies this. Hence
`A<=4k`, `I+L<=2F`, `O<=4.25F`.

Apply the corrected transformed allowance inequality (Section 9):

    sum(raw before removals)
      >= k h + (U+Fpath/2-E_lambda)h - 25(k+1)F - 4kF.

The term `4kF` conservatively pays the count difference between h and
the number of original ordinary/virtual columns. Indeed that count
is `h-v-(2|N|+c)/3`. In the weaker case apply the inequality at k=0
with cap 1 before adding the unit bonus; the displayed bound is weaker
and still valid. `E_lambda<=.0751k` (at k=1 there are 17 high terms).
For Test 4 define the virtual pairing before applying the tangent
bound, pairing the chosen top 2z deadlines among themselves and the
remaining pairs as in the constructor. The tangent and individual
clipping-count bounds only require B_X>=B_Y; they are independent of
which such pairing is used. This avoids silently charging just z
columns after changing the pairing. Remove the terminal columns and
retired ordinary labels (at most 5F columns in total), at cost at
most 20kF. The remaining raw sum S is therefore >.91kh.

The number of positive ordinary columns is at least S/A-V>.22h,
since V<=.75F. The guard lengths satisfy

    gL<=theta W+2.25F,  gR<=theta W+F,
    gL+gR<.018h.

They can be reserved, losing at most `.072kh`. The raw sum available
for the four-region partition is consequently >.838kh.

Write x_t=alpha(X_t), y_t=alpha(Y_t). We have `sum x_t<=Fpath<.3`
and v<=36. The full width of block t is bounded by

    2q_t+1 <= x_t W + 6.7F

using `(w-W)_+<=F/2`, `k<=.75F`, F>=5 and A<=3k+1 (the weaker case
is smaller). Summing gives full width <.32h. The left and right outer
lengths are each >.17h (subtract O, k, ell width <=2.25F, and the
entire block width as appropriate). Thus both can hold their own
endpoint reserve, and their free sizes are nonnegative.

The shifted deficit Q is at most `max(1,theta W/2+F/2+2)<.0044h`.
The term omega is <=A+Q<.0047kh, and t<=.0352kh. With sizes
`(W1_o,W2_o,Left_len-gL,Right_len-gR)` and shifts `(1,1,0,0)`, the
right side of (FC) is bounded above by

    .32h + 4(.0352kh+.0047kh) < .48kh < .838kh.

This proves the allocation claim with substantial slack, using the
corrected density estimate. In particular it does not need an
all-left or an ordinary-only donor budget. The estimates also show
why reserving the endpoint guards before allocation is affordable.

## 5. Exact middle-block dates

The original fixed interval `[.50h,.66h]` for later Y labels is not
needed. Use exact dates. Let E be the ell width (z for Test 2, zero
otherwise); let `b_t=2q_t+1`. The converted Y first dates are

    Y_1: w+H-q_1,
    Y_t: w+H+E+sum_{2<=i<t} b_i+q_t+1   (t>=2).

The corresponding converted X first/second dates are H and
`2w+H-2q_1` for t=1; in later blocks they are the block end in row 1
and block start in row 3. The X gap is always `2w-2q_t<=B(X_t)`;
its first date is <=w. Every Y returns by T.

For t=1, `y_1+x_1/2<.462`: this is the original two-charge bound,
also obtained by the tangent of f(y)=y/(2-y) at 6/13 and f(x)>=x/2.
Thus T-Y_1 <= `(1.5+x_1/2+.02)W < (2-y_1)W <= B(Y_1)`.
Its first date is <=w+H<1.501W<1.51W<=B(Y_1).

For t>=2 use the stronger *joint* first-date estimate

    y_t + sum_{i=2}^{t-1} x_i + x_t/2 <= Fpath < .30.       (J)

Indeed f(y_1)+f(y_t)>=2f(y_t)>=y_t by order, each disjoint
intervening pair costs f(y_i)+f(x_i)>=x_i, and f(x_t)>=x_t/2.
These are disjoint charges. Also `y_t<6/23<.261` since
`2f(y_t)<=Fpath`. The integer and scale error in the date formula is
<.02W: even summing 36 errors of 6.7F, plus E<=2.25F, the shifts
of w,H from W,W/2, e, and rounding, costs less than 250F<.014W.
Therefore Y_t starts by `(1.5+.30+.02-y_t)W<B(Y_t)` and returns
within `(1.5+.02)W<B(Y_t)`. No assumption of a fixed .66h upper
phase is required.

For Test 2 the `ell_i=H+i`, `v_i=w+i` terminal/middle construction
is unchanged and no moving label crosses ell. For each i=1,...,z,
its three N labels have dates

    (H+i,2w+i), (w+i,2w+H+i), (w+H+i,3w+i).

All first dates and return gaps are <=`1.5h+2k`: the largest first
date is `w+H+z`, the gaps are `2w-H` and `w+H`. The extra tail
visit of a selected long triple has gap <=T-2w<W+4F. This verifies
Test 2 directly with the actual middle block, including odd h.

The unchanged openings obey `h+2k+I+L<W+4F` for remaining N first
dates and have gap w. Short-pair deadlines exceed that bound, and
long triple deadlines are >=W+4F; their tail waits also fit. A late
single i is at `2w+z+i=2h+k+i` with retained rank at least
`I+z+2L+i`, so the mixed rank bound `3C_j>=2(T+j)-1` pays it
(using T>=3h and i<=L). Terminal Test 1 fits the strong/weak rank
bounds, Test 3 ends by 3h, and in Test 4 the selected virtual pairs
have B>=2h+4k, sufficient for dates w+i,2w+i,3w+i and the tail.
All early single and retirement dates are covered as before. Restore
omitted visits by the existing restoration lemma.

## 6. Smaller counterexample and exact checks

For the following family, set a=W-V-2, take a-3 ordinary deadlines W,
three W+1, two middle pair deadlines Bm and 2V near-pair deadlines Bv.
The mixed horizon is `T=3W+V-2`, h=W-1 after conversion, e=V-2,
p_+=V+2. There are v=1 converted pair and V original virtuals.
Strong Test 1 passes at k=1. The raw ordinary allowance after opening
and terminal removals is 2. The old all-left capacity is `2(L-V)`
where `L=floor(h/2)-3-(2q_1+1)`. The virtual demand is
`-V*(floor((Bv-2h)/2)+1)`.

| W | V | Bm | Bv | old capacity | demand | deficit |
|---:|---:|---:|---:|---:|---:|---:|
| 5,400,000 | 113 | 9,391,305 | 10,754,101 | 2,582,380 | 2,593,124 | 10,744 |
| 60,000,000 | 226 | 115,800,000 | 119,491,200 | 51,599,546 | 57,493,948 | 5,894,402 |

The first has full task profile
`5,399,882 x 5,400,000; 3 x 5,400,001; 2 x 9,391,305;
226 x 10,754,101`. It satisfies the width inequality at equality
(30,000*111+18,000*115=5,400,000) and density <1. Its path charge
is 0.29999984027778887. It is a smaller counterexample to the old
allocation, not to schedulability. No global minimality is claimed.

Run `check_wide_horizon_71_compressed.py` for exact rational profile
checks and breakpoint-based mixed-calendar checks on both instances.
For homogeneous ordinary donors the three ordinal rank maps are
piecewise affine. The script checks the endpoints of all affine
intervals, explicitly checks every virtual and converted date, and
accounts for all slots. The allocations (block,left,right) of old
virtuals are (53,60,0) and (8,190,28), respectively; these differ from
the previous 197/29 witness and do not require an all-ordinary block.

The focused `check_wide_horizon_71.py` verifies randomized allocation
budgets, all four terminal layouts, the weaker layout, and a scaled
regression. The local replay used the fetched constructor and insertion
fragments rather than a complete checkout (container GitHub DNS was
unavailable). It passed 999 qualifying random allocations, five
36,023-date isolated layout tests, and a 180,111-date scaled mixed
calendar. The scaled and isolated tests exercise the construction,
not the theorem's width hypothesis. The optional full-size expanded
replay exceeded the local 60-second limit; the compressed checks
above did finish. No full three-visit restoration replay or full
upstream test suite was run in this round. The proof uses restoration
analytically. Independent integration/review is still recommended.
