# Counterexample to ordered compact-phase initialization

Take the sorted ten-label deadline list (9,9,9,9,10,11,11,11,11,11). Its density is 989/990. For all t≤22, no term of F(t)=Σ min(3,t/d_i) is saturated, so F(t)=989t/990. The supported middle domains are [9,18] for the four 9s, [10,20] for the 10, and [11,22] for the five 11s. Every strictly increasing supported anchor choice has Hall deficiency at least two. This disproves the ordered compact-phase initialization conjecture. An unordered supported choice gives a full 3-Visits calendar for the same instance. [Pinned conjecture](https://github.com/tonyfettes/open-problems/blob/dc8af5fdc49477bedc399535882eb638999c519c/3-Visits/notes/hall_compressed_phases.md#6-new-proof-target)

## Two Hall intervals

Write the ordered middle dates as m₁<⋯<m₁₀. A label of deadline d and middle date m has first-job interval [max(1,m−d), min(d,m−1)], middle singleton {m}, and third-job interval [m+1,min(30,m+d)].

If m₄≤13, the dates [1,22] contain all 10 middle jobs and all 10 first-job windows. They also contain the four third-job windows of the deadline-9 labels, since m_i+9≤22 for each i≤4. At least 24 jobs require the 22 dates.

If m₄≥14, use [5,22], of length 18. It contains all 10 middle jobs. For a deadline-9 label whose anchor is at most 13, its third-job window lies within [5,22]. For one whose anchor is at least 14, its first-job window lies within [5,22]. This accounts for a further four jobs. Order gives m₅≥15 and m_i≥16 for i≥6, so the first-job windows of the 10 and the five 11s also lie within [5,22]. At least 20 jobs require the 18 dates. These cases exhaust the ordered choices.

## A supported unordered schedule

In deadline order the triples are
(1,9,18), (3,12,21), (5,14,23), (7,16,25),
(10,20,30), (2,13,24), (4,15,26), (6,17,28),
(8,19,29), (11,22,27).
They cover precisely days 1 through 30. All first waits and both gaps meet their deadlines, and each middle date is supported. The middle sequence is not increasing across deadline groups.

Independent exhaustive augmentation found 1,001 ordered choices, with minimum D=2. Their D=2,3,4,5 counts are 573, 390, 37, 1. Quotienting permutations of equal deadlines, the unordered check found 91,924 choices, including five at D=0. [Exact independent checker](../../scripts/hall_exchange/check_ordered_anchor_counterexample.js)


## Blow-up: the ordered deficiency is unbounded

Let s be an arbitrary positive integer. Take 4s deadlines 9s, s deadlines 10s, and 5s deadlines 11s. There are 10s labels, 30s dates, and density 989/990, independent of s. For times through 22s, the compact phase map is F(t)=989t/990. Therefore an anchor supported for d is in [floor(989d/990)+1, ceil(1978d/990)]. All anchors lie in [3s+2,22s]: the minimum is at least 9s−ceil(9s/990)+1 ≥3s+2, and the maximum is ≤22s.

For any ordered supported anchor assignment let x=m_(4s), the final anchor of the 9s group.

* If x≤13s, all middle jobs, all first jobs, and all 4s third jobs of the shortest group are confined to [1,22s]. This is 24s jobs for 22s dates, giving deficiency at least 2s.
* If x≥13s+1, use [3s+2,22s] of length 19s−1. It contains all 10s middles. Each shortest label with anchor ≤13s has its third-job window in the interval (right endpoint at most 22s); a shortest label with anchor ≥13s+1 has its first-job window in it (left endpoint at least 4s+1). The 10s-deadline group has every anchor ≥13s+2, and the 11s-deadline group has every anchor ≥14s+2, so all of their first-job windows have left endpoint at least 3s+2 and right endpoint at most 11s. Thus at least 20s jobs share 19s−1 dates, giving deficiency at least s+1.

In all cases D≥s+1. This is a lower bound, not a claim of equality for s>1.

The same family has unordered supported D=0. Use the following base schedule in deadline order (9,9,9,9,10,11,11,11,11,11):

    (2,11,20), (4,13,22), (6,15,24), (8,17,26), (9,19,29),
    (1,12,23), (3,14,25), (5,16,27), (7,18,28), (10,21,30).

It covers all dates, each first wait and gap is within its base deadline d, and every middle m satisfies d+1≤m≤2d−1. Replace each date t by a block of s dates and give copy j of that label date (t−1)s+j, 1≤j≤s. The first waits are ≤ds, gaps scale exactly by s, and the middle blocks lie within the supported domains because their first element is ≥ds+1 and their last is ≤(2d−1)s<2(989/990)ds. Hence this blow-up only defeats ordering, not unrestricted supported initialization.

For s=1, the independently audited ordered minimum is 2. Among unordered assignments, the fewest cross-group anchor inversions to achieve D≤1 is one, and to achieve D=0 is six.


Bounded inversions do not suffice uniformly either. Inverted adjacent anchors can be exchanged while preserving supported membership because the domain endpoints are monotone. Each exchange keeps the middle-date set fixed and changes at most four outer intervals, so it can change the maximum matching size by at most four (delete the up to four old affected matched edges). Bubble-sorting any successful D<=1 assignment of this family into an ordered assignment with D>=s+1 therefore requires at least ceil(s/4) inversions. Equal-deadline labels may be sorted within groups without affecting deficiency; the remaining bound is on cross-deadline inversions.

## Further restrictions

- [Quadratic inversion lower bound](hall_anchor_inversions.md).
- [Circular deadline blocks and a contiguous shortest class](hall_anchor_blocks.md).

## Replay

From the repository root (Node.js, no dependencies):

```sh
node 3-Visits/scripts/hall_exchange/check_ordered_anchor_counterexample.js
node 3-Visits/scripts/hall_exchange/check_scaled_anchor_inversion_bound.js
node 3-Visits/scripts/hall_exchange/check_scaled_ordered_anchor_upper.js
node 3-Visits/scripts/hall_exchange/check_circular_deadline_block_obstruction.js
node 3-Visits/scripts/hall_exchange/check_circular_deadline_block_obstruction_small.js
node 3-Visits/scripts/hall_exchange/check_shortest_block_obstruction.js
```
