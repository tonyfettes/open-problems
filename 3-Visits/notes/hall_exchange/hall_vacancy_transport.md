# One-defect calendars and two-label preparation

[Minimum step](hall_minimum_step.md) · [Prefix normal form](hall_prefix_normal_form.md) · [Unordered reservations](../mixed_horizon/unordered_reservations.md) · [Fixed-capacity exchanges](hall_fixed_capacity.md)

Base: `f73791f147e664460c542804bbf6cdffbe434bfa`. This is an alternative to chronological middle-anchor exchange. The initialization, terminal-hole normalization, fixed-pair rematching lemma, and negative examples are analytic. The positive escape result for the three-operation graph is finite evidence only. No density-one theorem or change to the cutoff follows yet.

## 1. A direct initialization after tightening

Let `T=3n`. A partial calendar consists of disjoint legal triples for all but one label, an extendable pair for that label, and one free date (hole). Extendable means there exists a third date in `[1,T]` distinct from the two pair dates making a legal triple; it need not be free. No anchor or phase support is prescribed.

For a triple with sorted dates `r<s<t`, put `L(r,s,t)=max(r,s-r,t-s)`. Consider an instance of density at most one, with shortest deadline `a<n`, and a legal compact calendar for the relaxation increasing one shortest label X to `a+1`. Necessarily `a>=2` and there are at most `a-2` other labels of deadline `a`. Write X's dates as `x<y<z`.

If `(x,y)` is extendable at deadline `a`, drop `z`. This always works unless `x=a+1` and `y=2a+2`: when `x<=a` and `y-x<=a`, the pair is legal and can be split (or extended); if the first or second wait is `a+1` but not both, one can insert a legal first or intermediate date. In the legal-pair case, a possible extension exists within `[1,T]` since `z>y` and `a>=2` (if `z` is too late, use `y+1`).

In the exceptional case, choose the latest date `t` in `[1,a]` that is not a first visit of a deadline-a label. There are at least two such dates, so `t>=2`. Its owner J has no subsequent visit before `a+1`: all later dates through `a` are first visits of shortest labels. Move J's visit from `t` to `a+1`, vacated by X. If this is J's first visit, J has deadline at least `a+1`; otherwise the preceding visit is at least 1 and its new gap is at most `a`. Any subsequent gap decreases. Give X the pair `(t,2a+2)`, leaving `z` free. Its middle extension interval `[a+2,t+a]` is nonempty since `t>=2`, so this is a valid partial calendar.

**Consequently, it suffices to repair partial calendars produced by this initialization to prove the general conjecture.** Indeed reverse the relaxation path of `hall_minimum_step.md`, beginning with round robin when all deadlines are at least n. Every intermediate density is at most the final density. This initialization is simpler than the chronological-anchor version because no distinctness condition for a missing middle anchor is required. It does not claim that an arbitrary density-one input admits a near schedule without using the feasible relaxation.

## 2. Three operations and a normalization

For a pair `x<y` of deadline d, its extension dates, with its own two dates removed and clipped to `[1,T]`, are the following interval (empty if inverted):

| condition | interval |
|---|---|
| `x<=d`, `y-x<=d` | `[1,y+d]` |
| `x<=d`, `y-x>d` | `[y-d,x+d]` |
| `x>d`, `y-x<=d` | `[x-d,d]` |
| `x>d`, `y-x>d` | empty |

This is the formula in `unordered_reservations.md`, now used in both directions. Our elementary operations are:

* Defect transfer: fill the deficient pair using a date of a full label, removing that date from its old owner. The new deficient pair is automatically extendable (the removed date is a witness). If the chosen date is the hole, finish.
* Hole transport: move a visit of a full label to the hole if the resulting triple is legal.
* Full-label swap: exchange one date from each of two complete labels if both resulting triples are legal.

All nonterminal operations are reversible and preserve exactly one defect and one hole. These are moves on calendars, not a claim about nonincreasing deficiency under *single* chronological anchor relocations.

**Terminal-hole normalization.** In at most two nonterminal moves, or by finishing, one can put the hole at T. If T belongs to a full label, replace its last visit by the current hole: sorting the resulting triple either splits one of the legal first two waits or appends a visit earlier than the old last. If T belongs to the deficient pair, either fill at the hole or take any other extension date, necessarily owned by a full label. The old deficient label is now full with last date T, so the preceding hole move applies. This uses only the first two operations and no density hypothesis. It reduces unrestricted escape to states with hole T, but does not justify keeping the hole there thereafter.

## 3. A fixed-pair rematching theorem

Fix two distinct, extendable dates for every label, with all 2n reserved dates disjoint. The remaining n slots are ordered. Each label has one flexible job, whose domain is the intersection of its extension interval with the remaining slots. Thus every neighborhood is consecutive in the remaining slot order. Partial calendars respecting these fixed pairs are exactly matchings of size n-1.

**Lemma.** If the fixed-pair instance has a perfect matching, an augmenting path using defect transfers completes any size-(n-1) matching. Otherwise every two size-(n-1) matchings are connected by defect transfers, hole transports, and full-label swaps preserving the reserved pairs throughout.

Proof. In the second case the matchings are maximum. Their symmetric difference consists of alternating paths and cycles. An odd path with one more edge in either matching would augment the other, so all paths are even. A path with two job endpoints is traversed by transferring the unmatched job; a path with two slot endpoints is traversed by transporting the free slot. After processing the paths, only alternating cycles remain. Every simple cycle of length at least six in a bipartite graph with consecutive slot neighborhoods has a chord: the smallest slot on the cycle has two neighboring jobs whose other cycle slots are different; the job incident with the larger of those slots is also incident with the smaller. An alternating cycle with a chord can be flipped by first flipping the smaller alternating cycle formed by the chord and the path whose first and last edges belong to the current matching, then flipping the complementary smaller cycle. Induction reduces every cycle to 4-cycles, each a swap of the flexible visits of two complete labels. This proves the lemma.

This explains why a two-label preparation can be necessary and also gives a bridge to exact Hall tests: with two reserved visits per label, the three operations are sufficient to simulate arbitrary maximum rematching. The lemma says nothing yet about changing the reserved pairs themselves, which is the outstanding difficulty. In particular it does not claim that every relocation in the chronological anchor model is simulated by these three moves.

## 4. Two obstructions and an escape

**Two-label direct repair is false.** On deadlines `(2,4,5)` of density 19/20, take the relaxed round robin `(1,4,7),(2,5,8),(3,6,9)` with the first deadline 3. Repairing the first label while freezing all but one helper fails. For each helper Y, enumerate the 20 choices for X on their union of six dates, retaining those with L<=2. The minimum required deadline of the complementary triple is 5 for the second label and 6 for the third, exceeding their respective deadlines. All three labels together can use `(1,2,4),(3,6,8),(5,7,9)`.

More generally the minimum required helper deadline computed in this way is an exact, monotone two-label certificate; to construct a counterexample to direct repair one can set each helper deadline to one less than its threshold, if that still permits its original triple and the total density is at most one.

**A tightening-initialized closed component.** Take `d=(3,4,4,6)`, density exactly one. Denote the labels by X,B,C,D in that order. The relaxed calendar for deadline 4 on X is

```
X=(4,8,12)   B=(1,5,9)   C=(2,6,10)   D=(3,7,11).
```

The exceptional initialization in Section 1 chooses `t=3`, moves D's 3 to 4, and leaves the hole at 12. With only defect transfers and hole transports the following six states form a closed component: the three rows of this table, independently combined with `D=(4,7,11), hole=12` or `D=(4,7,12), hole=11`.

| X | B | C |
|---|---|---|
| 3,8 | 1,5,9 | 2,6,10 |
| 3,5,8 | 1,9 | 2,6,10 |
| 3,6,8 | 1,5,9 | 2,10 |

The deficient extension intervals are respectively `{5,6}`, `{5}`, `{6}`, so no finish and no further transfer are possible. Checking each possible removed date in a full triple by the interval table gives only D's last-visit move between 11 and 12 as a hole transport. This proves closure, not merely a failed search. The simpler two-state defect-transfer obstruction in `unordered_reservations.md` is not needed for this argument.

Full-label swaps break the component. Starting at the first row with hole 12:

1. Swap B's 1 and D's 4; B becomes `(4,5,9)`, D `(1,7,11)`.
2. X takes B's 5: X `(3,5,8)`, B `(4,9)`.
3. Swap X's 3 and C's 2: X `(2,5,8)`, C `(3,6,10)`.
4. B takes X's 8: B `(4,8,9)`, X `(2,5)`.
5. Swap C's 6 and D's 7: C `(3,7,10)`, D `(1,6,11)`.
6. X takes D's 1: X `(1,2,5)`, D `(6,11)`.
7. D fills at 12, completing the calendar.

Every intermediate state has exactly one extendable pair and one hole. This example actually requires preparation outside the two-operation component. It refutes universal escape for the two-operation graph even with the prescribed tightening initialization, but does not exclude alternative initialization algorithms or the three-operation conjecture.

## 5. Exact finite experiments

Compile and run from the repository root:

```sh
c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/check_hall_vacancy_transport.cpp -o /tmp/check-hall-transport
/tmp/check-hall-transport 3
/tmp/check-hall-transport 4 minimal
python3 -B 3-Visits/scripts/hall_exchange/check_hall_vacancy_regressions.py
```

The C++ checker enumerates disjoint pairs and triples directly and quotients equal effective deadlines by relabeling. For T=3n use cap T-2: no triple in the calendar can require a larger deadline. A capped class represents arbitrary actual deadlines at least T-2, not necessarily a density-one vector at the cap. Its effective profile is admissible iff the sum of reciprocals of the uncapped deadlines is strictly below one. Without any capped class, check the ordinary density condition exactly. At n=4 the run tests only componentwise minimal admissible effective profiles; this does not imply that all four-task partial calendars were tested.

The checker enumerates the initialization images of actual failing one-unit tightenings (both the direct deletion and the exceptional latest-date move). It then runs reverse BFS from every state admitting direct completion. All transitions are generated by exact triple feasibility, not a Hall heuristic. Distances include the final insertion.

| n | profiles | partial states | tightening images | two-operation misses | tightening misses | three-operation misses | max three-operation distance | max tightening distance |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 6 | 372 | 0 | 0 | 0 | 0 | 3 | — |
| 3 | 47 | 181372 | 2131 | 0 | 0 | 0 | 5 | 5 |
| 4 (minimal) | 12 | 260254 | 13386 | 38 | 2 | 0 | 9 | 8 |

At n=3, requiring the hole to be fixed misses 174 states; requiring it only to move left or only right misses 32 states each. At n=4 minimal these counts are 4402, 2292, and 2351. These failures include actual tightening images. Both directions of hole movement are needed for the unrestricted strategy; the counts concern the graph without swaps.

The independent Python regression enumerates the closed six-state component, verifies the seven-step escape, and checks the two-helper thresholds. The finite positive results do not bound the escape length for arbitrary n.

## 6. Next target

Prove escape in the three-operation graph for tightening images, or find a closed component not escaped by two complete-label swaps. The fixed-pair lemma suggests separating exact maximum rematching from changing the reserved pairs. A closed component must fail the Hall test for every pair choice it reaches, and changing which visits are reserved can be free when they already belong to a complete triple. Investigate whether this flexibility forces a pair choice with a perfect matching using the reciprocal density condition, or identify a new obstruction. No general escape or polynomial bound is asserted.
