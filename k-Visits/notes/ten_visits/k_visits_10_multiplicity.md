# 10-Visits: multiplicity trees for a globally fewest-task strict obstruction

All results here concern a counterexample of globally fewest tasks among lists with density **strictly** below `53/60`, if such a counterexample exists. They use smaller-instance induction, not an assumed pointwise scheduling theorem at the target. The [base proof](k_visits_10_base.md) gives minimum at most 150. The [strict reduction](k_visits_10_strict.md) excludes seven or more copies; the trees below reduce the unconditional-on-minimum multiplicity cap for this selected obstruction to four.

## Six shortest labels

Suppose there is a 10-Visits obstruction at density strictly below C=53/60. Choose one with globally fewest labels among all such obstructions. Its shortest deadline occurs at most five times. The previous result excluded multiplicities seven and above. The new exact exhaustion rules out multiplicity six for every minimum a≤150. The established unconditional large-minimum proof supplies a≤150. This strengthens the necessary conditions on the globally fewest-task object and leaves the global numerical threshold open. [Previous multiplicity reduction](k_visits_10_strict.md) · [Large minimum cutoff](k_visits_10_base.md)

## Strict-density reservation test

At a sorted prefix of distinct deadlines, the multiplicities in the prefix are exact, including the last one. This is why the next unlisted deadline is strictly larger. A balanced reservation of m slots at period p leaves at least f₀(d)=floor((p−m)d/p) unreserved dates in every d-day window, including the initial one. Every scheduled label assigned to that reservation has deadline at least p. One may reserve a second group in the free stream, this time at virtual period B with k reserved residues. The composite free-window lower bound becomes f(d)=floor((B−k)f₀(d)/B). Each selected second-stage label has virtual deadline at least B. Thus the selection gives a legal calendar for the reserved labels, and a schedule for the rest in the remaining dates lifts to their physical deadlines.

Project all the known unreserved labels using f and charge their exact virtual density Q₀. Write L=C−Q₀ and let R be the remaining raw density budget after subtracting every known label. Require L>0. Any further tasks have aggregate raw density strictly below R. For all admissible later d, verify f(d)≥1 and Lf(d)≥Rd. The projected list then has density strictly below C, whether or not there is an unlisted tail. It has fewer labels than the hypothetical obstruction, so it schedules by minimality. If a fixed core ends before a tail with a certified cutoff, the script also checks that the core has at most a labels, hence ten ordinary round-robin rounds suffice.

All window checks use integer cross-multiplication. For two filters, put A=p−m and F=B−k. The map increases by a fixed integer under d→d+P for P=pB/gcd(B,A). The code checks the slope and either one whole residue period or a shorter initial segment justified by the floor error bound
f(d) ≥ AFd/(pB) − [F(p−gcd(p,A))+p(B−gcd(B,F))]/(pB).
The next distinct deadline starts no earlier than the last known deadline plus one and floor(1/R)+1. Any larger value above the computed cutoff is certified directly by the six-slot map with exact costs for all known unreserved groups. Below the cutoff the program enumerates every possible next deadline and every positive multiplicity allowed by strict density.

## Exact exhaustion

Six shortest tasks imply a≥7. With no second distinct deadline they fit in round robin. Any second distinct deadline b>2a is excluded by the elementary six-slot bound, since 42d>53a for every d≥2a. The previous exact grid leaves 13,963 triples (a,b,t), where t is the number of copies of b. The consolidated program recomputes that frontier and then checks:

| Stage | Cases tested | Cases continuing |
| --- | ---: | ---: |
| Two deadlines with exact residual charges and optional second filter | 13,963 | 968 |
| Third distinct deadline and its multiplicity | 748,409 | 538 |
| Fourth distinct deadline and its multiplicity | 429,777 | 8 |
| Last eight roots and their children | 7,180 | 0 |

All eight last roots close after branching to a fifth distinct deadline. The largest cutoff endpoint used for such a fifth deadline is 176. Each of the 7,172 children closes by a common-period reservation and exact accounting of the unreserved known tasks. The standalone script verifies the reported counts using only exact BigInt decisions. [Exact checker](../../scripts/ten_visits/six-minimum-closed.js) · [Continuation arithmetic](k_visits_10_strict.md)

A second execution replaced the affine shortcut with a full residue-period scan on every 73rd eligible window test. It reproduced all table counts and the empty final frontier across 1,452,654 eligible calls.

## Five shortest labels

Choose a 10-Visits obstruction with globally fewest labels among instances of density strictly below C=53/60, if one exists. Its shortest deadline now occurs at most four times. The previous exact proofs ruled out all multiplicities six and higher and excluded five copies through minimum 66. The new exact replay rules out five copies at every remaining minimum from 67 through 150. The existing large-minimum theorem rules out minima above 150. This concerns the globally chosen strict-density obstruction. The global threshold interval remains [37/42,53/60]. [Earlier six-copy exclusion](k_visits_10_multiplicity.md#six-shortest-labels) · [Earlier five-copy proof through 66](k_visits_10_multiplicity.md#five-shortest-labels)

## Average the scores of two alternative reservations

Let a sorted prefix fix the exact multiplicities of its distinct deadlines. For reservation i, let f_i(d) be a lower bound on free dates in every physical d-day window, and let L_i>0 be the remaining virtual density budget after charging all unreserved fixed labels at their projected deadlines. Let R>0 be the raw density budget of the unlisted tasks. Each reservation removes at least one fixed label. If it succeeds in compressing the unlisted tasks into virtual density strictly below L_i, the smaller game schedules by global minimality and lifts to the original calendar.

It suffices to find a common λ in [0,1] such that for every possible next deadline or later deadline d,

    R * d * [ λ/(L₁ f₁(d)) + (1−λ)/(L₂ f₂(d)) ] ≤ 1.

Normalize the two actual virtual tail densities by L₁ and L₂. Their weighted average is strictly below one because the actual raw tail density is strictly below R. Consequently at least one normalized density is strictly below one. Choose its corresponding reservation. The argument never needs to combine the schedules or to predetermine which reservation succeeds for a particular tail.

The two plans in the averaging step each reserve a common period a among a subset of the shortest known labels. They may reserve different counts and leave different fixed labels to be charged. Each gives a finite individual suffix cutoff from the balanced-floor inequality. Beyond the larger cutoff, both pass individually. For smaller d, clear the positive denominators of the displayed inequality. Each d gives an exact linear upper or lower bound on the same λ. Intersect these bounds starting from the larger individual cutoff and moving down until the interval is empty. The last nonempty interval certifies a whole unbounded tail. The standalone program also considers single candidate reservations, including a second filter applied to the first one's free stream, when computing cutoffs.

## Exact validation

The previous individually optimized high-minimum frontier had 201,796 possible third-deadline cells across 15,788 two-group triples. The weighted common-period cutoffs reduce that to 3,323 cells and close 14,937 triples before opening the next group. The full replay checks the 84 rows from 67 through 150, including all 413,093 later third-group cases, 67,590 fourth-group cases and 5,131 explicit deeper nodes. There are no leftovers. A separate audit sampled every seventh two-group triple across the high range and explicitly substituted a feasible rational λ into 117,453 inequalities for 2,256 triples. All passed. [Standalone exact program](../../scripts/ten_visits/five-minimum-closed.js) · [Previous high-minimum windows](k_visits_10_multiplicity.md#five-shortest-labels)

The earlier segment through minimum 66 is replayed by [minima 6–50](../../scripts/ten_visits/five-minimum-through-50.js), [51–61](../../scripts/ten_visits/five-minimum-through-61.js) and [62–66](../../scripts/ten_visits/five-minimum-62-66.js). Their interval acceleration fixes the same reservation for a whole range of the next multiplicity. With a common conservative next-deadline floor, both density budgets are affine in that multiplicity, so checking the two endpoints proves the entire interval. A separate jump optimization scans only starts of segments where both deleted-slot ceilings are constant: there the free-window bound grows by one per added day, so the verified slope makes the slack nondecreasing.

## Four and three shortest labels

Choose a globally fewest-task 10-Visits obstruction among instances of density strictly below 53/60, if one exists. Its shortest deadline occurs at most three times if that deadline is at most 44. This follows from the completed global five-copy exclusion and exact checking of the four-copy branch for minimums 5 through 44. Four copies with minimum at most four already exceed the target density. [Global five-copy exclusion and weighted reservation proof](k_visits_10_multiplicity.md#five-shortest-labels)

The checker uses strict smaller-instance induction, one- and two-stage reservations, exact charges for known labels, and the weighted two-plan proof. At the first distinct deadline it removes four minimum labels. The second distinct deadline can be restricted to b≤2a, because for d≥2a the margin 28d from removing four exceeds the maximum rounding cost 53a. The checker independently passed all 40 rows. It checks 1,962 two-group triples, 66,130 third-group cases, 168,777 fourth-group cases and 117,500 explicit deeper nodes, with none left over. [Exact replay](../../scripts/ten_visits/four-minimum-through-44.js)

The result does not change the numerical threshold interval.

## Extension through minimum 50

A second exact run closes every row from 45 through 50 with the same proof. It checks 904 two-group triples, 80,563 third-group cases, 310,304 fourth-group cases and 341,595 deeper nodes. None remains. Thus any globally fewest-task strict obstruction with four copies of its minimum must have minimum at least 51. [Exact extension script](../../scripts/ten_visits/four-minimum-45-50.js)

The same exact checker covers [minima 51–52](../../scripts/ten_visits/four-minimum-51-52.js): 29,974 third-group cases, 148,106 fourth-group cases and 187,311 deeper nodes, with no leftovers. Thus the minimum multiplicity is at most three when the minimum is at most 52.

The three-copy tree uses `b<=3a` for the second distinct deadline: for larger `d` the margin `21d` exceeds the rounding loss `53a`. The [initial exact rows through 9](../../scripts/ten_visits/three-minimum-through-nine.js) close 18 two-group triples. The remaining verified rows use compact finite prefix words in place of pure round robin where necessary. If the prefix finishes in `B` dates and the raw tail budget is `R<C=53/60`, the tail projects by `d -> d-B` for `d>=ceil(CB/(C-R))`; the strict inequality in the original tail budget makes the projection strictly subcritical. The prefix word and all physical gaps are verified, and newer reservations can sharpen that cutoff. The additional certificate rows are:

| Minima | Third group | Fourth group | Deeper nodes | Replay |
| --- | ---: | ---: | ---: | --- |
| 10–15 | 4,962 | 18,230 | 36,446 | [script](../../scripts/ten_visits/three-minimum-through-15.js) |
| 16 | 3,240 | 17,771 | 89,997 | [script](../../scripts/ten_visits/three-minimum-16.js) |
| 17 | 4,247 | 21,276 | 72,589 | [script](../../scripts/ten_visits/three-minimum-17.js) |

This leaves at most two shortest labels when the minimum is at most 17. The minimum-18 row is not claimed closed.
