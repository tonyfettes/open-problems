# Retained-pair exchange: physical Hall cores and defect transport

[One-defect calendars](hall_vacancy_transport.md) · [Minimum tightening](hall_minimum_step.md) · [Canonical Hall cores](hall_deficiency_one.md)

Base: `6b8c0cb57601c566c0501ff16b8ad788c8f14878`. The physical-core frontier, colored-path criterion, and three-pair lower bound below are proved. The monotone-defect escape conjecture is only finite evidence. No change to the general density-one theorem follows.

## 1. The physical Hall core

Let a partial calendar on `E=[1,3n]` contain one extendable pair and n-1 legal triples. Select two dates of each triple, retaining the deficient pair. Call the disjoint reserved pairs `p_i`, the unreserved set `S` (n dates), and the physical extension interval `I_i` the interval in the table of [one-defect calendars](hall_vacancy_transport.md#2-three-operations-and-a-normalization), clipped to E **before** removing the two own reserved dates. Thus the flexible job of i has domain `W_i=I_i intersect S`. The given partial calendar matches n-1 jobs, so if the fixed-pair chart does not have a perfect matching, its deficiency is exactly one.

Let `g(U)=#{i:W_i subset U}-|U|` for U subset S. The intersection K of all maximum witnesses is the unique minimum witness, including K empty if some flexible window is empty. Put `J={i: W_i subset K}`, so `|J|=|K|+1`. Every maximum matching saturates K with J jobs, and every label outside J is matched outside K. The standard alternating reachability argument identifies K as the slots reachable from the unmatched job, and J as the reached jobs (all J jobs can individually be left unmatched). This works for the empty-domain case too.

Define the **physical core** `I=union_{i in J} I_i`. Then

    I is an integer interval,   I intersect S=K,   |I|=|J|-1+|I intersect R|,

where R=E\\S is the set of reservations. In fact J is a minimal deficient job set: a proper subset with positive deficiency would have its neighborhood in K, and either give a smaller witness or have at least |K|+1 jobs. If the physical union were disconnected, the corresponding partition of J would have disjoint flexible neighborhoods; their deficiencies sum to one, so one proper part would be deficient. This is impossible. All slots in K are reached and hence belong to the union of these neighborhoods, giving the identity. When K is empty, J consists of one label and its physical interval is nonempty by extendability.

## 2. Exact frontier for a single retained-date switch

**Theorem.** Fix any deficient chart and any label i outside J. In the current maximum matching, let t be its flexible date and let r be either of its reserved dates. Replace the reservation r by t, so the new unreserved set is `S'=(S minus {t}) union {r}`. Keep the other n-1 reservation pairs unchanged. Then:

* The background of the other n-1 jobs admits a complete matching on S' **if and only if** r belongs to I.
* In this case, either the new chart has a perfect matching, or it has deficiency one and its minimum Hall core includes i. Thus i can be made the deficient label with the new pair (the third old date and t).
* If r does not belong to I, the new chart still has deficiency one and i cannot be its unmatched job in any maximum matching.

**Proof.** Removing i and its matched t leaves a matching of n-2 background jobs into the n-1 old slots S minus {t}. Since i is outside J and t outside K, K still has |K|+1 contained jobs, so the background deficiency is one. Its old minimum core is still K: the old alternating search from the unmatched job reached only the jobs J and slots K, and removing i,t outside them changes none of the reachable edges. Add the new free slot r. If r belongs to I, it is adjacent to some reached job j in J (r was not reserved by j since i differs from j). The alternating path to j, followed by the edge to r, matches all background jobs. If r does not belong to I, the old K still witnesses deficiency one, so no such matching exists. The original partial calendar is also a legal size-(n-1) matching for the switched chart (label i now uses r as its flexible visit). Consequently the chart has deficiency at most one. If the background is complete and the chart is deficient, i is a possible unmatched job and hence belongs to the new core; otherwise i cannot be unmatched. QED.

All operations here can be realized in the three-operation graph of `hall_vacancy_transport.md`: change the chosen pair for free, then use the existing fixed-pair rematching theorem, or follow the augmenting path. In particular, among noncore labels, the ones that can be made deficient by switching their own pair are exactly the owners of reserved dates in I, unless the switch completes the calendar instead. The labels in J can already be made deficient without a pair switch. The theorem does not characterize all other labels that might become deficient after such a switch. This does not claim that the individual steps of the rematching path have monotone deficient deadlines.

For a specific switch, direct completion has an exact further test. Match all n-1 background jobs, and draw directed arcs from an occupied slot s to every slot in its matched job's domain. A slot can be made free iff it reaches the free slot (alternating paths; equivalently use the free-rank test). The new job i completes iff its new domain contains such a slot. This separates opening the old core from meeting the new label's deadline.

**Closed-component necessary condition.** Suppose a closed component of the unrestricted three-operation graph has no completion, and let D be the largest deadline of a label that is deficient anywhere in the component. For every fixed-pair chart of every state in that component, all dates of its physical core I are owned by labels with deadline at most D: the flexible slots in K are owned by J, and every reserved owner outside J can become deficient by the theorem. No date of I is the hole. Hence

    |I| <= 3 N(D)-1,  N(D)=#{i:d_i<=D}.

For a nonconstant density-at-most-one instance, N(D)<=D-1 (equality N(D)=D at density at most one would force exactly D identical deadlines D and no others). Thus `|I|<=3D-4`. In a state with a deficient deadline-D label retaining a legal first pair x<y (x<=D and y-x<=D), its interval contains [1,min(3n,y+D)]. Since this interval cannot contain the hole if it belongs to the core, y+D<3n and `y<=3N(D)-D-1<=2D-4`. Choosing the first two dates of each full label makes all their physical intervals prefixes; a nonprefix core in that chart must consist solely of the deficient job. These are necessary conditions for a hypothetical closed component, not a proof that none exists. In particular a maximal D of 2 is impossible: there is at most one deadline-2 label, and every extension date either is the hole or transfers deficiency to a longer label.

## 3. One-shot completion is a colored augmenting path

For a partial calendar, make a directed graph on dates. The source has arcs to all extension dates of the deficient pair. A date v belonging to a full label i has arcs to every extension date of the pair obtained by removing v from its old triple (omit self loops). The hole is the target; the color of an occupied vertex is its owner. Do not use the deficient label's own reserved dates as internal vertices.

**Lemma.** Some choice of two retained dates per full label from its current triple, keeping both deficient dates, permits a perfect matching iff there is a source-to-hole path with no repeated full-label color. A path of this kind is executed by filling the defect and transferring the hole/defect along the path, changing each full label at most once. Conversely compare such a completed calendar to the old partial calendar: each full label gives at most one directed edge from its removed date to its new date, and the deficient label gives the source edge. All changed dates have indegree and outdegree one except the source and old hole. The source component is a path to the hole, with no color repeated; disjoint cycles can be discarded. QED.

Plain reachability is not sufficient. At density one use d=(2,3,6), rows `(2,6), (1,3,4), (5,7,8)`, hole 9. This is the exceptional initialization of the relaxed calendar `(3,6,9),(1,2,4),(5,7,8)` by moving day 2 to day 3. The uncolored path `4,5,1,7,9` repeats both full-label colors. The deficient pair requires date 4, so it must take that from the second label. After dropping 4, the second label retains (1,3), so its extension dates lie through 6. Excluding the deficient pair (2,6) and the already used label leaves only day 5 of the third label. After dropping 5 from the third label, it retains (7,8), with extension interval [1,6], so the hole 9 cannot finish a distinct-color path. The exact completion search also shows that even allowing one label to lose its old pair is insufficient. Keeping the deficient pair, the full schedule `(2,4,6),(3,5,8),(1,7,9)` breaks the retained pairs of both other labels.

## 4. Three broken pairs are sometimes necessary at any scale

A broken pair means a label retains **fewer than two** of its original partial-calendar dates in a completed calendar. This permits the retained pair to be chosen adaptively, even for the deficient label.

For every n>=4 take the density-at-most-one family

    (n-1, n^(n-2), n+2),
    rho=1-(n-4)/(n(n-1)(n+2)).

Use X for deadline n-1, D for deadline n+2, and B_j for the neutral labels j=2,...,n-1. The relaxed round robin has D at phase 1, B_j at phase j, X at phase n. Tightening X to n-1 invokes the exceptional initialization: move B_(n-1)'s day n-1 to n, leave X with (n-1,2n), and leave 3n free.

The forced-prefix theorem of [one short and one long deadline](../single_band/one_fast_one_slow.md#two-thresholds-and-a-forced-prefix-for-h1) says every complete legal calendar has X=(1,2,n+1), D starting on n+2, and the neutral labels in identical orders in days 3..n and n+3..2n. Consequently X retains fewer than two dates; B_2 has lost both 2 and n+2; D has lost both 1 and n+1. This holds even if equal-deadline neutrals are freely relabeled in the target, since these dates cannot be occupied by any neutral. At least three broken pairs are necessary. They suffice: assign X=(1,2,n+1), D=(n+2,2n+1,2n+2), B_2=(n,2n,3n), and B_j=(j,n+j,2n+j) for 3<=j<=n-1. All dates are distinct and legal, and all other labels keep at least two dates.

Thus a single augmentation retaining all but one or two of the old pairs cannot prove even the tightening-restricted conjecture. This is a bound on simultaneous endpoint changes, not on the number of intermediate switches; nor is it a lower bound growing with n.

## 5. Finite experiments and a narrower conjecture

The checker uses the exact effective profile enumeration of the previous note, with labeled target calendars and symmetry-quotiented source calendars. Capped deadlines represent arbitrarily large actual deadlines. n=4 is restricted to componentwise minimal effective profiles. Compile from the root:

~~~sh
c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/check_hall_retained_dates.cpp -o /tmp/check-retained
/tmp/check-retained 3
/tmp/check-retained 4 minimal
c++ -O3 -std=c++17 3-Visits/scripts/hall_exchange/check_hall_monotone_defect.cpp -o /tmp/check-monotone
/tmp/check-monotone 3
/tmp/check-monotone 4 minimal
~~~

| n | partial states | tightening images | no colored path (all) | no colored path (tightening) | tightening images needing >=2 breaks | needing >=3 breaks |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 372 | 0 | 4 | 0 | 0 | 0 |
| 3 | 181372 | 2131 | 913 | 72 | 18 | 0 |
| 4 minimal | 260254 | 13386 | 23817 | 1491 | 509 | 78 |

The ordinary reachability false positives number 142 and 5098 for n=3 and n=4 minimal. The colored-path criterion is cross-checked with a separate brute completion solver for all n=2 states and every 503rd state at n=3,4. The solver tests broken-pair budgets 1 and 2 for every no-colored-path state. On the same sampled states enumerate every possible chart and compare the physical-core switch criterion against exact background and full matching ranks. The deficient chart counts are 110,433,6948; tested noncore switches 176,1374,33094; of these, 120,638,10836 release the core; 110,521,5660 complete directly. All assertions pass.

**Monotone-defect conjecture (tightening images only).** Restrict the three-operation graph to transfers for which the deadline of the newly deficient label is at least that of the old one. Hole transports and full swaps are unchanged. Reverse BFS gives:

| n | all states not escaping monotonically | tightening images not escaping | max distance among escaping states |
|---|---:|---:|---:|
| 2 | 1 | 0 | 3 |
| 3 | 30 | 0 | 5 |
| 4 minimal | 426 | 0 | 10 |

Every one of the 15,517 genuine tightening images in these runs escapes. This is not true for arbitrary partial calendars: at d=(2,3), rows `(1,2,3),(4,5)`, hole 6, the latter must take a date in [1,3]. No hole transport of the short label or full-label swap exists, so the defect must first move to deadline 2. The tightening restriction is essential in the tested conjecture. No test for arbitrary n or all four-task profiles is claimed. The next goal is to derive a preserved property of tightening images that prevents such late-pair traps, or find a genuine tightening image that fails monotone escape; if monotonicity fails, the physical-core frontier still holds without it.
