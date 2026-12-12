# 10-Visits: small minimum deadlines at density 53/60

At density at most 53/60, every sorted instance of minimum deadline three has a 10-visit schedule, with the sole exception (3,4,4,20) at equality. The earlier two-threes and (3,4,4) proofs apply. The new (3,4) proof handles the other lists containing a four. The present audit handles one three with no four. Its nine roots are the possible second deadlines 5 through 13. A second deadline at least 14 uses the earlier A** calendar, and a one-label list is immediate. [Earlier branch proof](k_visits_10_base.md) · [New complete (3,4) classification](k_visits_10_small_minima.md#the-complete-34-prefix) · [Sparse A** audit](k_visits_10_small_minima.md#repeated-minimum-four)

## Nine exact roots

| Second deadline | Certificate records |
| --- | ---: |
| 5 | 820 |
| 6 | 34 |
| 7 | 21,113 |
| 8 | 2,308 |
| 9 | 9 |
| 10 | 3,457 |
| 11 | 70 |
| 12 | 5 |
| 13 | 34 |

These roots have 27,850 records. The verifier checks 2,333,400 finite visits, 2,100,060 return gaps, and 445,948 window inequalities. There are 14,956 finite leaves, 33 periodic stream nodes, 3,581 inherited periodic reservation nodes, and 9,280 inherited finite reservation nodes. Every continuation through a node's stream cutoff is checked. Both the periodic and finite inherited-reservation checks charge the exact virtual cost of already fixed unreserved labels and use a certified bound on all later free-slot windows. The method and applicability conditions are detailed in the linked (3,4) proof.

The deterministic script generates candidates and separately verifies each calendar and all threshold arithmetic. The lists projected to density 53/60 are restricted to previously established cases: minimum 2, two threes, repeated minimum four, prefix (3,5,5), prefixes (3,4,e) with 5≤e≤8, or minimum at least 151. The rest uses the known closed guarantee 37/42. The verification of these nine roots has no dependency on the new minimum-three theorem, and the 618-record (3,4) extension does not use the nine roots. [Full no-four verifier](../../scripts/ten_visits/single-three-no-four.js) · [Closed 37/42 backend](https://github.com/tonyfettes/open-problems/blob/1712d873e86c11677c0f59e0885e6ecacb9dde96/k-Visits/notes/k_visits_11.md)

Combined with the earlier minimum-2 result, the putative obstructions below 53/60 now have minimum deadline at least four. The separate repeated-four theorem further excludes a minimum-four obstruction with two fours. Minimums 5 through 150 and the remaining single-four cases are outside this result. The global threshold interval remains [37/42,53/60].

## The complete (3,4) prefix

At density at most 53/60, every sorted instance starting with (3,4) admits ten visits, with the sole exception (3,4,4,20) at equality. In particular, a counterexample below 53/60 cannot start with (3,4). The (3,4,4) family was already settled. Third deadlines 5–8 have previous exact certificates, deadlines 9–21 are closed here, and deadlines at least 22 use the previous periodic head, checked again in the new script. The instance with only (3,4) can be obtained by deletion from the (3,4,9) branch, or by alternating. [Earlier (3,4,4) result](k_visits_10_base.md) · [Earlier small third deadlines](k_visits_10_small_minima.md#earlier-prefix-certificates)

## Preserve the reserved prefix while classifying later deadlines

At a classification node, periodically reserve or finitely schedule only an initial part of the core, retaining the other listed tasks for the shared backend. In a d-day window let f(d) be a lower bound on free dates. For the finite reservation, f(d) is exactly d minus the largest number of occupied dates in such a window. For the periodic reservation, the verifier computes the minimum over all phases and uses f(d+p)=f(d)+g for period p and g vacancies. Both bounds include the initial window. A virtual schedule at deadline f(d) therefore lifts to the physical deadline d.

Project the already listed unreserved tasks and charge their exact virtual density. Use the closed bound S=37/42 for the projected list, or C=53/60 when the projected prefix guarantees an independently closed C branch. The verifier checks the prefix condition explicitly. Its higher-cap cases are minimum two, two threes, two fours at the minimum, (3,5,5), (3,4,e) with 5≤e≤8, or minimum at least 151. The projected list remains sorted when further tasks are appended because f is nondecreasing. None of those higher-cap branches uses the new proof.

Let R be the exact residual raw density after the listed tasks and let L be the virtual density left in the selected backend. Future tasks all have d at least some branching cutoff D, or their next deadline is classified as a separate child. The verifier checks f(d)L≥dR and f(d)≥1 for all d≥D. For a finite head it checks D through max(D,word length) and then the slope of d−B, where B is the number of occupied dates. For a periodic head it checks a complete residue block and the slope over one period. Any finite-leaf record uses padded ten-visit words and the exact sorted-tail lower bound max(last listed deadline,ceil(j/R)). This accounts for all tail cardinalities without assuming that the global 53/60 target holds.

## Exact replay

The 13 new roots take 618 literal certificate records. There are 211 finite word leaves, 303 with an inherited finite reservation, and 104 with an inherited periodic reservation. The checks cover 31,550 finite word visits, 28,395 ordinary return gaps, and 13,442 window inequalities, including the previously known sparse mask check. The largest root is (3,4,13), with 302 records. The static checker has no generation step. [Standalone literal verifier](../../scripts/ten_visits/prefix-three-four.js)

The overall [37/42,53/60] interval still applies. The no-four cases are covered above. The exact closure here does not address single-four cases or minimums between 5 and 150.

## Earlier prefix certificates

At density at most 53/60, every sorted list starting with any of the following prefixes admits 10 visits, independently of the number of tasks.  The sharp global threshold interval remains [37/42,53/60]. [Earlier 10-Visits proof](k_visits_10_base.md)

| Sorted prefix | Exact proof records |
| --- | ---: |
| (3,4,5) | 19 |
| (3,4,6) | 32 |
| (3,4,7) | 38,217 |
| (3,4,8) | 46 |
| (3,5,5) | 8 |

The boundary profile (3,4,5,10) has density exactly 53/60 and is feasible. With letters in deadline order, one word is AABACABCADBACABACABDACBBCBBCDBCCCDDDDDDD. The sorted prefix (3,5,5) covers every way two fives can occur with one three and no four. A third five in that case exceeds the cap.

## Certificate and replay

The checker uses the exact residual density R of each prefix. Its jth unlisted deadline is at least the maximum of the last listed deadline and ceil(j/R). Each node is checked by one of the following methods.

- A finite word visits each listed and auxiliary label exactly ten times. The auxiliary deadlines use the lower bound above. The verifier checks the first date of every remaining ten-day block up to the start of the reciprocal regime. The remainder follows because R≤1/10, so the lower deadline bound advances by at least ten per block.
- A periodic core word passes its cyclic gaps. The verifier checks every residue class for the number of free slots in a window of length d. Starting at the stored D, this free count divided by d suffices to put the remaining density at or below the closed bound 37/42. The inequality stays valid on a residue class because each additional period adds the same number of free dates.
- A finite core word visits each listed task exactly ten times and uses at most B dates in any window. The larger tails map into at least d−B usable dates in each d-day window. The verifier uses the endpoint at D and verifies that the inequality remains valid for larger d.

For each stream node, the code explicitly descends through every admissible next deadline below D. It checks all word gaps, first visits, exact quotas, sorted branching and the absence of extra records. The four smaller prefixes are available as literal words. The whole verifier regenerates the deterministic certificates before checking them. Its generator can propose words and use floating-point cutoffs, but exact rational and physical-date verification decides whether the resulting tree passes. [Closed 37/42 backend](https://github.com/tonyfettes/open-problems/blob/0caaa91a266b93d4bf26f02c6e6f242d25b540ea/k-Visits/notes/k_visits_11.md)

The full run verifies 38,322 nodes, 36,009 finite leaves, eight periodic stream nodes, and 2,305 finite stream nodes. It checks 6,054,020 visits in finite words, 5,448,618 return gaps, and 95 periodic residue inequalities. The maximum listed core length is eight. Many finite words are reused or contain auxiliary labels, so these counters measure verifier work rather than unique input instances. The four small literal certificates cover 105 nodes. [Full standalone deterministic builder and verifier](../../scripts/ten_visits/single-three.js) · [Literal certificates for the four smaller roots](../../scripts/ten_visits/single-three-small.js)

The remaining (3,4) cases are concentrated among third deadlines 9 through 21, given the prior independent sparse-tail cutoff at 22. Most of those cases still need a complete tree. Other single-three classes outside these five prefixes also remain open.

## Repeated minimum four

This closes all instances at the target density cap whose minimum is 4 and occurs at least twice. It adds to the minimum-2, double-three, and exceptional (3,4,4) work already reported. [Prior branch proof](k_visits_10_base.md) · [Exact verifier and all calendar words](../../scripts/ten_visits/minimum-four-repeated.js)

Let C=53/60 and let S=37/42 be the known closed guarantee for ten visits. A repeated calendar with s usable slots in every d-day window, including the initial d-day window, gives virtual deadline s for a task of deadline d. Scheduling a suffix at these virtual deadlines and placing it into the usable dates respects its first wait and its return gaps. A finite head of B used dates removes at most B dates from any window. A periodic head lets the verifier check just one period of residue classes, because the free-slot count increases by exactly one period's free count each time the window length increases by a period. [Pinned 11-Visits theorem used for S](https://github.com/tonyfettes/open-problems/blob/0caaa91a266b93d4bf26f02c6e6f242d25b540ea/k-Visits/notes/k_visits_11.md)

## Three or more fours, and no five

Four fours exceed C. With three fours, reserve three residues modulo four. The remaining budget is 2/15, so every remaining deadline is at least 8. The virtual deadline floor(d/4) gives ratio d/floor(d/4) at most 11/2, and hence virtual density at most 11/15.

With exactly two fours and no five, use the odd dates for the fours, alternating them. The raw tail budget is 23/60 and virtual deadlines are floor(d/2). If there are zero or one sevens, all other tail ratios are at most 9/4, giving at most 69/80 or 1469/1680 respectively, both below S. If there are two sevens, all other deadlines are at least 11 because the remaining density budget is smaller than 1/10. Their ratios are at most 11/5. The virtual density is at most 617/700, which is below C. It has exactly two threes, so the previously proved branch at C applies directly. Three sevens exceed the raw budget.

## A five

Two fives together with two fours exceed C. The only further root is therefore (4,4,5). The supplied exact tree closes all tails from this root in 49 reachable records. It has 44 finite words with padding when needed, four periodic words, and one finite stream. Each core is in sorted deadline order. At a node with residual density R, every continuation starts at max(last deadline, ceil(1/R)) or later, and its jth deadline is at least max(last deadline, ceil(j/R)). Each stream upper branch is verified using a lower bound on the number of usable dates and backend S. Each finite record verifies its actual core and auxiliary dates plus every condition for successive ten-day blocks. If there are fewer actual tasks than padding labels, delete the unused labels before compacting. For a tail beyond the last auxiliary label, block first dates advance by ten and the reciprocal lower bound advances by at least ten. Before the reciprocal bound overtakes the last core deadline, the verifier checks the blocks individually.

The tree has maximum core depth six. The verifier checks 2,930 visits and 2,637 return gaps in its finite records, and checks every edge implied by the density and sortedness bounds. The sole finite stream is the prefix (4,4,5,10,22), with every next deadline ≥53 certified by the occupied-date bound. Empty tails are covered by the chosen core word or the periodic head. A finite 49-record classification therefore accounts for all possible tail lengths, with no cutoff on the number of labels.

## Additional sparse-tail branches

The same exact verifier certifies three periodic heads. A single three followed only by deadlines at least 14 uses A**. A (3,4) prefix followed only by deadlines at least 22 uses A*AB*A*B. A single four followed only by deadlines at least 22 uses A***. Each branch works for arbitrary tail length with residual transformed density at most S.

These branches leave the rest of minimum 3, the single-four cases with second deadline 5–21, and part of the minimum 5–150 range open. They advance the 53/60 target but do not change the global threshold interval.
