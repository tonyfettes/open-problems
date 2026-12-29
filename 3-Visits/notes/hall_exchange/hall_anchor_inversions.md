# Quadratic order violations are necessary in the replicated anchor family

For any integer s≥1 use 4s labels of deadline 9s, s of deadline 10s, and 5s of deadline 11s. The density is ρ=989/990. The compact supported middle domains are [floor(ρd)+1,ceil(2ρd)] for each deadline d, since F(t)=ρt through 22s. Write U=ceil(22ρs). Every middle date is between 8s+1 and U. Let D be the maximum-matching deficiency after fixing distinct supported middles, and let I count pairs where a strictly shorter deadline has a strictly later middle. [Family and original lower bound](hall_anchor_order_obstructions.md)

## Inversions versus deficiency

In the Hall interval [1,U], all 10s middles and all 10s first-job windows lie inside. Also count the third-job windows of the deadline-9s labels whose middles are at most U−9s. If E of the 4s deadline-9s labels have middles after U−9s, this gives E≥24s−U−D.

In [U−18s+1,U], all middles lie inside. Each deadline-9s label contributes one outer job: its third job if the middle is at most U−9s, otherwise its first job. For a label with deadline 10s or 11s, its first job lies inside if its middle is at least U−18s+1 plus its own deadline. Let B be the number of longer labels below those thresholds. The interval then contains at least 20s−B jobs in 18s slots, so B≥2s−D.

An E-short versus B-long pair is an inversion unless the short middle comes first. Every such noninverted pair has both middles in [U−9s+1,U−7s], an interval of 2s dates. If e and b of the two categories lie in this interval, their distinctness implies e+b≤2s, so at most eb≤s² pairs can be noninverted. With x₊=max(0,x), this proves

    I ≥ (24s−U−D)₊ (2s−D)₊ − s².

For D≤1, this is quadratic in s. The leading coefficient in terms of s is 3+44/990. In particular the earlier linear lower bound from adjacent transpositions can be strengthened to a quadratic lower bound even for inversions involving only the shortest group. There are n=10s labels, so no o(n²) inversion allowance can guarantee D≤1 on this family.

## Upper construction with the same order of growth

An interior supported zero-deficiency calendar (the original family witness) gives 10s² inversions immediately by lifting each visit into s consecutive dates. A tighter version uses two base calendars. In deadline order their triples are:

| Group | Six inversions at s=1 | Ten inversions at s=1 |
| --- | --- | --- |
| Four 9s | (1,10,19), (3,12,21), (5,14,23), (7,16,25) | (2,11,20), (4,13,22), (6,15,24), (8,17,26) |
| One 10 | (8,18,28) | (9,19,29) |
| Five 11s | (2,13,24), (4,15,26), (6,17,27), (9,20,30), (11,22,29) | (1,12,23), (3,14,25), (5,16,27), (7,18,28), (10,21,30) |

Let r=22s−U. At each residue j∈[1,s−r] lift the six-inversion calendar by t↦(t−1)s+j. For the other r residues use the interior ten-inversion calendar. Each phase covers its own 30 dates and preserves its first waits and gaps. The only middle reaching coarse time 22 in the six-inversion calendar is clipped at U by the phase choice. Every other middle is inside its support. Same-type phases contribute 6(s−r)² and 10r². The two cross directions contribute 6 and 9 inversions per pair of phases of different types, using the fact that the six-inversion phases precede the interior phases on ties. The complete D=0 schedule therefore has 6s²+3rs+r² inversions.

## Sharper lower bound for completely ordered anchors

If the middles are ordered, let x be the last of the 4s shortest middles. The interval [1,max(U,x+9s)] contains all first jobs, all middle jobs and all 4s shortest third jobs. It gives D≥min(24s−U,15s−x).

Also use [L,U] where L=min(x−10s+1,U−18s+1). Every shortest label contributes one outer job by the earlier cutoff U−9s. Each deadline-10s middle is at least x+1 and each deadline-11s middle is at least x+s+1, so all their first-job windows are in [L,U]. Together with the middles this gives D≥min(x+10s−U,2s). Since 21s≤U≤22s, the two intervals yield D≥ceil((25s−U)/2), asymptotically (748/495)s. This is a lower bound. The original two-hole ordered base matching, with middles 10 through 19, lifts with interior support and gives D≤2s. [Ordered base and independent check](hall_anchor_order_obstructions.md)

The exact replay verifies literal lifted calendars, the Hall inequalities, and the inversion bound on 660 assignments over ten scaling factors up to s=1,000. The results concern the supported-anchor order restriction. The unordered initialization and exchange questions remain open. [Exact replay](../../scripts/hall_exchange/check_scaled_anchor_inversion_bound.js)

## Extension: tighter ordered upper bound for every even scale

Put s=2L, U=ceil(44ρL), r=44L−U. At base scale 2, use ordered middle list
(19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,36,37,38,44).
A partial matching with three missed outer jobs is:
(1,19,26), (2,20,-), (3,21,39), (4,22,40), (5,23,41), (6,24,42), (7,25,43), (9,27,45), (8,28,46), (10,29,47), (11,30,48), (12,31,49), (13,32,50), (14,33,51), (15,34,52), (16,35,53), (17,36,54), (18,37,55), (-,38,56), (-,44,57).
Here d_i is 18 for labels 1–8, 20 for 9–10, 22 for 11–20.

Moving just the last middle from 44 to 43 gives a second pattern with four missed outer jobs:
(1,19,26), (2,20,-), (3,21,39), (4,22,40), (5,23,41), (6,24,42), (7,25,-), (9,27,44), (8,28,45), (10,29,46), (11,30,47), (12,31,48), (13,32,49), (14,33,50), (15,34,51), (16,35,52), (17,36,53), (18,37,54), (-,38,55), (-,43,56).

Blow up each date t to (t−1)L+j. Use the first pattern for j≤L−r and the second for j>L−r. All middle dates except coarse 44 are strictly interior; those using 44 do not exceed U. Relabel copies within each equal-deadline group to sort; group-to-group order never changes. The union partial matching of the separate residue classes has 3L+r unfilled outer jobs, proving D_ordered≤3L+r=(3s/2)+floor(s/45). The lower bound from the lower bound above is ceil((3s+r)/2); these match, for example, at s=2, 4 and 48, and differ asymptotically by s/90. V8 replay over six even scales through 1000 confirmed both literal base deficiencies and the lifted bounds. [Replay](../../scripts/hall_exchange/check_scaled_ordered_anchor_upper.js).
