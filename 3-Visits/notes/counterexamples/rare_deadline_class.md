# A unit-density counterexample must contain a rare deadline class at large scales

Let $a$ be the minimum deadline and $m_d$ the number of tasks with deadline $d$. Minima over classes use only those with $m_d>0$.

**Theorem 1.** Fix $\sigma>0$. If every class contributes density $m_d/d\ge\sigma$, then every instance of density at most 1 with sufficiently large $a$ has a 3-Visits schedule. Neither a bounded deadline ratio nor a minimum separation between distinct deadlines is required. Thus along any sequence of unit-density counterexamples with $a\to\infty$, we have $\min_d m_d/d\to0$.

**Proof.** The number of classes satisfies $q\le1/\sigma$. The [preceding concentration and construction results](separated_deadlines.md) restrict all sufficiently large potential counterexamples to within $O_\sigma(1)$ days of two centers $2g,3g$, both occupied. We may take $g$ integral since rounding the scale adds only a constant to the width. Each group has at least $\sigma a$ tasks. The [six-row construction allowing both groups to vary](../two_three/two_three_frame.md) schedules these instances for sufficiently large $a$. All size requirements come from explicit finite inequalities, so the cutoff is computable.

**Theorem 2.** For every fixed positive rational $\sigma$ the unit-density conjecture for this subclass is decidable **at all scales**.

Choose a counterexample with the fewest tasks and write its distinct deadlines as $d_1<\cdots<d_q$. If two adjacent classes satisfy $D=d_{j+1}\ge3d_j$, suppose the first $j$ classes have $i$ tasks of density $r$. Then $i\le d_j r$ and hence $Dr\ge3i$. The nonempty suffix implies $r<1$, thus $D>3i$. Use the first $3i$ days for the prefix and uniformly tighten suffix deadlines to $d-3i$. The suffix density is at most
$$
 (1-r)D/(D-3i)\le1 .
$$
Both parts retain whole deadline classes and tightening the suffix increases each class's density contribution. Both parts stay in the subclass and have fewer tasks, so both have schedules. Concatenating gives a contradiction. Thus a minimal counterexample satisfies $d_q\le3^{q-1}a$. Theorem 1 bounds $a$, we have $q\le1/\sigma$, and the number of tasks satisfies $n\le d_q$. It suffices to enumerate bounded positive integer inputs and check their visit words exactly. This general finite enumeration has not been carried out here.

## A multiplicity estimate without a per-class density bound

**Theorem 3.** Fix $B\ge1$. Every unit-density counterexample with $d_{\max}\le Ba$ has a deadline class of multiplicity
$$
 m_*:=\min_d m_d\le C_B(qa)^{2/3},
$$
where $C_B$ depends only on $B$. In particular every such counterexample has $m_*\le C'_B a^{4/5}$. For a counterexample with the fewest tasks to the full conjecture one can take $B=42$. [Minimal-counterexample span bound](minimal_counterexample.md)

By [daily quota rounding and its dual](../anchors/quota_rounding.md), a counterexample admits day prices with nonnegative class deficits $b_d$ satisfying
$$
 \sum_d (m_d/d)b_d<4q/(3a),\qquad
 b_d\le4Bq/(3m_*) .
$$
Suppose instead $m_*>C_B(qa)^{2/3}$. Since $q\le n\le Ba$, we have $q/m_*=O_B(1/C_B)$, so all deficits can be made smaller than the absolute threshold in the [finite ratio stability lemma](../large_minimum/harmonic_concentration.md#ratios-between-two-deadlines-with-small-deficits). We may take $a$ sufficiently large, since bounded $a$ can be handled by increasing $C_B$. Apply the lemma directly on actual days to the minimum deadline $a$ and every other deadline. Every $d$ is within $O_B(qa/m_*)$ days of the corresponding position in either $a\{1,2\}$ or $a\{1,3/2,3\}$, with one template for the entire instance. Rounding the central scale to an integer gives a common width of
$$
 w\le c_B(1+qa/m_*).
$$
With one center, if $a<n$ then $a<n\le d_{\max}$, so all deadlines are within $O(w)$ of $n$. Since $n\ge m_*$ and $m_*\gg_B w$, apply the [single-group construction](../single_band/single_cluster_frame.md). If $n\le a$ use round robin directly.

Each occupied center has at least $m_*$ tasks. Choosing $C_B$ large gives $m_*\ge C(w+1)^2$, with $C$ as large as the absolute constants in the constructions below require. This follows from $m_*^3>C_B^3(qa)^2$. Also $a\ge m_*/B$, so we can ensure $a\ge C'(w+1)^2$. The constructions for [double deadlines](../binary_bands/binary_bands.md), [deadlines in ratio two to three](../two_three/two_three_frame.md), and [both the shortest and triple-length extremes](../harmonic/fully_perturbed_tiers.md) cover all occupied subsets of the two templates. Each produces a schedule, proving the first bound.

Finally $q m_*\le n\le Ba$ gives $m_*\le C_B(Ba^2/m_*)^{2/3}$, yielding the second bound.
