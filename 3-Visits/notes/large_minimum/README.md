# The computable cutoff

[3-Visits overview](../../README.md)

Read the cutoff theorem first. The reduction concentrates deadlines, eliminates two populated bands and bounds the remaining exceptions. The [single-band construction](../single_band/README.md) supplies the last coverage argument. The audit discusses a separate bounded-depth approach.

**Density at most one suffices whenever the minimum deadline reaches the computable bound**
$$
 A=\max\{A_{\rm ent},\lceil 100U(B)/99\rceil\},\qquad a_0\le A.
$$
Here $A_{\rm ent}$ is the threshold for reaching one populated band, $B$ bounds the number of tasks outside it, and $U(B)$ comes from a terminating search for a finite cover by scheduling certificates. The reduction preserves at least $99/100$ of the input minimum. The numerical value of $A$ has not been computed. Standalone native box checks exclude minima 6 through 11, and recursive replays together with the native certification of the final 27 profiles of $a=14$ exclude minima through 14 for counterexamples with globally fewest tasks. Any such counterexample must therefore have $15\le a<A$. [Replay status](../small_minima/fixed_minimum_replay_status.md) · [Computable global cutoff](computable_large_minimum.md) · [Finite searches and minima already checked](../small_minima/fixed_minimum_decision.md) · [Qualitative bounded-exception theorem](../single_band/bounded_arbitrary_exceptions.md)

**If counterexamples exist with arbitrarily large minimum deadline, there is a counterexample sequence on which all but $o(N)$ deadlines are $N+o(N)$**, where $N$ is the number of tasks. The error in the surviving group is uniform. The outliers in this one-band case may still grow in number.

To see this, first choose a sequence of counterexamples with $a\to\infty$ and scales $h$ comparable to $a$ such that, apart from $O(\sqrt{a(1+\log a)})$ tasks, **every deadline lies within $O(\sqrt{a(1+\log a)})$ days of $h$ or $2h$**. Either band may be empty. The exceptional tasks have total density $O(\sqrt{(1+\log a)/a})$.

To obtain this sequence, keep each prescribed minimum-deadline cutoff when selecting a counterexample with the fewest tasks. The resulting deadline ratio is bounded by 3300. Logarithmic concentration then gives two or three bands with the width and exceptional count above. In the three-band case the centers may be rounded to $2g,3g,6g$. If both outer counts exceed 2000 times $w+q+1$, where $w$ is the width on either side and $q$ the exceptional count, the instance has a schedule. Otherwise one outer band has only $O(w+q+1)$ tasks. If the first band is small, the remaining centers are $3g,6g$. If the last band is small, include it among the exceptions and apply the two-band theorem at $2g,3g$. It forces one of these two bands also to have only $O(w+q+1)$ tasks. This leaves one center, which can serve as $h$. In each application $g$ is comparable to $a$, every exceptional deadline is at least $a$, and $w+q+1=o(a)$. [Three bands with outliers](../harmonic/three_bands_with_outliers.md) · [Two populated bands in ratio two to three](../two_three/two_three_sublinear_outliers.md)

For this sequence the smaller of the two band counts must be $o(a)$. Otherwise a subsequence would have both counts bounded below by a fixed multiple of $h$, and the remaining $o(h)$ tasks would be schedulable with them by the new theorem. Write $D$ for the center of the larger band and $M$ for its count. All tasks outside it have total density $o(a)/a=o(1)$. Since $D$ is comparable to $a$ and the density tends to one, $M/D=1+o(1)$. Consequently $N=M+o(a)=D+o(D)$, which gives the asserted concentration at the task count. [Two populated bands with sublinear exceptional count](../binary_bands/binary_growing_outliers.md) · [Density shortfall](logarithmic_concentration.md)

The endpoint is rigid even in an exactly aligned two-band calendar. Suppose $m$ tasks have deadlines at most $h$, another $b$ have deadlines at most $2h$, and $2m+b=2h$. By day $2h$ each short task must have received exactly two visits and each long task exactly one. The first $h$ days contain distinct labels. A short task visited twice by $h$ would need its third visit by $2h$, and a long task has only one visit by $2h$. For the label first visited on day $x\le h$, the next visit still owed after day $2h$ is due by day $2h+x$. Induction on $x$ forces that visit to occur exactly on day $2h+x$. In particular each short task has dates $x,h+x,2h+x$.

## Alternative cutoff estimates

[Joint inverse-polynomial radius](single_band_polynomial_radius.md) gives $[10^6(2p+C+1)]^{-1920}$ for the full single-band prefix test, conditional on the fast, integral, endpoint and filling results. A second proof uses a literal slow prefix with exponent 5760. The explicit recursion replaces the single-band radius search without evaluating the global cutoff. [Exact window and transfer checks](../../scripts/large_minimum/check_single_band_radius.py).

[Shared radius at integral slow mass](slow_shared_radius.md) gives $B^{-240}$ whenever the mass is within $B^{-70}$ of an integer, where $B=10^6(n+C+1)$. The proof uses a common phase increment and a separate second-window saving for restored groups. It assumes the ordinary filling and endpoint lemmas. [Exact checks](../../scripts/large_minimum/check_slow_shared.py).

[Separated scales](slow_separated_scales.md) cover every real slow prefix of integral mass, conditionally on the filling and endpoint lemmas. The radius is independent of denominators but can shrink exponentially in the number of occupied scales. [Exact checks](../../scripts/large_minimum/check_slow_scales.py).

[Integral slow mass](slow_integer_radius.md) gives conditional polynomial radii for several slow-only regimes and a bound in the largest individual denominator at rational integral centers. [Exact checks](../../scripts/large_minimum/check_slow_integer.py).

[A polynomial radius for fast and mixed prefixes](polynomial_fast_radius.md) reduces the joint single-band radius problem to slow-only prefixes of length at most the positive-deviation cap. It includes a polynomial grid, an inverse carry estimate and a shifted guard construction. The original cutoff remains the reference.

[Single-band radius without general real QE](single_band_radius_without_qe.md) handles the four finite-profile families with linear program bases, explicit rational grids and the binary integer height bound. Its type-4 construction covers both half-period words and the one-extra-column frame. The result assumes the existing finite-profile and lifting lemmas.

[Binary radius without general real QE](binary_radius_without_qe.md) gives an explicit arithmetic radius for the three original binary tests assuming their finite-support lemmas. It works with the shorter witness recursion. The same note gives a family obstructing direct two- and three-way folds of the slowest tasks.

A [bounded-depth binary note](explicit_binary_cutoff.md) develops a common explicit head-depth bound for the sparse-half, sparse-double and populated-binary coverage tests. The [interface audit and composed bound](explicit_cutoff_audit.md) check the reduction conditional on the existing finite-profile and quantitative lifting theorems. Both the scalar allocation and typed phase-word regressions are reproducible; the numerical global cutoff remains unevaluated.

An [adaptive binary coverage research note](adaptive_binary_cutoff.md) removes the finite slow-chain slack from the exponential depth factor by keeping slow phases fixed as anchors. The sparse tests also admit an amortized bound using the actual reciprocal gain across dyadic heads. Exact-rational phase-word regressions accompany the refinement; the original cutoff and lifting theorems remain the reference results.

A [source-credit populated binary refinement](source_credit_binary.md) reuses the existing integer word construction to absorb a small negative exceptional net surplus when an ordinary endpoint source is available. Its alternative populated coverage branch places the inverse phase margin linearly, rather than inside the thirtieth power, in the size bound. The new dyadic bound retains the old branch; exact-rational budget and phase-word regressions accompany it. This is a conditional refinement, not an evaluated numerical cutoff.

An [adaptive single-band refinement](adaptive_single_cutoff.md) allocates the surplus in each charge group in proportion to its length, replacing the inverse-square budget margin in the strict-word filler by a linear one. It also gives a direct, radius-free amortized cutoff for all-fast clipped profiles of total deficit at most $1-\kappa$ for fixed $\kappa>0$. Both refinements have exact-rational allocation and compressed fixed-slot regressions. The numerical global cutoff remains unevaluated.

A [shorter scale-witness recursion](short_witness_recursion.md) reduces the number of nested radius QE calls for each binary test from 6C+20 to C+2: two near-unit fast witnesses suffice because the large rooted weights cannot consume them. At the single-band entry it reduces 101C+303 calls to 2C+4+ceil(log_4(16(C+2))) by counting carries only between near-unit witnesses. The original slot inventories, lifting hypotheses and physical scale tests remain unchanged. Exact-rational regressions accompany both estimates. The composed global cutoff is still conditional on the reference theorems and numerically unevaluated.

A [bounded-depth single-band note](explicit_single_band_cutoff.md) gives an alternative finite-dimensional QE route to the last coverage cutoff. The interface audit includes exact fixed-slot and compressed integer-date checks. Together the two reductions conditionally remove all increasing-depth coverage searches, without evaluating QE or replacing the reference lifting theorems.

## Reading order

- [A computable upper bound for the large-minimum threshold in 3-Visits](computable_large_minimum.md) · [`check_single_band_cover.py`](../../scripts/large_minimum/check_single_band_cover.py)
- [A logarithmic bound on the spread of deadlines in a counterexample](logarithmic_concentration.md)
- [An effective reduction from arbitrary counterexamples to the single-band entry](general_to_single_band.md)
- [Removing the population ratio from the single-band exception bound](ratio_independent_exception_bound.md)
- [Audit of the bounded-depth cutoff reductions](explicit_cutoff_audit.md) · [`check_binary_phase_certificate.py`](../../scripts/large_minimum/check_binary_phase_certificate.py) · [`check_explicit_single_band.py`](../../scripts/large_minimum/check_explicit_single_band.py)

## Further notes

- [Adaptive binary coverage: anchored spacing and amortized sparse depth](adaptive_binary_cutoff.md) · [`check_adaptive_binary_depth.py`](../../scripts/large_minimum/check_adaptive_binary_depth.py) · [`check_binary_phase_certificate.py`](../../scripts/large_minimum/check_binary_phase_certificate.py)
- [Adaptive single-band coverage: linear filling and a direct small-deficit branch](adaptive_single_cutoff.md) · [`check_adaptive_single_fill.py`](../../scripts/large_minimum/check_adaptive_single_fill.py)
- [A bounded number of exceptions to a harmonic template under global minimality](bounded_template_exceptions.md)
- [Bounded-depth binary return-chain coverage](explicit_binary_cutoff.md) · [`check_binary_depth.py`](../../scripts/large_minimum/check_binary_depth.py) · [`check_binary_phase_certificate.py`](../../scripts/large_minimum/check_binary_phase_certificate.py)
- [A bounded-depth reduction for the single-band cutoff in 3-Visits](explicit_single_band_cutoff.md) · [`check_explicit_single_band.py`](../../scripts/large_minimum/check_explicit_single_band.py)
- [A numerical positive-offset cap for a fixed number of exceptions](finite_exception_cap.md)
- [Effective decision for unit density with a fixed number of exceptional tasks](fixed_exception_count.md)
- [How far can a counterexample lie from two sets of harmonic ratios?](harmonic_concentration.md)
- [Possible limiting ratios for large deadlines](large_period_limits.md)
- [An absolute count outside a harmonic template by sampling tasks](sampling_template_bound.md)
- [Shorter scale-witness recursion for the global 3-Visits cutoff](short_witness_recursion.md) · [`check_short_witness_recursion.py`](../../scripts/large_minimum/check_short_witness_recursion.py)
- [Source-credit populated binary lifting](source_credit_binary.md) · [`check_source_credit.py`](../../scripts/large_minimum/check_source_credit.py)
