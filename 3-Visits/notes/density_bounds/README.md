# Universal density bounds

[3-Visits overview](../../README.md)

**The inclusive three-visit bound is $19/20$.** The [prefix scaling theorem](prefix_scale.md) uses exact certificates for at most 38 tasks. A shorter check through 18 tasks proves $9/10$. The [eleven-visit theorem](../../../k-Visits/notes/sharp_threshold/k_visits_11.md) gives the independent bound $37/42$ by truncation.

[Early third visits](../fixed_count/wrapped_rows.md) give $\rho+8/a\le1$ for arbitrary deadline lists and density one if $4d_n\le5a+3$, where $a$ is the minimum deadline. [Constructor and checks](../../scripts/fixed_count/check_wrapped_rows.py)

[Prefix rounding](ten.md) gives the closed bound $1-10/a$ for minimum deadline $a$. [An extra opening visit](../fixed_count/extra_opening.md) gives density one if the ratio of the largest to smallest deadline is at most $6/5$. [Constructor and checks](../../scripts/fixed_count/check_extra_opening.py)

**Every instance of density at most $13/15\approx0.86667$ is feasible.** At minimum deadline at most 4, the small-minimum results apply up to density 1; at minimum deadline at least 5, Arisan's perpetual theorem applies and the first three visits per task can be compacted into a finite schedule. [Proof of the $13/15$ guarantee](density_13_15.md) · [Independent span argument and $0.8502$ bound](three_date_span.md)

The [research overview](three_visits.md) collects earlier finite enumerations, more feasible subclasses, and counterexamples for four visits.

## Reading order

- [Prefix scaling and the universal guarantee](prefix_scale.md) · [Generator](../../scripts/density_bounds/generate_prefix_scale.cpp) · [Verifier](../../scripts/density_bounds/verify_prefix_scale.py) · [Tests and lift](../../scripts/density_bounds/check_prefix_scale.py)

- [Prefix rounding at a cost of ten](ten.md) · [Constructor](../../scripts/density_bounds/check_ten.py)
- [Scaling consecutive bands](scaled_bands.md) · [Constructor](../../scripts/density_bounds/check_scaled_bands.py)
- [Scheduling gain from variation and a linear multiplicity bound](band_gain.md) · [Constructor](../../scripts/density_bounds/check_band_gain.py)
- [A universal density guarantee of 13/15 for 3-Visits](density_13_15.md)
- [A shorter deadline span for a minimal three-visit counterexample](three_date_span.md)
- [Distinct deadlines up to density $\log(71/25)$ and a condition for repeated deadlines](distinct_returns.md) · [Checker](../../scripts/density_bounds/check_distinct_returns.py)
- [Sharp threshold $2/\sqrt3-1/3$ for prescribed ordered reservations](ordered_returns.md) · [Checker](../../scripts/density_bounds/check_ordered_returns.py)
- [An explicit density guarantee for distinct deadlines](distinct_anchors.md)
- [Towards a 9/10 density guarantee for 3-Visits](density_09_reduction.md) · [Scripts](../../scripts/anchors/) · [Scripts](../../scripts/density_bounds/)
- [Initial results for 3-Visits and higher $k$-Visits](three_visits.md) · [Scripts](../../scripts/calendars/) · [Scripts](../../scripts/search/)
