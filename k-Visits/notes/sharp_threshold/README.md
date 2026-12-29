# Sharp thresholds from eleven visits onward

[k-Visits overview](../../README.md)

Read from 11 upward to trace the dependencies. For verification, start with the proof for $k\ge44$, extend it to 34–43, then 30–33, then 16–29 and finally each quota down to 11. The legacy [Agda proof](../../agda/KVisits.agda) covers the overlapping range $k\ge94$ under the hypotheses in the [project overview](../../README.md#formalizations).

## Reproducing the extensions

For quotas 11–13 the [minimum-five checker](../../scripts/sharp_threshold/minimum_five_prefixes.py) shares the periodic crossing tests and absorption trees. The quota-specific scripts supply finite witnesses or the extra eight-task check. For a single task of deadline three, the [twelve-visit checker](../../scripts/sharp_threshold/verify_k_visits_12_three.py) applies its corrections to the thirteen-visit records. The [eleven-visit checker](../../scripts/sharp_threshold/verify_k_visits_11_three.py) inherits that corrected layer before applying its own corrections.

First follow the [44-visit replay](k_visits_44.md#reproduction) and the [34-visit replay](k_visits_34.md#reproduction). Then run the following commands from the repository root. The eleven-, twelve-, and thirteen-visit checkers use a C++17 compiler available as `c++` for their nine-period coverage checks.

```sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_30.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_below_30.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_15.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_14.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_13.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_12.py
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_11.py
```

## Reading order

- [The exact threshold for eleven visits](k_visits_11.md) · [`verify_k_visits_11.py`](../../scripts/sharp_threshold/verify_k_visits_11.py)
- [The exact threshold for twelve visits](k_visits_12.md) · [`verify_k_visits_12.py`](../../scripts/sharp_threshold/verify_k_visits_12.py)
- [The exact threshold for thirteen visits](k_visits_13.md) · [`verify_k_visits_13.py`](../../scripts/sharp_threshold/verify_k_visits_13.py)
- [The exact threshold for 14 visits](k_visits_14.md) · [`verify_k_visits_14.py`](../../scripts/sharp_threshold/verify_k_visits_14.py) · [`verify_k_visits_sharp.py`](../../scripts/sharp_threshold/verify_k_visits_sharp.py)
- [The exact threshold for 15 visits](k_visits_15.md) · [`verify_k_visits_15.py`](../../scripts/sharp_threshold/verify_k_visits_15.py)
- [The exact threshold for k ≥ 16](k_visits_below_30.md) · [`verify_k_visits_30.py`](../../scripts/sharp_threshold/verify_k_visits_30.py) · [`verify_k_visits_below_30.py`](../../scripts/sharp_threshold/verify_k_visits_below_30.py)
- [The exact threshold for k ≥ 30](k_visits_30.md) · [`verify_k_visits_30.py`](../../scripts/sharp_threshold/verify_k_visits_30.py)
- [The exact threshold for k ≥ 34](k_visits_34.md) · [`verify_k_visits_34.mjs`](../../scripts/sharp_threshold/verify_k_visits_34.mjs)
- [The exact threshold for k ≥ 44](k_visits_44.md) · [`verify_k_visits_44.py`](../../scripts/sharp_threshold/verify_k_visits_44.py)
- [Extending the exact threshold to $k\ge94$](k_visits_94.md) · [`verify_k_visits_94.py`](../../scripts/sharp_threshold/verify_k_visits_94.py)
- [The exact density threshold for sufficiently large $k$](k_visits_sharp.md) · [`verify_k_visits_sharp.py`](../../scripts/sharp_threshold/verify_k_visits_sharp.py) · [`verify_k_visits_theta.py`](../../scripts/sharp_threshold/verify_k_visits_theta.py)
- [The exact asymptotic order of the $k$-Visits density threshold, $\theta_k = \frac{5}{6} + \Theta\!\left(\frac{1}{k}\right)$](k_visits_theta.md) · [`verify_k_visits_theta.py`](../../scripts/sharp_threshold/verify_k_visits_theta.py)
- [External proofs of density thresholds for finite k-Visits](finite_threshold_sources.md)
