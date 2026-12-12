# 10-Visits: partial results at density 53/60

The global density threshold is still in **[37/42, 53/60]**. The lower bound is closed: truncate the [11-visit theorem](../sharp_threshold/k_visits_11.md) and schedule its equality exception (3,4,4,21) for ten visits. The known obstruction (3,4,4,20) has density exactly 53/60 and cannot make ten visits. The work below does not yet prove sufficiency for all strictly smaller densities.

## Pointwise results at the target density

For any finite number of labels and density at most 53/60:

- **Minimum 2:** all lists are feasible.
- **Minimum 3:** all lists are feasible except (3,4,4,20) at equality.
- **Minimum 4 appearing at least twice:** all lists are feasible.
- **Minimum at least 151:** all lists are feasible, even for arbitrary finite quota.

The [base constructions](k_visits_10_base.md) prove the minimum-2 and large-minimum cases, and give the two-three and (3,4,4) arguments. The [small-minimum certificates](k_visits_10_small_minima.md) cover the remaining minimum-3 and repeated-four cases. Their use of the higher cap invokes only already certified prefixes; the generic backend remains 37/42.

## Pointwise multiplicity filter

If the minimum `a` occurs `t` times, reserve those labels on a balanced set of residues modulo `a`. The free-window lower bound is `v(d)=floor((a-t)d/a)`. The tail, of density at most `53/60-t/a`, fits the known 37/42 backend whenever `(53/60-t/a)d <= (37/42)v(d)` for every `d>=a+1`. Check the first `a` residue representatives and the increments after adding `a`. The [integer grid](../../scripts/ten_visits/balanced_pointwise.js) checks all 9,923 feasible pairs for `5<=a<=150`: 8,855 pass, including every pair with `t>=10`. This is a pointwise test, unlike the following restrictions.

## Restrictions on a globally fewest-task strict counterexample

Choose a counterexample of globally fewest tasks **among instances of density strictly below 53/60**, if any exist.

- The minimum lies in 4–150 and occurs at most four times. It occurs at most three times if the minimum is at most 52, and at most twice if it is at most 17.
- If the minimum is 4, it is unique and the second deadline is in {5,6,7,8,9,10,11,13,14}.
- For sorted deadlines `d_i` with prefix density `R_i`, every nontrivial split satisfies `d_(i+1) R_i < 10i (53/60)`. This gives an explicit but large finite domain, not an exhaustive global check.

See the [strict reductions](k_visits_10_strict.md) and the [multiplicity trees](k_visits_10_multiplicity.md). These rules do not exclude arbitrary nonminimal obstructions or any additional equality case.

## Reproduce

The JavaScript entry points select the cases to replay and retain their own expected totals where available. The [multiplicity checker](../../scripts/ten_visits/verify-rows.cjs) handles the three- through six-copy batches. The six-copy search and five-copy minima 6–50 check individual dates and multiplicities. For five copies, minima 51–61 group tail multiplicities and minima 62–66 also group the third and fourth deadlines. The remaining batches use stronger paired cutoffs. These distinctions preserve the counts in the [multiplicity proof](k_visits_10_multiplicity.md). The [minimum-four checker](../../scripts/ten_visits/verify-min4.cjs) replays the two strict batches with different root sets. Keep the shared modules beside the entry points.

Run the certificate checks with Node.js and the endpoint regression with Python 3 from the repository root.

```sh
python3 -B k-Visits/scripts/ten_visits/partial.py
for f in k-Visits/scripts/ten_visits/*.js; do node "$f" || exit; done
```

The larger rows regenerate their certificates and can take several minutes. Counts in the notes measure proof work, not distinct complete instances. These certificates are separate from the Agda theorem for k>=94.
