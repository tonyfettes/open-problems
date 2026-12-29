# External results relevant to three visits

Search snapshot, 30 December 2026 · [Project status](../README.md) · [Earlier finite-threshold survey](../../k-Visits/notes/sharp_threshold/finite_threshold_sources.md)

The model here requires exactly three visits per label, first date and both gaps at most the label's deadline, and no terminal constraint. I found no external proof or counterexample for the unrestricted density-one claim, and no stronger external universal guarantee than the repository's [inclusive 19/20](density_bounds/prefix_scale.md). This is a search result, not a priority claim.

## A new complexity result and its density

The [SODA paper](https://arxiv.org/abs/2507.11681) introduces the finite model. The [ICALP paper](https://doi.org/10.4230/LIPIcs.ICALP.2026.122) discusses hardness for distinct deadlines in Conjecture 62 and separates this from the density question. Its [arXiv version](https://arxiv.org/abs/2604.16030) also treats the mixed one/two-visit model and the limiting threshold.

Yuanhongde Wang's December preprint [Three Visits with Distinct Deadlines Are Strongly NP-Complete](https://github.com/zianyan233/three-visits-distinct-deadlines/tree/0be55d9cec1e7b9ed20f0199a97276ad8ed8ed57) claims the conjecture, even with $222N/1472<d<2N$. [Author-linked DOI](https://doi.org/10.5281/zenodo.25132530). I inspected the [construction](https://github.com/zianyan233/three-visits-distinct-deadlines/blob/0be55d9cec1e7b9ed20f0199a97276ad8ed8ed57/paper/main.tex), [Lean theorem statement](https://github.com/zianyan233/three-visits-distinct-deadlines/blob/0be55d9cec1e7b9ed20f0199a97276ad8ed8ed57/lean/PinReduction.lean) and [verification scope](https://github.com/zianyan233/three-visits-distinct-deadlines/blob/0be55d9cec1e7b9ed20f0199a97276ad8ed8ed57/verification/REVIEW.md). The formal statement relates balanced numerical matching to schedule feasibility and bounds the output. Source hardness, encoding complexity and NP membership are separate paper arguments. No independent Lean rebuild or full proof audit here.

**Density check derived here.** The reduction outputs $N=1472L$ tasks. Dropping the entire $X$ group already gives the following lower bound. Counts and maximum deadlines are in units of $L$.

| Group | Count | Upper bound on deadline |
|---|---:|---:|
| P | 218 | 440 |
| E | 198 | 858 |
| F | 96 | 960 |
| J | 372 | 1356 |
| T | 582 | 2880 |

Thus every output, including a yes instance, has
$$
 \rho\ge\frac{218}{440}+\frac{198}{858}+\frac{96}{960}
 +\frac{372}{1356}+\frac{582}{2880}>1.30.
$$
This explains directly why the reduction is compatible with [our distinct-deadline sufficient condition](density_bounds/distinct_returns.md). It does not witness hardness near density one. A potentially useful part of the proof is the use of saturated prefixes to force selected visits, followed by a sum equality to recover a matching. For our [tight horizons](binary_bands/tight_horizon.md), the relevant question is how much freedom remains with a small positive prefix slack.

The [companion manuscript](https://github.com/zianyan233/fixed-visits-distinct-deadlines/tree/5278894dd105c6c5e1d2c97439a187346abc6b53) ([DOI](https://doi.org/10.5281/zenodo.25132532)) claims analogous hardness for every fixed $k\ge4$. The [Reduction Zoo campaign](https://github.com/reduction-zoo/three-visits-scheduling/tree/2883dbad6ffdc1c1d1b0efba12e558f74b837f73) asks for a particular two-to-three reduction with solution recovery. Wang's source problem is different. The campaign README makes no solution claim.

## Density and constructions

- **Direct three-visit result.** Lishuo Guo, [The Asymptotic Density Threshold of Finite Pinwheel Scheduling](https://doi.org/10.5281/zenodo.24621183), Theorem 6.3, gives the inclusive $17/20$ bound according to the [earlier repository audit](../../k-Visits/notes/sharp_threshold/finite_threshold_sources.md). That audit records a replay of 568 prefixes, including 191 supplied schedules. This update relies on that audit. [Wu and Peng, reference 4](https://hexagonmath.org/2612.00093v2) corroborates the bibliographic link.
- **Large quotas.** [FanShuwi](https://github.com/FanShuwi/finite-pinwheel-scheduling/tree/1f9ba6a0352b227e66c3655b76b386a8d651dead) gives exact thresholds from 76 visits. Truncation gives a lower bound at three visits, but failure at a larger quota need not persist at three. Compare [the repository's result from 11 visits](../../k-Visits/README.md).
- **Two visits.** [Fetik's manuscript and materials](https://github.com/fabianfetik/math/tree/f4531932c07727d04153f9e19fe8ddd546db44e1/two-visits) and [a Lean project](https://github.com/GabeeeM/two-visits-density-threshold/tree/4b35c3a47d053bc5a6f405c2316c2c2bc5b106c3) address density one. See the [existing comparison](../../2-Visits/README.md#full-density-one-results) and [fixed-count differences](fixed_count/fixed_count_threshold.md). [Bounded cut surplus](https://github.com/AMD-Aljohani/finite-pinwheel-cut-surplus/tree/5803dac71bdf6e9b065236c76eaf92fb9c61bd65) supplies two-visit and position-matching DP experiments. A three-visit adaptation would need to distinguish pending second and third visits.
- **Different constraints.** [Perpetual pinwheel scheduling](https://arxiv.org/abs/2606.27104) yields sufficient schedules by truncation. [Finite pinwheel covering](https://arxiv.org/abs/2607.28574) instead imposes minimum separations. Moniz's [round obstructions](https://github.com/mikesupo/pinwheel-rounds/tree/3336e88674d1ffc4995b20391b06a930c6fe5c72) and [four-visit census](https://github.com/mikesupo/pinwheel-four-visits/tree/5b4b9cdc24a002504aa9f1193d7093d3cc422abc) are in that covering model. They do not refute any of our row constructions.

## Search scope and access

GitHub repository and README queries included “finite pinwheel”, “k-visits” with “pinwheel”, “three visits” with “deadlines”, and “finite quota”. Public web and arXiv searches used these terms, names, manuscript titles and “density threshold”. Direct Zenodo record retrieval failed for 25132530, 25132532, 24621183, 23309435, 23320181 and 25315527. The DOI links above come from author repositories, bibliographies or the prior audit. No fresh verification of those deposits or their latest versions is implied.

Publicly indexed discussions were checked on MathOverflow, Math Stack Exchange, Reddit, Hacker News, X, Bluesky, Mathstodon, Zhihu and LinkedIn. [MathOverflow's sequence question](https://mathoverflow.net/questions/264961/sequence-with-upper-bounded-distance-between-same-element) concerns infinite schedules with a gap convention shifted by one. [Mishra's announcement](https://www.linkedin.com/posts/ahan-mishra_np-hardness-and-a-ptas-for-the-pinwheel-problem-activity-7480301328309784576-bWew) concerns the perpetual problem. Neither establishes a finite three-visit density theorem. Public indexing misses private, blocked and unindexed discussions.
