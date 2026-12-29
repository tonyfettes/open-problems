# Finite scheduling with two visits

[Proof dependencies](../PROOFS.md#two-visits) · [Reproduction guide](../REPRODUCING.md) · `make check-2` from the repository root

Each task $i$ must be performed exactly twice. Its first visit and the interval between its visits must both be within its integer deadline $d_i$. Every such instance has a schedule when its density satisfies $\rho=\sum_i 1/d_i\le1$. The sum runs over individual tasks, and a deadline may occur any number of times.

## Results

**Density-one theorem.** Partition the reserved days into maximal consecutive blocks. Each block's density bounds its share of all visits required by any given date. At most one block requires rounding its share up. Adding the bounds gives all the calendar constraints and yields a direct polynomial-time schedule construction. The universal threshold of 1 is optimal. [Full proof and eight-task example](density_one.md) · [General solver](scripts/density_schedule.py)

The general theorem and optimality of the threshold are formalized in **Lean 4** (primary, zero dependencies) and in legacy Agda. In Lean 4, [`density_one`](../lean/Pinwheel/TwoVisits/DensityOne.lean) proves `AllPos ds → density ds ≤ 1 → Feasible 2 ds`, and [`UpperBound`](../lean/Pinwheel/TwoVisits/UpperBound.lean) establishes $\theta_2\le1$ via `d + 1` tasks of deadline `d` (`make check-lean`). The legacy Agda formalization ([entry point](agda/TwoVisits.agda) · [definitions](agda/TwoVisits/Model.agda) · [sharpness](agda/TwoVisits/Sharpness.agda)) is retained during migration to Lean 4.

**Shorter returns.** At density at most one the first bound can stay $d_i$ and every return bound can be reduced to $d_i-1$, except when all deadlines equal the task count. A [separate analytic proof](notes/constructions/shorter_returns.md) uses two rates within a block. This strengthening is used in [splitting the mixed three-visit instance](../3-Visits/notes/mixed_horizon/splitting_pairs.md).

**External fixed-count refinement.** Fetik's Theorem B identifies the minimum infeasible density for each $n\ge2$ as $1+1/[n(n-1)]$, with unique endpoint obstruction $(n-1,n,\ldots,n)$ up to relabelling. See [related work](#full-density-one-results) for the source and inspection status. This stronger statement is not part of our current Lean 4 or Agda theorems.

Ordered canonical matching also has a sharp multiplicity bound. If each deadline occurs at most three times, pairing in order gives a schedule at density at most 1. At multiplicity four, some instances require reassigning reserved days. [Multiplicity theorem and counterexample](notes/special_cases/multiplicity_three.md)

## Research notes

- [Constructions and reductions](notes/constructions/README.md)
- [Rounding and exchange obstructions](notes/rounding/README.md)
- [Three deadlines, boundary cases and multiplicities](notes/special_cases/README.md)

[Comparison of special cases and reproduction commands](notes/README.md)

## Related work and other proofs

The density-one theorem is not claimed as a first discovery. The original published lower bound was $\sqrt{2}-1/2$ (Kanellopoulos, Mitropoulos, Pergaminelis and Tolias, [ICALP 2026, Sections 5.2 and 8](https://doi.org/10.4230/LIPIcs.ICALP.2026.122)); their conclusion explicitly raised the possibility that the exact threshold is 1.

### Full density-one results

- **Gabriel Alan Mack, _The 2-Visits density threshold is exactly 1 (Lean-verified)_.** The repository's citation metadata dates the release to 2026-10-12. [Citation DOI](https://doi.org/10.5281/zenodo.23309435) · [v1.2 archive record](https://zenodo.org/records/23320181) · [Pinned proof outline](https://github.com/GabeeeM/two-visits-density-threshold/blob/4b35c3a47d053bc5a6f405c2316c2c2bc5b106c3/PROOF.md) · [Lean proof](https://github.com/GabeeeM/two-visits-density-threshold/blob/4b35c3a47d053bc5a6f405c2316c2c2bc5b106c3/Solution.lean) · [Julia constructor](https://github.com/GabeeeM/two-visits-density-threshold/blob/4b35c3a47d053bc5a6f405c2316c2c2bc5b106c3/reproduce.jl). The theorem `TwoVisits.two_visits_density_threshold` covers arbitrary positive integer deadlines with multiplicities, includes equality at density 1, and proves sharpness. Its proof generalizes the problem to calendars starting at offset $c$, under $\sum_i1/d_i+c/(2d_1)\le1$ and $d_i\ge c+i$ for sorted deadlines. Strong induction splits the instance or reduces it to a core; a two-row chunked-rotation construction then uses reciprocal convexity inequalities and threshold matching (Hall's theorem). This is a different proof from our canonical-reservation and proportional-block construction. The repository discloses Claude assistance. Its README reports a Lean 4/Mathlib check using only the standard axioms; the proof outline and source were inspected for this note, but the Lean build was not independently replayed.
- **Fabian Fetik, _Sharp density thresholds for finite two-visit scheduling_.** [Zenodo DOI 10.5281/zenodo.23089289](https://doi.org/10.5281/zenodo.23089289) (bibliographic link from our [earlier literature survey](../k-Visits/notes/sharp_threshold/finite_threshold_sources.md)). The 22-page v1 manuscript supplied by the repository maintainer was read on 2026-12-12. Theorem A proves feasibility for all densities $\rho\le1$, including equality. Theorem B is stronger: for each fixed $n\ge2$ the minimum infeasible density is exactly $\alpha_n=1+1/[n(n-1)]$, attained uniquely up to relabelling by $B_n=(n-1,n,\ldots,n)$. Every other instance with $\rho\le\alpha_n$ is feasible. The obstruction follows because all first visits must occupy days $1,\ldots,n$, so the sum of the gaps is $n^2$, whereas $\sum_i d_i=n^2-1$. Corollary C gives a constructor using $O(n\log n)$ deadline comparisons, $O(n)$ additional scheduling operations and linear combinatorial storage; exact rational density checking is accounted for separately and has polynomial bit complexity.

  **Proof method (Sections 2–7).** Like our proof, Fetik uses the latest canonical anchors and their maximal consecutive clusters. Unlike our proportional-block construction, he assigns each cluster its own fixed slice of the sorted complementary positions and repairs both the anchor and partner orders locally. Failed clusters reduce to a baseline gap $K$, short deadlines $K-\delta_j$, and long deadlines $K+c_\ell$. An auxiliary calendar packs intervals of nonincreasing lengths $\delta_j$ into columns of nondecreasing capacities $c_\ell$. Raising availability cuts keeps starts $s_j$ and ends $e_j$ ordered and has a telescoping artificial-idle bound. Inserting a short label after $e_j$ long labels in the anchor order and after $s_j=e_j-\delta_j$ in the partner order decreases its gap bound by $\delta_j$; the number of intervals crossing long column $\ell$ bounds the increase in that label's gap by $c_\ell$. An ordered reciprocal inequality (Lemma 4.1, Cauchy, ordered pooling and polynomial inequalities) rules out a late auxiliary completion at density at most one. Sections 8–10 extend this to the fixed-count threshold using the strengthened margin $1+1/(12M)$ for charged prefixes of size $M\ge13$ and four analytic small-prefix patterns for $M\le12$. No quantifier elimination or asymptotic compactness is needed in the manuscript.

  **Inspection status.** The uploaded file `two-visits-v1.pdf` has SHA-256 `290b97f51abc8d689efa5e15a9c25ceee254aa67577766d947560489a4c1fa45` and PDF creation metadata 2026-10-01 (not an independently verified public deposit date). The manuscript discloses ChatGPT/Codex assistance. The theorem statements, construction, sharpness argument and fixed-count extension were inspected; the eight-task word in Section 7.3 was independently checked against its deadlines. The claimed accompanying software was not included in the supplied PDF, and neither a complete independent proof audit nor a formal verification has been performed. Direct Zenodo metadata retrieval and matching of this file to the cited DOI remain unverified. The fixed-count theorem is attributed to Fetik and is not covered by our present Agda density-one theorem.

**Mack v1.2 archive inspection (2026-12-12).** The supplied release archive contains 1,356 lines of `Solution.lean`, pins Lean 4.35.0-rc2, and includes the challenge statement, comparator configuration, proof outline, Julia constructor, and recorded test output. The Git blob hashes of `Solution.lean`, `Challenge.lean`, `CITATION.cff`, `README.md`, `PROOF.md`, and `formalization.yaml` match those at the pinned GitHub commit above. Static inspection found no `sorry`, `admit` tactic, `native_decide`, or custom axiom declaration in `Solution.lean`. The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`. The supplied test log records zero invalid schedules among 5,862,658 bounded exhaustive instances and 593,204 sampled instances satisfying the density bound. The local toolchain was unavailable, so neither the Lean build nor Julia tests were independently replayed. The archive is the same proof source, not an additional discovery. The repository maintainer confirmed on 2026-12-12 that the supplied `two-visits-density-threshold-v1.2.zip` was downloaded from [Zenodo record 23320181](https://zenodo.org/records/23320181). The archive's internal citation metadata gives DOI `10.5281/zenodo.23309435`; the six matching Git blob hashes identify its contents with Mack's pinned GitHub proof. Both references therefore point to the same proof for purposes of this survey. Direct retrieval of the Zenodo and DataCite metadata for record 23320181 was unavailable, so its formal version/concept DOI relationship and deposit date are not independently verified.

The companion [MoonBit implementation](https://github.com/tonyfettes/two-visits) verifies the executable proportional-block scheduler, including exact arithmetic and its arithmetic-operation bound. It is a further formalization of this repository's construction, not a separate mathematical discovery.

The [three-visit fixed-count note](../3-Visits/notes/fixed_count/fixed_count_threshold.md) compares Fetik's auxiliary calendar with our earlier deficit-packing and local insertion proofs. It proves a different all-size obstruction family for three visits, with density $1+2/(n^3-n)$ for $n\ge3$, and a matching lower bound in two restricted regimes. In particular, Fetik's two-visit fixed-count formula does not extend unchanged to three visits.

### Partial results and other approaches

- [FanShuwi, *Finite pinwheel scheduling*](https://github.com/FanShuwi/finite-pinwheel-scheduling): the archive currently reports a general lower bound of 0.93, a density-one result for at most five distinct deadlines with arbitrary multiplicities, and a fixed-support large-multiplicity result. The archive explicitly leaves unrestricted density one open within its own notes. These are relevant partial results, not another general proof of threshold 1.
- [AMD-Aljohani, *Finite pinwheel scheduling with bounded cut surplus*](https://github.com/AMD-Aljohani/finite-pinwheel-cut-surplus): the public artifact describes an exact decision algorithm and tests, not a general density-one theorem; the manuscript is not included in that archive.

Search updated 2026-12-12: GitHub repository and code searches (including `two-visits-density`, `two visits pinwheel`, `two_visits_density`, and `2-Visits density`), public literature search, and attempts to resolve the Zenodo and DataCite records. This list is provisional: separate proof sources are distinguished from partial results and unresolved records; neither chronological priority nor completeness of the literature search is asserted.

## Reproduction

The Agda proof uses Agda 2.6.4.1 and standard library 2.0. Register the standard library as `standard-library` and run the following command from `2-Visits/` to check both theorems and their dependencies.

~~~sh
agda --safe --without-K -l standard-library -i agda agda/TwoVisits.agda
~~~

The general solver requires Python 3.10 or later and uses only the standard library. The commands below generate the daily sequence of task IDs (starting at 0) for the eight-task example and then check the block inequalities and the full solver. The third command uses SymPy to expand the six polynomial certificates in the multiplicity theorem for ordered matching.

~~~sh
python3 -B scripts/density_schedule.py 6 6 9 9 9 9 9 9
python3 -B scripts/check_proportional_blocks.py --solver
uv run --no-project --with sympy python -B scripts/check_multiplicity_three.py
~~~

The [research notes](notes/README.md) cover the alternating-cycle proof for three deadlines, maximum flow and date exchanges, early enumeration results, and commands to reproduce them.
