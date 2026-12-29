# Reproducing the scheduling results

Run GNU Make at the repository root. Start with `make check` for an offline regression run in a Git checkout with Python 3.10 or later. Use `make help` to list the targets and `make -n TARGET` to inspect the commands.

## Quick checks

| Target | What it checks |
|---|---|
| `check-2` | Example schedule, proportional blocks, exhaustive small inputs and larger examples against the [solver](2-Visits/scripts/density_schedule.py) and [shorter returns](2-Visits/scripts/shorter_returns.py) |
| `check-3` | [Mixed date splits](3-Visits/scripts/anchors/check_splitting_pairs.py), [two adjacent triple deadlines](3-Visits/notes/anchors/adjacent_triples.md#6-checks), [unrestricted pairs](3-Visits/notes/anchors/late_pairs.md#6-finite-checks), [adjacent triples with singles](3-Visits/notes/anchors/adjacent_singles.md#6-finite-checks), [complete adjacent triples](3-Visits/notes/anchors/adjacent_complete.md#5-checks), [long mixed horizons](3-Visits/notes/anchors/long_horizon.md#finite-checks), [advancing a prefix](3-Visits/notes/anchors/early_grid.md#4-finite-checks), [merging prescribed orders](3-Visits/notes/anchors/word_merge.md#finite-checks), [single-band coverage self-test](3-Visits/scripts/large_minimum/check_single_band_cover.py), [second-minimum construction](3-Visits/notes/fixed_count/second_minimum.md), [extra opening date and scaling checks](3-Visits/notes/fixed_count/extra_opening.md#6-regression-tests), [early third visits and scaling at cost eight](3-Visits/notes/fixed_count/wrapped_rows.md#6-finite-checks), [load from deadlines below the task count](3-Visits/notes/fixed_count/short_load.md#4-finite-checks), [single-long threshold](3-Visits/notes/fixed_count/single_long.md#5-independent-finite-checks), [the $0.998n$ to $1.51n$ band](3-Visits/notes/fixed_count/near_minimum.md#finite-checks), [prefix rounding checks](3-Visits/notes/density_bounds/ten.md#5-regression-tests), [two-chain](3-Visits/notes/binary_bands/one_spare_day.md#5-checks-and-a-failed-simplification) and [horizon cut tests](3-Visits/notes/binary_bands/tight_horizon.md#5-finite-tests), [three-row cut](3-Visits/notes/binary_bands/third_cut.md#5-checks), [six-row cut](3-Visits/notes/binary_bands/six_rows.md#6-checks-and-a-failed-placement), [half-integral exact pairs](3-Visits/notes/anchors/fractional_exact_pairs.md#finite-checks), [target orders](3-Visits/notes/anchors/target_order.md#reproduction), [reservation sums](3-Visits/notes/anchors/reservation_sum.md#finite-checks), [one unordered reservation](3-Visits/notes/anchors/unordered_reservations.md#finite-checks) and [reservation displacement](3-Visits/notes/anchors/latest_reservations.md) checks, [last-visit exchanges](3-Visits/notes/anchors/last_visit_exchange.md#6-finite-checks-and-a-local-obstruction), [second-visit exchanges](3-Visits/notes/anchors/second_visit_exchange.md#4-verification), [mixed calendars](3-Visits/notes/anchors/mixed_horizon.md#4-checks), [extra day](3-Visits/notes/anchors/extra_horizon.md#4-scope-and-replay), [sparse reservations](3-Visits/notes/anchors/sparse_reservations.md#finite-checks), [mixed tail](3-Visits/notes/anchors/mixed_tail.md#checks), [compressed narrow-horizon calendars](3-Visits/notes/anchors/narrow_horizon.md#finite-checks), [unconditional wide-horizon calendars](3-Visits/notes/anchors/wide_horizon.md#8-reproduction), [late-date placement](3-Visits/notes/anchors/late_slots.md#5-checks) and [slow reassignment](3-Visits/notes/anchors/spread_late_slots.md#6-finite-tests), [sparse chains](3-Visits/notes/common_deadline/longest_chains.md), [paths of slower pairs](3-Visits/notes/common_deadline/slow_pairs.md#4-independent-replay-of-the-dates), [one-task reinsertion obstructions](3-Visits/notes/counterexamples/inserting_one_task.md#4-finite-checks), [shifted guards](3-Visits/notes/common_deadline/shifted_guards.md#finite-checks), [simultaneous Hall displacements](3-Visits/notes/common_deadline/outer_horizon.md#7-checks-and-remaining-scope), [middle-row insertion](3-Visits/notes/common_deadline/middle_row.md#4-verification) and [column paths](3-Visits/notes/anchors/longest_columns.md) checks, [prefix scaling reader tests](3-Visits/scripts/density_bounds/check_prefix_scale.py) and short [offset construction and reader checks](3-Visits/notes/anchors/offset_extension.md#5-regression-tests) |
| `check-k` | Rational template checks, the four-task boundary and the [94-visit extension](k-Visits/notes/sharp_threshold/k_visits_94.md) |
| `check-links` | Inline local Markdown links, heading fragments and reachability of tracked Markdown files from [README.md](README.md). Stage new files before checking. External URLs are skipped. |

## Prerequisites

Each target checks its own tools. `make doctor` probes the entire set and exits unsuccessfully if anything is missing, including the optional archive. A missing optional dependency leaves the quick checks available. No target installs software or downloads data.

| Tool or input | Used by | Setup |
|---|---|---|
| Python 3.10+ | Checkers and dependency probes | Set `PYTHON` to a Python executable. Keep assertions enabled. |
| Git | Navigation check | Run in a checkout with the index available. |
| SymPy | `check-2-full` | Use a Python environment containing SymPy, e.g. `make PYTHON=/path/to/venv/bin/python check-2-full`. |
| Node.js 18+ | `check-3-full`, `check-10`, `check-upstream` | Put `node` on PATH. |
| C++17 | `check-columns`, `check-extensions`, `check-cores` | Put `c++` on PATH. These checks compile temporary executables. |
| Boost.Multiprecision | `check-cores` | Install the development headers (`boost` on Arch). For a private copy, set `CPLUS_INCLUDE_PATH` to the directory containing `boost/`. |
| Z3 | `check-columns`, `check-3-full` | The checkers invoke the `z3` executable. |
| Agda and its standard library | `check-agda` | Tested with Agda 2.6.4.1 and standard library 2.0 registered as `standard-library`. The probe imports `Data.Nat.Base`. |
| Upstream ZIP | `check-upstream` | Follow the [pinned download instructions](k-Visits/notes/sharp_threshold/k_visits_44.md#reproduction). Set `UPSTREAM` to the ZIP path. The probe checks for the member and the replays verify its SHA-256. |

## Extended checks

Run `python3 -B 3-Visits/scripts/large_minimum/check_single_band_radius.py` for the [joint single-band radius](3-Visits/notes/large_minimum/single_band_polynomial_radius.md). It compares full lattice counts with the floor identity, checks selected windows and integer slots, and uses `check_slow_shared.py` for integral transfer tests. The endpoint scheduling theorems remain dependencies.

Run `python3 -B 3-Visits/scripts/large_minimum/check_slow_shared.py` to check the [shared radius near integral slow mass](3-Visits/notes/large_minimum/slow_shared_radius.md). The standalone regression counts unit windows and replays compressed integer dates. It does not reprove the endpoint or filling lemmas.

The [positive-offset check through 21 tasks](3-Visits/notes/anchors/offset_finite.md#reproduction) uses a separate C++17 generator and Python integer verifier. It is independent of the ordinary density bounds.

The [three-visit prefix scaling replays](3-Visits/notes/density_bounds/prefix_scale.md#4-computer-assisted-results) run separately from Make. The $19/20$ proof uses the C++17 generator and the Python integer verifier with arguments `38 19 20`. The smaller run with `18 9 10` proves $9/10$. The same tools in [fixed-count mode](3-Visits/notes/fixed_count/box_counts.md#reproduction) verify the stronger count-dependent ceilings with one known exception each.

```sh
make UPSTREAM=/tmp/k-visits-upstream.zip doctor
make UPSTREAM=/tmp/k-visits-upstream.zip check-full
```

`check-full` runs the quick checks, the three project suites and both Agda entry points. Allow time for large enumerations. Choose a smaller target to isolate a certificate or avoid unrelated dependencies.

| Target | Scope beyond the quick checks |
|---|---|
| `check-2-full` | [Six cubic certificates for ordered matching](2-Visits/notes/special_cases/multiplicity_three.md) |
| `check-3-full` | Both second-minimum constructions, the upper-tail construction, fixed counts through nine, minimum five, the common-deadline replays including `check-columns`, and selected [single-band](3-Visits/notes/single_band/README.md) and [sparse-band](3-Visits/notes/sparse_bands/README.md) checks |
| `check-columns` | [Four vacant columns](3-Visits/notes/common_deadline/deficiency_four.md), including the native word generator and both large-width encodings |
| `check-k-full` | All four general-visit targets immediately below |
| `check-upstream` | [44 and above](k-Visits/notes/sharp_threshold/k_visits_44.md) and [34–43](k-Visits/notes/sharp_threshold/k_visits_34.md) using the same archive |
| `check-extensions` | [Bundled certificates](k-Visits/notes/sharp_threshold/README.md) from 30–33 down to 11 |
| `check-10` | [Ten-visit arithmetic and all JavaScript batches](k-Visits/notes/ten_visits/k_visits_10.md#reproduce) |
| `check-cores` | [Local insertion bounds and four native replay ranges](k-Visits/notes/obstruction_cores/local_core_37_42.md#reproduction) for sizes 6–44 |
| `check-agda` | [TwoVisits](2-Visits/agda/TwoVisits.agda) and [KVisits](k-Visits/agda/KVisits.agda) with `--safe --without-K`. The latter takes [two external hypotheses](k-Visits/README.md#agda-theorems). |

The suite covers the listed proofs and regression cases. Exploration scripts, unpublished inputs and the remaining [fixed-minimum search](3-Visits/notes/small_minima/fixed_minimum_replay_status.md) are outside its scope. A successful run leaves the open conjectures unchanged.
