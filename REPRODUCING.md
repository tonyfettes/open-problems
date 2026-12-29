# Reproducing the scheduling results

Run GNU Make at the repository root. Start with `make check` for an offline Python/Git regression run, and `make check-lean` to verify all Lean 4 proofs. Use `make help` to list targets and `make -n TARGET` to inspect commands.

## Quick and formal checks

| Target | What it checks |
|---|---|
| `check-links` | Inline local Markdown links, heading fragments, and reachability of all tracked Markdown files from [README.md](README.md). Stage new files before checking. External URLs are skipped. |
| `check-lean` | Builds the zero-dependency [Lean 4 library](lean/README.md) (`cd lean && lake build`) and runs [lint.py](lean/scripts/lint.py) to enforce zero `sorry`, axioms, or search tactics. |
| `check-pinwheel` | Compiles [Pinwheel/check_idle.cpp](Pinwheel/check_idle.cpp) and replays the confirmed perpetual counterexamples for minima 6–8 plus the `(2,4,8)` control. |
| `check-2` | Example schedule, proportional blocks, exhaustive small inputs, and larger examples against the [2-Visits solver](2-Visits/scripts/density_schedule.py) and [shorter returns](2-Visits/scripts/shorter_returns.py). |
| `check-3` | Offline Python regression suite for 3-Visits (broken down by topic below). |
| `check-k` | Rational template checks, the four-task boundary, and the [94-visit extension](k-Visits/notes/sharp_threshold/k_visits_94.md). |

### Scope of `make check-3`

| Topic directory | Verified results |
|---|---|
| [`mixed_horizon`](3-Visits/notes/mixed_horizon/README.md) | [Last-visit](3-Visits/notes/mixed_horizon/last_visit_exchange.md#6-finite-checks-and-a-local-obstruction) and [second-visit](3-Visits/notes/mixed_horizon/second_visit_exchange.md#4-verification) exchanges, [mixed horizon](3-Visits/notes/mixed_horizon/mixed_horizon.md#4-checks), [extra day](3-Visits/notes/mixed_horizon/extra_horizon.md#4-scope-and-replay), [two–four extra days](3-Visits/notes/mixed_horizon/four_extra_days.md), [slack chains](3-Visits/notes/mixed_horizon/slack_chains.md), [vacancy paths](3-Visits/notes/mixed_horizon/vacancy_paths.md), [wide rows](3-Visits/notes/mixed_horizon/wide_rows.md), [wide horizon](3-Visits/notes/mixed_horizon/wide_horizon.md#8-reproduction) (under audit), [mixed tail](3-Visits/notes/mixed_horizon/mixed_tail.md#checks), [narrow horizon](3-Visits/notes/mixed_horizon/narrow_horizon.md#finite-checks), [splitting pairs](3-Visits/notes/mixed_horizon/splitting_pairs.md), [adjacent triples](3-Visits/notes/mixed_horizon/adjacent_complete.md#5-checks) (and earlier stages), [long horizon](3-Visits/notes/mixed_horizon/long_horizon.md#finite-checks), [early grid](3-Visits/notes/mixed_horizon/early_grid.md#4-finite-checks), [word merge](3-Visits/notes/mixed_horizon/word_merge.md#finite-checks), [moving pair slots](3-Visits/notes/mixed_horizon/moving_pair_slots.md), [sparse](3-Visits/notes/mixed_horizon/sparse_reservations.md#finite-checks)/[unordered](3-Visits/notes/mixed_horizon/unordered_reservations.md#finite-checks)/[sum](3-Visits/notes/mixed_horizon/reservation_sum.md#finite-checks) reservations, and [late slots](3-Visits/notes/mixed_horizon/spread_late_slots.md#6-finite-tests). |
| [`common_deadline`](3-Visits/notes/common_deadline/README.md) | [Longest chains](3-Visits/notes/common_deadline/longest_chains.md), [slow pairs](3-Visits/notes/common_deadline/slow_pairs.md#4-independent-replay-of-the-dates), [middle row](3-Visits/notes/common_deadline/middle_row.md#4-verification), [outer horizon](3-Visits/notes/common_deadline/outer_horizon.md#7-checks-and-remaining-scope), and [shifted guards](3-Visits/notes/common_deadline/shifted_guards.md#finite-checks). |
| [`fixed_count`](3-Visits/notes/fixed_count/README.md) | [Second minimum](3-Visits/notes/fixed_count/second_minimum.md), [extra opening](3-Visits/notes/fixed_count/extra_opening.md#6-regression-tests), [wrapped rows](3-Visits/notes/fixed_count/wrapped_rows.md#6-finite-checks), [near minimum](3-Visits/notes/fixed_count/near_minimum.md#finite-checks), [single long](3-Visits/notes/fixed_count/single_long.md#5-independent-finite-checks), and [short load](3-Visits/notes/fixed_count/short_load.md#4-finite-checks). |
| [`density_bounds`](3-Visits/notes/density_bounds/README.md) | [Prefix scaling reader tests](3-Visits/scripts/density_bounds/check_prefix_scale.py) and [prefix rounding](3-Visits/notes/density_bounds/ten.md#5-regression-tests). |
| [`binary_bands`](3-Visits/notes/binary_bands/README.md) | [One spare day](3-Visits/notes/binary_bands/one_spare_day.md#5-checks-and-a-failed-simplification), [tight horizon](3-Visits/notes/binary_bands/tight_horizon.md#5-finite-tests), [third cut](3-Visits/notes/binary_bands/third_cut.md#5-checks), and [six rows](3-Visits/notes/binary_bands/six_rows.md#6-checks-and-a-failed-placement). |
| [`anchors`](3-Visits/notes/anchors/README.md) | [Fractional exact pairs](3-Visits/notes/anchors/fractional_exact_pairs.md#finite-checks), [target order](3-Visits/notes/anchors/target_order.md#reproduction), [latest reservations](3-Visits/notes/anchors/latest_reservations.md), and [column paths](3-Visits/notes/anchors/longest_columns.md). |
| [`offsets`](3-Visits/notes/offsets/README.md) | [Offset packet](3-Visits/notes/offsets/offset_packet.md) and [offset extension](3-Visits/notes/offsets/offset_extension.md#5-regression-tests). |
| [`large_minimum`](3-Visits/notes/large_minimum/README.md) & [`counterexamples`](3-Visits/notes/counterexamples/README.md) | [Single-band cover self-test](3-Visits/scripts/large_minimum/check_single_band_cover.py) and [one-task reinsertion obstructions](3-Visits/notes/counterexamples/inserting_one_task.md#4-finite-checks). |

## Prerequisites

Each target checks its own tools. `make doctor` probes the entire set and exits unsuccessfully if anything is missing, including the optional upstream archive and legacy Agda toolchain. A missing optional dependency leaves the quick checks available. No target installs software or downloads data.

| Tool or input | Used by | Setup |
|---|---|---|
| Python 3.10+ | Checkers and dependency probes | Set `PYTHON` to a Python executable. Keep assertions enabled. |
| Git | Navigation check | Run in a checkout with the index available. |
| Lean 4 / Lake | `check-lean` | Pinned in [lean/lean-toolchain](lean/lean-toolchain) (install via `elan`; `~/.elan/bin` is detected automatically). |
| C++17 | `check-pinwheel`, `check-columns`, `check-extensions`, `check-cores` | Put `c++` on `PATH`. These checks compile temporary executables. |
| Node.js 18+ | `check-3-full`, `check-10`, `check-upstream` | Put `node` on `PATH`. |
| SymPy | `check-2-full` | Use a Python environment containing SymPy, e.g. `make PYTHON=/path/to/venv/bin/python check-2-full`. |
| Boost.Multiprecision | `check-cores` | Install the development headers (`boost`). For a private copy, set `CPLUS_INCLUDE_PATH` to the directory containing `boost/`. |
| Z3 | `check-columns`, `check-3-full` | The checkers invoke the `z3` executable. |
| Agda (legacy) | `check-agda` | Optional legacy check (being replaced by Lean 4). Tested with Agda 2.6.4.1 and `standard-library` 2.0. |
| Upstream ZIP | `check-upstream` | Follow the [pinned download instructions](k-Visits/notes/sharp_threshold/k_visits_44.md#reproduction). Set `UPSTREAM` to the ZIP path. |

## Extended checks

Run `python3 -B 3-Visits/scripts/large_minimum/check_single_band_radius.py` for the [joint single-band radius](3-Visits/notes/large_minimum/single_band_polynomial_radius.md). It compares full lattice counts with the floor identity, checks selected windows and integer slots, and uses `check_slow_shared.py` for integral transfer tests. The endpoint scheduling theorems remain dependencies.

Run `python3 -B 3-Visits/scripts/large_minimum/check_slow_shared.py` to check the [shared radius near integral slow mass](3-Visits/notes/large_minimum/slow_shared_radius.md). The standalone regression counts unit windows and replays compressed integer dates. It does not reprove the endpoint or filling lemmas.

The [positive-offset check through 21 tasks](3-Visits/notes/offsets/offset_finite.md#reproduction) uses a separate C++17 generator and Python integer verifier. It is independent of the ordinary density bounds.

The [three-visit prefix scaling replays](3-Visits/notes/density_bounds/prefix_scale.md#4-computer-assisted-results) run separately from Make. The $19/20$ proof uses the C++17 generator and the Python integer verifier with arguments `38 19 20`. The smaller run with `18 9 10` proves $9/10$. The same tools in [fixed-count mode](3-Visits/notes/fixed_count/box_counts.md#reproduction) verify the stronger count-dependent ceilings with one known exception each.

```sh
make UPSTREAM=/tmp/k-visits-upstream.zip doctor
make UPSTREAM=/tmp/k-visits-upstream.zip check-full
```

`check-full` runs the quick checks, Lean 4 build/lint, perpetual Pinwheel check, the three project suites, and the legacy Agda entry points. Allow time for large enumerations. Choose a smaller target to isolate a certificate or avoid unrelated dependencies.

| Target | Scope beyond the quick checks |
|---|---|
| `check-2-full` | [Six cubic certificates for ordered matching](2-Visits/notes/special_cases/multiplicity_three.md) |
| `check-3-full` | Both second-minimum constructions, the upper-tail construction, fixed counts through nine, minimum five, the common-deadline replays including `check-columns`, and selected [single-band](3-Visits/notes/single_band/README.md) and [sparse-band](3-Visits/notes/sparse_bands/README.md) checks |
| `check-columns` | [Four vacant columns](3-Visits/notes/common_deadline/deficiency_four.md), including the native word generator and both large-width encodings |
| `check-k-full` | All four general-visit targets immediately below |
| `check-upstream` | [44 and above](k-Visits/notes/sharp_threshold/k_visits_44.md) and [34–43](k-Visits/notes/sharp_threshold/k_visits_34.md) using the same archive |
| `check-extensions` | [Bundled certificates](k-Visits/notes/sharp_threshold/README.md) from 30–33 down to 11 (certificate data stored in `k-Visits/data/sharp_threshold/`) |
| `check-10` | [Ten-visit arithmetic and all JavaScript batches](k-Visits/notes/ten_visits/k_visits_10.md#reproduce) |
| `check-cores` | [Local insertion bounds and four native replay ranges](k-Visits/notes/obstruction_cores/local_core_37_42.md#reproduction) for sizes 6–44 |
| `check-agda` | Legacy [TwoVisits](2-Visits/agda/TwoVisits.agda) and [KVisits](k-Visits/agda/KVisits.agda) with `--safe --without-K` (retained during migration to Lean 4). |

The suite covers the listed proofs and regression cases. Exploration scripts, unpublished inputs, and the remaining [fixed-minimum search](3-Visits/notes/small_minima/fixed_minimum_replay_status.md) are outside its scope. A successful run leaves the open conjectures unchanged.
