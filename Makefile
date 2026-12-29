# Run from the repository root. No target downloads certificates or packages.
.DEFAULT_GOAL := help
PYTHON ?= python3
PY := $(PYTHON) -B
export UPSTREAM
unexport PYTHONOPTIMIZE
K := k-Visits/scripts/sharp_threshold
THREE := 3-Visits/scripts
CORES := k-Visits/scripts/obstruction_cores
DEPS := python git node z3 cxx boost sympy lean agda upstream
ELAN_BIN := $(HOME)/.elan/bin

.PHONY: help doctor check check-2 check-3 check-k check-links check-lean check-pinwheel check-agda \
        check-full check-2-full check-3-full check-k-full check-10 \
        check-extensions check-upstream check-cores check-columns $(addprefix need-,$(DEPS))

help:
	@echo 'make check          Quick checks (check-links, check-2, check-3, check-k)'
	@echo 'make check-lean     Build the Lean 4 library and run its zero-sorry linter'
	@echo 'make check-pinwheel Replay the perpetual pinwheel counterexample checker'
	@echo 'make doctor         Check all prerequisites, including Lean, Agda, and upstream ZIP'
	@echo 'make check-full     All targets below plus quick checks, Lean, Pinwheel, and legacy Agda'
	@echo '  check-2-full      Two visits and the SymPy certificates'
	@echo '  check-3-full      Three-visit batches, including check-columns'
	@echo '  check-k-full      check-10, check-extensions, check-upstream, check-cores and check-k'
	@echo '  check-agda        Type-check legacy Agda formalizations (being replaced by Lean 4)'
	@echo 'See REPRODUCING.md for scope and UPSTREAM=/path/to/archive.zip.'

doctor:
	@$(PY) tools/dependencies.py $(DEPS)

$(addprefix need-,$(DEPS)): need-%:
	@$(PY) tools/dependencies.py $*

check: check-links check-2 check-3 check-k

check-links: need-python need-git
	$(PY) tools/check_links.py

check-lean: need-lean need-python
	cd lean && PATH="$(ELAN_BIN):$$PATH" lake build
	$(PY) lean/scripts/lint.py

check-pinwheel: need-cxx
	@set -e; tmp=$$(mktemp -d); trap 'rm -f "$$tmp/check_idle"; rmdir "$$tmp"' EXIT; \
	c++ -std=c++17 -O2 -Wall -Wextra Pinwheel/check_idle.cpp -o "$$tmp/check_idle"; \
	"$$tmp/check_idle" 6 7 7 7 7 13 27 35; \
	"$$tmp/check_idle" 7 7 8 8 8 8 16 23; \
	"$$tmp/check_idle" 8 8 9 9 9 9 9 18 26; \
	"$$tmp/check_idle" 2 4 8

check-2: need-python
	$(PY) 2-Visits/scripts/density_schedule.py 6 6 9 9 9 9 9 9
	$(PY) 2-Visits/scripts/check_proportional_blocks.py --solver
	$(PY) 2-Visits/scripts/shorter_returns.py

check-3: need-python
	$(PY) $(THREE)/large_minimum/check_single_band_cover.py
	$(PY) $(THREE)/calendars/second_minimum.py
	$(PY) $(THREE)/density_bounds/check_prefix_scale.py
	$(PY) $(THREE)/fixed_count/check_extra_opening.py --all 16 --trials 32
	$(PY) $(THREE)/fixed_count/check_wrapped_rows.py --all 16 --trials 32
	$(PY) $(THREE)/density_bounds/check_ten.py --limit 16 --trials 32
	$(PY) $(THREE)/binary_bands/check_one_spare_day.py --limit 12 --trials 20
	$(PY) $(THREE)/binary_bands/check_tight_horizon.py --limit 10 --trials 32
	$(PY) $(THREE)/binary_bands/check_third_cut.py --limit 12 --trials 32
	$(PY) $(THREE)/binary_bands/check_six_rows.py --width 3 --trials 32
	$(PY) $(THREE)/anchors/check_fractional_exact_pairs.py
	$(PY) $(THREE)/anchors/check_target_families.py
	$(PY) $(THREE)/anchors/check_latest_reservations.py --limit 1 --witness 20
	$(PY) $(THREE)/anchors/check_column_paths.py --limit 9 --size 15
	$(PY) $(THREE)/mixed_horizon/check_reservation_sum.py
	$(PY) $(THREE)/mixed_horizon/check_unordered_reservations.py
	$(PY) $(THREE)/mixed_horizon/check_last_visit_exchange.py --days 9 --trials 64 --obstructions 5
	$(PY) $(THREE)/mixed_horizon/check_second_visit_exchange.py
	$(PY) $(THREE)/mixed_horizon/check_mixed_horizon.py
	$(PY) $(THREE)/mixed_horizon/check_extra_horizon.py
	$(PY) $(THREE)/mixed_horizon/check_two_extra_days.py --tasks 5 --width 32
	$(PY) $(THREE)/mixed_horizon/check_slack_chains.py --width 32 --trials 100
	$(PY) $(THREE)/mixed_horizon/check_vacancy_paths.py --size 4 --width 32 --trials 64
	$(PY) $(THREE)/mixed_horizon/check_four_extra_days.py --width 32 --trials 100
	$(PY) $(THREE)/mixed_horizon/check_wide_rows.py --trials 4
	$(PY) $(THREE)/mixed_horizon/check_wide_horizon.py --trials 4
	$(PY) $(THREE)/mixed_horizon/check_moving_pair_slots.py
	$(PY) $(THREE)/mixed_horizon/check_splitting_pairs.py
	$(PY) $(THREE)/mixed_horizon/check_adjacent_triples.py
	$(PY) $(THREE)/mixed_horizon/check_late_pairs.py
	$(PY) $(THREE)/mixed_horizon/check_adjacent_singles.py
	$(PY) $(THREE)/mixed_horizon/check_adjacent_width.py
	$(PY) $(THREE)/mixed_horizon/check_adjacent_long.py
	$(PY) $(THREE)/mixed_horizon/check_adjacent_complete.py
	$(PY) $(THREE)/mixed_horizon/check_long_horizon.py
	$(PY) $(THREE)/mixed_horizon/check_early_grid.py
	$(PY) $(THREE)/mixed_horizon/check_word_merge.py
	$(PY) $(THREE)/mixed_horizon/check_sparse_reservations.py
	$(PY) $(THREE)/mixed_horizon/check_mixed_tail.py
	$(PY) $(THREE)/mixed_horizon/check_narrow_horizon.py
	$(PY) $(THREE)/mixed_horizon/check_late_slots.py --limit 5 --trials 32
	$(PY) $(THREE)/mixed_horizon/check_late_slots.py --extended --limit 4 --trials 32
	$(PY) $(THREE)/fixed_count/check_near_minimum.py
	$(PY) $(THREE)/fixed_count/check_single_long.py
	$(PY) $(THREE)/fixed_count/check_short_load.py
	$(PY) $(THREE)/common_deadline/check_longest_chains.py --limit 5 --trials 32
	$(PY) $(THREE)/common_deadline/check_slow_pairs.py --limit 12 --boundary 5 --trials 32
	$(PY) $(THREE)/common_deadline/check_middle_row.py --limit 5 --trials 32
	$(PY) $(THREE)/common_deadline/check_outer_horizon.py --limit 2 --trials 16
	$(PY) $(THREE)/common_deadline/check_shifted_guards.py --limit 2 --trials 32
	$(PY) $(THREE)/counterexamples/check_inserting_one_task.py --limit 20
	$(PY) $(THREE)/offsets/check_offset_packet.py --days 10 --limit 5 --trials 50
	$(PY) $(THREE)/offsets/check_offset_extension.py --limit 5 --trials 80

check-k: need-python
	$(PY) $(K)/verify_k_visits_theta.py
	$(PY) $(K)/verify_k_visits_sharp.py
	$(PY) $(K)/verify_k_visits_94.py

check-agda: need-agda
	agda --safe --without-K -l standard-library -i 2-Visits/agda 2-Visits/agda/TwoVisits.agda
	agda --safe --without-K -l standard-library -i k-Visits/agda k-Visits/agda/KVisits.agda

check-2-full: check-2 need-sympy
	$(PY) 2-Visits/scripts/check_multiplicity_three.py

check-3-full: check-3 need-node need-z3 check-columns
	node $(THREE)/fixed_count/check_one_deep_short_deadline.mjs
	$(PY) $(THREE)/fixed_count/check_two_deadlines_above_n.py
	$(PY) $(THREE)/fixed_count/check_fixed_count_threshold.py 9
	$(PY) $(THREE)/calendars/check_minimum_five.py
	$(PY) $(THREE)/calendars/check_six_exceptional.py
	$(PY) $(THREE)/calendars/audit_five_exceptional.py 6
	$(PY) $(THREE)/calendars/check_five_exceptional.py
	$(PY) $(THREE)/calendars/audit_five_exceptional.py
	$(PY) $(THREE)/calendars/check_deficiency_three_finite.py
	$(PY) $(THREE)/calendars/check_deficiency_three_large_k.py
	$(PY) $(THREE)/common_deadline/check_many_slow_exceptions.py
	$(PY) $(THREE)/calendars/check_sparse_slow_pair.py
	$(PY) $(THREE)/calendars/check_sparse_half_secondary.py
	$(PY) $(THREE)/calendars/check_single_band_carries.py
	$(PY) $(THREE)/calendars/check_fixed_slow_carry.py
	$(PY) $(THREE)/calendars/check_finite_exceptions.py
	$(PY) $(THREE)/large_minimum/check_finite_resonant_fast.py

check-columns: need-python need-cxx need-z3
	@set -e; tmp=$$(mktemp -d); trap 'rm -f "$$tmp/words"; rmdir "$$tmp"' EXIT; \
	c++ -O3 -std=c++17 $(THREE)/common_deadline/deficiency_four_words.cpp -o "$$tmp/words"; \
	for size in small medium; do \
	  $(PY) $(THREE)/calendars/check_deficiency_four_$$size.py --word-helper "$$tmp/words"; \
	done
	$(PY) $(THREE)/calendars/check_deficiency_four_large_k.py
	$(PY) $(THREE)/calendars/audit_five_exceptional.py --four-columns

check-10: need-python need-node
	$(PY) k-Visits/scripts/ten_visits/partial.py
	@set -e; for f in k-Visits/scripts/ten_visits/*.js; do echo "$$f"; node "$$f"; done

check-extensions: need-python need-cxx
	@set -e; for k in 30 below_30 15 14 13 12 11; do \
	  echo "Replaying $$k"; $(PY) $(K)/verify_k_visits_$$k.py; \
	done

check-upstream: need-python need-node need-upstream
	$(PY) $(K)/verify_k_visits_44.py "$$UPSTREAM"
	@set -e; tmp=$$(mktemp -d); trap 'rm -f "$$tmp/min3.json"; rmdir "$$tmp"' EXIT; \
	$(PY) -c 'import os,zipfile,sys; sys.stdout.buffer.write(zipfile.ZipFile(os.environ["UPSTREAM"]).read("large-quotas/two-visits/stability/min3-certificate.json"))' > "$$tmp/min3.json"; \
	node $(K)/verify_k_visits_34.mjs "$$tmp/min3.json"

check-cores: need-python need-boost
	$(PY) $(CORES)/bound_local_cores_37_42.py
	@set -e; tmp=$$(mktemp -d); trap 'rm -f "$$tmp/cores"; rmdir "$$tmp"' EXIT; \
	c++ -O3 -std=c++17 $(CORES)/check_local_cores_37_42.cpp -o "$$tmp/cores"; \
	"$$tmp/cores" 6 30 2000000; "$$tmp/cores" 31 38 2000000; \
	"$$tmp/cores" 39 42 2000000; "$$tmp/cores" 43 44 2000000

check-k-full: check-k check-upstream check-extensions check-10 check-cores
check-full: $(addprefix need-,$(DEPS)) check-links check-lean check-pinwheel check-2-full check-3-full check-k-full check-agda
