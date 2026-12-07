# Finite scheduling with two visits

Each task $i$ must be performed exactly twice. Its first visit and the interval between its visits must both be within its integer deadline $d_i$. Every such instance has a schedule when its density satisfies $\rho=\sum_i 1/d_i\le1$. The sum runs over individual tasks, and a deadline may occur any number of times.

## Results

**Density-one theorem.** Partition the reserved days into maximal consecutive blocks. Each block's density bounds its share of all visits required by any given date. At most one block requires rounding its share up. Adding the bounds gives all the calendar constraints and yields a direct polynomial-time schedule construction. The universal threshold of 1 is optimal. [Full proof and eight-task example](density_one.md) · [General solver](scripts/density_schedule.py)

The general theorem and optimality of the threshold are formalized in Agda. The top-level `density-one` constructs a schedule from any list of deadlines and a proof of the density bound. Each task receives two valid dates, and all the dates together form a permutation of days 1 through $2n$. For every rational $r>1$, `sharp-threshold` gives an unschedulable instance with density in $(1,r]$. [Agda entry point](agda/TwoVisits.agda) · [Definitions of density and schedule](agda/TwoVisits/Model.agda) · [Optimality proof](agda/TwoVisits/Sharpness.agda)

Ordered canonical matching also has a sharp multiplicity bound. If each deadline occurs at most three times, pairing in order gives a schedule at density at most 1. At multiplicity four, some instances require reassigning reserved days. [Multiplicity theorem and counterexample](notes/multiplicity_three.md)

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
