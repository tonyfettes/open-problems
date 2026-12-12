# Restrictions on minimum counterexamples

[3-Visits overview](../../README.md)

Start with minimality and the [span bound](../density_bounds/three_date_span.md). The class-size restrictions narrow the possible profiles. Reinsertion would yield an induction if suitable dates could always be found.

- A counterexample with the fewest tasks globally must have minimum deadline at least 12 by standalone native box checks (excluding minima 6 through 11, with task counts up to 75), and at least 15 together with the recursive certificate replays through minimum 14. [Finite search and checker](../small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) · [Replay status](../small_minima/fixed_minimum_replay_status.md)
- If a counterexample exists, one with the fewest tasks satisfies $N<6.855a$ and has maximum deadline less than $20.565a$, where $a$ is its minimum deadline. For any prescribed lower bound on the minimum deadline, a minimum-task counterexample among the instances satisfying that bound has $N<65a$ and maximum deadline below $195a$. [Global span](../density_bounds/three_date_span.md) · [Restricted span and numerical concentration](../quantitative/quantitative_concentration.md)
- In every sufficiently large-minimum counterexample, the density shortfall $1-\rho$ and the sum of truncated log distances to a single harmonic template, weighted by reciprocal deadline, are each $O((1+\log a)/a)$. Some integer deadline occurs at least $c a/(1+\log a)$ times for an absolute $c>0$. [Logarithmic concentration](../large_minimum/logarithmic_concentration.md)
- Removing one task and reinserting its three visits gives a sufficient condition for ruling out a minimal counterexample. It remains open whether one can always choose a suitable task and insertion dates. [Reinsertion criterion](retiring_column_reduction.md)

## Reading order

- [Deadline span of a minimal counterexample](minimal_counterexample.md) · [`check_prefix_subtrees.py`](../../scripts/calendars/check_prefix_subtrees.py) · [`check_density_band.py`](../../scripts/density_bounds/check_density_band.py)
- [A unit-density counterexample must have a deadline of square-root multiplicity](multiplicity_growth.md)
- [A unit-density counterexample must contain a rare deadline class at large scales](rare_deadline_class.md)
- [Large counterexamples require a rare deadline class or two deadlines a bounded distance apart](separated_deadlines.md)
- [Deletion induction with just three reinserted days](retiring_column_reduction.md) · [`check_retiring_column.py`](../../scripts/counterexamples/check_retiring_column.py)

## Further notes

- [Scaling deadlines and multiplicities together, and retiring one class early](dilations.md) · [`check_dilations.py`](../../scripts/counterexamples/check_dilations.py)
- [Reserving visits on consecutive days at the end](terminal_packet.md)
