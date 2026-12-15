# Restrictions on minimum counterexamples

[3-Visits overview](../../README.md)

Start with minimality and the [logarithmic prefix bound](log_prefix.md). The class-size restrictions narrow the possible profiles. Reinsertion would yield an induction if suitable dates could always be found.

- A counterexample must have more than 30 tasks by the [fixed-count computation](../fixed_count/box_counts.md). Its deadline ratio must exceed $6/5$ by [the extra opening visit](../fixed_count/extra_opening.md) and its density must exceed $1-10/a$ by [prefix rounding](../density_bounds/ten.md).
- If the [minimum occurs at least $3a/4$ times](../common_deadline/slow_pairs.md), the maximum must exceed $2a$. With at least $6a/7$ copies, [a middle-row insertion](../common_deadline/middle_row.md) also forces a deadline strictly between $a$ and $2a$.
- If the maximum deadline $D$ occurs $D-r$ times and $s=D-N(D)-N(\lfloor D/2\rfloor)-N(\lfloor D/3\rfloor)$, then [chains from retired tasks](../common_deadline/longest_chains.md) force $D<30r$ and $s\ge1$. Here $N(t)$ counts deadlines at most $t$.
- Sort the $2n$ values $d_i,2d_i$ with repetitions. In any counterexample the $j$-th value is at least $j+2$ by [the cut at any horizon](../binary_bands/tight_horizon.md). The same lower bound holds after sorting the $3n$ values $d_i,3d_i,3d_i$ by [a second cut](../binary_bands/third_cut.md). For $D$ divisible by six, if $N(D/3)$ is even and $N(D/2)-N(D/3)$ is divisible by three, [six rows](../binary_bands/six_rows.md) give $N(D)+N(D/2)+N(D/3)\le D-2$ in a counterexample.
- Every counterexample has $N(u)+N(\lfloor2u/3\rfloor)+N(\lfloor(u-1)/2\rfloor)>u$ at some $3a\le u<3n$ by the [mixed horizon theorem](../anchors/mixed_horizon.md). This holds for infeasible instances at any density. At density at most one the [extra day](../anchors/extra_horizon.md) gives such a witness with $u\ge3a+1$.
- Every counterexample needs [at least four distinct deadlines](../anchors/three_classes.md), regardless of the minimum deadline.
- Some interval of $k$ consecutive integers must contain more than $k+\lfloor a/16\rfloor$ tasks by the [ordered reservation theorem](../density_bounds/distinct_returns.md), where $a$ is the minimum.
- In a counterexample with the fewest tasks globally, some $i>(3n-12)/8$ must have $2d_i+2<2n+i$ by [the late-date construction](../anchors/spread_late_slots.md). This restriction uses only the analytic reduction and minimality.
- A counterexample with the fewest tasks globally must have minimum deadline at least 12 by standalone native box checks (excluding minima 6 through 11, with task counts up to 75), and at least 15 together with the recursive certificate replays through minimum 14. [Finite search and checker](../small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) · [Replay status](../small_minima/fixed_minimum_replay_status.md)
- The [prefix comparison](log_prefix.md) and [prefix retirement](prefix_retirement.md) give $N<\min(4.89a,4a+90)$ for a globally fewest-task counterexample, $N<6.362a$ when minimality preserves a given lower bound on the minimum, and $N+10<61.604a$ when it preserves the exact minimum $a$. All three satisfy $d_N\le3N-3$.
- Every infeasible input at density at most one has a deadline of [multiplicity greater than $a/34000$](../density_bounds/band_gain.md). The [harmonic concentration estimate](../quantitative/linear_concentration.md) bounds the sum of the density shortfall and the weighted truncated log distance to a harmonic template by $910000/a$. Both results apply without a span bound. [Earlier logarithmic estimate](../large_minimum/logarithmic_concentration.md)
- Removing one task and reinserting its three visits gives a sufficient condition for ruling out a minimal counterexample. It remains open whether one can always choose a suitable task and insertion dates. [Reinsertion criterion](retiring_column_reduction.md)

## Reading order

- [A sharp linear obstruction to reserving arbitrary tasks](window_split.md) shows why charging the worst window cannot give a general bounded-size induction. [Checks](../../scripts/counterexamples/check_window_split.py)
- [Retiring a whole prefix and the bound $n<4a+90$](prefix_retirement.md) · [Checks](../../scripts/counterexamples/check_prefix_retirement.py)
- [Logarithmic prefix bounds for three different minimality assumptions](log_prefix.md) · [Checks](../../scripts/counterexamples/check_log_prefix.py)
- [Deadline span of a minimal counterexample](minimal_counterexample.md) · [`check_prefix_subtrees.py`](../../scripts/calendars/check_prefix_subtrees.py) · [`check_density_band.py`](../../scripts/density_bounds/check_density_band.py)
- [A unit-density counterexample must have a deadline of square-root multiplicity](multiplicity_growth.md)
- [A unit-density counterexample must contain a rare deadline class at large scales](rare_deadline_class.md)
- [Large counterexamples require a rare deadline class or two deadlines a bounded distance apart](separated_deadlines.md)
- [A sharp threshold for the sufficiency of all future counts](terminal_demand.md) and an exact rule with one short gap · [Checker](../../scripts/counterexamples/check_terminal_demand.py)
- [Incompatible future demand bounds and a linear prefix edit lower bound](future_demand.md) · [Checker](../../scripts/counterexamples/check_future_demand.py)
- [Deletion induction with just three reinserted days](retiring_column_reduction.md) · [`check_retiring_column.py`](../../scripts/counterexamples/check_retiring_column.py)

## Further notes

- [Scaling deadlines and multiplicities together, and retiring one class early](dilations.md) · [`check_dilations.py`](../../scripts/counterexamples/check_dilations.py)
- [Reserving visits on consecutive days at the end](terminal_packet.md)
