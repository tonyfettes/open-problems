# 2-Visits research notes

Early steps toward the [general density theorem](../density_one.md) include [assigning reserved days by deadline deficits](constructions/packing_progress.md), the [clock construction for consecutive blocks](constructions/clock_progress.md), and [counterexample searches under a multiplicity bound](special_cases/counter_search.md). For the sharp multiplicity bound for ordered matching, see the [multiplicity-three proof](special_cases/multiplicity_three.md).

## Special cases and other constructions

| Scope | Verified guarantee |
|---|---|
| At most three distinct deadlines, any number of tasks | Schedulable when $\rho\le1$, with a constructive proof |
| Four deadlines, shortest deadline occurs once | When $\rho\le1$, fix that task and round the rest. [Exchange proof](rounding/fractional_start.md#5-the-shortest-class-with-four-deadlines) |
| Four deadlines, with 0 to 3 more reserved days by the second deadline than tasks in the first two classes | Schedulable when $\rho\le1$. [Density inequality and rotation construction](special_cases/middle_boundary.md) |
| Arbitrarily many deadlines, at most three in each block after splitting wherever the number of eligible reserved days equals cumulative demand | When $\rho\le1$, each block can be rounded independently. [Block proof](rounding/fractional_start.md#4-choosing-a-starting-point-by-deadline-blocks) |
| Any number of tasks, each deadline occurs once | Schedulable when $\rho\le\log 4$, with a sharp threshold. [Date counts and extremal construction](constructions/proofs.md#9-the-exact-threshold-when-each-deadline-occurs-once) |
| Arbitrarily many deadlines, at most 11 tasks | Schedulable when $\rho\le1$ |
| Any number of tasks, shortest deadline at least the task count minus one | Schedulable when $\rho\le1$, with an explicit construction |

The proof for three deadlines gives an exact rounding formula. With the short quota fixed, the attainable integer matching count for the medium deadline equals the floor of the fractional optimum. Adding a chord to a long cycle reduces the problem recursively to shorter cycles. A path traced by three labels on the planar triangular lattice guarantees a splitting point. [Density-one theorem and alternating-cycle proof](special_cases/cycle_rounding.md)

The published guarantee of $\sqrt2-1/2$ applies to arbitrarily many distinct deadlines. The paper closes by asking whether it can be raised to 1. [ICALP 2026 paper, Sections 5 and 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

For any number of deadlines there is a fractional schedule when $\rho\le1$. Fractional feasibility of the three-index linear program is equivalent to schedulability after multiplying all deadlines and multiplicities by a common positive integer. [Integer model and proof in both directions by scaling and projection](constructions/proofs.md#8-the-three-index-model-and-fractional-feasibility-for-arbitrary-deadlines)

For four deadlines there is a counterexample to rounding while keeping all pairs outside a cycle fixed. In a density-one instance, only fractional assignments within a 16-cycle meet the quotas, but changing one external edge yields an integral schedule. [37-task instance and proof](rounding/four_deadlines.md)

With five deadlines, adding any one external edge can be insufficient. Meeting all quotas can require changing exactly two external pairs, even at density exactly 1. [81-task instance, minimum number of changed edges, and density-one construction](rounding/exterior_exchange.md)

Maximizing the sum of cumulative counts over the whole graph avoids the local obstructions in the 37- and 81-task instances. Another four-deadline family has density 1, and at odd scales every optimum meeting the quotas is fractional. Increasing the weight of one tight quota allows an integral schedule to be selected directly on the corresponding optimal face of the ordinary assignment problem. [Exact optima and selection criterion](rounding/fractional_start.md)

Another approach uses maximum flow to allocate task classes exactly to reserved days, then matches them to slots using Hall cuts on calendar prefixes. For an instance with $q$ distinct deadlines and density at most 1, this schedules at least $n-q+1$ complete tasks. If at most one calendar cut can be overloaded, a minimum-cost full flow schedules every task. At a half-integral starting point, when each potentially overloaded cut depends on at most two cycles, choosing cycle orientations has an exact 2-SAT formulation. [Flow construction, deficit bound, and two conflicting calendar cuts](rounding/flow_rounding.md)

If deadlines may be reassigned on the whole graph, any two specified dates can meet their integral capacities simultaneously whenever they are fractionally feasible. In the 81-task instance, once deadlines on external rows are fixed, at least eight dates are needed to certify a capacity conflict. [Two-date proof and minimal conflict](rounding/flow_rounding.md#6-any-two-dates-can-be-preserved-simultaneously-on-the-full-graph)

Starting from the unit flow for the same instance, exchanging the deadlines on reserved days 34 and 42 repairs three overloaded dates at once. In an infinite two-deadline family of density 1, every reassignment that improves the earliest overloaded date must increase the count due over an earlier interval. Those earlier dates have enough spare capacity to absorb the increase. [Choosing exchange chains by date](rounding/calendar_exchange.md)

Starting from any legal assignment in a two-deadline instance of density at most 1, a single swap between two rows always improves any specified overloaded date without increasing the excess on any date. In three-deadline instances of density exactly 1, strictly improving the earliest overloaded date while maintaining feasibility at all earlier dates can require changing arbitrarily many rows. The construction has a complete schedule. [Lower bound on changed rows, window counts, and explicit schedule](rounding/strict_exchange.md)

## Reproducing the experiments

Run these commands from `2-Visits/` with Python 3.10 or later. The three-deadline solver `cycle_rounding.py` and independent checker `check_cycle_rounding.py` use only the standard library. Each solver argument is the deadline of one task. Its output lists task IDs, starting at 0, in execution order. The SMT branch of the early enumeration program `two_visits.py` and its self-check require the Z3 executable on PATH. The original statistics used Python 3.14.10 and Z3 4.16.0, with integer arithmetic for density comparisons and rounding.

```sh
python3 -B scripts/cycle_rounding.py 5 7 7 8 8 8 8
python3 -B scripts/check_cycle_rounding.py
python3 -B scripts/check_fractional_start.py
python3 -B scripts/check_flow_rounding.py
python3 -B scripts/check_strict_exchange.py
python3 scripts/two_visits.py --self-test
python3 scripts/two_visits.py --denominator 100
python3 scripts/two_visits.py --max-a 26
python3 scripts/two_visits.py --general-n 11
```

- `--denominator 100` checks $99/100$. Two independent enumerators both found 1,359,044 representative instances. The minimum-deadline construction covered 40,134, and 251,443 could be tightened to two-deadline instances. Schedules were generated and checked task by task for all remaining 1,067,467 instances. Of these, 931,113 used ordered reserved days, 115,849 reassigned reserved days, 11,484 directly merged the class clocks, and 9,021 repaired the clock schedule by swapping visit dates. This run used only the Python standard library.
- The faster `--denominator 50` checks $49/50$ for three deadlines. After the analytical reductions, 29,633 instances remained. The construction for minimum deadline at least $n-1$ covered 3,383, another 7,303 could be tightened to two-deadline instances of density at most 1, and schedules were generated for 18,947. All 18,947 schedules were checked day by day against their original tasks. This run made no Z3 calls.
- `--max-a 26` checks density 1. Schedules were generated and verified for all 944,568 boundary instances. Of these, 819,533 used the paper's ordered reserved days, 118,582 reassigned reserved days, 1,795 merged the class clocks, and 4,658 decoded schedules from the integer model. The largest boundary instance had 79 tasks. The tail reduction and monotonicity extend these checks to arbitrary task counts.
- `--general-n 11` covers arbitrary numbers of distinct deadlines, verifying 2,513,447 boundary instances. If the largest deadline is at least $2n-1$, recursively schedule the remaining tasks and give that task the last two days. Otherwise all deadlines are at most $2n-2$. Fix the first $n-1$ sorted deadlines and check only the smallest legal final deadline that gives density at most 1. The case $n=1$ holds directly.
- The self-check compares against exhaustive arbitrary pairing for 11,264 combinations of a single class's dates and deadline, then compares against all schedule words for 56 three-task SMT instances, both schedulable and unschedulable. A wider enumeration also compares the two computational reductions and checks the explicit construction for minimum deadline at least $n-1$.

The independent C++ program directly scans the wider range $1\le z\le2b$. It checks the total number of instances and branch counts for the target-density search, without the Python version's tight bound on $z$ or pruning of entire ranges. The Python function `valid` verifies each schedule.

```sh
c++ -O2 -std=c++17 scripts/audit.cpp -o /tmp/two-visits-audit
/tmp/two-visits-audit 100
```

## Scope of the early constructions

At density 1, the reductions still allow an arbitrarily large minimum deadline. One concrete obstacle is that fixing the order of tasks in the complementary slots misses a schedulable instance of density $713/715$. [Example and valid schedule](constructions/proofs.md#5-exact-decision-only-requires-grouping-dates)

Another approach directly constructs a sequence of dates in three colors. A prefix count $F$ describes each class. Whether the dates of a class can be paired depends only on whether every window of length equal to its deadline $d$, starting on days 1 through $d+1$, contains at least $2m-F(d)$ dates of that class. The integer model reconstructs a schedule from these windows. The alternating-cycle proof now guarantees the existence of such a sequence at unit density.

For three-deadline instances of density at most 1, every late visit in the clock schedule is at most one day late. Local swaps repair many instances, but even a one-day delay can require first making a swap with no immediate gain. Deadlines $(5,7,8)$ with multiplicities $(1,2,4)$ give a reproducible example. [Seven-task instance](constructions/proofs.md#7-limits-of-a-single-swap)

## Combinatorial counts and density one

The three deterministic rules independently cover 931,113, 1,046,962, and 593,639 instances. Reserved-day intervals, Hall conditions, and clock remainders characterize where they succeed. At density at most 1, whenever ordered pairing succeeds for the shortest class, an exchange argument guarantees a schedule for the other two classes. An infinite family of density exactly 1 defeats all three rules at odd scales but has an explicit two-round schedule. [Counts, exchange lemma, and infinite family](special_cases/combinatorics.md)

One swap handles an eight-cycle directly. An equivalent integer program only needs to choose a deadline for each reserved day. [Direct eight-cycle proof and interval integer program](special_cases/matching.md)
