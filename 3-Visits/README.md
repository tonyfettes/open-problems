# Finite scheduling with three visits

Each task $i$ must be visited on three distinct days, with at most one visit per day. Its first visit must occur by day $d_i$ and the next two gaps must each be at most $d_i$. For arbitrary positive integer deadlines, does density $\rho=\sum_i 1/d_i\le1$ guarantee a schedule? The general case remains open.

Theorem 6.3 of Guo's preprint proves feasibility at density at most $17/20$, with no restriction on the number of tasks or on the number of distinct deadlines. [Preprint and computational certificates](https://doi.org/10.5281/zenodo.24621183) · [Related external results](../k-Visits/notes/finite_threshold_sources.md)

## A common deadline with exceptions

All results below assume $\rho\le1$. Write $N$ for the total number of tasks and $m_D$ for the number whose deadline is exactly $D$.

| Condition | Result at density at most one |
|---|---|
| $N-m_D\le5$ | Feasible for any number of common-deadline tasks and any exceptional deadlines. The reduction needs only 12 groups of certificates and includes an example where a common-deadline task must move. [Proof and examples for five exceptions](notes/five_exceptional_tasks.md) |
| $D\ge4$ and $m_D\ge D-3$ | The remaining tasks can have arbitrary deadlines and multiplicities. Designate $D-3$ of the common-deadline tasks and include the rest in the proof along with the other tasks. [Reduction and certificates](notes/deficiency_three_finite.md) |

Consequently, for each deadline $D$ occurring in a counterexample, we must have $N-m_D\ge6$ and $m_D\le D-4$. Instances with $D\le3$ are covered by the [small-deadline results](notes/small_minima.md).

## Progress on the general case

- If a counterexample exists, one with the fewest tasks satisfies $N<14a$ and has maximum deadline less than $42a$, where $a$ is the minimum deadline. [Bounds on a minimal counterexample](notes/minimal_counterexample.md)
- If an instance with very large minimum deadline $a$ is infeasible, its density must be close to one. When weighted by density, its deadlines concentrate near values in the proportions $1:2$ or $2:3:6$. [Concentration theorem](notes/harmonic_concentration.md)
- Removing one task and reinserting its three visits gives a sufficient condition for ruling out a minimal counterexample. It remains open whether one can always choose a suitable task and insertion dates. [Reinsertion criterion](notes/retiring_column_reduction.md)

The [research overview](notes/three_visits.md) collects earlier finite enumerations, more feasible subclasses, and counterexamples for four visits.

## Reproducing the results

Run these commands from `3-Visits/`. The five-exception and three-free-column checks use the Python standard library and the `z3` command-line program on PATH.

```sh
python3 -B scripts/check_five_exceptional.py
python3 -B scripts/audit_five_exceptional.py
python3 -B scripts/check_deficiency_three_finite.py
python3 -B scripts/check_deficiency_three_large_k.py
```

The first two commands verify the five-exception certificates by negative cycles and by elimination, respectively. The first also reconstructs the actual dates and checks each day of the schedule. The last two cover the finite branches in the three-free-column reduction and the four remaining unbounded parameter families, respectively.
