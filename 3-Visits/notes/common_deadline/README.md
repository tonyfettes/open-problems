# A common deadline with exceptions

[3-Visits overview](../../README.md)

Count either tasks outside the common class or vacant columns in its calendar. The first measure gives the six-exception theorem. The second gives the four-vacancy theorem even with unboundedly many exceptions.

All results below assume $\rho\le1$. Write $N$ for the total number of tasks and $m_D$ for the number whose deadline is exactly $D$.

| Condition | Result at density at most one |
|---|---|
| $D$ is the minimum and the only deadline retaining three visits in the mixed reduction | [Rounding up on pairs](../mixed_horizon/splitting_pairs.md) covers every multiplicity. In particular $D\ge3r$ works with all other deadlines at least $2D$. |
| $D$ is the minimum and $D\ge4r$ with $r=D-m_D$ | [Different orders in the last two rows](shifted_guards.md) allow arbitrary larger deadlines. [Checks](../../scripts/common_deadline/check_shifted_guards.py) |
| $D$ is the minimum, $D\ge4r$ with $r=D-m_D$, exactly $r$ deadlines in $(D,3D/2]$ and all others outside the common group at least $2D$ | [Mixed reduction and simultaneous Hall displacements](outer_horizon.md), including additional rank tests for larger middle deadlines. [Checks](../../scripts/common_deadline/check_outer_horizon.py) |
| $D$ is the minimum, $m_D\ge6D/7$ and every larger deadline is at least $2D$ | [Insert a middle row](middle_row.md) in the two-visit schedule. [Checks](../../scripts/common_deadline/check_middle_row.py) |
| $D$ is the minimum, $r=D-m_D$, $D\ge7r$, every larger deadline is at least $2D-1$ and at most $r$ are less than $2D$ | [Adaptive middle row](mixed_middle_row.md), with wider sufficient ranges and exact interval tests. [Checks](../../scripts/common_deadline/check_mixed_middle_row.py) |
| $D$ is the minimum, $m_D\ge3D/4$ and the maximum is at most $2D$ | Retire part of the common class early and keep the rest fixed. [Paths of pairs](slow_pairs.md) · [Checks](../../scripts/common_deadline/check_slow_pairs.py) |
| $D$ is the maximum and $D\ge30r$ for $r=D-m_D$, or $D$ is the maximum with zero spare days through $D$ after the mandatory visits | All $m_D$ tasks can stay in fixed columns. In particular $m_D\ge29D/30$ suffices. [Chains beginning at early retirements](longest_chains.md) · [Finite results and limitations of even spacing](../anchors/longest_columns.md) |
| $N-m_D\le6$ | Feasible for any common multiplicity and any exceptional deadlines. Fourteen rows of integer certificates cover the new six-exception case. [Six-exception proof and worked schedule](six_exceptional_tasks.md) · [Five-exception proof and an instance requiring a common task to move](five_exceptional_tasks.md) |
| $D\ge5$ and $m_D\ge D-4$ | The remaining tasks may have arbitrary deadlines and multiplicities. The proof reduces any counterexample with $D\ge97$ to six unbounded rows. [Four-vacant-column proof and certificates](deficiency_four.md) · [Three-vacant-column theorem](deficiency_three_finite.md) |

Consequently, for each deadline $D$ occurring in a counterexample, we must have $N-m_D\ge7$ and $m_D\le D-5$. Every deadline in a counterexample must also be at least 6. If 6 occurs, it occurs exactly once.

If $D$ can also be smaller than the maximum, the earlier results give two ranges. At $D\ge1000r^2$, write $r=D-m_D$. Repeatedly delete an exceptional task whose three visits can be appended at the end. A counterexample must leave a core whose exceptional count $k$ lies strictly between $4r/9$ and $13r/5$. Both endpoint constructions keep every common task in a fixed column. [Few exceptions relative to the vacant columns](first_row_exceptions.md) · [Many exceptions relative to the vacant columns](many_slow_exceptions.md)

## Reproduction

Run these commands from `3-Visits/`. The scale-free word-certificate checks use the Python standard library and the `z3` command-line program on PATH.

```sh
python3 -B scripts/calendars/check_six_exceptional.py
python3 -B scripts/calendars/audit_five_exceptional.py 6
python3 -B scripts/calendars/check_five_exceptional.py
python3 -B scripts/calendars/audit_five_exceptional.py
python3 -B scripts/calendars/check_deficiency_three_finite.py
python3 -B scripts/calendars/check_deficiency_three_large_k.py
python3 -B scripts/common_deadline/check_many_slow_exceptions.py
```

The two catalogues for five and six exceptions have independent negative-cycle and column-elimination checks. The cycle checks reconstruct schedules and replay their dates. The next two commands cover three vacant columns, and the last checks the many-exception construction.

The [four-vacant-column proof](deficiency_four.md) gives the commands for compiling its candidate-word generator and replaying its finite checks and two large-width encodings.

## Reading order

- [A common deadline with six arbitrary exceptions](six_exceptional_tasks.md) · [Scripts](../../scripts/calendars/)
- [A common deadline and at most five arbitrary exceptional tasks](five_exceptional_tasks.md) · [Scripts](../../scripts/calendars/)
- [Four vacant columns and an arbitrary number of other tasks](deficiency_four.md) · [Scripts](../../scripts/calendars/) · [Scripts](../../scripts/common_deadline/)
- [Three unoccupied columns and arbitrarily many exceptional tasks](deficiency_three_finite.md) · [`check_deficiency_three_finite.py`](../../scripts/calendars/check_deficiency_three_finite.py) · [`check_deficiency_three_large_k.py`](../../scripts/calendars/check_deficiency_three_large_k.py)
- [A common period with a fixed number of unoccupied columns](deficiency_reduction.md) · [`check_deficiency_one.py`](../../scripts/calendars/check_deficiency_one.py)

## Further notes

- [Two unoccupied columns and arbitrarily many exceptional jobs](deficiency_two.md) · [`check_deficiency_two.py`](../../scripts/calendars/check_deficiency_two.py)
- [Few exceptional tasks relative to the number of vacant columns](first_row_exceptions.md)
- [How many common tasks need to change columns?](fixed_column_normal_form.md) · [`check_exceptional_calendar.py`](../../scripts/common_deadline/check_exceptional_calendar.py) · [`exceptional_calendar.py`](../../scripts/common_deadline/exceptional_calendar.py)
- [Four exceptional tasks and three free columns](four_exceptional_r3.md) · [`check_four_exceptional_r3.py`](../../scripts/calendars/check_four_exceptional_r3.py)
- [Four arbitrary exceptions and four free columns](four_exceptional_r4.md) · [`check_four_exceptional_r4.py`](../../scripts/calendars/check_four_exceptional_r4.py)
- [One common deadline and four arbitrary exceptions](four_exceptional_tasks.md) · [`check_exceptional_words.py`](../../scripts/calendars/check_exceptional_words.py)
- [Three free columns and four long tasks](four_long_tasks.md) · [`check_four_long_tasks.py`](../../scripts/calendars/check_four_long_tasks.py)
- [A range of exceptional counts valid for unbounded deficiency](many_slow_exceptions.md) · [`check_many_slow_exceptions.py`](../../scripts/common_deadline/check_many_slow_exceptions.py)
- [One common deadline and three arbitrary exceptions](three_exceptional_tasks.md) · [`check_exceptional_words.py`](../../scripts/calendars/check_exceptional_words.py)
- [Two ordinary deadlines and an exceptional task with three free columns](three_free_residues.md) · [`check_three_free_residues.py`](../../scripts/calendars/check_three_free_residues.py)
- [One common deadline and two arbitrary deadlines](two_exceptional_tasks.md) · [`check_two_exceptional_tasks.py`](../../scripts/calendars/check_two_exceptional_tasks.py)
- [Two free columns beside a short deadline](two_free_residues.md) · [`check_two_free_residues.py`](../../scripts/common_deadline/check_two_free_residues.py)
