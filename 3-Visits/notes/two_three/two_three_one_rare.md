# Exact $2g,3g$ bands can accommodate one arbitrary deadline

**Theorem.** Given $a$ tasks of deadline $2g$, $b$ of deadline $3g$ and one task of arbitrary positive integer deadline $e$, if
$$
\frac a{2g}+\frac b{3g}+\frac1e\le1,
$$
then a 3-Visits schedule exists. The scale $g$ is any positive integer and either ordinary multiplicity may be zero. [Construction and day-by-day verification](../../scripts/calendars/check_two_three_one_rare.py)

Let $D=6g-3a-2b$. The density condition is equivalent to $D\ge1$ and $e\ge\lceil6g/D\rceil$. If either ordinary group is empty there are at most two deadlines, so use the [two-class virtual clocks](../fixed_count/upper_deadline.md). Assume both ordinary deadlines occur.

**Large slack.** If $D\ge9$, give the exceptional task three consecutive visits first. Temporarily tighten the ordinary deadlines to $2g-3,3g-3$. Their density is at most
$$
\left(\frac a{2g}+\frac b{3g}\right)\frac{2g}{2g-3}
=\frac{6g-D}{6g-9}\le1,
$$
so a two-class virtual-clock schedule can be appended. Tightening covers the three extra days before first visits. Return gaps incur no additional delay.

Similarly, for $k$ exceptional tasks of common deadline $e$, the bound $D\ge9k$ suffices to cycle them three times first and then tighten the ordinary deadlines by $3k$ days. Density ensures $e\ge k$. With at least one ordinary task, $D\ge9k$ also ensures $2g>3k$.

**Two slack values allowing an immediate merge.** If $D=2$ then $e\ge3g$. If $D=3$ then $e\ge2g$. Merge the exception into the $3g$ or $2g$ group, respectively. The merged instance has density exactly one, so the two-class virtual clocks apply.

**Schedules for the other slack values.** Lowercase letters in the table denote distinct $2g$ tasks and uppercase letters distinct $3g$ tasks. The label $X$ denotes the exception of deadline $e$. Read each word in rows of $g_0$ days, then add $g-g_0$ columns at the end of each row. Each new column cycles either two $2g$ tasks or three $3g$ tasks for three rounds. The quantities $a_0,b_0$ are the ordinary multiplicities in the table.

| $D$ | Condition | $g_0$ | $(a_0,b_0)$ | Schedule word |
|---|---|---:|---|---|
| 1 | All | 1 | $(1,1)$ | `aaBaXBBXX` |
| 4 | $b\ge4$ | 3 | $(2,4)$ | `XXXabABCDabABaCbDABCD` |
| 5 | All | 2 | $(1,2)$ | `XXXaABaAaBAB` |
| 6 | All | 1 | $(0,0)$ | `XXX` |
| 7 | $a\ge3$ | 3 | $(3,1)$ | `XXXabcAabcabAcA` |
| 7 | $b\ge4$ | 3 | $(1,4)$ | `XXXaABCDaABaCDABCD` |
| 8 | All | 3 | $(2,2)$ | `XXXabABabaAbBAB` |

For each row, $3a+2b=6g-D$ fixes the parity of $a$ and the residue of $b$ modulo 3 in terms of $D$. They agree with $(a_0,b_0)$. The selection conditions give $a\ge a_0,b\ge b_0$, hence
$$
\frac{a-a_0}{2}+\frac{b-b_0}{3}=g-g_0 .
$$
This is exactly the number of columns to add. In the original table every ordinary task's first wait and return gaps are at most $p g_0$, with $p=2$ for lowercase and $p=3$ for uppercase letters, as can be checked from the words. Such a gap crosses at most $p$ insertion positions and therefore spans at most $p g$ in the new calendar. Ordinary tasks in the added columns also meet their deadlines.

It remains to check $X$. Every word with $g_0=3$ begins with `XXX`, so the task still finishes within the first three days after expansion. For $D=5$ the $X$ visits occur on $1,2,g+1$ with return gaps at most $g\le e$. For $D=6$ the task $X$ uses the first three rows of the same column, giving gap $g=e$ at the minimum allowed deadline. For $D=1$ the task $X$ uses rows 5, 8 and 9 of one column, starting by $5g$ with both gaps at most $3g$, hence at most $e$. Delete unused days after all tasks finish.

The two branches outside the table also have no scale limit. For $D=4$ we have $b\equiv1\pmod3$. If $b=1$ there is one common deadline $2g$ and two exceptions, so apply the [two-exception theorem](../common_deadline/two_exceptional_tasks.md). For $D=7$ the count $a$ is odd and $b\equiv1\pmod3$. Only $a=b=1,g=2$ remains outside the table. Here $e\ge2$ and the word `XXaXBaaBB` is valid. This covers every slack value.
