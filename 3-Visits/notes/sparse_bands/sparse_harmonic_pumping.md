# An explicit finite bound for a few deviations from integer harmonics

**Theorem.** Suppose $m$ short tasks and an even number of long tasks satisfy $2m+\ell=2h$. Their standard deadlines are $h$ and $2h$ respectively. At most $k$ tasks have actual deadlines differing from the standard by integer offsets of absolute value at most $W$, and all actual deadlines are positive. Fix $k,W\ge1$. If this subclass has a 3-Visits counterexample of density at most one, then it has one satisfying

$$
h\le W+4kW^2 .
$$

Thus the unit-density conjecture is effectively decidable for this subclass without prior bounds on either multiplicity. With no deviations, give each column to one short task or two alternating long tasks. The proof also builds large schedules from small ones.

## Inserting the same column into every block of length $h$

Give each task a positive integer $p_i$ and write its deadline as $p_i h+s_i$. Start with a feasible schedule, allowing empty days, and count the interval from day zero to the first visit as a gap. Among $h$ column indices choose $c$. In each consecutive block of $h$ days insert one day immediately **before** original column $c$. A gap from day $u$ to $t$ grows by the number of original days in $(u,t]$ whose column is $c$. This also holds for $u=0$.

If $t-u\le p_i h$, the increase is at most $p_i$ for any column. Otherwise $s_i>0$. Remove the first $p_i h$ days of $(u,t]$. At most $s_i$ remain, and it suffices to avoid their columns. Each task has just three gaps, so all tasks together exclude at most

$$
3\sum_i\max(0,s_i)
$$

columns. If $h$ exceeds this count there is a common permitted column such that every original task's gaps increase by at most $p_i$. Their new deadlines are precisely $p_i(h+1)+s_i$.

The inserted days form an arithmetic progression of period $h+1$ starting at $c$. For any positive integer $p$, cycle through $p$ new tasks on this progression and keep their first three visits each. Each new first visit and return gap is at most $p(h+1)$. Original and new visits use distinct dates. Delete empty days for a compact full schedule. Thus $p=1$ adds one standard short task, and $p=2$ adds two standard long tasks.

## Density depends only on the exceptions and scale

Fix the list $(p_i,s_i)$ of all nonzero offsets, with $p_i=1,2$. The balance equality gives total density one at standard deadlines. Put $A=\sum_i s_i/p_i^2$. Calculating each exceptional task's contribution gives the exact identity

$$
h^2(\rho-1)=-A+\sum_i\frac{s_i^2}{p_i^2(p_i h+s_i)}.
$$

For positive actual deadlines the sum on the right is positive and strictly decreasing in $h$. If $A\le0$ the nonempty list admits no unit-density instance. If $A>0$ then $A\ge1/4$. For $h>W$ the sum is at most $kW^2/(h-W)$. Thus at $h\ge H=W+4kW^2$ every balanced instance with this list has density at most one. Also $H>3kW$, so the insertion lemma applies.

Suppose the exceptional list contains $a$ short and $b$ long tasks. Let $x$ count standard short tasks and write the number of standard long tasks uniquely as $(b\bmod2)+2y$. Thus $h=a+\lceil b/2\rceil+x+y$. From any instance with $h>H$ remove a total of $h-H$ units from $x,y$ to obtain scale exactly $H$. The exceptional list is unchanged, so density is still at most one. Given a schedule for this boundary instance, restore standard short tasks individually or standard long tasks in pairs to schedule the original instance. This proves the finite bound.

A smaller bound suffices for verification. For each list with $A>0$ let $h_0$ be the smallest scale accommodating the exceptions, making actual deadlines positive, and giving $\rho\le1$ in the identity above. The permitted scales are exactly $h\ge h_0$. Consider the scales

$$
h_0\le h\le \max\!\left(h_0,\,1+3\sum_i\max(0,s_i)\right)
$$

It suffices to check all splits into standard task counts in this range. The base check can enumerate finite visit words. This reduction does not assume an outcome for arbitrary $k,W$.

## Two infinite subclasses decided

For $W=2,\ k\le4$ or $W=3,\ k\le3$ every qualifying instance is schedulable. For each exceptional list with nonnegative offsets, use the standard schedule. If $A\le0$ there are no instances satisfying the density bound. For every remaining list, check all multiplicity splits in the preceding interval and directly verify every generated word's counts, first visits, and return gaps.

| $W$ | Maximum exceptions | Finite instances individually verified | Schedules obtained by insertion from the next smaller scale |
| ---: | ---: | ---: | ---: |
| 2 | 4 | 9,101 | 8,403 |
| 3 | 3 | 8,359 | 7,492 |

The remaining visit words come from existing constructions, virtual clocks, earliest-due-date schedules, swapping two visits, or inserting a column into a smaller schedule. Search supplies candidates. The conclusion uses words verified day by day and the insertion lemma. The [checker](../../scripts/calendars/check_sparse_harmonic_pumping.py) takes $W,k$ in order. From `3-Visits/scripts/` run it with Python 3 using arguments $(2,4)$ and $(3,3)$ to reproduce the table.

## Other integer harmonics

The same insertion lemma applies to $p_i$ in any fixed finite set $P$ of positive integers. Suppose the balance condition is $\sum_i1/p_i=h$ and put $L=\operatorname{lcm}(P)$. If $A>0$ then $A\ge1/L^2$, so $h\ge W+L^2kW^2$ guarantees density at most one for the list. In each group fix the residue of the standard-task count modulo $p$. One further unit is $p$ standard tasks and increases $h$ by 1. Once residues are fixed the minimum scale is at most $k+|P|$, so taking

$$
H_P=\max(W+L^2kW^2,\ 3kW+1,\ k+|P|)
$$

gives the same reduction. This also decides the balanced $2:3:6$ template for a bounded number of deviations from standard deadlines.
