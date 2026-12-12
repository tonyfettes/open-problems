# Four arbitrary exceptions and four free columns

**Theorem.** Let the total number of jobs be $d$. Suppose $d-4$ have period $d$, two have periods $a\le b<d$, and the other two have periods $d<c\le e$. If the density is at most one, all jobs admit three visits. The periods $a,b,c,e$ may vary independently.

Write $A=d-a$, $B=d-b$, $C=c-d$, $E=e-d$. All four offsets are positive. The density assumption for these four jobs is $1/a+1/b+1/c+1/e\le4/d$. Strictness in the harmonic-arithmetic mean inequality gives
$$
 A+B<C+E .
$$
Since $A\ge B$ and $C\le E$, this implies $E\ge B+1$. Also $b>d/2$ because $2/b<4/d$. If $a\le3$ the [small-minimum theorem](../small_minima/small_minima.md) applies, so assume $b\ge4$.

## The longest period is at least $d+4$

Leave the four columns $1,2,3,p$ empty for three rows of length $d$, and give each remaining column to a different ordinary job. The exceptional jobs use these four columns as follows, reading left to right.

| Row | $C\ge2$ | $C=1$ |
|---|---|---|
| 1 | $a,a,a,b$ | $a,a,a,b$ |
| 2 | $b,c,b,e$ | $c,b,b,e$ |
| 3 | $c,c,e,e$ | $c,c,e,e$ |

If $C\ge2$ take $p=\max(4,B+1)$. We have $p\le b$ since $b>d/2$, and $p\le E$ since $E\ge4$ and $E\ge B+1$. Thus $b$ starts by its period and reaches day $d+1$ within $b$ days. Its last gap is 2. The other two jobs start on days $d+2,d+p$ within $c,e$.

If $C=1$ take $p=\max(4,B+2)$. First, $2b\ge d+2$. Otherwise $2/b+1/(d+1)\ge5/(d+1)\ge4/d$ for $d\ge4$, which contradicts the density after including $e$. Second, $E\ge B+2$. Indeed $E=B+1$ would imply $A+B<C+E=B+2$, so $A=B=1$ and $E=2$. Thus $p\le b,E$. The job $b$ reaches day $d+2$ within its period, and the two long jobs start on days $d+1,d+p$.

In both arrangements, $a$ visits on days $1,2,3$. The return gaps of $c$ are at most $d,1$ and those of $e$ are $d+3-p,p-3$, each at most $d$.

## The longest period is at most $d+3$

Here $1\le C\le E\le3$. Since $A+B<C+E$, we have $1\le B\le A\le4$. There are only 15 quadruples of positive offsets meeting these inequalities. Each has a verified word at $d=19$, whether or not its density there is at most one. For $4\le d<19$ the checker separately constructs a word for each admissible profile.

Here is why one word at width 19 covers every larger $d$ for that profile. For a cut column $p\in[1,19]$, insert $d-19$ new columns immediately before $p$ in each row. Give each new column to a different ordinary job in all three rows. For the old visits, let $s,t$ be two consecutive dates of a job, including $s=0$ for the first visit. Its gap increases by $(d-19)$ times the number of cut dates in $(s,t]$. If $t-s\le19$, there is at most one cut date for every $p$. If $t-s=19+j>19$, exactly $j$ choices of $p$ make this gap cross two cuts. Only the two long jobs can have such gaps, each with at most three gaps and $j\le3$. Thus at most 18 of the 19 phases are forbidden. Pick a remaining phase. All old gaps increase by at most $d-19$, satisfying precisely the desired new deadlines. The [constructor and checker](../../scripts/calendars/check_four_exceptional_r4.py) verifies the chosen phase for every profile and replays the resulting schedules.
