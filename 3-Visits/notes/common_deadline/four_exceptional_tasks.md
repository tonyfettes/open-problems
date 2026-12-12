# One common deadline and four arbitrary exceptions

**Theorem.** Suppose $m$ tasks have deadline $D$ and four further tasks have positive integer deadlines $a\le b\le c\le e$. For all $m,D,a,b,c,e$, density at most one guarantees a three-visit schedule. The four exceptional deadlines may lie on either side of $D$ and may coincide.

Let $N=m+4$ and $r=D-m$. Four tasks by themselves are schedulable at density at most one: if their minimum is at least four use three rounds, otherwise use the [small-minimum theorem](../small_minima/small_minima.md). This handles $m=0$. When $r\ge12$, first schedule the four exceptions in twelve days, then give the common tasks three rounds. Thus suppose $m\ge1$ and $1\le r\le11$.

1. For $r=1,2$ apply the all-multiplicity theorems for [one](deficiency_reduction.md) and [two](deficiency_two.md) unoccupied columns. For $r=3$ the [three-column construction](four_exceptional_r3.md) proves the result directly.
2. If $e\ge3N-2$, append its three visits to a schedule given by the [three-exception theorem](three_exceptional_tasks.md). If $b\ge N-1$ and $r\ge4$, the [second-minimum theorem](../fixed_count/second_minimum.md) applies since $D\ge N$. At $r=4$, $N=D$, so if $c\le D$ the [unique-long-deadline theorem](../single_band/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline) applies when $e>D$. If $e\le D$, density forces all deadlines to equal $D$.
3. It remains to check $4\le r\le11$, $D\ge r+1$, $b\le D+2-r$, $e\le3D+9-3r$. For $r=4$ one may also assume $c\ge D+1$. [A separate four-column construction](four_exceptional_r4.md) handles that row.

In these eight cases the common tasks can all keep fixed columns. Choose $r$ free columns and place a word containing three copies of each of $A,B,C,E$ in their first twelve slots. There are at least twelve slots in the first three rows. For each word, the [difference constraints and weighted density inequalities](three_exceptional_tasks.md#four-to-eight-free-columns) are the same as for three exceptions, with one additional letter. In particular, a word fails exactly when its graph has a simple cycle of weight at most $-1$. For each fixed nonnegative integer vector $u$, either
$$
 r\sum_i u_i^2t_i-D(\sum_i u_i)^2\ge1,\qquad t=(a,b,c,e),
$$
or this quantity is zero and all $u_i t_i$ are equal.

The [certificate and checker](../../scripts/calendars/check_exceptional_words.py) give the exact words and weight vectors. The letter `D` in the code denotes the fourth exception with deadline $e$. For $r=4,5,6,7,8,9,10,11$ the catalogue contains respectively $3,8,6,6,5,4,4,3$ words. For each row, the checker verifies that simultaneous failure of its words under the listed necessary inequalities is unsatisfiable. For $r=6,9$ the verification uses quantifier-free **linear integer** arithmetic; the other six checks already work over the reals. This is an all-scale computer-assisted proof. Run `python3 -B scripts/calendars/check_exceptional_words.py` with Z3 on the path to verify it. The same command also constructs and replays 14,049 four-exception calendars through $D=16$ at the minimum admissible $e$.
