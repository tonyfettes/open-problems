# Long deadlines near twice the short deadline

**Theorem.** Fix a positive integer $g$. Suppose $m$ tasks have deadline $g$ and the remaining $\ell$ tasks each have a deadline in $\{2g-1,2g,2g+1\}$. If the total density is at most $1$, a 3-Visits schedule exists. Any class may have multiplicity zero.

When $m=0$, the deadlines differ by at most $2$, so the [small-span corollary](../fixed_count/upper_deadline.md) gives a schedule. Assume $m\ge1$ and write $r=g-m$. The density bound gives $r\ge0$. When $r=0$, the short tasks use all the available density, so these $g$ tasks constitute the entire instance. Repeat them in the same order for three rounds. An empty long-task class is equally straightforward.

For $0<m<g$, the density available to long tasks is at most $r/g$. Since every long deadline is at most $2g+1$,
$$
\ell\le (2g+1)r/g=2r+r/g<2r+1.
$$
It suffices to consider $\ell\le2r-1$ and $\ell=2r$.

## Fewer than 2r long tasks

In each calendar block of length $g$, give the first $m$ days to the short tasks in a fixed order. Cycle through the long tasks in a fixed order on the remaining $r$ days. Every window of length $2g$ contains exactly $2r$ long-task slots, so every window of length $2g-1$ contains at least $2r-1$. Any $\ell$ consecutive such slots cover all long tasks, so their first visits and return gaps are at most $2g-1$. Short tasks have gap $g$. Keep the first three visits to each task and remove the remaining days.

## Exactly 2r long tasks

Let $b_-,b_0,b_+$ be the multiplicities of the three long deadlines. Comparing their density with $2r/(2g)$ gives
$$
\frac{b_-}{2g-1}\le\frac{b_+}{2g+1}.
$$
If $b_->0$ then $b_+>b_-$, hence $b_-<r$. If $b_-=0$, we again have $b_-<r$. Sort the long tasks by increasing deadline. Group the first $r$ into list $B$ and the last $r$ into list $A$. Every task in $A$ then has deadline at least $2g$, and the last task in $B$ also has deadline at least $2g$.

Let $S$ list the $m$ short tasks in a fixed order. Concatenate the following six blocks. Each of the first three has length $g$ days, and each of the last three has length $r$ days.

```text
S A  |  S B  |  S A  |  B  |  A  |  B
```

Each task in $S$ occupies the same position in the first three blocks, so its first visit is at most $g$ and its return gaps are $g$. For the task at position $j$ ($1\le j\le r$) in either long-task list, the visit days are

| Task | First visit | Second visit | Third visit | Both return gaps |
|---|---:|---:|---:|---|
| $A_j$ | $m+j$ | $2g+m+j$ | $3g+r+j$ | $2g,\;2r$ |
| $B_j$ | $g+m+j$ | $3g+j$ | $3g+2r+j$ | $2g-m,\;2r$ |

Each task in $A$ has a deadline allowance of $2g$. For $B_j$ with $j<r$, the first visit occurs by day $2g-1$. Only $B_r$ must wait until day $2g$. Both return gaps for $B$ are at most $2g-1$, including when $m=1$ or $r=1$. The schedule has length $3g+3r=3(m+2r)$ and visits each task exactly three times.

The [Python construction and checker](../../scripts/calendars/check_harmonic_perturbations.py) accepts $g,m$ and the long deadlines in input order. Run `python3 -B scripts/calendars/check_harmonic_perturbations.py` to enumerate every combination of multiplicities satisfying the density bound in the range $1\le g\le17$ and check each resulting schedule day by day.
