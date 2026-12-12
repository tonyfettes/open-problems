# Two ordinary deadlines and an exceptional task with three free columns

**Theorem.** Suppose $d-3$ tasks have deadline $d\ge3$, $n$ tasks have deadline $f\ge d$, and one task $X$ has any positive deadline $e$. If the density is at most one, the instance has a three-visit schedule, with no upper bound on the parameters. In some unit-density instances at least one short task must move between columns. [Sharp fixed-column obstructions](../single_band/fixed_residue_limits.md)

Write the density condition as $3f>nd$ and $e\ge df/(3f-nd)$. If $n\le3$, the ordinary deadlines are all at least the total task count minus one, so the [second-minimum theorem](../fixed_count/second_minimum.md) applies. If $f\ge3d$, apply the [separated-period construction](../harmonic/separated_period_outlier.md). Thus one need only consider $4\le n\le8$ and $f<3d$. At any point, if $e\ge3(d-3+n)+1$, first schedule both ordinary classes, then append three visits to $X$.

For $n=4$ the [four-long-task construction](four_long_tasks.md) covers all ratios. For the remaining counts we give the long labels successive names from $B,C,D,F,G,H,I$. A row word assigns the indicated three columns in increasing order in each of three rows of length $d$. Short labels occupy the other columns. The tail starts on day $3d+1$.

## Five long tasks

If $f\le7d/4$, density gives $e\ge7d\ge3d+7$, so append $X$. For $7d/4<f<2d$, put $a=2d-f$. Here $4a+1\le d$ and
$$
  e\ge\frac{d(2d-a)}{d-3a}=2d+\frac{5da}{d-3a}>2d+5a.
$$
Take columns $a+1,2a+1,3a+1$, with rows $XBC$, $DFG$, $BCX$, then append $DFGBCXDFG$. The first-return gaps for $B,C$ equal $2d-a$. For $D,F,G$ these gaps are $2d-a,2d+1-2a,2d+2-3a$ and their last first visit is at $d+3a+1\le f$. The gap from the first to the third row for $X$ is $2d+2a$. The remaining long gaps are at most $\max(6,d+3-a,d+4-2a)\le f$, using $d\ge4a+1$.

For $f=2d$ we have $e\ge2d$, so $X$ can join the five long tasks. For $f=2d+1$ use the [near-integer-ratio construction](../harmonic/near_harmonic_outlier.md). For $f\ge2d+2$, take columns $1,2,3$ with rows $XXX$, $BCD$, $FGB$, then append $CDFGBCDFG$. The last long first visit is at day $2d+2$. The return gaps are at most $\max(2d-1,d+4,5)\le2d+2$.

## Six long tasks

Density requires $f>2d$. For $f=2d+1$ apply the same near-integer-ratio theorem. For $f\ge2d+3$ use columns $1,2,3$ with rows $XXX$, $BCD$, $FGH$, followed by two full rounds $BCDFGH$. All long first visits occur by $2d+3$, and the first returns are within $\max(2d,d+3)$. For $f=2d+2$, density gives $e\ge d(d+1)/3$. If $d\ge11$ this is at least $3d+10$, the append threshold. This leaves only $3\le d\le10$ for this one value of $f$.

## Seven long tasks

Let $p=\lfloor d/2\rfloor+1$. If $f\ge2d+p+2$ and $p+2\le d$, use columns $p,p+1,p+2$ with rows $XBC$, $XDF$, $GHI$, followed by $X$ and two full rounds $BCDFGHI$. The last long first occurs on day $2d+p+2$. The largest first-return gap occurs for $B,C$ and equals $3d+1-p\le2d+p+2$. The last gap is seven. The largest gap for $X$ is $2d+1-p=\lceil3d/2\rceil$. Since $f<3d$, density implies $e>3d/2$.

If $d\ge34$ and the construction does not apply, then $f<2d+p+2\le(5d+6)/2$. Therefore
$$
 e\ge\frac{df}{3f-7d}>\frac{d(5d+6)}{d+18}\ge3d+13
$$
because $2d^2-61d-234\ge0$ for $d\ge34$. We can append $X$. For $3\le d<34$, exactly 32 pairs $(d,f)$ remain after the two constructions.

## Eight long tasks

Write $s=3d-f>0$. Density implies $3s<d$ and
$$
 e\ge\frac{3d-s}{1-3s/d}=3d+\frac{8s}{1-3s/d}.
$$
For $s\ge2$ we have $e\ge3d+16$ and can append $X$. The case $s=1$ is covered by the near-integer-ratio theorem at $f=3d-1$.

## Finite checks

For each remaining pair with six or seven long tasks take the least integer $e$ allowed by density, construct a full word, and verify each task's three visits against its deadline. Increasing $e$ preserves each witness. The same [constructor and direct replay](../../scripts/calendars/check_three_free_residues.py) checked 59,907 profiles at their tightest exceptional deadline, including the two finite ranges above.

## A sufficient condition with any number of free columns

For $3\le r\le d$, leave columns $1,\ldots,r$ free and give the exceptional task the first three days. For $n\ge1$, cycle through the $n$ long tasks on the subsequent free dates until each has three visits. We may keep this pattern after the short tasks retire. The free dates, starting at index zero, are $t_j=d\lfloor j/r\rfloor+(j\bmod r)+1$. The final long first visit is $t_{n+2}$. A gap of $n$ slots crosses at most $\lceil n/r\rceil$ row boundaries and thus lasts at most $n+(d-r)\lceil n/r\rceil$ days. Hence
$$
     f\ge\max\bigl(t_{n+2},\ n+(d-r)\lceil n/r\rceil\bigr)
$$
suffices for every positive $e$. For example, at $n=2r-1$ it suffices that $f\ge2d+2$, and at $n=2r$ it suffices that $f\ge2d+3$.
