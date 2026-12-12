# 3-Visits schedules for deadlines near g and 3g

**Theorem.** For any integer $g\ge1$ suppose short deadlines belong to $\{g-1,g,g+1\}$ and long deadlines to $\{3g-1,3g,3g+1\}$, using positive deadlines only. If total density is at most $1$ the instance is schedulable. All six multiplicities are arbitrary.

Let $m,\ell$ be the numbers of short and long tasks and set $T=3m+\ell$. If only one group occurs, its deadlines differ by at most two and it is directly schedulable. If both groups are nonempty, $m/(g+1)+\ell/(3g+1)\le1$ gives $m\le g$ and
$$
T\le3g+1+\frac{2m}{g+1}<3g+3.
$$
If $m=1$ the total task count is $n=T-2\le3g$ and each long deadline is at least $n-1$, so the second-smallest deadline theorem gives a schedule. [Small-span corollary](../fixed_count/upper_deadline.md) and [second-smallest deadline theorem](../fixed_count/second_minimum.md)

Assume $m\ge2,\ell\ge1$. If $T\le3g-1$, then $m\le g-1$. Cycle through the short tasks for three rounds in fixed order, then do the same for the long tasks. The first long-task round finishes on day $T$ and both return gaps equal $\ell\le3g-1$. It suffices to consider $T=3g+\delta$ with $\delta\in\{0,1,2\}$.

## Reserving the last few short-task visits

First suppose $g\ge10$. Let $p,q$ count short tasks with deadlines $g+1,g-1$ respectively. Let $L$ be the number of deadline-$3g+1$ long tasks minus the number of deadline-$3g-1$ long tasks. By $1/(h+s)\ge1/h-s/h^2$ the density bound implies
$$
9(p-q)+L\ge3g\delta.
$$

Select $k$ short tasks of deadline $g+1$ with $k\le m-1$. When $k=\delta$ we also ensure at least one long task has deadline at least $3g$.

| $\delta$ | Choice of $k$ and justification |
|---|---|
| 0 | If $p>0$ take $k=1$. Otherwise take $k=0$. By $L\ge9q\ge0$ some long task has deadline at least $3g$. |
| 1 | We must have $p\ge1$, since otherwise $9(p-q)+L\le\ell=3g-3m+1<3g$. If $m\ge3$ and $p\ge2$ take $k=2$. Otherwise take $k=1$. Then $p\le2$, and if all long deadlines were $3g-1$ we would have $3g\le9p-\ell<18$, a contradiction. |
| 2 | Take $k=3$. Since $L\le\ell=3g-3m+2$, we have $3g\le9p-3m+2\le6p+2$ and hence $m\ge p\ge4$. |

Reserve the last $k$ days in each of the first three blocks of length $g+1$ for the selected $k$ tasks in fixed order. Call the remaining days free. The selected tasks finish on time. First schedule all three visits of the other short tasks on free days, then visit all long tasks on free days for three rounds in the same increasing deadline order.

### Remaining short tasks

For any $d\le g+1$, every original window of $d$ consecutive days has at least $d-k$ free days. Thus a schedule for the unselected short tasks with deadlines reduced by $k$ embeds in the original calendar. If $m\le g-1$, the new deadlines are at least the task count $m-k$, so repeat the order for three rounds.

If $m=g$ then $\ell=\delta\in\{1,2\}$. Relative to the baseline in which all short deadlines equal $g$, the short tasks must release enough density for the long tasks. Specifically,
$$
\frac p{g+1}-\frac q{g-1}\ge g\sum_{\text{long tasks }i}\frac1{d_i}
\ge\frac{g\ell}{3g+1}.
$$
so $p-q\ge\lceil g(g+1)\ell/(3g+1)\rceil$. Since $g\ge10$, the right side is at least $4$ for $\ell=1$ and at least $7$ for $\ell=2$. In both cases $p-k-q\ge2$. Let $n'=g-k$. Then $q\le n'-1$, so
$$
p-k-q\ge \frac{2q}{n'-1},\qquad
\frac{p-k}{n'+1}\ge\frac q{n'-1}.
$$
The unselected short tasks have new deadlines $n'-1,n',n'+1$ and the last inequality says precisely that their density is at most $1$. Apply the existing near-equal-deadline construction. [Maximum-deadline theorem](../fixed_count/upper_deadline.md)

### Long tasks

By day $3g-1$ exactly $2k$ reserved days have been used. The earliest reserved day of block three is $3g+4-k$, which is at least $3g+1$ if $k>0$. On free days the unselected short tasks and a full first round of long tasks require a total of
$$
3(m-k)+\ell=3g+\delta-3k
$$
days. If $k=\delta+1$ this is at most $3g-1-2k$, so first visits occur by day $3g-1$. If $k=\delta$ only the last task may need day $3g$, and the choice of $k$ ensured the longest task could start then.

Successive visits to a long task are exactly $\ell$ free days apart and may cross at most $3k$ extra reserved days in the original calendar. Since $m-k\ge1$,
$$
\ell+3k=3g+\delta-3(m-k)\le3g-1.
$$
Remove unassigned days to obtain schedule length $3(m+\ell)$.

## Verification for small parameters

For $1\le g\le9$ the same reductions leave only $3g\le T\le3g+2$ to check. The checker enumerates nonnegative integer multiplicities, filters by density using integer arithmetic with a common denominator, and tries the same construction for each $0\le k\le\min(3,p)$. Every instance yielded a legal word. Extending to $g=12$ cross-checks the general proof. The program verifies 64,421 multiplicity combinations in this narrow band day by day, independently checking each word's length, three occurrences of each task, first visits, and return gaps. [Construction and reproducible checker](../../scripts/calendars/check_ternary_harmonic.py)
