# Packing deadline deficits into consecutive reserved days

Let $n<D<2n$, let $D$ be the maximum deadline, and set $h=D-n$. First consider canonical reserved days forming the entire interval $[h+1,D]$. Write each task's deficit as $g_i=D-d_i$ and sort them by $g_1\ge\cdots\ge g_n=0$. The unit density condition is equivalent to

$$
\sum_i\frac{g_i}{D-g_i}\le h .
$$

Row $p$ can receive deficit $g$ only if $p\le D-g$. At date $D+v$ this row consumes one more unit of slack than it would with the maximum deadline exactly when $p-g\le v<p$. For $1\le D+v\le 2n$ and dates by which a positive-deficit task could be due, the slack with all rows assigned the maximum deadline is $h+\min(h,\max(v,0))$. Indeed, the slots are $[1,h]\cup[D+1,2n]$, and every positive-deficit row has actual due date later than $h$. [Calendar capacities and two-deadline windows](../rounding/strict_exchange.md#2-with-two-deadlines-one-swap-always-improves-the-selected-day)

## 1. A construction for large maximum deficit

**Theorem.** If $\rho\le1$ and $g_1\ge h^2+1$, there is an integral schedule for any number of distinct deadlines. If the positive deficits are not all equal, $g_1\ge h^2$ suffices.

First place only the tasks with $g_i>h$ and require at most $h$ of their intervals to cover any coordinate. Write each index uniquely as $i=th+r$, where $1\le r\le h$. Choose right endpoints

$$
p_i=h+r+\sum_{j=1}^t g_{jh+1}.
$$

Within each group of $h$ endpoints, the endpoints increase by 1 per row. Between groups they increase by at least $g_{th+1}-(h-1)>0$. Consecutive tasks with the same remainder have right endpoints differing by $g_{th+1}\ge g_{th+r}$, so their half-open intervals are disjoint. Each remainder forms a track and, across all tracks, at most $h$ intervals cover any coordinate.

We must still show $p_i\le D-g_i$. Divide into $t$ full groups of length $h$ and lower-bound every term of group $j$ by the first term $g_{jh+1}$ of the following group. The differences between the first terms sum to $g_1-g_{th+1}$. Adding the $r$ terms from the final group gives

$$
h\sum_{j=1}^{t}g_{jh+1}\le \sum_{\ell=1}^i g_\ell-g_1-(r-1)g_i.
$$

Since $D-g_\ell\le D-g_i$ for $\ell\le i$, the density condition gives $\sum_{\ell\le i}g_\ell\le h(D-g_i)$. Thus

$$
h\bigl(p_i-(D-g_i)\bigr)\le h(h+1)-g_1+(r-1)(h-g_i)\le h(h+1)-g_1.
$$

If $g_1\ge h^2+1$, the right-hand side is at most $h-1$, and the left-hand side is a multiple of $h$, so $p_i\le D-g_i$. If the positive deficits take at least two sizes, the area bound above is strict. Equality would require all of the first $i$ deficits to be equal and every subsequent deficit to be zero. Both sides are integers, so strictness saves another unit, covering the case $g_1=h^2$ as well.

Place tasks with remaining deficits $g\le h$ on the earliest remaining rows in increasing deadline order. Each long interval ends within its task's own deadline, and these tasks form a prefix of the shortest deadlines. Removing them therefore leaves enough eligible positions for all remaining rows. At $v\le0$ no small-deficit interval has started. At $1\le v\le h$ the endpoints that could cover $v$ all lie in $[h+1,v+h]$, so there are at most $v$. At $v\ge h$ their endpoints lie in $(v,v+h]$, giving at most $h$. Adding the previous $h$ tracks satisfies the calendar capacity everywhere.

## 2. A construction for maximum deficit close to $2h$

If $g_1\le2h$, every assignment respecting row eligibility succeeds. For $v<0$, endpoints that can cover $v$ lie in $[h+1,v+2h]$, giving at most $h$. For $0\le v<h$ there are at most $h+v$, and thereafter at most $2h$.

**Theorem.** When $G=g_1=2h+1$, density at most 1 suffices for a complete schedule. Write $a=D-G$ and let $x,y$ be the respective task counts for deficits $G$ and $G-1$. Retaining just these two terms in the density formula gives $2x+2y\le a+1$. We also have $2x\le a$, which follows from $(2h+1)x/a\le h$.

If $x\le h$, place deficit $G$ on the earliest $x$ explicitly eligible rows and place the remaining tasks in order. If $x>h$, first put deficit $G$ on rows $h+1,\ldots,2h$, then use $x-h$ pairs of adjacent rows. In each pair place a task of deficit at most $G-2$ followed by one of deficit $G$. The last endpoint is $2x\le a$.

Choose the $x-h$ tasks serving as predecessors from among the shortest deadlines with deficit at most $G-2$. There are enough such tasks since $2x+y\le a+1\le D$. Assign the remaining tasks to the earliest remaining rows in deadline order. For any deadline threshold $d'\ge a+1$, if every fixed task is eligible at $d'$, the original row-count dominance still holds after their removal. If some predecessor has deadline greater than $d'$, all remaining tasks with deadlines at most $d'$ have deficit $G-1$, and there are at most $y$. At least $a+1-2x\ge y$ remaining rows are no later than $d'$. This proves all eligibility conditions.

For any $v<0$, at most $h$ intervals cover $v$. For $v\ge0$, exceeding capacity would require row $p=v+G$ to exist with deficit exactly $G$, and every row from $\max(h+1,v+1)$ through $p$ to cover $v$. When $p\le2h$, we have $v<0$. Otherwise $p-1$ is a designated predecessor row with deficit at most $G-2$, whose interval starts only after $v$. Thus no date is overloaded.

## 3. Maximum deadline one or two greater than the task count

**Corollary.** If $\rho\le1$ and either $D=n+1$ or $D=n+2$, a complete schedule exists for any number of distinct deadlines.

For a single consecutive block, Sections 1 and 2 cover every integer $g_1$ for $h=1,2$. If $D\ge2n$, then $n\le2$ here and the two-deadline result applies directly. In all other cases, sort the task deadlines as $d_i$. If $D>n$ and the density is at most 1, then $d_i\ge i+1$, since otherwise the first $i$ terms already have density 1 with tasks still remaining. Thus the canonical reserved days are at least $i+1$. When $D=n+1$, they must be consecutive. When $D=n+2$, a gap forces $d_m=m+1$ for some $m<n$. The density condition gives

$$
\frac m{m+1}+\frac{n-m}{n+2}\le1,\qquad m(n-m-1)\le2.
$$

If the tail has at least two tasks, then $n\le4$, within the known small-instance result for arbitrary deadlines. If there is just one tail task, then $D=m+3$ and the other $m$ tasks satisfy

$$
\sum_{i\le m}\frac{m+1-d_i}{d_i}
\le(m+1)\left(1-\frac1{m+3}\right)-m=\frac2{m+3}.
$$

Hence $\sum_{i\le m}(m+1-d_i)\le2(m+1)/(m+3)<2$. The first $m$ terms have just two possible deadlines $m,m+1$, so even with the tail task there are at most three deadlines. The three-deadline theorem gives a schedule. [Three-deadline theorem](../special_cases/cycle_rounding.md)

## 4. Merging all blocks for task counts greater than $h^2$

**Theorem.** For any number of distinct deadlines, if $n<D=n+h<2n$, $\rho\le1$, and $n>h^2$, there is a complete schedule.

Use the weaker assumptions of the single-block clock construction. If we cap the maximum deadline at $D'=n+j$ and each entry satisfies $d'_i\ge i+j$, the canonical reserved days are $[j+1,D']$. A schedule exists whenever, for every $d'_i<n$,

$$
\sum_{\ell\le i}(D'-d'_\ell)\le j d'_i,
$$

holds. This prefix condition guarantees exactly that clock endpoints occur no later than task deadlines. The rest of the proof of the load and row eligibility bounds is the same as in the single-block construction. [Original clock and rightward shifts of endpoints](clock_progress.md#a-single-block-of-consecutive-reserved-days-of-arbitrary-length)

Set $j=\min_i(d_i-i)$, choose an index $m$ attaining this minimum, and write $w=n-m$. Density guarantees $j\ge1$. If $j=h$, we already have a single block. Henceforth $j<h$, so $m<n$. Estimating density using maximum deadline $m+j$ in the prefix and $D$ in the tail gives

$$
\frac m{m+j}+\frac wD\le1,\qquad m(w-j)\le jh .
$$

If $w\ge j+1$, then $(m-1)(w-j-1)\ge0$ implies $n=m+(w-j)+j\le jh+j+1\le h^2$, a contradiction. Thus $w\le j$ and $d_m=m+j\ge n$. Set $D'=n+j$ and replace each deadline with $d'_i=\min(d_i,D')$. All row eligibility conditions $d'_i\ge i+j$ hold.

For a heavy prefix $d'_i=d_i<n$ we must have $i<m$. The original density condition $\sum_\ell(D-d_\ell)/d_\ell\le h$ gives $i(h+1)/(n-1)\le h$, so $n-i\ge D/(h+1)>h$ and then $m-i\ge h-j$. From $D'\rho-n\le j$ and $D'-d_m=w$ we obtain

$$
\sum_{\ell\le i}\frac{D'-d_\ell}{d_\ell}
\le j+\frac{w(h-j)}D-\frac{(m-i)w}{m+j}
\le j .
$$

where each term of $i<\ell\le m$ is at least $w/(m+j)$. Each of the remaining $w$ tail tasks contributes at least $-(h-j)/D$. The first $i$ deficits are nonnegative and their deadlines are at most $d_i$, so the required prefix area bound holds. The single-block construction gives a schedule for the capped deadlines, which also meets every original deadline.
