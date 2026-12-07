# A sparse band at three halves of the ordinary period

There are $m=n-q$ ordinary tasks with deadlines $d_i=n+o(n)$ and $q$ slow tasks with deadlines $e_j=(3/2+o(1))n$, both uniformly. Assume $q\to\infty$ and $q=o(n)$. Write $H=m+2q/3$. The ideal instance with periods $H,3H/2$ has density one.

**Theorem.** If the harmonic mean of the ordinary deadlines is at least $H$, every sufficiently late instance has a three-visit schedule. In particular, at total density at most one it suffices that $\sum_j H/e_j\ge 2q/3$. The widths of both bands may exceed $q$.

There is also a result on the other side of the equality. Write $r=q\bmod 3$ and $\bar d=m^{-1}\sum_i d_i$. On the subsequence $r=1$ it suffices that $\limsup(H-\bar d)<1/6$. On $r=2$ it suffices that $\limsup(H-\bar d)<1/3$. Under density at most one these conditions follow from the respective strict bounds on $\limsup(2q/3-\sum_j H/e_j)$, because the reciprocal tangent at $H$ gives $m(H-\bar d)\le H(2q/3-\sum_j H/e_j)$ and $H/m\to1$.

## Removing triples of slow tasks

Put $k=\lfloor q/3\rfloor$, $b=3k$, and $t=m-k$. Finish the $k$ ordinary tasks of smallest deadline in the first $b$ days, three consecutive visits each. Set aside $b$ slow tasks. The virtual instance has $t$ ordinary tasks with deadlines $d_i-b$ and $r$ slow tasks with deadlines $e_j-2b$. Let $L=\max_{i\text{ retained ordinary}}(d_i-b)$. Given a virtual schedule, insert one block of $b$ days immediately after each of virtual days $L,2L,3L$, padding the virtual schedule with idle days if needed. In every block visit the set-aside slow tasks in the same order.

Their first visits occur by $L+2b$ and their return gaps equal $L+b$, all $(1+o(1))n$. The retired ordinary tasks finish by $b=o(n)$. Every retained ordinary first visit is within $L$ virtual days and loses only the initial $b$ days. A return interval of at most $L$ virtual days crosses at most one insertion. Each retained slow deadline in the virtual instance is less than $2L$ for large $n$. Its first wait includes the prefix and at most one insertion, and a return crosses at most two insertions. Thus every virtual schedule lifts.

## No remainder

Here $q=b$ and $H-b=t$. It suffices to prove $\sum_{\rm retained}1/(d_i-b)\le1$. All virtual deadlines then differ from $t$ by $o(t)$, so the [single-band theorem](single_cluster_frame.md#width-proportional-to-the-number-of-tasks) gives the schedule.

Put $x_i=1/d_i-1/H$, so $\sum_i x_i\le0$. We removed the $k$ largest $x_i$. If none of the retained values is positive, the claim follows directly. Otherwise the removed values are positive. Write $R$ for their sum and $P$ for the sum of all positive $x_i$. Then $P\le mR/k$ and the retained signed sum is at most $-R$. Exactly,

$$
\frac1{d_i-b}-\frac1{H-b}=a_i x_i,\qquad
a_i=\frac H{H-b}\frac{d_i}{d_i-b}.
$$

Write $W=\max_i|d_i-H|=o(n)$. The factors are $1+o(1)$ and their range is $O(bW/n^2)$ by subtracting the fractions for the extreme deadlines. Consequently the retained sum of $a_i x_i$ is at most

$$
-a_{\min}R+(a_{\max}-a_{\min})P
\le [-1+o(1)+O(bWm/(kn^2))]R\le0.
$$

Here $b=3k$, so the last error is $o(1)$ even when $W\gg q$.

## One or two remaining slow tasks

Let $N=t+r$ be the virtual task count, and $\delta=(H-\bar d)_+$. Removing the shortest tasks leaves the arithmetic mean at least $\bar d$. Since $H-b=N-r/3$, the retained ordinary offsets from $N$ satisfy

$$
\sum_{\rm retained\ ordinary}(d_i-b-N)\ge -(r/3+\delta)t.
$$

Under the harmonic mean hypothesis one can take $\delta=0$. For the strengthened assertion assume its limsup is less than $1/6$ for $r=1$ or $1/3$ for $r=2$. Write $c=r/3+\delta$. Thus $c$ stays strictly below one, and below $1/2$ for $r=1$. The remaining slow deadlines are $(3/2+o(1))N$.

If just one virtual deadline exceeds $N$, then $r=1$. The ordinary deficits $h_i=(N-(d_i-b))_+$ sum to at most $ct$, and their maximum is $o(N)$. In the [single-long-task chain](one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline) all its first-row columns are at most $1+\sum h_i$, below every ordinary deadline. The slow task starts by $N+1+\sum h_i\le (1+c)N+1$, with a fixed relative margin below $3N/2$, and its subsequent gaps are at most $N$. If all deficits vanish use three rounds.

Otherwise at least two tasks exceed $N$, one of them by at least two. Here are the details applying the [early-retirement frame and rank sweep](single_outlier.md#early-retirements-and-positions-in-three-rows) without requiring virtual density at most one. Choose an integer $W=o(N)$ bounding the ordinary absolute offsets and at least three. Clip the slow offsets above at $W$. The resulting offsets $s_i$ have sum at least $-cN$. Choose the largest $j\ge1$ for which $3j$ tasks have $s_i\ge 2j$, taking $j=1$ as fallback. With $u_i=\min(s_i,2j+1)$ at most $3j+2$ offsets lose anything and $\sum u_i\ge-cN-O(jW)$. The number of labels with $u_i\ge-j$ is $\Omega(N)$, since if there are $v$ such labels then $\sum u_i\le(3j+1)v-jN$. In fallback there are also $\Omega(N)$ nonnegative labels by integrality and the upper cap three.

Use $2j$ high labels between the rows and $j$ at the end as in the frame. In fallback, choose three distinct labels with offsets at least $0,1,2$ respectively, available by the preceding counts and the two long labels. Retire $j$ other labels early and complete a fixed suffix of length $W$ with labels of offset at least $-j$. These are the frame's first-visit and special-return conditions. Both moving rank increments are bounded above by $u_i+j$. After fixing the at most $W+3j$ labels the net allowance on moving labels is at least

$$
(j-c)N-O(jW)=\Omega(jN).
$$

Positive allowances are $O(j)$ and negative demands are $O(W)$. The [three-row rank sweep](binary_rank_sweep.md) needs only $O(jW)=o(jN)$ net. This supplies the virtual schedule and finishes the proof for both remainders.

## A density-one family with both widths larger than the slow count

For integer $s\ge2$, take $H=6s^3$, $q=6s$, and $m=H-4s$. Among the ordinary tasks give $s-1$ deadline $H(1-1/s)$ and $s+1$ deadline $H(1+1/s)$, with the other $m-2s$ at $H$. Among the slow tasks give $3(s-1)$ deadline $(3H/2)(1-1/s)$ and $3(s+1)$ deadline $(3H/2)(1+1/s)$. The two ordinary subgroups contribute exactly $2s/H$ and the slow group contributes $q/(3H/2)$. Thus both density budgets are attained exactly. The widths are of order $s^2$ and the slow count is of order $s$.

The full density-one question remains when the ordinary harmonic mean is below $H$ and the longer slow deadlines supply the missing density. The block construction uses a slow deadline only through the stated waiting-time bounds and does not convert that additional time into earlier ordinary visits.
