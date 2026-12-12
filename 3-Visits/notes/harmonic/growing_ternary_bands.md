# Allowing deviations near $g$ and $3g$ to grow with scale

**Theorem.** Suppose $m$ short tasks and $\ell$ long tasks have deadlines respectively in the integer intervals $[g-w,g+w]$ and $[3g-w,3g+w]$, with $1\le w<g$. If density is at most one and $m\ge4w$ and $\ell\ge50w$, an explicit 3-Visits schedule exists. In particular, when each count is at least a fixed positive fraction of $g$, the construction handles any perturbation of width $w=o(g)$. The final section proves the linear multiplicity bounds.

First consider the construction under stronger multiplicity assumptions. Suppose
$$
 \rho\le1,\qquad m\ge4w,\qquad \ell\ge120w^2 .
$$
Arbitrary multiplicities and many distinct deadlines are allowed within each band.

Write the short deadlines as $d_i$ and sort the long deadlines as $e_1,\ldots,e_\ell$. Completing all short tasks and starting each long task requires $T=3m+\ell$ visits. From
$$
 m/(g+w)+\ell/(3g+w)\le1
$$
we obtain $T\le3g+3w$ and $m\le g+w-\ell/3\le g-w$. Three rounds of the short tasks in fixed order are therefore legal. Also $\ell=T-3m\le3g-w\le e_1$, so once cyclic visits to the long tasks start their gaps are legal. If $3m+j\le e_j$ for every $j$, finish all short tasks first and then give the long tasks three rounds in sorted order.

## How many final short-task visits must be delayed?

In the remaining case put
$$
 K=\max_j(3m+j-e_j)>0,\qquad D=\lceil T/3\rceil .
$$
Then $3g-w<T\le3g+3w$ and $K\le T-e_1\le4w$. If index $j$ attains the maximum, then $t=\ell-j=T-e_j-K<4w$. The first $j$ long deadlines are at most $T-1$ and the last $t$ at most $T+2w$, so
$$
 \sum_{i=1}^\ell (e_i-T)\le-\ell+t(2w+1)\le-\ell+12w^2.
$$
Using the tangent lower bounds at $T/3,T$ for $1/x$ to estimate the short and long densities, respectively, and using $3m/T+\ell/T=1$ yields
$$
 9\sum_{i=1}^m(d_i-T/3)+\sum_{i=1}^\ell(e_i-T)\ge0 .
$$
A short task's positive offset is at most $g+w-T/3<4w/3$. Thus at least $(\ell-12w^2)/(12w)\ge9w$ short tasks have deadline at least $D$. Choose $K$ of them, giving each a distinct residue modulo $D$, namely $D-K+1,\ldots,D$. Use just the first three dates of each residue. Here $D\ge m$ and $m\ge9w$ ensure validity of the selected residues.

## Using the $K$ residues to make room for first visits to long tasks

On the remaining dates visit the other $m-K$ short tasks for three rounds in fixed order, then visit all long tasks for three rounds of increasing deadline. Any window of length $\min(d_i,D)$ contains at most $K$ reserved dates and hence at least $\min(d_i,D)-K\ge m-K$ vacancies. This ensures first visits and return gaps for ordinary short tasks.

The third visits of reserved tasks occupy the last $K$ consecutive days $3D-K+1,\ldots,3D$. By day $e_j$ at least $\min(K,(3D-e_j)_+)$ reserved visits remain in the future. If $3m+j-e_j>0$, the positive shortfall exceeds neither $K$ nor $T-e_j\le3D-e_j$. Thus the first $e_j$ days, after removing dates already used or reserved for short tasks, have room for at least $j$ long first visits. If $3m+j-e_j\le0$, the total of $3m$ short-task days suffices on its own. Between consecutive visits to a long task only the $K$ reserved tasks can interrupt the cycle, so its actual gap is at most
$$
 \ell+3K=T-3(m-K)\le T-15w\le 3g-w\le e_1 .
$$
All three visits are therefore legal. Compress any remaining idle days at the end. [Day-by-day construction and verification](../../scripts/calendars/check_growing_ternary.py)

## Counting deadlines across all visits

**Alternative sufficient conditions.** For the same two deadline groups, if
$$
\rho\le1,\qquad g\ge5w^2,\qquad 6w\le m\le g-w,
$$
then the same construction gives a schedule. Here the long count $\ell$ may be arbitrarily small. For $\ell=0$ visit all short tasks in three rounds.

For each short task write $3d_i$ three times, and for each long task write $e_j$ once. The resulting list has length $T$ and its reciprocal sum is the original density. Let its maximum be $M$ and the smallest original long deadline $e=e_1$. From $T/M\le\rho\le1$ we get $T\le M\le3g+3w$. If $T\le e$, use ordinary rounds. Otherwise $k=T-e$ satisfies $1\le k\le4w$. Let $S$ count short tasks with $3d_i\ge T$ and $L$ count long tasks with $e_j\ge T$. Exactly $3S+L$ list entries are at least $T$.

Summing over entries $D$ of the list gives
$$
1\le T-(T-1)\rho
=\sum_D\left(1-\frac{T-1}{D}\right)
\le (3S+L)\frac{M-T+1}{M}.
$$
Integrality of deadlines makes the terms with $D<T$ nonpositive. If $S+L<k$, then
$$
M\le3(k-1)(4w-k+1)\le12w^2<3g-w\le M,
$$
a contradiction. The second step maximizes over $0\le k-1\le4w$ the quantity $(k-1)(4w-(k-1))$. Thus $S+L\ge k$.

For each index satisfying $3m+j-e_j>0$, we have $e_j<T$, so at least $L$ tasks follow it. Therefore
$$
3m+j-e_j=T-e_j-(\ell-j)\le k-L .
$$
The necessary number of reservations $K$ is thus at most $S$. The selected short deadlines are all at least $\lceil T/3\rceil$. The other short deadlines and $\lceil T/3\rceil$ are all at least $m$, so cycling on the compressed calendar is legal. The long-task gap is at most
$$
\ell+3K=e+k-3m+3K\le e+4k-3m\le e.
$$
The same reserved dates as in the preceding section guarantee long first visits. The program's `construct_by_expanded_deadlines` entry point checks these conditions and calls the same scheduler. [Construction and day-by-day verification](../../scripts/calendars/check_growing_ternary.py)

## Linear multiplicities in the perturbation width suffice for both groups

**Strengthening.** Replace the first section's $\ell\ge120w^2$ with $\ell\ge50w$ and keep the other assumptions. Thus when both counts are at least a fixed positive fraction of $g$ the construction covers every $w=o(g)$ and also sufficiently small linear widths.

Use the same list and $T,M,K,D$ as above. The bound $m\le g+w-\ell/3\le g-w$ allows ordinary short-task rounds. If $K>0$, choose an index $j$ attaining the maximum and put $t=\ell-j$, $\delta=K+t=T-e_j\le4w$ and $z=M-T+1\le4w+1$. Let $S$ count short tasks with deadline at least $D$. The first $j$ long deadlines are at most $T-\delta$, so
$$
1\le\sum_{D'\text{ in the list}}\left(1-\frac{T-1}{D'}\right)
\le (3S+t)\frac zM-j\frac{\delta-1}{T-1}.
$$
Using $j\ge46w$, $j/z\ge9$ and $M\ge T$ gives $3S+t\ge M/z+9(\delta-1)$. If $\delta=1$, then $t=0,K=1$ and positivity gives $S\ge1$. If $\delta\ge2$, then $9(\delta-1)\ge3\delta\ge3K+t$. Thus there are indeed $K$ tasks with deadlines large enough for reservation.

We also have $m\ge2K$. For $K\le2$ this follows from $m\ge4w$, and for $K\ge3$ the preceding inequality gives $S\ge3K-3\ge2K$. Hence $m-K\ge m/2\ge2w$, so the long-task gap is at most $\ell+3K=T-3(m-K)\le3g-w$. First visits and short-task gaps follow the original construction. This bound retains the actual separation of the first $j$ long deadlines from $T$ and also applies when [all three deadline bands vary](fully_perturbed_tiers.md).
