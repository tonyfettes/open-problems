# Faster deadlines with arbitrary summable limiting deficits

**Theorem.** Consider a sequence of density-at-most-one 3-Visits instances with $N\to\infty$. Partition the tasks into an ordinary band with deadlines uniformly $N+o(N)$ and $o(N)$ designated exceptions, all with $e_i\le N$. Order the exceptions by increasing $e_i$. Suppose their fixed-rank limits in units of $N$ are
$$
 0<\alpha_0\le\alpha_1\le\cdots<1,\qquad
 \alpha_i\longrightarrow1,\qquad \sum_{i\ge0}(1-\alpha_i)<\infty .
$$
There are infinitely many positive limiting deficits. Then all sufficiently late instances have a schedule. The sum can be arbitrarily large. The hypothesis is about the limiting profile, so the total of the actual individually vanishing deficits need not converge to this sum. Other deadlines uniformly $N+o(N)$ can be on either side of $N$.

The same statement applies on any convergent subsequence with such a profile. In the [locally finite reduction](single_band_sparse_reduction.md#the-locally-finite-alternative) all ratios are already bounded away from zero. If one starts before that reduction and the minimum deadline diverges, its extreme-deadline step can remove finitely many small ratios, including zero limits, before applying the theorem.

The [earlier single-chain construction](single_band_accumulating_fast.md#retiring-the-fastest-task-first) covers finite as well as infinite profiles of total deficit strictly below one. Here the phases may return to the beginning of a row repeatedly. Each such return reserves additional columns. A reciprocal sum bounds their total charge, and a strict increase of the limiting deadlines supplies the margin needed to fill the ordinary columns. The proof below treats the infinite profile. The [extension to one slower deadline](single_slow_carry.md) allows a further task of any limiting ratio $\beta\in(1,\infty]$ alongside the faster tasks.

## The phases and their cost

Write $b_i=1-\alpha_i$ and $\gamma_i=b_i/\alpha_i$. Their sums are finite since $\alpha_i\ge\alpha_0>0$. Keep the fastest task $A$ (ratio $\alpha_0$) separate and prescribe the dates of tasks $1,\ldots,m$. The cutoff $m$ will tend to infinity. Start at a phase $x_0$ and use
$$
 t_i=\left\lfloor\frac{1+x_{i-1}}{\alpha_i}\right\rfloor,\quad
 c_i=t_i-1,\quad x_i=1+x_{i-1}-t_i\alpha_i .
 \tag{1}
$$
We choose $0<x_0<\alpha_1$. Then $0\le x_i<\alpha_i$, $c_i\ge0$. Each task reserves $t_i$ columns with first-row phases
$$
 x_i,\ x_i+\alpha_i,\ \ldots,\ x_i+(t_i-1)\alpha_i
       =1+x_{i-1}-\alpha_i<1.
 \tag{2}
$$
For $t_i=1$ it reserves just $x_i$. Write $C_m=\sum_{i=1}^m c_i$ for the extra columns beyond one per task. Since $x_i=x_{i-1}+b_i-c_i\alpha_i$, summing gives the exact identity
$$
 G_m:=\gamma_0+\sum_{i=1}^m\gamma_i-C_m
  =\gamma_0-\frac{x_0}{\alpha_1}
       +\frac{x_m}{\alpha_m}
       +\sum_{i=1}^{m-1}x_i\left(\frac1{\alpha_i}-\frac1{\alpha_{i+1}}\right).
 \tag{3}
$$
Every term in the last sum is nonnegative. In particular $C_m\le\sum_{i\ge1}\gamma_i+x_0/\alpha_1$, so there are only finitely many carries ($c_i>0$). Thereafter $x_i=x_{i-1}+b_i$ is strictly increasing, with limit $L\in(0,1]$.

Pick the seed according to the fastest deadline. There is an $a>0$ such that for all large cutoffs we can arrange
$$
 \begin{array}{lll}
 \alpha_0>1/2 &: x_0=b_0+\eta<\alpha_0, & G_m\ge x_m+a,\\
 \alpha_0\le1/2 &: x_0=\eta, & G_m\ge1+a,
 \end{array}
 \tag{4}
$$
where $\eta>0$ is a sufficiently small fixed constant. To see the strict margin, first use the unperturbed seed $b_0$ or $0$. After its last carry, there is a fixed index $j$ with $x_j>0$ and $\alpha_{j+1}>\alpha_j$, since the infinite positive deficits tend to zero. This gives a strictly positive term in (3). For this fixed prefix the floor decisions and phases have right limits equal to their values at the unperturbed seed: increasing the seed slightly increases every remainder in that prefix by the same amount, even at an exact multiple. Thus the positive term persists. In the first case $\gamma_0-b_0/\alpha_1\ge0$ and $x_m/\alpha_m\ge x_m$. In the second, $\gamma_0\ge1$. Choosing $\eta/\alpha_1$ below a small fraction of the persistent term proves (4), including $\alpha_0=1/2$.

Choose $\eta$ also so that no finite remainder vanishes and $L<1$. There are only countably many excluded values: for each finite pattern of carries, a zero remainder at a given index determines $x_0$ by (1), and $L=1$ determines $x_0$ by $L=x_0+\sum b_i-\sum c_i\alpha_i$, where the sums here start at one. This gives fixed positive distances from both row ends for the limiting tail phases.

## Exceptional visits on three rows

A column in (2) provides one cell in each reference row. Number the rows from zero for this description, so their ideal dates are $p,1+p,2+p$ at phase $p$. Each task takes the first three entries of the following list in order. Start with its $t_i$ first-row dates (2). If it still needs visits, take the first one or two visits of its predecessor translated by one row. For the first task the predecessor is a pair of seed dates, with these translated positions:

| Case | First translated seed date | Second translated seed date |
|---|---:|---:|
| $\alpha_0>1/2$ | $1+x_0$ | $2$ (end of row two) |
| $\alpha_0\le1/2$ | $1+x_0$ | $1+x_0$ (two consecutive cells) |

The next task can use the first seed cell translated once more, at $2+x_0$. Only this one extra third-row cell can be needed. Across any fixed row, different successors use cells of different predecessors. A task's internal first-row gaps are $\alpha_i$, its gap to $1+x_{i-1}$ is $\alpha_i$, and the gap inherited from its predecessor is at most $\alpha_{i-1}\le\alpha_i$. For the split seed the inherited gap is $1-x_0<\alpha_0$; for the two consecutive cells it has limiting length zero. The first visit is $x_i<\alpha_i$. These inequalities are made strict before integer rounding below.

Keep all unused placeholder cells idle, with three exceptions. Delete the middle cell at $x_m$ and the third cells at $x_{m-1},x_m$ (we take $m\ge2$). Only a successor can use the last middle cell, and only a task at least two indices later can use a third-row cell of a reserved column. Thus all three deletions are available. Insert the three seed cells of the preceding paragraph, using idle cells for unneeded seeds. Each seed or deletion is at its specified column or boundary even when empty.

### Separation and integer margins

We give details because many nearly equal deadlines can require adjacent phases. Work first at the limiting ratios. Fix $K$ beyond the last carry, with at least two regular steps just before $K$, large enough that $L$ is strictly below $\alpha_{K+1}$ and the limiting tail stays in the interior with a uniform first-visit margin. Decrease $\alpha_i$ for $1\le i\le K$ by the same sufficiently small positive number and recompute (1), keeping $x_0$ fixed. For the split seed also keep $1-x_0$ strictly below the tightened $\alpha_1$. The finitely many floors are stable since their remainders are strictly interior. The later phases change by a common small translation, and there is still no later carry: their translated limit is below $\alpha_{K+1}$. The charge $C_m$ stays the same. The inequalities for visits of the finite prefix now have fixed strict margins against their original deadlines, and (4) persists with a smaller $a$. For (4) use the original density weights $\gamma_i$ and the unchanged counts of columns.

For cutoff $m>K+2$, order all prescribed interior points, including the seed and the $m+C_m$ columns. Give different columns separate ranks even if their phase coordinates coincide. The two cells of the coincident seed and any prescribed use or deletion of a particular column share that column's coordinate. Move the point of rank $j$ to the right by $\lambda j/m$ for a small fixed $\lambda>0$. The total change is $O(\lambda)$. Choose it below the finite-prefix, endpoint, tail first-visit and budget margins. Distinct columns are now separated by at least $\lambda/m$. For a regular tail link the two differences required on returns are $x_i-x_{i-1}\ge b_i$ and $x_{i-1}-x_{i-2}\ge b_i$. The latter follows from $b_{i-1}\ge b_i$. Both phase pairs are in strictly increasing order and their differences each increase by at least $\lambda/m$. This applies at the join since the last two prefix steps are regular. All earlier constraints retain their fixed strict margins. The moved seed is also used for $A$'s second visit in the split case. Denote the moved terminal phase by $X_m$. It stays a fixed positive distance from zero and one, and $G_m\ge X_m+a'$ in the split case, with fixed $a'>0$.

For the finite instances use the [slow cutoff for a summable profile](single_band_sparse_reduction.md#the-locally-finite-alternative). Specifically $m\to\infty$ with $m^2=o(N)$, $m\max_{i\le m}|e_i/N-\alpha_i|=o(1)$, and every deadline outside the selected $m+1$ has offset from $N$ of absolute value at most $W=o(N/m)$. These hold by diagonalization since $m(1-\alpha_{m+1})\to0$. Include the original uniform ordinary width in $W$. On a putative counterexample only a bounded number of these ordinary deadlines exceed $N+B$ for some constant $B$, by the [positive-offset bound](single_band_sparse_reduction.md#the-locally-finite-alternative). The count horizon is $H=N+C_m=N+O(1)$. Round each moved phase to a rank in a row of length $H-1$, and retain the order of the insertions relative to these ranks. All actual exceptional dates differ by $O(1)$ days from the indicated phases times $H$, including at the row boundaries. The $\Omega(H/m)$ margins dominate the offset approximation and rounding.

## Ordinary dates and available displacement

There are $N-m-1$ true ordinary tasks, $m+C_m$ reserved columns, and one separate task $A$. Thus the three equal reference rows of $H-1$ positions each contain exactly the true ordinary tasks and reserved columns. Write $z=d-H$ for a true ordinary offset and enlarge $W$ by a constant for this change of center. The density bound and $1/d\ge1/H-z/H^2$ give
$$
 \sum_{\rm ordinary}z\ge
 H\left(\sum_{i=0}^m H/e_i-(m+1+C_m)\right)
 =H(G_m+o(1)).
 \tag{5}
$$
The last estimate uses $m^2=o(N)$ and the uniform cutoff approximation. Cap the positive $z$ at a fixed constant using the positive-offset bound above. This loses $O(W)=o(H)$ in total. Write $\bar z$ for these capped offsets, using a cap of at least two.

**Split case, $\alpha_0>1/2$.** Give $A$ day one, insert its second visit immediately before the seed rank in row one, and give it the first day after row one. These are near $0,x_0,1$ in row units, so the first wait and gaps fit by $1-\alpha_0<x_0<\alpha_0$ and the preserved margins. Include the middle seed at the same rank as the insertion in row one, and the other middle seed after all row-two ranks. For a true ordinary position before any changes the row spacing is $H-1$. Let $E_p(u)$ be the indicator that position $u$ is after the cut at rank $p$, and denote the moved and rounded seed, penultimate and terminal ranks by $p_0,p_{m-1},p_m$. For interior ordinary dates the shifts relative to the three consecutive reference rows are
$$
 D_1=1+E_{p_0},\qquad
 D_2=3+E_{p_0}-E_{p_m},\qquad
 D_3=4+E_{p_0}-E_{p_{m-1}}-E_{p_m}.
$$
In particular the first return gap at fixed rank is $H+1-E_{p_m}$, the second $H-E_{p_{m-1}}$. For the first, the surcharge of one day occurs precisely before the terminal column. The latest ordinary first visit is $H+1$.

**Early case, $\alpha_0\le1/2$.** Finish $A$ on days $1,2,3$. Insert both middle seeds at $p_0$ and the third seed at $p_0$. The shifts are now
$$
 D_1=3,\qquad
 D_2=3+2E_{p_0}-E_{p_m},\qquad
 D_3=4+E_{p_0}-E_{p_{m-1}}-E_{p_m}.
$$
Consequently the first same-rank gap is at most $H+1$ and the second at most $H$. The latest ordinary first visit is $H+2$.

In each case fix $W+4$ high ordinary labels at the end, after all cuts, increasing $W$ to an integer if necessary. They can have $\bar z\ge1$ in the split case, since (4) and (5) give positive linear capped mass. In the early case they can have $\bar z\ge2$ by the strict lower bound $G_m>1+a$. There are linearly many qualifying labels in either case by the constant cap and integrality. These final labels meet their first and both return deadlines. All other first ordinary visits are by $H-W$, and the suffix costs $O(W)$ capped mass.

For ordinary labels keeping their three ranks in one interval between cuts, the same computations apply with the change of rank added to the respective gap. In the early case allow each step an increase of $\bar z-1$ everywhere. By (4) and (5) the sum of these allowances on the free positions is $\Omega(H)$. In the split case use $\bar z-1$ before $p_m$ and $\bar z$ afterwards. The charged length is $X_m H+o(H)$, so (4) again gives total net $\Omega(H)$. Both unions have linear size. An exact allocation follows by giving the charged positions the largest offsets first. If their complement already has positive linear sum, the charged group can stay stationary since its members all have offset at least one. Otherwise exchange labels toward the complement of largest possible sum until its sum passes a sufficiently small fixed multiple of $H$. The target has positive linear sum by averaging, each exchange changes it by $O(W)$ and the charged group retains positive linear net. This is the [charged and uncharged allocation](single_band_accumulating_fast.md#filling-the-ordinary-positions).

In a group that requires movement, [sorted proportional allocation](../binary_bands/binary_many_cuts.md#assigning-symbols-to-all-the-intervals) gives each interval its exact count with sum error $O(W)$. The interval lengths are $\Omega(H/m)$ by the phase separation, including at the two ends after reserving the suffix. Thus each has net $\Omega(H/m)$ and bounded positive allowances. The [three-permutation rank bound](single_outlier.md#early-retirements-and-positions-in-three-rows) needs only $O(W)$ net in that interval. Its permutations give all first and return dates just checked. Delete the idle cells to obtain the schedule.

## Exact density and arbitrarily large total deficit

Fix any integer $k\ge1$. Use $6k$ deadlines $2P/3$. Also use one deadline $P\,2^j/(2^j+1)$ for $1\le j\le t$ and repeat the last deadline. Write $n_f=6k+t+1$ and choose $P$ a sufficiently large multiple of $3\prod_{j=1}^t(2^j+1)$ with $P/2^t\to\infty$. Give $P-n_f-3k-1$ ordinary tasks deadline $P$. The exceptional reciprocal weights in units of $1/P$ total
$$
 n_f+3k+\sum_{j=1}^t2^{-j}+2^{-t}=n_f+3k+1 .
$$
The density is exactly one and the task count is $N=P-3k-1$. The limiting deficit sum is $2k+\sum_{j\ge1}1/(2^j+1)>2k$, and infinitely many distinct faster ratios survive. [Physical and compacted calendar checks](../../scripts/calendars/check_single_band_carries.py)
