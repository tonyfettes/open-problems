# An integral reciprocal sum for finitely many slow exceptions

Let $M$ ordinary tasks have deadlines uniformly $N+o(N)$, where $N\to\infty$ is the total number of tasks. A fixed nonempty list of other tasks has finite limiting deadline ratios $\beta_i>1$ in units of $N$. Assume density at most one and
$$
                     K=\sum_i 1/\beta_i\in\mathbb Z.
$$
We prove eventual feasibility when some $\beta_i<2$. The [bounded-outlier proof](bounded_arbitrary_exceptions.md) handles the case when all ratios are at least two. All dates in a normalized three-row calendar below are in units of the reference row length, which is $N+O(1)$. A date clipped at 3 is put after all ordinary positions. Simultaneous visits occupy consecutive days. Every prescribed exceptional date has a fixed limiting deadline margin.

## Reserving a group of equal ratios

Write each rational rate $1/\beta=h/m$ in lowest terms. At that rate remove disjoint groups of $m$ tasks as long as possible. Each removed group has integral reciprocal sum $h$. The remainder has integral reciprocal sum too. In particular, at a rational rate $h/m$ its multiplicity is less than $m$.

A removed group can contribute exactly $h$ insertions to every first-return window and at most $h$ to every second-return window except on one arbitrarily short prescribed interval near phase zero, where one extra insertion is allowed. It uses $h$ slots in row one. The following construction allows unused slots to stay idle. It also permits the exceptional intervals for finitely many groups to be disjoint.

Take $h$ slots in each row at phases $u_j=(j+c)/h$, $0\le j<h$, with $0<c<1$. Cycle the $m$ labels in chronological order until the last slot, then complete their visits at the tail. Equivalently, give a label its first three cyclic dates clipped at 3. No fourth visit occurs within the rows since $m>h$. Initially the untruncated gaps equal $m/h$. Initial waits and gaps strictly shortened by tail clipping already have strict margins because the unperturbed slots are interior.

For $h<m<2h$, put $a=m-h$. The return edges between grid phases are $j\mapsto j+a\bmod h$. A nonwrapping edge occurs from row one to two and from row two to three. A wrapping edge can occur only from row one to three. The edges form a single cycle since $\gcd(a,h)=1$. Remove the wrapping edge from $h-a$ to 0. Choose arbitrarily small perturbations of the $h$ phases, equal across all rows and strictly decreasing along the remaining directed path. All its return gaps become strictly less than $m/h$. Move the third-row copy of slot $j=0$ a little farther to the left than the perturbation of its omitted predecessor. This shortens the last required return too. Ordering and all previous strict margins persist. Row one and row two still have identical phases. Moving that single third-row slot earlier increases the second-window count by one precisely between its new and old phases. Choose $c/h$ in the desired open interval inside $(0,1/h)$, then make the perturbations sufficiently small.

For $2h<m<3h$, only nonwrapping edges from row one to three are needed, with increment $m-2h$. Decreasing perturbations along these paths suffice without moving any third-row copy separately. For $m=2h$ the primitive group has $h=1$; move its third-row slot slightly earlier. For $m\ge3h$ no return within the rows needs tightening. Labels whose first visit is appended begin strictly before their limiting deadline when $m>3h$. For $m=3h$ every label has already started strictly before 3. These constructions establish the claimed counts.

## A nonempty remainder

Write $k$ for its integral reciprocal sum. Set aside one task of largest rate $w$; call it $A$. The other tasks are nonempty because $0<w<1$. Order their true rates in decreasing order. Multiply them by a common factor slightly above one to give trial rates $p_1\ge\cdots\ge p_l>0$, all below one. Their sum is
$$
 \sigma=k-w+\delta,\qquad 0<\delta<w .
$$
Choose $a_0$ just below $w-\delta$ and positive. Define $a_i=\{a_{i-1}+p_i\}$; avoid the finitely many seed values giving a zero phase. As in the [lattice-window proof](fixed_slow_carry.md#an-insertion-schedule-on-three-rows), the carries sum to $k-1$. Use the first three positive dates $(a_i+j)/p_i$, $j=0,1,2$, before clipping.

Here are the two modifications needed for an integer total. Write $u$ for a fixed point of $(0,\min(1,1/w-1))$. The indices whose **true** rate equals $w$ form an initial block, possibly empty. Translate all three selected positive dates of every member of this block to the right by the same small constant $\tau$, before clipping. When the block is empty take $\tau=0$. When it is nonempty, with size $b$, its limiting first phases prior to translation have numerators $\{(i+1)w\}$ for $1\le i\le b$. None is zero: for a rational $w$ its reduced denominator exceeds $b+1$ by the full-group removals, and for irrational $w$ this is automatic. Choose $\tau>0$ sufficiently small that all translated first waits still fit strictly below $1/w$, with $\tau<u/2$. If there is a lower rate after the block, also take $\tau w<u(w-w_{\rm next})/2$. Now take $\delta$ and the seed displacement sufficiently small. With or without a block,
$$
                         a_0/p_1+\tau>1.
$$
In the empty-block case the limiting ratio on the left is $w/w_1>1$ for the largest remaining true rate $w_1$. Give the set-aside task the dates $1+u,2+u,3$; its first wait and both gaps are strictly below $1/w$.

For clarity, first count just the $l$ tasks other than $A$. Write $s$ for the beginning of a window of length one. The full translated lattices bound the counts of retained appointments, apart from visits clipped to the tail, which follow all ordinary visits. For each translated index the floor calculation uses $s_i=s-\tau$; otherwise put $s_i=s$. It gives the bound
$$
 k-1+\lfloor s_1p_1-a_0\rfloor-\lfloor s_lp_l-a_l\rfloor
 +\sum_{i=1}^{l-1}
 \bigl(\lfloor s_{i+1}p_{i+1}-a_i\rfloor-\lfloor s_i p_i-a_i\rfloor\bigr).
$$
Within the translated block the rates are equal. Within the untranslated block each intervening difference is nonpositive. For $s\ge u$ the boundary difference is nonpositive by the choice of $\tau$; for $0\le s<u$ it is at most one. If all indices are translated there is no boundary difference. In that case the last floor is at least $-2$ for $0\le s<u$, and at least $-1$ for $s\ge u$. In every other case it is at least $-1$ throughout.

For $0\le s\le1$ the initial floor is at most $-1$. Hence the count is at most $k$ on $[0,u)$ and at most $k-1$ on $[u,1]$. For $1\le s<2$ the initial floor is at most zero, and still at most $-1$ just to the right of 1. The count is therefore at most $k$ on the second range and at most $k-1$ near its left endpoint. At $s=0$ the number of actual first-row visits is at most $k-1$: before any translation the floor sum telescopes to $k-1$, and delaying previously selected **positive** visits does not increase the first-row count. These finite half-open window counts are right-continuous.

Adding $A$ contributes $\mathbf1_{t\ge u}$ to the first-return window beginning at $0\le t<1$, and one to the second-return window beginning at $1+t$. In particular the remainder uses at most $k-1$ slots before the end of row one. Everywhere its first and second counts are at most $k,k+1$, respectively. On a fixed interval just to the right of zero the bounds improve to $k-1,k$. Restore each removed group as above, choosing disjoint extra intervals inside a proper subinterval of this improved region. The combined first and second counts are at most $K,K+1$; on a remaining interval of positive length they are at most $K-1,K$. The first-row count is at most $K-1$.

## When every rate is in a complete group

Choose a primitive group with rate $p>1/2$, possible under the theorem's hypothesis. Write $m$ for its count and $h=mp$ for its integer mass. Complete one ordinary task on days 1,2,3. Normalize the three rows of the other ordinary tasks to length one. Reserve two members of the chosen group as guards. For $i=1,2$ use dates $1+x_i,2+y_i,3$, choosing
$$
 0<x_1<y_1<x_2<y_2<1/p-1 .
$$
Both guards meet their limiting deadline strictly. Their two window counts at ordinary phase $t$ are $\sum_i E_{x_i}(t)$ and $2+\sum_i E_{y_i}(t)-\sum_i E_{x_i}(t)$, with $E_x(t)=\mathbf1_{t\ge x}$. Both are at most two everywhere and at most one on $(x_1,y_1)$.

The other $m-2$ labels use an equally spaced grid of total rate $\lambda=(m-2)p'$, where $p'>p$ is sufficiently close to $p$ that $h-2<\lambda<h-1$ and $p'<1$. Here $m\ge3$. Cycle their labels, keeping three positive visits per label and clipping at the tail. Choose the grid phase so that exactly $h-2=\lfloor\lambda\rfloor$ grid dates lie in the first row. Every unit window has at most $h-1$ grid dates; each label starts within $1/p'$ and returns at gaps at most $1/p'$. Consequently the chosen group's two window counts are both at most $h+1$ everywhere and at most $h$ on $(x_1,y_1)$. Its first-row count is at most $h-2$. Put the other groups' disjoint extra intervals in a proper subinterval of $(x_1,y_1)$, choosing $x_1,y_1$ sufficiently close to zero. The total two window counts are at most $K+1$ everywhere and at most $K$ on a fixed smaller interval; the first-row count is at most $K-2$.

## Filling the ordinary calendar

In the nonempty-remainder case, reserve an ordinary task for days 1,2 and the start of row two. Use $M-1$ other ordinary tasks in three permutations. Before slow insertions their fixed-rank gaps are $M,M-1$. With insertions they are at most $M+K$ everywhere and at most $M+K-1$ on the improved interval. The latest ordinary first date is at most $M+1+(K-1)=M+K$. Select the reserved task with deadline at least $M+K$; its third visit is by $M+K+1$, and its second is on day 2.

In the complete-group case the early retirement gives base gaps $M-1$ on both returns. Their combined bounds are again $M+K$ everywhere and $M+K-1$ on the improved interval. The last ordinary first visit is by $3+(M-1)+(K-2)=M+K$.

In either case the actual density bound and $1/d\ge 1/M-(d-M)/M^2$ give
$$
           \sum_{\rm ordinary}(d-M)/M\ \ge\ \sum_{\rm slow} M/e_i=K+o(1).
$$
On a putative failing subsequence the [one-band positive-offset bound](single_band_sparse_reduction.md#the-locally-finite-alternative) caps positive offsets at a fixed integer with total loss $O(W)=o(M)$, where $W=\max_{\rm ordinary}|d-M|+O(1)$. Integrality supplies linearly many labels with capped offset at least $K$. Reserve $W+O(1)$ of them for the suffix, so earlier ordinary first dates meet all their deadlines. Use the smaller charge $K-1$ on a closed positive-length subinterval of the improved region and $K$ elsewhere. The average charge is strictly below $K$. The [two-charge allocation and three row permutations](single_band_carries.md#ordinary-dates-and-available-displacement) therefore fill all remaining intervals with positive net allowance or stationary labels whose offsets already suffice. All cuts are fixed; coincident appointments are consecutive before the corresponding ordinary rank in every row, with no ordinary label between them. Row-boundary appointments go between rows, and the clipped visits follow every row. Rounding changes the slow dates by $O(1)$, within their fixed margins. Deleting idle days completes the schedule.
