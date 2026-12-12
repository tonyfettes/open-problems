# A numerical positive-offset cap for a fixed number of exceptions

Let an instance of density at most one have $n$ ordinary tasks with integer deadlines $d_i$ and $B\ge1$ exceptional tasks with deadlines $e_j$. Put
$$
 w=\max_i|d_i-n|,\qquad W=1+w+3B,\qquad k_0=12B,\qquad C_B=3B+2k_0=27B .
$$

**Cap or schedule.** Assume $n\ge200W$ and every $e_j\ge3B$. If at least $3k_0=36B$ ordinary deadlines reach $n+C_B$, the instance has a three-visit schedule. Consequently any failing instance under these hypotheses satisfies
$$
 \#\{i:d_i\ge n+27B\}\le36B-1,\qquad
 \sum_i\bigl((d_i-n)-27B\bigr)_+\le (36B-1)w .
$$
In particular the positive ordinary offsets may be capped at $27B$ with the displayed loss. All quantities here use the actual instance. If the number of exceptions is only bounded above by $B$, these same sufficient bounds still work by reserving a prefix of $3B$ days and deleting unused days.

## Proof of the scheduling alternative

Give each exceptional task three consecutive visits during the first $3B$ days. For the ordinary calendar use the tighter deadlines $d'_i=d_i-3B$ and offsets $s_i=d'_i-n$. These deadlines are positive and $|s_i|\le W$. A schedule meeting them can follow the prefix: adding $3B$ to its first dates is covered, and return gaps do not change.

The tangent inequality $1/d_i\ge1/n-(d_i-n)/n^2$ and ordinary density at most one imply $\sum_i(d_i-n)\ge0$, hence $\sum_i s_i\ge-3Bn$. Let $k$ be the largest positive integer for which at least $3k$ labels have $s_i\ge2k$. The hypothesis gives $k\ge k_0$ and $2k\le W$. At most $3k+2$ offsets exceed $2k+1$, by maximality at $k+1$ and integrality. Write $u_i=\min(s_i,2k+1)$. The loss at each affected label is at most $W$, so
$$
                      \sum_i u_i\ge-3Bn-5kW.
$$
If $b$ labels have $u_i\ge-k$, then $\sum_i u_i\le(3k+1)b-kn$. Since $3B\le k/4$, $W\le n/200$ and $3k+1\le4k$, this gives $b\ge29n/160>n/6$. In particular $b>W+3k$.

Use the [early-retirement calendar](../single_band/single_cluster_frame.md#choosing-how-many-tasks-retire-early). Of the $3k$ qualifying labels choose $2k$ for its special positions between rows and $k$ for the last $k$ ranks of its fixed suffix. Choose another $W-k$ labels of offset at least $-k$ for the rest of the suffix. Retire $k$ other ordinary labels in the first $3k$ days of the ordinary calendar; all their first dates are at most $n-W$. For the special labels the latest first visit is $n+k$ and the two gaps are at most $n$. The first $W-k$ suffix labels start by $n-k$, the last $k$ by $n+2k$, and the remaining prefix starts by $n-W$.

The moving prefix has $n-W-3k$ ranks in each of three rows. For an increase of $j$ ranks its actual gap is at most $n-k+j$, so the permitted increase of label $i$ is $u_i+k$. Removing the $W+3k$ fixed or retired labels costs at most $(W+3k)(3k+1)\le10kW$ in this allowance. The moving labels therefore retain
$$
             \sum_{\rm moving}(u_i+k)\ge nk-3Bn-15kW
                   \ge \tfrac{27}{40}nk > 6(3k+1)W .
$$
The last strict inequality follows from $6(3k+1)W\le24kW\le3nk/25$. The [all-real three-permutation bound](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) requires net allowance at least $6PQ$, with $P$ bounding positive moves and $Q$ bounding the magnitude of negative allowances. Here $P=3k+1$ and $Q=W$. Its permutations give both required returns. The cap assertion follows by contraposition; each excess above $C_B$ is at most $w$.

## A finite-width corollary

Assume
$$
 n\ge 2{,}000{,}000(1+w+3B),\qquad n\ge12B\max(1,w).
$$
If some exceptional deadline is at most $n/(12B)$, the whole instance has a three-visit schedule. In the same width range the cap-or-schedule assertion applies to every exceptional list.

Indeed the ordinary density is at least $n/(n+w)$. If $w=0$, a nonempty exceptional list is incompatible with density at most one. For $w>0$ this lower bound forces every exceptional deadline to be at least $(n+w)/w\ge12B+1$. Thus the initial $3B$-day prefix is available. Removing the task with $e_j\le n/(12B)$ alone saves at least $12B/n$ density. The sum of reciprocal increases on all ordinary tasks when shortening their deadlines by $3B$ is at most
$$
 \frac{3Bn}{(n-w)(n-w-3B)}<\frac{5B}{n},
$$
since both denominator factors are at least $9n/10$. After deleting all exceptions the tightened ordinary instance still has density at most one and its width around $n$ is at most $w+3B$. The [single-band theorem with numerical width constant](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) now schedules it. Prepending the exceptional triples completes the construction.

At the other end, a deadline at least $3(n+B)$ can always be handled by appending its three visits to a compacted schedule of the other tasks. This also works for several such deadlines. These estimates allow a fixed-$B$ analysis in the displayed width range to restrict the remaining exceptional ratios to $[1/(12B),\,3(n+B)/n]$ and use the explicit ordinary cap above. They give no cutoff for intermediate ratios with fewer than $36B$ high ordinary deadlines, nor a value for the unrestricted large-minimum threshold.

## A bound on the total faster-task deficit

Under the cap-or-schedule hypotheses, let $N=n+B$ be the total task count. In any failing instance at most $37B-1$ tasks, including the exceptional ones, have deadline above $n+27B=N+26B$. Each of these contributes less than one to $\sum_i(1-N/d_i)_+$. Each other task contributes at most $26B/N$. Density at most one gives $\sum_i(N/d_i-1)\le0$. Hence the actual deadlines satisfy
$$
 \sum_i(N/d_i-1)_+\ \le\ \sum_i(1-N/d_i)_+\ <\ 63B,
 \qquad
 \sum_i(1-d_i/N)_+\ <\ 63B.
$$
The second inequality uses $1-d_i/N\le N/d_i-1$ when $d_i<N$. Thus a bound on the exceptional count outside even one sufficiently narrow band already bounds the total relative deficit from below on a failing instance.

For an integer $L\ge1$ and $\eta>0$, order the deficits as $b_1\ge b_2\ge\cdots$, padding by zeros. Among
$$
  \ell_j=2^{j+1}L,\qquad 0\le j<\lceil126B/\eta\rceil,
$$
some index has $\ell_j b_{\ell_j+1}<\eta$. Otherwise each disjoint block $2^jL<i\le2^{j+1}L$ would contribute at least $\eta/2$ to the sum, contradicting the strict $63B$ bound. This selects a single finite prefix with tail width less than $\eta/\ell_j$; the estimate does not assert that all longer prefixes meet the same tolerance.
