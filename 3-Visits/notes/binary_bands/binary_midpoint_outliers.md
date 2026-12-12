# Bounded exceptional tasks that can start in the middle row or in the tail

Suppose two groups of $m,b=\Omega(g)$ tasks have deadlines $g+o(g)$ and $2g+o(g)$ uniformly as $g\to\infty$. There are a bounded number $q$ of additional tasks. Fix $c,\eta>0$. Allow an arbitrary mixture of the following three ranges of exceptional deadlines:
$$
[cg,\ (2/3+o(1))g],\qquad
[(3/2+\eta)g,\ (2+o(1))g],\qquad
[(3+\eta)g,\ \infty).
$$
At total density at most one, all sufficiently late instances are feasible for three visits. There is no parity condition. The first range is the [bounded faster-exception theorem](resonant_bounded_outliers.md), and the other two ranges use dates after the third ordinary row.

## The weighted count for the three rows

It suffices to rule out a counterexample sequence. Pass to a subsequence where each exceptional deadline divided by $g$ converges in the extended real line, with fixed group counts. A task in the middle range with limit $2$ can be included among the ordinary long tasks. If a deadline divided by $g$ tends to infinity, set that task aside until the end, since the full schedule after compaction has $O(g)$ days, even if we append three visits for every such task. If only the first range remains, use the bounded faster-exception theorem. Hence assume that at least one remaining task is either in the middle range with limiting ratio strictly below $2$, or in the last range with finite limiting ratio.

Denote the three remaining exceptional groups by $F,M,S$. Give their tasks weights $3,1,0$, respectively. Put $H=2m+b+3|F|+|M|$, $h=\lfloor H/2\rfloor$ and $\epsilon=H-2h$. As in the bounded faster-exception theorem, ordinary density gives $H\le2g+o(g)$. If along a subsequence $h/g$ stays below one by a fixed margin, finish all exceptional visits first and schedule the ordinary tasks with periods $p,2p$ in fixed residues, choosing $p=m+\lceil b/2\rceil$. The linear margin absorbs the preceding $O(q)$ days. We can thus assume $h/g\to1$. Let $s_i=d_i-h$ and $z_i=f_i-H$ be the two ordinary offset types, bounded in absolute value by an integer $W=o(g)$ with $W\ge2$.

Represent each $F$ task by three distinct placeholders of long deadline $H$, each $M$ task by one such placeholder, and each $S$ task by none. The resulting two-band counts have weighted total $H$. The ordinary tangent inequality gives
$$
2\sum s_i+\tfrac12\sum z_i\ge
\epsilon m+\frac H2\sum_{i\in F\cup M\cup S}(H/e_i-j_i)
\ge \epsilon m+\Omega(g),
$$
where $j_i=3,1,0$ is the exceptional weight and placeholders have zero offset. The first inequality follows by bounding ordinary density below by its tangent at $H/2,H$. In the second inequality, the first-range summands are at least $-o(1)$, middle summands are bounded below by a positive constant, and finite-limit slow summands are positive in the limit. There is at least one of the last two sorts.

Use the ordinary [binary short- or long-source pattern](binary_sublinear_width.md), choosing individually scheduled labels from the genuine ordinary tasks. A pattern always exists. In the only fallback that needs checking, absence of both genuine patterns would allow at most two positive offsets of size at most $W$, contradicting the strict tangent gain. Capping offsets, choosing endpoints and allocating permutations now proceed by the binary proof. We describe the prescribed changes.

## Placing the early and middle first visits

The $X$ long symbols appear in rows one and three, and $Y$ labels occupy the corresponding positions in row two. Force the $3|F|$ first-range placeholders into $X$ and the $|M|$ middle-range placeholders into $Y$. Any necessary exchanges after the prescribed endpoint choices cost $O(qW)$. The individually scheduled long tasks are genuine, and the endpoint choices can avoid all placeholders as in the faster-exception theorem. Enlarge the endpoint parameter $W+4k+8$ to $W+4k+8+3q$, ensuring the later margin for genuine $Y$ visits. The additional endpoint cost is $O(kq)$.

For a fixed $0<\alpha<\min(c/4,1/8)$ put the first-range placeholders in a consecutive stationary block at ordinary column $\lfloor\alpha h\rfloor$. They have overall rank capacity $k_0\ge k$. Each actual $F$ task receives three of their row-one dates, all before $cg$, exactly as in the faster-exception proof. Discard their later visits.

Prescribe $|M|$ virtual positions of row two within $O(q(W+1))$ columns of $h/2$, assigning the middle placeholders to those positions. The corresponding row-one and row-three symbols are genuine $X$. In binary endpoint cases 2 and 3, there is a linear supply of $X$ with nonnegative overall rank capacity, of which $|M|$ can be placed in fixed columns. In case 1, choose any otherwise unused genuine $X$ for each such position. Take $W$ distinct real symbols of $s_i\ge1$ as a list $D$ for that symbol $X_i$ and use the three blocks
$$
D X_i,\qquad D X_i,\qquad X_i D.
$$
There is a linear supply of these real symbols. Each moves later by only one position, and the virtual symbol moves earlier by $W$, legal even at its least possible rank bound $z_i+k_0\ge-W$. The designated row-two position is its virtual cell. Each block has identical lengths and real counts in the three rows. Concatenating the bounded number of blocks consumes $O(q(W+1))$ cells. In both cases the total positive capacity lost to prescribing these blocks is $O(qk(W+1))=o(gk)$ after capping.

The remaining central intervals before, between and after the two prescribed regions have lengths $\Theta(g)$ (omit an empty prescribed region). Split the scalar capacities proportionally up to $O(W)$ by the [sorted exact-size sampling argument](resonant_bounded_outliers.md#when-ordinary-tasks-can-supply-the-early-and-late-visits). Each central interval has $\Omega(gk)$ capacity, enough for its $O(kW)$ rank-sweep. Both patterns therefore give all their original date bounds. Each $M$ task is first visited in its prescribed row-two position on day $(3/2+o(1))g$. The order of the genuine $Y$ labels can be chosen after marking the midpoint positions, so the prescribed qualifying endpoint labels are available where required.

## Finishing the outliers without disturbing tight returns

The binary tail starts at day $3h+O(k+1)=(3+o(1))g$ and begins with its $Y$ list in row-two order. Start by processing the $Y$ entries in the left endpoint region. This prefix of the tail contains $O(W+k+q)=o(g)$ entries, and contains none of the middle placeholders. Immediately afterwards insert two consecutive visits to every $M$ task and three to every $S$ task, in any order between tasks. Suppress both ordinary tail occurrences of every middle placeholder, leaving their unused positions empty if necessary for counting dates. Now every $M$ task has its return by $(3+o(1))g$, at most $(3/2+o(1))g$ after its first visit. Every $S$ task starts and finishes by $(3+o(1))g$. The fixed $\eta$ ensures all these dates meet the actual deadlines.

Check the delayed genuine visits. Those $Y$ first returns before the insertion are unchanged. For every later genuine $Y$, all the left endpoint's $W+4k+8+3q$ real symbols preceded its row-two position. Thus $x-j\ge W+4k+8+3q$ where $x$ is the row-two position of the $j$th $Y$. The first return gap before the insertion was $H-2k+j-x$ in either binary pattern. Adding at most $3q$ dates therefore leaves the gap below $H-W$. The later gaps of the individual $D$ tasks in the long-source pattern and all final $X,Y$ gaps have margin $\Omega(g)$, more than the $3q$ added dates. Every other ordinary wait and return occurs before the insertion. Finally delete the unused positions and append any previously set-aside tasks. This gives a complete schedule.
