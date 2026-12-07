# Two populated bands near a 1:2 ratio with sublinear width

For each fixed $\eta>0$, consider deadlines in the two bands $g\pm w,2g\pm w$, with each band containing at least $\eta g$ tasks. If $w=o(g)$ as $g\to\infty$, every instance in this family with density at most one eventually has a three-visit schedule. We take $g,w$ integral: a real center may be rounded to the nearest integer and the width enlarged by at most two days.

Let the counts be $m$ and $2r+\epsilon$ with $\epsilon=0,1$. Set $h=m+r$, $R=2h+\epsilon$. If $R\le2(g-w)$ use residues of periods $g-w$ and $2(g-w)$; the necessary capacity is $2m+2r+\epsilon=R$. Otherwise $R>2(g-w)$; using density to compare each task with its nominal weight gives $R\le2g+2w$ (a short task contributes $2-2g/d\le 2w/d$, and a long task $1-2g/e\le w/e$). Thus the offsets $s_i=d_i-h$, $z_i=e_i-R$ have absolute value at most some integer $W=o(g)$, which we enlarge to at least 2. Both $m,r$ are bounded below by fixed positive multiples of $g$, and $h$ is comparable to $g$. The tangent inequality for reciprocals at periods $R/2,R$ yields
$$
   2\sum s_i+\tfrac12\sum z_i\ge\epsilon m.
$$
Indeed the tangent inequality is $2\sum (2d_i-R)+\sum(e_i-R)\ge0$.

## Selecting the exceptional visits

Choose the largest positive $k$ for which at least $20k$ shorts have $s_i\ge20k$ or at least $20k$ longs have $z_i\ge20k$. If neither occurs even at $k=1$, put $k=1$. The positive offsets can all be capped at $40k$ at total loss $O(kW)$: in each type fewer than $20(k+1)$ exceed $40k\ge20(k+1)$. Use capped values, still denoted $s_i,z_i$, in displacement estimates. In particular the total of all negative parts is $O(kg)$, and the tangent lower bound loses at most $O(kW)$. We have $k=O(W)$.

If the short type supplied $20k$ high values, use the first of the following two patterns; if only the long type qualified, use the second. If none qualified, choose the first if some short has $s_i\ge1$ and a different short has $s_i\ge0$. Otherwise the second pattern is available, apart from the exactly homogeneous even case which is periodic. To see this, it needs one $z_i\ge1$, and, for even parity, a second $z_i\ge0$. If both patterns fail, a positive short offset can only be the unique nonnegative short, and it brings losses $\Omega(m)$ from the other shorts. Likewise a positive long offset in even parity can only be the unique nonnegative long, with $\Omega(r)$ losses. No positive long offset exists in odd parity if the second pattern fails. At most two positive offsets, each $O(W)$, cannot cover either linear loss. If all offsets are nonpositive, the tangent requires even parity and zero offsets throughout.

Rows $I_1,I_2,I_3$ permute the same ordinary symbols. Ordinary short symbols are real. Each virtual symbol represents an $X$ long task in rows one and three; its row-two position is filled by a $Y$ long task. Within the tail, order $Y$ according to row two and $X$ according to row three. Individual lists of repeated letters below use the same order on each occurrence.

* Short source. Choose lists $A,C$ of $k$ short tasks each, with $s_A\ge0$, $s_C\ge k$. There are $r$ tasks in $X$ and $r+\epsilon$ in $Y$. Use
$$ AA\ I_1\mid CA\ I'_2\mid C\ I_3\ C\mid YXY.$$
Here $I'_2$ inserts one additional $Y$ when $\epsilon=1$. The three segments before the tail have lengths $h,h+\epsilon,h$. Every member of $A,C$ meets its deadline: $A_j$ visits $j,k+j,h+k+j$ and $C_j$ visits $h+j,R+j,R+h-k+j$. A real symbol whose position in $I_2$ precedes the optional insertion tolerates both rank increases $s_i$; this is because the base gaps are $h,h+\epsilon-k$. A real symbol after the optional insertion will be fixed with $s_i\ge1$; all other symbols after the insertion are virtual. Virtual overall increases can be up to $z_i+k$. First visits to real symbols require attention only at the last $W$ positions of row one.

* Long source. Choose $k$ arbitrary short tasks $A$ and $t=2k-\epsilon$ long tasks $D$. Their first visits occur in increasing deadline order on days $R-k+\epsilon+1,\ldots,R+k$. Under the high-source condition there are enough tasks of $z_i\ge k$ for all these dates; for $k=1$ without a high source the weaker fallback conditions above suffice. The other long tasks split into $X,Y$ of equal size $r'=r-k+\epsilon$. Write $b=h-2k+\epsilon$. Use
$$ AAA\ I_1\ I_2\ D\ I_3\ YDDXY.$$
The three equal ordinary rows have length $b$. The $j$th member of $A$ visits on days $j,k+j,2k+j$; it starts and returns within $k$ days, and all $A$ jobs finish by $3k$. The first return gap of a $D$ job is $t+b+r'=h+r'$, and its last gap is $t$. Both are below $R-W$ for sufficiently large $g$ since $m=\Omega(g)$. Real symbols can increase rank by $s_i$ at each step (the two base gaps are $b,h$); virtual symbols can increase by $z_i+2k$ overall. The last day of row one is $h+k+\epsilon$.

In the short pattern, let $x$ be the position of the $j$th $Y$ among the physical slots of $I'_2$. Its first return gap is $R-2k+j-x$. In the long pattern let $x$ be its position in $I_2$; the gap is again $R-2k+j-x$. Its first day is at most $R$ in the short pattern and $R-k+\epsilon$ in the long pattern. For all $Y$ the final gap is $2r+\epsilon$ in the short pattern and $2r'+2t$ in the long pattern. For the $j$th $X$ in the order of $I_3$, write $x$ for its column there. Its final gap is $h+r+\epsilon-k+j-x$ in the short pattern and $b+r'+2t+j-x$ in the long pattern. Both are at most $h+r+O(k)$ since $j\le x$. Since $m=\Omega(g)$, all these final gaps are below $R-W$. Every $X$ starts in row one.

## Capacity and endpoint symbols

Initially put the largest remaining long offsets in $X$, the others in $Y$. For odd parity in the short pattern first remove a median long and give it to $Y$; at cost $O(W)$ one can now analyze equal halves. After removing special tasks, the sum of the caps on increases,
$$2\sum_{\rm real}s_i+\sum_X(z_i+k_0),\qquad k_0=k\text{ or }2k,$$
is at least $|X|k+\Delta/2-O(kW)$, where $\Delta=\sum_X z_i-\sum_Y z_i\ge0$ denotes the difference of the two equal sorted halves before any exchanges. The estimate follows from the capped tangent inequality and the fact that the $O(k)$ removed tasks have offsets of absolute value at most $W$.

We will sometimes need $O(W)$ long tasks satisfying $z_i\ge z_0$ in each of $X$ and $Y$, when $\Omega(g)$ long tasks meet this condition. The upper half already contains $\Omega(g)$ qualifying tasks. If necessary take the smallest $O(W)$ qualifying members of $X$ and exchange them with the largest nonqualifying members of $Y$. The eligible pool in $X$ and ineligible pool in $Y$ then both have size $\Omega(g)$. For a separator $t$ between the original halves, the sum of the selected $z_i-t$ in $X$ and $t-z_i$ in $Y$ is $O(W/g)\Delta$, by averaging the smallest deviations within these two pools. Thus the lower bound on capacity retains $|X|k-O(kW)$. An exchange of only $O(k)$ arbitrary members can always be afforded directly at cost $O(kW)$.

Put $B=W+4k+8$. It suffices to rule out an infinite sequence of counterexamples, so pass to a subsequence on which the fractions of short tasks with $s_i\ge1$ and long tasks with $z_i\ge0$ have limits. We prescribe endpoint blocks of $O(W)$ positions in each row. Removing their symbols from the displacement problem loses at most $O(kW)$ net capacity, since individual positive caps are $O(k)$.

1. If a positive fraction of the short tasks have $s_i\ge1$, fix $B$ such real symbols at both ends of each ordinary row. With the short pattern insert the extra $Y$, if present, immediately before the fixed suffix. In the long pattern append a further $k+\epsilon$ fixed virtual symbols to the suffix; these positions protect all real first visits later than day $h$. Use genuinely high long tasks ($z_i\ge0$) for the $X$ and $Y$ occupying those extra positions. A long-source pattern in this case has $20k$ high long tasks available before choosing $D$: if no high source had qualified at $k=1$, the first pattern would have been chosen. Arbitrary swaps for these $O(k)$ labels cost $O(kW)$. Now every other $Y$ starts at least $B$ days before its latest possible row-two day, and has at least $B$ preceding real symbols, giving $x-j\ge B$. The extra odd $Y$ also has the full suffix after it. Thus their deadlines and all real first visits hold.

2. Otherwise suppose a positive fraction of long tasks have $z_i\ge0$. Use the median exchange to assign $O(W)$ such tasks to guard positions in both $X$ and $Y$. Fix $B$ qualifying virtual symbols as the suffix, which puts every real first visit by $h-W$. Build a prefix containing $B$ real symbols as follows. At least half the shorts satisfy $s_i\ge-ck$ for some constant $c$ depending only on the two population fractions, by the $O(kg)$ bound for total negative offsets. Choose $B$ such tasks. In batches $N$ of at most $\max(1,\lfloor k/2\rfloor)$ such real symbols, use two disjoint lists $D_1,D_2$ of $\lceil ck\rceil$ qualifying virtual symbols. Put the following packet into the three rows:
$$D_1D_2N,\qquad D_1ND_2,\qquad ND_1D_2.$$
Every real in $N$ moves earlier by $\lceil ck\rceil$ on each step. Each virtual symbol moves later overall by $|N|\le k$. The total number of donor symbols is $O(B+k)=O(W)$. The inserted odd $Y$, when present, goes immediately before the fixed suffix. Assign qualifying $Y$ tasks on all virtual positions in the prefix and suffix, including this optional insertion. They have deadline at least $R$, which bounds their first day and their first return. Every other $Y$ has $B$ real symbols before its position and $B$ positions after it, meeting its tighter deadline.

3. Otherwise both fractions tend to zero. Then the sum of positive offsets after capping is $o(gk)$, and the loss $O(kW)$ is also $o(gk)$. The tangent implies the total absolute negative offset is $o(gk)$. All but $o(g)$ tasks in each class have offset at least $-k/8$. We may assume $k\ge8$, since along a subsequence with $k<8$ almost all long tasks would have nonnegative integer offsets. In particular the $20k$ high tasks from the chosen source exist. Use the prefix and suffix in part 2 with these mild offsets in both groups. A qualifying virtual now has overall capacity at least $7k/8$, enough for every packet. Assign mild $Y$ to all guard positions by the preceding median exchange. Their first return is at most $R-2k$. In the long pattern their first day is at most $R-k+\epsilon$. In the short pattern append $k$ further fixed real tasks after the virtual suffix, chosen from the high short source. The extra odd $Y$ goes just before these last $k$ reals. Every $Y$ then starts no later than $R-k$, and the appended short tasks accommodate the one-cell insertion. Remaining first-visit and return bounds follow as in part 2.

## Filling the central permutations

The remaining real bounds are $s_i$ per step, and virtual bounds $z_i+k_0$ overall. Their positive parts are bounded by $P=42k$ and their absolute negative parts by $W$. Their weighted net capacity is at least $|X|k-O(kW)$, where $|X|=\Omega(g)$ is the original size before removing endpoint symbols.

In the [rank-sweep construction](binary_rank_sweep.md), a net capacity of $80WP$ suffices when the largest demand is $W$ and the largest positive capacity is $P$. Indeed each positive block has at most $2W$ symbols and the total range of its capacities across successive blocks is at most $P$. Each negative block has at most $2P$ symbols, and their total range of demands is at most $W$. The initially reserved positive block, discarded partial positive block and incomplete negative block each lose at most a constant times $WP$. The original four-pair calculation therefore applies with every $W^2$ replaced by $WP$. Since $W=o(g)$, the available net capacity eventually suffices. Concatenating these permutations with the prescribed endpoints gives the desired rows and verifies every visit.

## Additive tightening when many tasks have long deadlines

The same construction tolerates an additive loss in all deadlines if enough tasks can fill one of the two patterns at a scale larger than the loss. Consider positive **real** ideal periods $d_i^*,e_i^*$ in the bands $g\pm w,2g\pm w$, under the same assumptions $w=o(g)$ and $m,r=\Omega(g)$. Assume their ideal density $\sum_i1/d_i^*+\sum_i1/e_i^*$ is at most one. Use the actual counts to form $h=m+r$ and $R=2h+\epsilon$. Suppose there are positive integers $k_*$ and real numbers $B\ge1$ with $B=o(k_*)$ such that at least one of the following holds:

* At least $20k_*$ short tasks have $d_i^*-h\ge40k_*$.
* At least $20k_*$ long tasks have $e_i^*-R\ge40k_*$.

Then for all sufficiently large instances there is a three-visit schedule at the **integer** deadlines $d_i=\lfloor d_i^*-B\rfloor$ and $e_i=\lfloor e_i^*-B\rfloor$. In particular the density condition is imposed only before the tightening.

To prove this, choose an integral center $g$ and enlarge $w$ by at most two as above. The ideal density gives $m+2r+\epsilon=O(g)$ since every ideal period is at most $2g+w$. Thus $k_*=O(g)$ and $B=o(g)$. Use $w_0=\lceil w+B+1\rceil=o(g)$ as a width for the actual deadlines. If $R\le2(g-w_0)$, the fixed residues of periods $g-w_0$ and $2(g-w_0)$ already work. Otherwise the estimate $R\le2g+2w$ follows from **ideal** density by comparing the weight of each task with $2g$ divided by its ideal period. Along with $R>2(g-w_0)$ this gives an integer $W=o(g)$ bounding the actual absolute offsets from $h,R$.

For large $g$ the $20k_*$ specified tasks still have actual offsets at least $40k_*-B-1\ge20k_*$. Let $k$ be the largest integer satisfying the high-offset selection rule in the main proof, using actual offsets. Then $k\ge k_*\to\infty$, $B=o(k)$ and $k=O(W)$. In particular the fallback choice for bounded $k$ is unnecessary.

The ideal tangent inequality, valid for real periods, is
$$
2\sum_i(d_i^*-h)+\tfrac12\sum_i(e_i^*-R)\ge\epsilon m.
$$
Replacing each period by its tightened integer deadline decreases the left side by at most $(2m+(2r+\epsilon)/2)(B+1)=O(gB)$. Capping positive actual offsets at $40k$ loses a further $O(kW)$ by maximality of $k$. The total loss $O(gB+kW)$ is $o(gk)$.

These bounds account for each use of the density hypothesis in the remainder of the construction. The total absolute negative offset after capping is $O(gk)$, because the total positive offset is $O(gk)$. In endpoint case 3 the positive total is $o(gk)$, hence the negative total there is also $o(gk)$. For the central permutations the lower bound before sorting exchanges is $|X|k+\Delta/2-O(kW+gB)$. It retains $|X|k-O(kW+gB)$ after those exchanges and fixing the endpoints. As $|X|=\Omega(g)$, this exceeds the rank-sweep requirement $80W(42k)$ eventually. All choices of dates, label counts and displacement bounds use the actual integer deadlines throughout.

## A sparse third group of deadline exactly $2g/3$

Suppose $3\mid g$ and $q$ is even. There are $q=o(g)$ tasks of deadline exactly $2g/3$, $m$ ordinary short tasks with integer deadlines $d_i=g+s_i$, and $2r$ ordinary long tasks with integer deadlines $e_i=2g+z_i$. Assume $m,r=\Omega(g)$, $|s_i|,|z_i|\le W=o(g)$, density at most one, and the exact count identity
$$
2m+2r+3q=2g.
$$
Then every sufficiently large such instance admits a three-visit schedule. Both ordinary bands may vary independently, and no lower bound on $q/W$ is needed.

Put $M=g/3$, $t=q/2$, $P=M-t$, and $h=m+r=3P$. In every physical period of $M$ days, keep the first $b=\lfloor P/2\rfloor$ dates free, reserve the next $t$ dates and keep the remaining dates free. Assign two exceptional tasks to each reserved residue and alternate them on its occurrences. This gives period $2M=2g/3$, including the first-visit bound. Keep the first three visits to each label and leave the other reserved dates unused. If $F(x)$ is the physical date of the $x$th free day, extend it to the integers with $F(0)=0$ and $F(x+P)=F(x)+M$. In particular $F(x+h)=F(x)+g$. Within a row of $h$ free dates, $F$ increases by one everywhere except immediately after the three cut positions
$$
b,\qquad b+P,\qquad b+2P.
$$
The map is a translation throughout a neighborhood of radius $\Omega(g)$ of each row boundary. Its translation is zero near virtual day zero. For $j=1,2$ and integer $\delta\le0$, strict increase gives
$$
F(x+jh+\delta)-F(x)\le jg+\delta. \tag{4}
$$
An interval of $O(g)$ free days meets only $O(1)$ reserved blocks and expands by at most $O(q)$ days.

Use the even-parity construction above on the free calendar with virtual periods $h+s_i,2h+z_i$. Its combinatorial argument requires the offset inequality $2\sum s_i+\tfrac12\sum z_i\ge0$. This holds at the **physical** periods: by the count identity the nominal density $m/g+2r/(2g)+q/(2g/3)$ is one, and tangents to the reciprocals at $g,2g$ give the inequality from actual density at most one. All offsets are sublinear also relative to $h\sim g$. Thus the same choices of $k$, special tasks and endpoint symbols, including the fallback for $k=1$, apply; their count and capacity estimates depended only on that tangent bound. The homogeneous fallback uses fixed phases of virtual periods $h$ and $2h$, which lift to the exact physical periods. In the other cases we modify only how the central permutations are made, to ensure that a rightward movement does not inadvertently cross a reserved block.

Number ordinary row positions $i$ starting at one within each $I_j$. The free-date coordinates of a fixed position $i$, after subtracting successive row bases $0,h,2h$, are
$$
i+(2k,2k,k)\quad\text{in the short-source pattern},\qquad
i+(3k,k,k)\quad\text{in the long-source pattern}.
$$
For each cut $c\in\{b,b+P,b+2P\}$, fix all positions with $|i-c|\le3k+1$ to the same symbols in each permutation. There are $O(k)$ such positions. In endpoint case 1 use short symbols with $s_i\ge1$. In cases 2 and 3 use virtual $X$ symbols of overall capacity $z_i+k_0\ge0$, abundant by the corresponding endpoint argument; here $k_0=k$ or $2k$. These interior positions are disjoint from all endpoint constructions and plentiful symbols remain available after selecting their endpoints, since $W=o(g)$. For a fixed real symbol the row-coordinate shifts are nonincreasing and its two gaps lift to at most $g$ by (4). For a fixed virtual symbol the lifted first return is at most $2g-k_0\le2g+z_i$, also by (4). The $Y$ labels in their middle slots need no further restriction beyond the ordinary first-visit and return estimates below. Removing these symbols loses at most $O(k^2)$ positive capacity since the existing cap is $O(k)$.

The four remaining central intervals, after the endpoint regions and the three fixed groups are removed, each have length $\Theta(g)$. Place each moving symbol in the same interval for all its rows. The weighted capacities $2s_i$ and $z_i+k_0$ of the available symbols lie in $[-2W,O(k)]$ after capping and still have net sum $\Omega(gk)$. Each interval can be assigned its exact number of symbols and a proportional share of this sum up to $O(W)$. To see this, sort the $N$ available scalars and, for an interval of length $n$, take positions $j$ for which $\lfloor jn/N\rfloor-\lfloor(j-1)n/N\rfloor=1$. Each prefix count differs from its proportional share by less than one, and summation by parts bounds the sum error by the range of the scalars. Repeat on the remaining sorted list for the next interval. There are only four intervals and their sizes are comparable, so all errors remain $O(W)$. Each interval now has $\Omega(gk)$ capacity, eventually exceeding its rank-sweep requirement $O(kW)$. Apply that construction in each interval separately. For all the resulting real and $X$ moves, both row coordinates lie strictly on the same side of each cut, even after including the displayed shifts of up to $3k$. On such a pair of row coordinates $F$ is the same translation. A virtual gap $jh+\delta$ therefore becomes exactly $jg+\delta$. This includes positive displacements.

It remains to check the rest of the lifted dates. The endpoint packets and suffixes have width $O(W)$; all their occurrences lie near row boundaries, where positive and negative displacements lift exactly. Every ordinary short first visit that is due before the end of row one already has virtual day at most $h+s_i$ if $s_i<0$ and lifts in time by (4). For nonnegative offsets, a first visit by $h$ lifts by $g$, and any delayed first visit for a positive-offset short task is within $O(W+k)$ of $h$ and hence translates exactly. All $X$ tasks start by $h+O(k)$ and their first deadlines are $2g-O(W)$. For a $Y$ task the original estimates give both its first date and first return gap at most $\min(2h,2h+z_i)$, so (4) gives the corresponding physical bound. The explicitly listed first dates and gaps of the special $A,C$ tasks are either $O(k)$ or within $O(k)$ of row boundaries with endpoints in the same boundary neighborhoods. Their small gaps remain unchanged and their near-period gaps translate exactly. The same applies to the first dates of $D$ near $2h$. The later $D$ gaps and final $X,Y$ gaps are below $2h$ by $\Omega(g)$, so the additional $O(q)=o(g)$ days cannot violate their physical deadlines. This accounts for every task. Compacting the unused dates gives the required finite schedule.

For a unit-density example with only one extended task in each ordinary band, take $u$ to be a growing positive multiple of three, $g=2u(u+1)$, and $q=2\lfloor\sqrt u\rfloor$. Divide $h=g-3q/2$ into $m=\lceil h/2\rceil$ and $r=\lfloor h/2\rfloor$. Begin with the nominal deadlines $g$ for $m$ tasks and $2g$ for $2r$ tasks, along with the $q$ tasks of deadline $2g/3$. Replace two of the $g$ deadlines by $g-u,g+u+1$ and two of the $2g$ deadlines by $2(g-u),2(g+u+1)$. The identity
$$
\frac1{g-u}+\frac1{g+u+1}=\frac2g
$$
and its half-scaled version preserve density exactly. The sparse group grows, while $q=o(u)$. The count condition requiring many extended deadlines fails in both ordinary bands, but the periodic reservation above still works.

For counts off this identity, set $G=m+r+3q/2$. The physical exceptional deadline is still $2g/3$. Applying the same reciprocal tangents at $G,2G$ gives the exact lower bound
$$
2\sum_{\rm short}(d_i-G)+\tfrac12\sum_{\rm long}(e_i-2G)
\ \ge\ 3q\,G(G-g)/g .
$$
Indeed the nominal ordinary density at those centers is $1-3q/(2G)$ and the exceptional density is $3q/(2g)$. If $G<g$, the exceptional tasks can wait longer than the reservation at $2G/3$ would require, while the lower bound on ordinary displacement is negative. If $G>g$, the ordinary displacement has a positive lower bound, while a reservation of period $2G/3$ can miss the actual exceptional deadline. The exact-balance construction does not transfer this signed difference between the two groups.

The [terminal-date construction for growing $q$](resonant_unbalanced_counts.md) and the [early positions for bounded $q$](resonant_bounded_outliers.md) remove the count identity and the parity assumptions, including when the exceptional deadlines are independently perturbed by $o(g)$.
