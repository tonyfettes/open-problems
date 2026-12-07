# Additional deadlines above three halves of the main period

Let $g\to\infty$. Suppose there are $m$ ordinary deadlines $(1+o(1))g$, $a$ fast deadlines $(2/3+o(1))g$, and $c$ slow deadlines $(2+o(1))g$, with uniform errors, $c\to\infty$ and $a+c=o(g)$. Allow $s=o(c)$ further deadlines $e$. There is no lower bound on $a$; in particular there may be no fast tasks. Assume total density at most one. Each of the following guarantees a three-visit schedule in all sufficiently late instances.

1. For some fixed $\eta>0$, every additional deadline is in $[(3/2+\eta)g,(2+o(1))g]$, uniformly. The additional count can be bounded or growing.
2. Suppose $s\to\infty$ and for some fixed $\eta>0$, every additional ratio $e/g$ belongs to $[3/2+\eta,2-\eta]\cup[2+\eta,3.1]$. The two intervals may be mixed in any proportions. A further $o(g)$ labels with deadlines greater than $3.1g$ can be appended separately, so here $s$ counts the labels in the displayed intervals.

The [full theorem for the outer pair](sparse_outer_secondary.md) also covers arbitrary secondary deadlines with a diverging global minimum. The proof below gives direct dates for the stated ranges. It uses three ordinary rows, as in the [general packet construction](mixed_outer_secondary.md). The dates needed in the third row will be supplied entirely by the slow group and the additional jobs.

## A group that starts one job in the third row

Fix $\alpha\in[2+\eta,3.1]$. There is an integer $n\ge2$ such that
$$
 2+1/n<\alpha,\qquad n-1<2n/\alpha. \tag{1}
$$
Take $n=\max(2,\lfloor1/(\alpha-2)\rfloor+1)$. For $\alpha\le3$ the upper inequality follows from $n\le1+1/(\alpha-2)<1+2/(\alpha-2)$. For $3<\alpha\le3.1$, $n=2$ satisfies both. Both inequalities remain strict on a neighborhood of $\alpha$. By compactness split the interval into finitely many sets with a choice of $n$ on each and uniform positive margins in both inequalities.

For $n$ labels in one such set, use $n-1$ stationary columns, at row phases $x_j=1-j/n$ for $j=1,\ldots,n-1$. Phases are in units of the row scale $h=g+o(g)$. A fixed finite set of phases can host $o(g)$ columns at disjoint positions within $o(g)$ of its targets. Give the $n$ labels the following visits, with the tail just after $3h+o(g)$.

* The first starts in row one at $x_1$ and takes two tail visits.
* For $2\le j\le n-1$, label $j$ starts in row one at $x_j$, returns in row three at $x_{j-1}$, then uses the tail.
* The last starts in row three at $x_{n-1}$ and takes two tail visits.

The first label's gap to the tail, the middle labels' gaps between rows one and three, and the last label's first wait are all $(2+1/n+o(1))h$. All other waits are at most $(1+o(1))h$. Give each middle-row cell to a distinct genuine slow helper, with both its remaining visits in the tail: its first wait and its gap to that tail are at most $(2-1/n+o(1))h$. All these labels meet their deadlines. The group occupies $2(n-1)$ slots in the first two rows, $n-1$ for the additional labels and $n-1$ for the helpers. Every third-row visit is to a distinct cell of the same stationary columns.

If fewer than $n$ additional labels remain in a set, give each an individual column at phase $1-1/n$, for its row-one start and a genuine slow helper's row-two start. Both take two tail visits. Each such label costs one principal slot. Across all sets there are $O_\eta(1)$ such leftovers.

## Putting the shorter additional labels in the middle of row two

An additional label with $e/g\ge3/2+\eta$ can start in a virtual middle-row cell of phase $x\in[1/2-\theta,1/2+\theta]$ and take two tail visits. Here $0<\theta<\min(\eta/4,1/24)$ is fixed. Both its first wait and its gap to the tail are at most $(3/2+\theta+o(1))h$. It costs one principal slot. The corresponding virtual $X$ symbol in rows one and three is a genuine slow helper; its deadline can be shorter than $2h$ and its rank need not stay fixed.

We explain below how to put all these $X$ in the chosen middle interval without exhausting its supply of ordinary displacement. They have to be assigned there before the final three permutations are built.

## Count horizon and density

Remove any tasks specified for direct appending. If $m/g$ stays below one by a fixed amount, retire all sparse tasks in the initial $o(g)$ days and use three ordinary rounds. Otherwise pass to a sequence with $m/g\to1$, using $m\le g+o(g)$ from density.

For part 2 assign additional weights as described above: one per shorter additional task, $n-1$ per complete upper group, and one per leftover upper label. Let $J$ be their total. Put
$$
 3a+c+J=2r+\epsilon,\quad h=m+r,\quad \epsilon\in\{0,1\}.
$$
To avoid ambiguity the groups are selected from the original ratios $e/g$; replacing $g$ by $h=g+o(g)$ preserves their fixed margins. With $u=d-h$, $z=f-2h$ and $v=3e_F-2h$ the scalars of the original ordinary, slow and fast tasks, respectively, the density tangent gives
$$
 2\sum u+\tfrac12\sum z+\tfrac32\sum v
 \ \ge\ \epsilon h+h\left(\sum_{\rm additional} 2h/e-J\right). \tag{2}
$$
The second inequality of (1) gives a fixed positive gain per label in every full upper group. Each lower label similarly has $2h/e-1$ bounded below by a positive constant. Boundedly many leftovers cost $O_\eta(1)$ in total. Thus the quantity in parentheses is $\Omega_\eta(s)$ in part 2.

For part 1 count every additional task as one slow label, so $J=s$. In the density calculation replace each additional deadline by $\max(e,2h)$, losing no feasibility inequality because deadlines are only enlarged there. Its new slow scalar $z^*=(e-2h)_+$ is $o(h)$ uniformly. Treat these labels as marked slow labels. With their scalars included on the left, (2) holds with just $\epsilon h$ on the right. Whenever $z^*>0$, the original deadline already equals the enlarged one. Those actually used as a positive slow source can therefore take any of the source dates.

## Ordinary rows and the prescribed middle interval

Use the source choice, positive truncation and three-row endpoint construction of the [mixed sparse theorem](mixed_outer_secondary.md#first-and-last-positions). For clarity, take the largest integer $k\ge1$ such that $200k$ labels of one native type have scalar at least $200k$, and otherwise take $k=1$ in fallback. In part 1 include the marked slow scalars. With $W=o(h)$ bounding all these native scalars in absolute value, and enlarged to include one day, capping at $400k$ costs $O(kW)=o(kh)$. Equation (2) shows that the total of the negative parts of the native slow scalars is $O(kh)$: positive capped scalars on all native labels have that total upper bound and all three tangent coefficients are positive. In part 2 the positive gain in (2) also implies $k=\Omega(s)$, so only high sources occur.

Retire $k$ ordinary labels before the three rows of length $h-k$. The odd additional middle-row day, when needed, goes to an unmarked true slow task. The physical row ends are $h+2k,2h+k+\epsilon,3h+\epsilon$. Protect both ends by $O(W+q+s+k)=o(h)$ guards with $q=a+c$. The high ordinary, slow or fast endpoints and the low-source endpoints use exactly the earlier constructions. If some marked slow labels reach a positive slow-source threshold, reserve the required qualifying labels first. Low-source endpoints requiring an unqualified slow partner use genuine unmarked slow labels. When all scalars vanish in the even fallback of part 1, the exact nominal calendar below works with $k=0$ and all moving genuine ordinary and slow symbols stationary. Marked labels receive their middle-row positions by the same placement below; if they were enlarged, those positions respect their original deadlines.

Complete any remaining native fast tasks by the four-label, six-column groups of the mixed sparse theorem. At most three leftover fast labels need three genuine slow partners apiece. The upper groups described above use $O(s)$ genuine slow partners. There is no requirement on the supply of genuine fast labels. After the source and these choices, there are $\Omega(c)$ genuine slow labels available, since $s=o(c)$ and any high slow source uses at most $6k$ from a supply of $200k$, of which only $o(c)$ can be marked.

For each of the $b\le s$ additional labels still requiring a middle-interval start, reserve one distinct true $X$ from this available slow pool, taking the $b$ *largest* capped scalars. Their total negative scalar magnitude is $o(kh)$: their negative parts are the $b$ smallest in a pool of $\Omega(c)$ and its negative total is $O(kh)$. The positive sum removed from any ordinary capacity allocation by these assignments is also $o(kh)$, since each positive cap is $O(k)$ and $s=o(h)$. Take the remaining genuine moving $X,Y$ in equal halves, with the larger capped $z$ in $X$. The counts agree because every upper group used exactly its allotted principal weight plus its helper weights, each lower label uses one slot paired with one genuine $X$, each fast group takes its full principal weight, and the odd slot has already been assigned.

Choose $\theta$ so that the endpoints $1/2\pm\theta$ avoid the finitely many fixed column phases. Inside $(1/2-\theta,1/2+\theta)$ choose a closed interval of positive length separated from all prescribed phases (including $1/2$), and place the $b$ selected moving $X$ there. Their row-two slots may be assigned independently to the $b$ selected middle-row starters. Prescribed blocks of $o(h)$ stationary columns at the same limiting phase can be combined, filling any intervening $o(h)$ ranks with stationary genuine ordinary guards. The one-positive-fast fallback keeps its specified local one-position guard shifts. Fixed blocks are placed away from this chosen interval.

For $k\ge1$ the ordinary and virtual moving bounds are $u+k-\epsilon$ per step and $z+2k-\epsilon$ overall, respectively. The upper-half estimate in the [mixed sparse proof](mixed_outer_secondary.md#remaining-sparse-labels-and-ordinary-permutations), applied after pairing the $b$ forced $X$, gives weighted net at least $(2k-\epsilon)h-o(kh)$ for the **unassigned** moving labels. Indeed omitting all the native fast or sparse fixed positive caps costs $o(kh)$, and omitting the $b$ reserved $X$ costs at most $o(kh)$ in positive caps. Divide the unassigned symbols among the intervals in exact cardinalities, leaving $b$ fewer places in the chosen interval. Every such interval has length $\Omega(h)$ before and after reserving its $b=o(h)$ places. Sorted sampling gives proportional net up to $O(W+k)$ at each step. Finally inserting the prescribed moving $X$ into their interval costs at most $o(kh)$ negative net there. All intervals retain $\Omega(kh)$ and their ordinary/virtual rank sweeps use only $O(k(W+k))=o(kh)$. When $k=0$ all nominal slow offsets are zero, so put the chosen $X$ stationary in their interval and simply fill the remaining open positions.

Every marked middle-row starter, including one whose own deadline is below $2h$, now has its first and first-return waits bounded by $(3/2+\theta+o(1))h$. The other moving slow tasks and guards obey the original row estimates. Slow or additional tail visits use at most $2(c+s)$ days after the last ordinary row, so all strict phase gaps survive. This completes both constructions.
