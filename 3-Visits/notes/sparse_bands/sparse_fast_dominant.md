# A sparse fast majority near two thirds of one ordinary period

Let $m=\Omega(g)$ ordinary tasks have deadlines $g+o(g)$ uniformly. There are $a$ fast tasks of deadlines $(2/3+o(1))g$ and $c$ slow tasks of deadlines $(2+o(1))g$, uniformly in both groups. Suppose $a+c=o(g)$ and $a\ge c+4$. At total density at most one, every sufficiently large instance has a three-visit schedule. In particular this covers a growing fast majority with $c=o(a)$, and also every fixed pair of counts with at least four more fast tasks than slow tasks.

## A bounded cap on a failing subsequence

If $m/g$ stays below one by a fixed positive margin, retire all sparse labels in the first $3(a+c)$ days and give three rounds of length $m$ to the ordinary labels. Otherwise assume $m/g\to1$ on a putative failing subsequence. Put
$$
 h=m+\left\lfloor(3a+c)/2\right\rfloor,\qquad
 \epsilon=(3a+c)\bmod 2 .
$$
Use offsets $s_i=d_i-h,z_i=e_i-2h,v_i=f_i-2h/3$ for ordinary, slow and fast labels respectively. Let $W=o(h)$ bound their absolute values. The reciprocal tangent gives
$$
 2\sum s_i+\tfrac12\sum z_i+\tfrac92\sum v_i\ge\epsilon h.
$$
By the [mixed high-source construction](../single_band/single_sparse_double_period.md#two-sparse-groups-with-no-proportion-assumption-and-a-growing-source), the largest $k$ for which some type has $20k$ offsets at least $20k$ is bounded on this subsequence. Its count center differs from $h$ by at most five, so an unbounded qualifying scale here would qualify there at half the scale for all sufficiently large $k$. Hence there is a fixed integer $C\ge2$ such that only boundedly many offsets exceed $C$ in each group. Capping their positive sides at $C$ loses $O(W)=o(h)$ in total. The sparse groups' remaining positive contributions total $O(C(a+c))=o(h)$. For the true ordinary labels this gives
$$
 \sum s'_i\ge\epsilon h/2-o(h),\qquad s'_i=\min(s_i,C).
 \tag{1}
$$
In particular at least $m/[4(C+1)]$ ordinary labels satisfy $s_i\ge\epsilon$ for all sufficiently large $g$. For even parity use that every other integer offset is at most $-1$ and every capped positive at most $C$. For odd parity every other offset is at most zero and (1) gives at least $(h/2-o(h))/C$ positive labels.

## Fast visits in the first two rows

Make three rows of $m$ ordinary positions. A reserved phase $x$ in a row means a block inserted just after its first $\lfloor xm\rfloor$ ordinary positions, with zero denoting a block before the first ordinary position. Phases below are relative to the start of each row. An absolute phase such as $1+x$ denotes phase $x$ in row two. All physical dates differ from their absolute phases times $h$ by $O(a+c+1)=o(h)$. No visit is inserted in row three. Slow tasks receive their last two visits after row three on at most $2c$ days.

Pair every slow task with a fast one. Give the fast label absolute phases $.10,.50,1.10$, and its slow partner $1.50$ followed by two tail dates. Their largest waits are $(.60+o(1))h$ and $(1.50+o(1))h$ respectively. Each such pair supplies the same two phase positions $.10,.50$ in both of the first two rows.

Write $a-c=4t+u$, $0\le u<4$. From $4t$ of the remaining fast labels form $t\ge1$ groups of four. Choose a fixed $b$ with
$$
0<b<1/[4000(C+1)^2].
$$
For each group complete one task in three consecutive slots at the very beginning of row one. Give the other three group members the following absolute phases:
$$
 (1/3+2b,\ 1,\ 1.62),\qquad
 (.52,\ 1.16,\ 1.79),\qquad
 (2/3-b,\ 4/3-3b,\ 2-5b).
$$
The visits at absolute phase one are all at the beginning of row two. The largest waits of the first and third tasks are strictly below $2h/3$ by fixed margins depending only on $b$, up to $o(h)$; the middle task's largest normalized wait is $.64$. The root labels finish within $3t=o(h)$ days.

If $u\ge2$, give two remaining fast tasks first phases $x=.14$ and $x+1/3$, respectively, and repeat each twice at intervals $2/3-b$ in absolute phase. Their waits fit with a fixed margin. Each row has three dates for this pair. Its two row-phase lists agree up to shifts of at most $2b$ from the three points $x,x+1/3,x+2/3$. If $u$ is odd, give the last fast task the three absolute phases $.60,1.15,1.64$. These waits are at most $(.60+o(1))h$. This exhausts the four residue classes of $a-c$. The first two rows contain respectively $\lfloor(3a+c)/2\rfloor$ and $\lceil(3a+c)/2\rceil$ reservations; their physical lengths are $h,h+\epsilon$. This count also shows that $u$ and $\epsilon$ have the same parity.

## Ordinary dates and both return gaps

Partition the ordinary positions at all the prescribed cut ranks, taking the same partition in the three rows. At a position of one component let $P_1,P_2$ be the numbers of reservations preceding it in the respective rows. Both are constant on this component. If a label stays within its component its first and second base gaps before signed rank increases are
$$
 h+P_2-P_1,\qquad h+\epsilon-P_2 .
$$
Every group of four contributes at least one to $P_2$ everywhere, from its initial row-two visit. Its contribution to $P_1-P_2$ is nonnegative everywhere. It is zero only on the components between phases $1/3-3b$ and $1/3+2b$, and beyond $1-5b$. To verify this, row one starts with three reservations and adds one at $1/3+2b,.52,2/3-b$. Row two starts with one and adds one at $.16,1/3-3b,.62,.79,1-5b$. The two stated intervals are precisely where their cumulative counts coincide; the integer convention at a cut assigns the change to the next ordinary position.

On these two intervals the pairs formed from a fast and a slow label have equal counts in both rows, as they do everywhere. The remaining two-fast pair, if present, also has equal counts there. The only exceptions to equality for that pair are in intervals of total length at most $6b$, near the three points $.14,.473\ldots,.806\ldots$. Indeed the three corresponding row-phase displacements have magnitude at most $2b$. These small intervals are disjoint from the two already identified. Include them among the guard intervals by taking the intervening components between the displaced cuts. At any such rank the pair contributes at most one to $P_2-P_1$. The final single fast label, if present, contributes at most one to $P_2-P_1$ everywhere: only its first row-two visit precedes its row-one phase, and altogether it has two row-two visits and one row-one visit.

In the two original guard intervals the four-task groups have $P_1=P_2$ and the two-fast pair contributes zero. In the extra guard intervals the groups supply at least $t$ units of $P_1-P_2$, enough for the pair's one unit of possible loss. Everywhere in the guard intervals both base gaps are therefore at most $h+\epsilon$. Outside all guard intervals the groups supply $P_1-P_2\ge t$ and the two-fast pair costs nothing. Since $P_2\ge t$ everywhere and $t\ge1$, both base gaps outside the guards are at most $h-1+\epsilon$. This is enough even for one complete group of four.

The guard intervals contain at most $16bm+O(1)$ positions. Fill them with distinct genuine ordinary labels of $s_i\ge\epsilon$, in unchanged order in all rows. The count following (1) suffices. Their first dates are at most $h$, and their base gaps are at most $h+\epsilon$. Every other ordinary first visit is by $h-5bm+O(1)\le h-W$, because the final interval of genuine guards follows it. The remaining positions permit the common per-step rank bound $s'_i+1-\epsilon$. Their net is at least
$$
 \epsilon h/2-o(h)-C(16bm+O(1)) +(1-\epsilon)(m-16bm-O(1))=\Omega(h).
$$
The positions outside the guards comprise a fixed number of components with fixed positive limiting relative lengths; $b$ was fixed on the chosen subsequence. Split the remaining labels in the required counts with proportional shares of their net up to $O(W+1)$, by [sorted exact-size sampling](../binary_bands/binary_one_arbitrary_outlier.md#choosing-the-middle-row-holder-and-allocating-the-intervals). Each component has positive linear net, positive cap at most $C+1$, and maximum demand $O(W+1)$. The [ordinary rank-sweep construction](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) therefore supplies the three permutations in each component. This verifies all ordinary visits and completes the schedule.
