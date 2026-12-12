# A sparse group near twice the ordinary deadline

Let $g\to\infty$. Suppose $m=\Omega(g)$ ordinary deadlines are $g+o(g)$ uniformly, and $q=o(g)$ other deadlines are $2g+o(g)$ uniformly. If the density is at most one, every sufficiently late instance admits a three-visit schedule. The count $q$ may be bounded or growing. The [single exceptional deadline theorem](single_outlier.md) treats $q=1$ and the [one-band theorem](single_cluster_frame.md#width-proportional-to-the-number-of-tasks) treats $q=0$.

## Density and the three ordinary rows

Write $q=2r+\epsilon$ with $\epsilon\in\{0,1\}$, and $h=m+r$. Density gives $m\le g+o(g)$. If $m/g$ stays below one by a fixed margin, retire the $q$ slow tasks in the first $3q$ days and follow with three ordinary rounds of length $m$. Thus assume $m/g\to1$ along a putative counterexample. Put $s_i=d_i-h$ for ordinary labels, $z_i=e_i-2h$ for slow labels. An integer $W=o(h)$ bounds all absolute offsets, and we enlarge it to at least two. The reciprocal tangent at $h,2h$ gives
$$
2\sum_{\rm ordinary}s_i+\tfrac12\sum_{\rm slow}z_i\ge\epsilon h. \tag{1}
$$

Let $k$ be the largest positive integer for which either $20k$ ordinary offsets or $20k$ slow offsets are at least $20k$. If none qualifies put $k=1$ and call this the fallback. Truncate positive offsets at $40k$. Fewer than $20(k+1)$ of either type exceed the cutoff, so the loss from (1) is $O(kW)=o(kh)$. All uses of offsets for upper displacement bounds may use these truncated values.

If $\epsilon=1$, reserve one slow label for an extra first visit at the center of row two. Retire $k$ true ordinary tasks in the first $3k$ days, each with three consecutive visits. Use three successive rows of $h-k$ positions, each permuting the same $m-k$ ordinary and $r$ virtual symbols. Each virtual symbol houses an $X$ slow label in its first- and third-row positions, and an independent $Y$ slow label in its second-row position. There are $r$ of each. Apart from prescribed special choices below, use the largest remaining slow offsets in $X$ and the others in $Y$. End the schedule by giving each $X$ its last visit and each $Y$, including the odd extra, its last two visits. This tail uses at most $2q$ days after day $3h+\epsilon$.

Before the odd insertion the three row ends are $h+2k,2h+k,3h$. Consecutive ordinary rank positions have base gap $h-k$ between rows, and an $X$ has base gap $2h-2k$ across the first and third rows. Thus the respective rank allowances
$$
 b_i=s_i+k-\epsilon\quad\hbox{per step},\qquad c_i=z_i+2k-\epsilon\quad\hbox{overall}
$$
suffice even for a rank change crossing the extra middle-row insertion. The rank of a virtual symbol in row two can be chosen independently of the task put in its physical slot.

Reserve a prefix and a suffix, each of $L=10(W+q+k+2)=o(h)$ positions. All but the individually specified endpoint symbols below are genuine ordinary guards. A moving real symbol gets its first visit by $h-W$. Middle-row slots in the moving region are between $h+L$ and $2h+k+\epsilon-L$, so every central $Y$ starts in time and returns to the tail within $2h-W$ days. The extra middle-row visit has the same margins. Each $X$ starts by $h+2k$ and its final tail gap is at most $h+O(k+q)<2h-W$. Tail gaps within a $Y$'s remaining visits are $O(q)$.

## A source of large offsets

Suppose $k$ qualifies. If supplied by genuine ordinary tasks, reserve $3k$ of the qualifying labels in the last $3k$ positions of each row, in unchanged order. Even the latest first visit is before $h+20k$ and each return is at most $h-k+\epsilon$. If supplied by slow tasks, use $6k$ of the qualifying labels to fill those same $3k$ stationary positions with pairs of high $X,Y$ labels. Each such $X$ has first return at most $2h-2k+\epsilon$, each $Y$ starts by $2h+k+\epsilon$, and its return to the tail is at most $h+O(W+q)$. The $3k$ stationary pairs do not restrict the choice of middle-row labels elsewhere. The extra odd label can be chosen disjointly from all the high labels used.

A positive fraction of genuine ordinary tasks have $s_i\ge -k+1$. Otherwise all but $o(h)$ have $s_i\le-k$ by integrality, and the sum of capped ordinary offsets is at most $-kh+o(kh)$. This contradicts (1) after truncation, since positive slow offsets sum to at most $40kq=o(kh)$. Fill the prefix and remaining suffix positions with these ordinary guards, avoiding the sources and early retirements. In row one the guard immediately before the stationary $3k$ positions appears by day $h-k$. All guards therefore start in time. Their unchanged ranks give return gaps at most $h-k+\epsilon$. This verifies every endpoint on this branch.

## The fallback at scale one

The positive caps are now fixed constants. Inequality (1) after truncation implies $\sum s_i\ge\epsilon h/2-o(h)$, since $q=o(h)$. Hence a positive fraction of ordinary labels have $s_i\ge0$. If $\epsilon=1$, a positive fraction have $s_i\ge1$. This permits $L$ guards at each end with $s_i\ge\epsilon$, even after reserving a fixed number of special labels.

First suppose a genuine ordinary $R$ has $s_R\ge1$. Use one virtual symbol in the suffix. In row one its $X$ is last and $R$ is second last. In rows two and three put $R$ last, putting the virtual symbol at the same suffix rank $h-1-3W-5$ counted from the start of each row. Fill the remaining suffix positions by the same ordered list of guards. Their first visits occur by $h$. Each may move right at most one position on the first step, and stays at the same rank on the second step. The first day of $R$ is $h+1$. Its second and third days are $2h+1+\epsilon$ and $3h+\epsilon$, so its returns fit. The $X$ moves from the latest rank to a position earlier by $3W+5$, making its first return shorter than $2h-W$. The $Y$ gets a first day at most $2h-W$ and its wait to the tail is at most $h+O(W+q)$. Prefix guards are stationary. These bounds use $s_i\ge\epsilon$ for the guards, including the effect of the odd insertion. This case covers every odd $q\ge3$.

It remains to consider even $q$, all ordinary $s_i\le0$. If all slow $z_i\le0$ as well, (1) forces every offset to be zero. A fixed period-$h$ ordinary calendar with the other $r$ phases each alternating between two slow labels supplies three visits to everyone. Otherwise some slow $Y$ has $z_Y\ge1$. Assume $q\ge4$, so two virtual symbols can be assigned to the suffix. In row one put their $X$ labels in the last two positions. In row two put the qualifying $Y$ last, and the other $Y$ at rank $a=h-1-3W-6$. In row three put both virtual symbols in ranks $a,a+1$. In each row fill the other suffix positions with the same ordered ordinary guards. The guards' first days are at most $h$. At each transition one virtual entry moves from the right end to the interior of the suffix, so each guard moves right by at most one. Its return gaps are at most $h$. The latest $Y$ first appears at $2h+1$, which its positive offset permits. The other $Y$ first appears by $2h-W$. Both are within $h+O(W+q)$ of the tail. Both $X$ first returns are shorter than $2h-W$ from the move to $a,a+1$. This proves all endpoints in the remaining case.

## The central rank problem

Removing the chosen $O(k)$ exceptional or retired labels from (1) costs $O(kW)$, including the extra odd label. Among the remaining slow labels divide the pool into equal halves, putting the larger offsets in $X$. The sum of these $X$ offsets is at least half the pool sum. For the initial symbols, up to the cost $O(kW)$, the weighted net of the ordinary and virtual rank bounds therefore satisfies
$$
 2\sum b_i+\sum c_i
 \ \ge\ \epsilon h+2(k-\epsilon)m+(2k-\epsilon)r-O(kW)
 \ \ge\ (2k-\epsilon)h-o(kh).
$$
Here $r=o(h)$ and omitting the $O(k)$ special symbols in the constant terms costs $O(k^2)$. Removing all other prefix and suffix guards costs at most $O(kL)=o(kh)$ positive allowance. The central region consequently retains $\Omega(kh)$ weighted net. Its positive rank bounds are $O(k)$ and absolute demands $O(W)$. The [anisotropic rank-sweep theorem](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) takes $O(kW)$ weighted net to realize three permutations with per-step bounds $b_i$ for real tasks and first-to-third bounds $c_i$ for virtual tasks. This fits the available net and completes the calendar, including the prescribed tail. The remaining two-label case has a smaller direct construction.

## Two slow labels when all ordinary deadlines are at most $h$

Here $q=2$, $h=m+1$ and $s_i\le0$ for every ordinary label. Set $D=\sum(-s_i)$ and let $z$ be the larger original slow offset, before any truncation. From (1), $4D\le z_1+z_2\le2z$, so $2D\le z=O(W)$. At least $m-O(W)$ ordinary labels have deadline exactly $h$. If $D=0$, the two slow deadlines have sum at least $4h$, but one can be shorter than $2h$. The construction below still works with no prefix packet if $z\ge1$. When $D=z=0$, (1) forces both slow deadlines to equal $2h$, giving the periodic case.

Choose a genuine exact label $A$, and put it on days $1,2,h+1$. The other $h-2$ ordinary labels form each of three rows, with $A$'s last visit between rows one and two. Insert the shorter slow label into the middle of row two. Insert the longer slow label after $l$ entries of row three, where $l=2D-n$ and $n$ is the number of ordinary labels with negative offsets. Its first visit is day $2h+l+1$. If $n\ge1$ then $l+1\le2D\le z$. If $n=0$ we are on the branch $z\ge1$, and the day still fits. Both slow labels receive their two remaining visits just after row three. The shorter label's first time and gap to the tail are $(3/2+o(1))h$, and the longer label's tail gap is $(1+o(1))h$. These fit their deadlines $2h+o(h)$.

In the first $l=o(h)$ positions neither insertion has yet taken place, so the consecutive gaps at a fixed rank are $h-1,h-1$. For each ordinary label $N$ with $u=-s_N\ge1$, take two private lists $U,V$ of $u-1$ exact labels each. Use the sequences $UVN,UNV,NUV$ in the three rows. The label $N$ advances $u-1$ places per step, and each supporting label moves right at most one place per step. These packets occupy exactly $\sum(2u-1)=l$ positions and their early first visits meet all deadlines. All remaining labels are exact and stationary. If $I,J$ indicate that their second-, respectively third-row slot follows its insertion, their return gaps are $h-1+I$ and $h-1+J-I$, both at most $h$. Row one ends on day $h$, and $A$'s largest wait is $h-1$. This completes the two-label case.

## Additive tightening when a source grows

The pure double-period construction also tolerates shortening every deadline by $o(k_*)$ when a source grows. Suppose the original real deadlines $d_i^*,e_i^*$ satisfy the two band assumptions and density at most one. Define $h=m+\lfloor q/2\rfloor$ as before. Suppose $k_*\to\infty$, and either at least $20k_*$ ordinary offsets $d_i^*-h$ or at least $20k_*$ slow offsets $e_i^*-2h$ are at least $40k_*$. For any $B\ge0$ with $B+1=o(k_*)$, the integer deadlines $d_i=\lfloor d_i^*-B\rfloor,e_i=\lfloor e_i^*-B\rfloor$ admit a schedule for all large instances.

Indeed $k_*=O(g)$ by the count bound, so $B=o(g)$ and the tightened groups still have the stated bands. If $m/g$ stays below one by a fixed margin the direct initial-prefix schedule works. Otherwise $h/g\to1$. Inequality (1) holds on the ideal deadlines. Tightening loses at most $(2m+q/2)(B+1)=o(hk_*)$ on its left. On the actual deadlines the large-offset selection qualifies at $k=k_*$, and its maximum $k\ge k_*$ satisfies $k=O(W)=o(h)$ for a width $W$ bounding the actual offsets. Capping now loses $O(kW)$ as before. The combined losses are $o(hk)$. The lower bound used for the ordinary guard count is still $-o(hk)$ and the weighted central net is still $\Omega(hk)$. The construction uses only the high-source case, with sources selected from actual integer deadlines. All first and return inequalities in that case are therefore unchanged.

## Two sparse groups with no proportion assumption and a growing source

Suppose in addition there are $f$ fast deadlines $a_i=(2/3+o(1))g$ uniformly, with $f+q=o(g)$. The ordinary and slow deadlines are still $g+o(g),2g+o(g)$, and the full density is at most one. Write $f=4t+u$ with $0\le u<4$, $q=2r+\epsilon$, and now put
$$
 h=m+r+6t+3u .
$$
Define the source size as the largest integer $k$ such that some one of the three groups has at least $20k$ labels with offset at least $20k$ above its respective center $2h/3,h,2h$. If $k\to\infty$, the instances admit a schedule. This includes either sparse group being of vanishing relative size.

Again assume $h/g\to1$ because a linear shortfall permits an initial list for all the sparse labels. Let $W=o(h)$ bound all absolute offsets, enlarged to at least two. The tangent on the three groups gives
$$
 2\sum(d_i-h)+\tfrac12\sum(e_i-2h)+\tfrac92\sum(a_i-2h/3)
 \ge 2h(m+q/2+3f/2-h)\ge -9h .
$$
Cap the three types of positive offsets at $40k$, at cost $O(kW)=o(kh)$. The fast positive offsets remaining have sum $O(kf)=o(kh)$. Thus the left side on just the ordinary and slow groups is at least $-o(kh)$, since $k\to\infty$. Its slow positive offsets likewise sum to $o(kh)$, so a positive fraction of the genuine ordinary tasks have $s_i\ge-k+1$, by the same counting argument used above.

Use the same $3k$-day early retirement prefix and three ordinary rows of length $h-k$. There are $m-k$ genuine ordinary labels, $r$ virtual slow symbols and $6t+3u$ stationary columns for the fast labels. The extra odd slow label starts in the middle of row two as before. For each ordinary group of four fast labels, use six stationary columns. Three have ranks $(1/12+o(1))h$ and three have ranks $(1/2+o(1))h$. One label takes all three early first-row dates. Each of the other three takes its own half-phase first-row date, one early second-row date and its own half-phase second-row date. The maximum first or return wait is $(7/12+o(1))h< a_i$. Give each of the $u$ leftover labels its own three early first-row dates. This consumes exactly $6t+3u$ columns and needs none of their third-row dates. All early columns may form a single block, and the half-phase columns another; both widths are $O(f)=o(h)$.

If the source is genuine ordinary or slow, fill the last $3k$ positions as in the high-source proof. All fast labels then use the groups just described. If the source is fast, take $8k$ qualifying fast labels in $4k$ pairs, replacing $2k$ ordinary groups of four. This uses the same $12k$ stationary columns. For pair index $1\le j\le4k$ use ranks
$$
 x_j=\lfloor h/3\rfloor+j,\qquad y_j=\lfloor2h/3\rfloor+j,\qquad
 v_j=h-5k+j .
$$
The $v_j$ form the last $4k$ row positions. If $D_b(i)$ denotes the date at rank $i$ in row $b$, give one label the dates $D_1(x_j),D_1(v_j),D_2(y_j)$, the other $D_1(y_j),D_2(x_j),D_2(v_j)$. Here $D_1(i)=3k+i$ and $D_2(i)=h+2k+i+\delta_i$ with $0\le\delta_i\le1$. The larger possible first date is at most $2h/3+7k$. The within-row gaps $v_j-x_j$, with at most one extra middle-row date, are at most $2h/3+2$. The two other gaps are $h-k+y_j-v_j+\delta_{y_j}$ and $h-k+x_j-y_j+\delta_{x_j}$, at most $2h/3+4k+2$. Each qualifying deadline exceeds all these bounds. The third-row terminal slots of these pairs stay empty until compaction.

Choose the prefix and remaining suffix guards of size $O(W+f+q+k)=o(h)$ as in the high-source construction. In the fast-source case the last true guard of row one appears by $h-2k$, ahead of its deadline. All the other endpoint and tail estimates for genuine labels, $X,Y$ and the odd singleton are unchanged. Fix the stationary fast columns in their indicated blocks and prescribe the same partition into central free intervals in each of the three rows. The normalized interior block locations are a subset of $1/12,1/3,1/2,2/3$. Each remaining interval has linear length. The physical $O(k+f+q)$ changes to the strict-margin fast groups are harmless; the terminal pairs instead have the explicit integer dates above.

The weighted net of the moving real and slow virtual rank allowances is $\Omega(kh)$ by the central estimate above, now using the lower bound $-o(kh)$ on the real and slow tangent. Sorting the remaining slow labels into equal halves and removing the $O(k)$ chosen high symbols loses only $O(kW)$. Endpoint removal costs $o(kh)$. The stationary fast columns do not enter this sum. Split the moving symbols among the central intervals in the required cardinalities with proportional shares of weighted net, using [sorted exact-size sampling](../binary_bands/binary_one_arbitrary_outlier.md#choosing-the-middle-row-holder-and-allocating-the-intervals). There are only a fixed number of intervals, each with $\Omega(kh)$ net after $O(W)$ sampling error. Their anisotropic rank sweeps cost $O(kW)$ each. This verifies all visits and proves the stated mixed sufficient condition.
