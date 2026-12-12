# A sparse fast majority with arbitrary secondary deadlines

Let the ordinary, fast and slow deadlines lie uniformly in the bands $g+o(g),(2/3+o(1))g,(2+o(1))g$, with respective counts $m,a,c$. There are also $s$ arbitrary deadlines at least $c_0g$ for fixed $c_0>0$. Suppose $g\to\infty$, $a\to\infty$, $a=o(g)$ and $c+s=o(a)$. At reciprocal density at most one, all sufficiently large instances have a three-visit schedule.

## The horizon and four classes of secondary labels

Let $w=o(g)$ bound the errors about the three original centers and put $V=1+w+a+c+s$. Density gives $m\le g+w$. If $m+3(a+c+s)\le g-w$, finish all sparse tasks first and then use three ordinary rounds. Otherwise $m=g+O(V)$. Choose $L$ and $b$ with
$$
 V\ll bg\ll L\ll g ,
$$
where $u\ll v$ here means $u/v\to0$. Starting at $T_0=2m+3a+c$, iterate the nondecreasing integer map
$$
 T\longmapsto T_0+\sum_{\rm secondary}\min(3,\lfloor(T+L)/e\rfloor).
$$
It stabilizes in $[T_0,T_0+3s]$. Use the final $T$ and put $H=T/2=g+O(V)$. For each summand $j>0$ with $je\ge T$, transfer the task into the slow, ordinary or fast group according as $j=1,2,3$. Thus $T\le je\le T+L$ on transfer. Write $m,a,c$ for the resulting genuine counts. They still satisfy $m\sim g$, $a\to\infty$, $c+s=o(a)$. The three genuine groups have absolute widths $O(L)$ about $H,2H/3,2H$ and negative widths only $O(V)$, since all transfers are on their positive sides.

Write $n_j$ for the remaining number of labels of weight $j$ and $J=\sum jn_j$. We have $T=2m+3a+c+J$. Each remaining task of positive weight satisfies $je<T$, so replacing its deadline for accounting by $T/j$ lowers its reciprocal density. Weight-zero labels can be omitted in accounting. The additional inequalities needed for **actual** visits are
$$
 e>T+L\ (j=0),\qquad e>(T+L)/2\ (j=1),\qquad e>(T+L)/3\ (j=2).
$$
For $j=3$ it suffices that $e\ge c_0g$. These inequalities allow the phase changes of order $bg$ below even when secondary deadlines approach a band center.

## A growing source of long deadlines

We give the modifications to the [three-row construction with a growing source](../single_band/single_sparse_double_period.md#two-sparse-groups-with-no-proportion-assumption-and-a-growing-source). All its symbols for secondary tasks here are stationary columns, at the same rank in the three rows. A cell at phase $x$ in row $r$ has physical date $(r-1+x)h+O(a+c+s+k+1)$, using row length $h-k$ after $3k$ initial genuine ordinary visits. The integer $h$ and the source size $k$ are specified below. Use the following columns before filling the other symbols. A block of equal target phases means consecutive distinct column ranks, and disjoint subblocks at the same phase can be allocated consecutively.

* For each weight-three label take three genuine fast companions and six columns, three near $x=b$ and three near $y=1/2$. The secondary takes all three early row-one cells. The companions use the three $y$ cells in row one, then the $x$ and $y$ cells in row two, one of each per task. Their largest wait is $(1/2+o(1))h$.
* For three weight-two labels take four genuine fast companions and three copies of the columns $x=b$, $u=1/3+4b$, $v=2/3-4b$. In each copy the secondary takes $v,1+u,2+x$, and one fast companion takes $u,1+x,1+v$. The fourth fast takes the three $x$ cells in row one. Every principal cell in rows one and two is used. The two potentially tight fast returns have normalized lengths $2/3-3b$ and $2/3-5b$. The largest secondary wait is at most $2/3+8b$ before the common physical error. Pad this class with at most two dummy labels to make triples, leaving their assigned cells idle if needed.
* For three weight-one labels take one genuine fast companion and three columns at $x=b$. The fast task uses their first-row cells and the secondaries their middle-row cells. Their remaining two visits are near $2+x$. Pad to triples as above. The first wait and return are at most $(1+b)h+O(a+c+s+k+1)$.
* Weight-zero labels use three free cells near $2+x$. There are enough third-row cells there for these visits and the weight-one returns. Indeed the remaining ordinary fast quartets below supply $\Omega(a)$ idle third-row cells near $x$, while the demand there is $O(s)$. Visits to the same task are put in increasing order.

Let $D$ be the number of columns specified by the first three prescriptions and $f$ the number of genuine fast labels left after choosing the companions. Write $f=4t+u_0$, $0\le u_0<4$, and $c=2r+\epsilon$, $\epsilon\in\{0,1\}$. Set
$$
 h=m+r+D+6t+3u_0 .
$$
Each special prescription charges one column per two principal visits, counting three for a genuine fast label and $j$ for a secondary. Padding and $u_0$ are bounded. Therefore $h=H+O(1)$. Choose $k$ maximal for which at least $20k$ genuine labels of one type exceed its respective center $h,2h/3,2h$ by at least $20k$. The counts $D,f$ were determined without choosing identities. Select high endpoint labels before choosing companions so none needed as sources are lost. If the source is fast it needs $8k$ of at least $20k$ qualifying labels; this leaves $\Omega(a)$ fast labels even after the $O(s)$ prescriptions above. Also $k=O(V)$, since only the at most $s$ transfers can have offsets larger than a sufficiently large constant times $V$. Thus the physical phase error is $O(V)=o(bg)$.

Suppose on a subsequence $k\to\infty$. The accounting tangent at $h,2h/3,2h$ gives, on the genuine labels alone,
$$
 2\sum(d-h)+\tfrac92\sum(f_i-2h/3)+\tfrac12\sum(e_i-2h)\ge-O(h).
$$
Indeed at center $H$ the full accounting list has exactly $2H$ principal visits; its tangent there gives a nonnegative left side. All artificial offsets there are zero, and shifting to $h=H+O(1)$ costs $O(h)$. Cap the positive offsets at $40k$, losing $O(kL)=o(kh)$ by maximality. The positive contributions from genuine fast and slow labels are $O(k(a+c))=o(kh)$. These are precisely the tangent estimates needed in the growing-source construction.

Use its $3k$-day prefix, $m-k$ moving or guarded ordinary symbols, $r$ slow virtual symbols and the odd middle-row insertion when required. Use its three endpoint prescriptions according to the source type. A fast source uses $8k$ labels in $4k$ high terminal pairs replacing $2k$ standard quartets, so the total number of columns stays fixed. Give the other standard quartets six columns with the same early and middle phases $x=b,y=1/2$ as the first prescription. The replacement of $1/12$ by $b$ only decreases the largest limiting fast wait to $1/2+o(1)$. Give each leftover fast task its three early first-row cells. The number of standard quartets is $\Omega(a)$, also in the fast-source case. All secondary physical waits now follow from their displayed deadline bounds and $V\ll bg\ll L$. In particular the weight-zero first visits at $2h+bh+O(V)$ fit.

For clarity, the small separations among new columns do not require a rank sweep on a short interval. Take prefix and suffix guards of size $O(L+bg+a+c+k)=o(h)$, large enough to include the early columns in the prefix and to protect first dates and genuine slow tail waits as in the cited proof. Around each interior limiting block location $1/3,1/2,2/3$ that is used, fix all intervening positions in an $O(bg+a+k+1)$ neighborhood. Keep the prescribed stationary columns at their specified ranks and use genuine ordinary guards for all other fixed positions, aside from the prescribed high endpoints. A positive fraction of the ordinary labels have offset at least $-k+1$ by the capped tangent, so these $o(h)$ guards are available and their stationary returns fit. Their first dates in the interior fit. Endpoint dates, including exact ranks in the fast-source terminal pairs, are those in the cited proof. The moving positions now form finitely many intervals of length $\Theta(h)$. The ordinary per-step bounds are $d-h+k-\epsilon$ and the $X$ slow overall bounds are $e-2h+2k-\epsilon$. Their weighted net is $\Omega(kh)$ by the same tangent and upper-half choice for $X$: removing $o(h)$ stationary guards costs $o(kh)$ in capped positive allowance and only $O(k)$ high endpoint labels cost $O(kL)$. Split this net proportionally among the intervals with error $O(L+k)$ each; the [rank sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) requires only $O(k(L+k))=o(kh)$ per interval. Third-row cells assigned above belonged to stationary fast or secondary symbols, never to a genuine slow $X$. This verifies the growing-source branch.

## Bounded positive offsets on a failing sequence

It remains to treat a failing subsequence on which $k$ is bounded. Now take $h=\lfloor H\rfloor$, $\epsilon=T-2h$. This moves the preceding centers by only $O(1)$. In each genuine group all but boundedly many positive offsets from these centers have a fixed upper bound $C$. Enlarging $C$ to a positive integer and truncating the offsets there costs $O(L)=o(h)$. The full accounting tangent at $h$ has right side $\epsilon h$: the artificial offsets from $h,2h/3,2h$ are $O(1)$ each, since their deadlines were exactly $T/j$. The positive contributions of all sparse genuine labels after truncation total $O(C(a+c))=o(h)$. Writing $s'_i=\min(d_i-h,C)$ for the genuine ordinary labels gives
$$
 \sum s'_i\ge\epsilon h/2-o(h).
$$
By integrality a fixed positive fraction of genuine ordinary labels have $d_i-h\ge\epsilon$.

Use the [fast-majority permutations](sparse_fast_dominant.md), inserting each phase just after its prescribed number of ordinary columns. Designate the weight-three labels to be roots of four-fast packets, each with three genuine fast partners. Pair each genuine slow with a genuine fast as in that construction. In addition use these prescriptions:

* A weight-one task starts at $1+b$. Give it a true fast partner with dates $.30,.90,1.50$. Each such pair uses two reserved positions in both rows. Give the secondary its last two visits immediately after $T$.
* A weight-two task uses $2/3-4b,4/3+4b$ and one date immediately after $T$. Its contribution is one reservation in each row. Weight-zero tasks take all three visits immediately after $T$.

Use the first $O(s)$ cells after $T$ for exactly these remaining visits, followed by the ordinary third row. The weight-one and weight-two bounds allow the $O(a+c+s+1)=O(V)$ physical date errors and phase changes of $O(bg)$. Weight-three roots finish in the initial $O(a)$ days. The genuine slow partners have their two remaining visits after the ordinary third row as in the original construction.

Use all remaining genuine fast labels in standard four-fast packets and the original residue patterns for up to three leftovers, with the parameter $b$ chosen above. There are $t=\Omega(a)$ complete packets, even after setting aside companions. Here and below a packet with a weight-three root is also a complete packet. Its three regular tasks have first/return margins at least $bh-O(V)>0$: all true fast deadlines are at least $2H/3-O(V)$, including transfers. After removing weight-one pairs, weight-two singletons and the true fast–slow pairs, the parity of the leftover fast count is exactly $\epsilon$. Each removed collection has an even principal count, and the four-fast packets, including substituted roots, also do. Hence the first two physical row lengths are $h,h+\epsilon$.

Let $P_j$ be the number of reserved dates preceding a position in row $j$. For the third row $P_3=O(s)$ everywhere. Every four-fast packet contributes at least one to $P_2$, and contributes at least one to $P_1-P_2$ everywhere except on the critical interval $[1/3-3b,1/3+2b]$ and the final interval $[1-5b,1]$, where it contributes zero. Use the exact cut-rank convention of the cited proof. On the first exceptional interval a weight-one pair has one reservation in each row, a weight-two label has none in either row, and true fast–slow pairs have equal counts. On the final interval their principal counts also agree. The displaced two-fast residue pair contributes zero there, and the odd leftover, when present, can cost one. Elsewhere the new labels can cost at most $O(s)$, and all residues cost $O(1)$. Thus the first-return base $h+P_2-P_1$ is everywhere at most $h+\epsilon$. Outside the two stated intervals it is at most $h-1+\epsilon$ eventually since $t=\Omega(a)$. The second-return base $h+\epsilon+P_3-P_2$ is also everywhere at most $h-1+\epsilon$.

Group the finitely many cut ranks by their limiting phases. Use as guards the positions within $20b$ in normalized rank of each distinct limiting phase, including both endpoints. This covers the two critical intervals and contains all cuts for large instances; it leaves finitely many intervals of lengths $\Theta(h)$. Fill the $O(bh+1)=o(h)$ guard positions in all three rows with the same ordered genuine labels of $d_i\ge h+\epsilon$. Their first dates and base gaps fit. Every remaining first date is by $h-10bm$, which fits because the negative width of the genuine ordinary band is $O(V)=o(bg)$. For each other label allow rank increase $s'_i+1-\epsilon$ in each step. The net is at least
$$
 \epsilon h/2+(1-\epsilon)m-o(h)=\Omega(h).
$$
The loss from fixing the guards is $o(h)$ by the constant positive cap. Proportional sorted allocation gives each long interval positive linear net up to an error $O(L+1)$. Positive caps are bounded and negative demands are $O(L+1)=o(h)$, so the ordinary rank sweep supplies all three permutations. Omitting idle dates, if any, only shortens waits. This completes the bounded-source case and the theorem.

## Secondary deadlines of arbitrary size on a dense ordinary band

If $\liminf m/g>2/3$, the lower bound $e\ge c_0g$ on the $s$ secondary deadlines may be dropped. Let $r$ of them be smaller than $g/20$. Their combined reciprocal density is at most one minus the ordinary density, hence is below $1/3$ for all sufficiently large instances. In ascending deadline order the $i$th of these deadlines is at least $3i$, since the first $i$ contribute at least $i/e_i$. Each of the $r$ labels can therefore receive three consecutive visits within the first $3r$ days.

Tighten every remaining deadline by $3r$. For the three genuine groups all original deadlines are at least $g/2$ eventually, so this increases their aggregate density by at most $(6+o(1))r/g$ times their original density. The other secondaries each had deadline at least $g/20$ and contribute a further $O(rs/g^2)=o(r/g)$ increase. If $r>0$, the removed labels contributed at least $20r/g$, so the tightened total is at most one. The genuine widths still are $o(g)$, and all remaining secondary deadlines exceed $g/21$ for large instances. The theorem schedules this remainder after the first $3r$ days. The case $r=0$ already falls under the theorem.
