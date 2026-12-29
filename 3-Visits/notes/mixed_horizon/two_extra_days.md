# Two extra days at the mixed horizon

[Mixed horizon](mixed_horizon.md) · [One extra day](extra_horizon.md) · [Calendar checks](../../scripts/mixed_horizon/check_two_extra_days.py)

**Theorem 1 (analytic).** For positive integer deadlines of density at most one, let $W$ be the minimum and $T$ the mixed horizon. Three visits are possible whenever $T\le 3W+2$. The number of distinct deadlines is arbitrary.

**Theorem 2 (with finite dependencies).** If all retained triples have deadlines in $\{W,W+1\}$, the same conclusion holds through $T=3W+3$. Section 4 gives the two remaining layouts above the finite range.

## 1. Reduction

Sort the bounds $d_i,\lceil 3d_i/2\rceil,2d_i+1$ into $u_j$. Put $T=\max(\{0\}\cup\{j:u_j<j\})$. By [restoration](second_visit_exchange.md), it suffices to schedule the visits with bounds strictly below $T$. Use $a,b,c$ for the numbers of tasks retaining three, two and one visits, respectively. Let $D_i,B_i,C_i$ be their deadlines in increasing order within each group. At $T=3W+e$ with $e>0$, the minimum is retained as a triple. Write $p=W-a$ and $N=a+b+c$. Counting the retained visits and ranking the first omitted visits gives

$$
\begin{gathered}
2b+c=3p+e,\qquad N=W+2p+e-b,\\
2D_i\le T-2,\qquad T+i-1\le2B_i,\qquad 3B_i\le2T-2,\\
2(T+i)-1\le3C_i,\qquad C_i<T.
\end{gathered} \tag{1}
$$

We use three reductions throughout.

* When $N\le W+2$, give the active tasks three visits using [minimum at least the count minus two](../fixed_count/minimum_minus_two.md) or identical rounds for $N\le W$. Delete the surplus visits and compact.
* When all triples have deadline $W$, apply [splitting off pairs and singles](splitting_pairs.md).
* When $a\le W$ and $b+c\ge3a$, give the triples three identical rounds and apply the [count reduction](sparse_reservations.md#when-bcge3a).

In each reduction the deleted visits of the original instance can then be restored in rank order. For these reductions only the active tasks need the density bound.

## 2. Two extra days

The [one-extra-day theorem](extra_horizon.md) covers $T\le3W+1$. Now $e=2$. By (1), $p\ge0$, $D_i\le3W/2$, $B_i\le2W$, $C_i\le3W+1$. After Section 1 we may assume $N>W+2$, $D_a>W$ and $b+c<3a$.

**At most one single.** For $b\ge6$ use the [few-singles theorem](mixed_tail.md#few-singles). Otherwise the only triples of counts $(p,b,c)$ are

$$
(0,1,0),\quad (2,4,0),\quad (1,2,1),\quad (3,5,1).
$$

The first three have $N\le W+2$. In the last, $6<3a$ forces $W\ge6$. For $W\ge7$ the [shifted endpoint](mixed_tail.md#shifting-the-endpoint) works with one qualifying triple and one remaining extra day, since $b=5\ge3$ and $2(5-2)\le W-1$. For $W=6$ use the following calendar, in deadline order. Each row of the table gives lower bounds sufficient for the displayed dates, all implied by (1) and $D_a>W$.

| Group | Deadline lower bounds | Dates |
|---|---|---|
| Triples | $6,6,7$ | $(5,11,17), (4,10,16), (6,13,20)$ |
| Pairs | $10,11,11,12,12$ | $(9,19), (7,18), (8,15), (1,12), (2,3)$ |
| Single | $14$ | $(14)$ |

**At least two singles and two pairs.** Since $3p=2b+c-2\ge4$, we have $p\ge2$. In the [split construction](extra_horizon.md#2-splitting-the-extra-dates-between-triples-and-pairs) take one qualifying triple and one remaining extra day. Its conditions are $\min(p,b)\ge2$ and $c\ge2$.

**At least two singles and at most one pair.** Now $1\le p<W/2$, by $N>W+2$ and $3p+2-b=b+c<3(W-p)$. At least two triples must exceed $W$. Indeed if only one did, then

$$
1\ge\frac{W-p-1}{W}+\frac{2}{3W}+\frac{b}{2W}
       +\frac{3p+2-2b}{3W+1}.
$$

This implies $(1-b/2)W\le p+1/3-b/2$, impossible for either $b=0$ or $b=1$. If $D_a\ge W+2$, two triples qualify for the [long-triple construction](extra_horizon.md#1-using-long-triples), since $b+2\le3\le a\le W$. It remains to handle adjacent triple deadlines.

## 3. Moving the last vacancy in rows two and three

Let $h$ be the number of triples of deadline $W+1$, with $2\le h<a$. Put $y=W+2-h\ge p+3$. Use two long triples on

$$
(W,2W+1,3W+1),\qquad (W+1,2W+2,3W+2).
$$

For each $x=p+2,\ldots,W-1$, place a triple at

$$
(x,\ W+x+\delta_x,\ 2W+x+\delta_x),\qquad
\delta_x={\bf1}_{x\ge y}.
$$

Exactly $h-2$ of these columns move right, each using a long triple. This is the two-tail pattern of the [adjacent-triples construction](adjacent_triples.md#2-two-ways-of-releasing-dates). The free offsets in rows one, two and three are respectively

$$
[1,p+1],\qquad [2,p+1]\cup\{y\},\qquad [3,p+1]\cup\{y\}.
$$

If $b=1$, put the pair at $(W+p+1,2W+y)$. Its first wait fits $B_1\ge(3W+2)/2$ by $p<W/2$. For the second wait, use density with $c=3p$ to obtain

$$
\frac{h}{W+1}\ge \frac12-\frac{p}{3W+1}.
$$

Thus $h+p\ge W/2$ and the gap is $2W+1-h-p\le(3W+2)/2$.

If $b=0$, reserve $2W+y$ for the last single. Density gives $(3p+2)W\le C_c(p+h/(W+1))$. This forces $C_c\ge2W+y$ because

$$
(3p+2)W-(3W+2-h)\left(p+\frac{h}{W+1}\right)
=(h-2)p+\frac{(W-h)(2W+2-h)}{W+1}\ge0.
$$

Fill the other free dates by singles in order. All dates through $2W$ fit by (1). The remaining third-row dates are $2W+2+i$ for $1\le i\le p-1$, with single ranks $2p+2-b+i$. By (1) their deadlines multiplied by three are at least $6W+4p+7-2b+2i\ge3(2W+2+i)$. This proves Theorem 1 analytically.

## 4. Three extra days for adjacent triple deadlines

Set $e=3$. Assume both $W$ and $W+1$ occur among the triples. Then $a\le W$ by density. The [no-singles theorem](late_pairs.md), [many-singles theorem](adjacent_singles.md), [long-horizon theorem](long_horizon.md) and [few-singles theorem](mixed_tail.md#few-singles) reduce us to

$$
c\in\{1,2\},\qquad b+c\le3p,\qquad b+c<3a,\qquad 3\le b<9.
$$

Here $b\ge3$ follows from $2b+c=3p+3$ and $b+c\le3p$. The only possibilities for $(p,b,c)$ are

$$
(2,4,1),\quad (3,5,2),\quad (4,7,1),\quad (5,8,2).
$$

In the last two cases $b+c<3a$ implies $W\ge7,9$, respectively. Use the [shifted endpoint](mixed_tail.md#shifting-the-endpoint) with one qualifying triple and two remaining extra days. Indeed $b\ge6$ and $2(b-4)\le W-1$.

For the first two cases $p\in\{2,3\}$, $b=p+2$, $c=p-1$ and $N=W+p+1$. If $W\le26$ then $N\le30$. Use the [fixed-count certificates](../fixed_count/box_counts.md) on the active tasks and delete surplus visits. Hence assume $W\ge27$.

### Two long triples and a sufficiently late pair

Let $h$ be the number of long triples, and let $u=h/(W+1)$. By (1), $B_b\le2W+1$ and $C_c\le3W+2$. Hence

$$
u\ge \frac{bW}{2W+1}+\frac{cW}{3W+2}-p>\frac1{28}.
$$

For the strict inequality the right side before comparison is increasing in $W$, and at $27$ it exceeds $1/28$ for both profiles. Thus $h\ge2$. Set

$$
z=\left\lceil\frac{W+3}{2}\right\rceil,\qquad
y=\max(z+1,W+2-h)\le W.
$$

We claim $B_b\ge W+y$. For $y=z+1$, (1) suffices since $b\ge4$. For $y=W+2-h$ use

$$
\frac{bW}{B_b}\le p+u-\frac{cW}{3W+2}\le p+u-\frac{c}{4}.
$$

For $p=2$, $(2-u)(7/4+u)\le225/64<4\cdot27/28$. For $p=3$, use $W/(3W+2)\ge 8/25$. Then $(2-u)(3-16/25+u)\le118/25<5\cdot27/28$. In both cases

$$
(2-u)\left(p+u-\frac{cW}{3W+2}\right)<\frac{bW}{W+1}.
$$

This proves the claim since $(2-u)(W+1)=W+y$ in this branch.

### Calendar

Take the same two special triples as in Section 3. Use the column rule there for $x=p+1,\ldots,W-1$ except $x=z$. This uses $a-2$ columns and at most $h-2$ shifts. The free offsets are

| Row | Free offsets |
|---|---|
| One | $[1,p]\cup\{z\}$ |
| Two | $[2,p]\cup\{z,y\}$ |
| Three | $[3,p]\cup\{z,y\}$ |

Day $3W+3$ is still free. Assign the last pair to $(W+y,2W+y)$, and use the other pairs on

$$
(1,2),\qquad (W+2,2W+z),\qquad (W+z,3W+3),
$$

adding $(W+3,2W+3)$ when $p=3$. All waits other than the last pair's first wait are at most $W+z=\lceil T/2\rceil$. Give the remaining dates $z$ and, if $p=3$, $3$ to the singles. This proves Theorem 2.

## 5. Replay and scope

Run the accompanying checker from the repository root using Python 3.10 or later.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_two_extra_days.py --tasks 7 --width 100
~~~

* Of the 641 profiles with $T=3W+2$ in the original extra-day enumeration, all 641 restored to a full calendar. The original checker covered 588. The 53 outside its tests all satisfy $N\le W+2$.
* Nine targeted full inputs exercise the branches missed by that enumeration, including the width-six layout and both choices of $b$ in Section 3.
* For Section 3 the checker audited 24,952 layouts without a pair and 52,664 with one pair. For Section 4 it audited 6,783 layouts and carried out 221 full restorations at widths 27, 28 and 100.
* The layout loops use the lower bounds proved above and can include mixed lists that do not arise from actual inputs. They check the calendars separately from the proof of the density deductions. The checker reuses the repository's constructors, audit and restoration functions. It does not rerun the fixed-count box certificates or replace the analytical arguments.

For adjacent triple deadlines, a counterexample would therefore require $4\le e<W$, $0<c<e$, $e\le b<3e$, $b+c\le3p$ and $b+c<3a$. For arbitrary triple deadlines this note only establishes the additional day $e=2$.
