# One short task at D = n with a single longer helper

Reviewed 31 December 2026. Base [4b38145](https://github.com/tonyfettes/pinwheel-scheduling/commit/4b3814596ee159ca7fa95892e2e21a2032892d31).

## Result

Use the moves and four pair types of the [two-short note](https://github.com/tonyfettes/pinwheel-scheduling/blob/4b3814596ee159ca7fa95892e2e21a2032892d31/3-Visits/notes/hall_exchange/hall_two_short.md), now with just one short task $X$. There are $b=D-1$ long tasks, $D=n$, $6\le a<D$ and $T=3D$. Each long row of deadline $d$ has a triple $f<s<t$ with $\max(f,s-f,t-s)\le d$. On $[1,T]$ there is one arbitrary hole and the remaining two dates $x<y$ form the deficient pair of $X$.

| Type | Conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Late | $x=a+1,\ y\le 2a+1$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Exceptional | $x=a,\ y=2a+2$ |

Full rows may exchange visits or move a visit to the hole, preserving legality after each operation. The deficient row may take a date completing it, either finishing at the hole or passing the defect to the donor at a weakly larger deadline.

**Theorem.** Suppose $D-2$ ordinary tasks have deadline $D$ and just one helper $H$ has deadline $d>D$. Put
$$
 k=D-a,\qquad r=k+1.
$$
If $D<2a$ and $d\ge D+r$, every starting calendar above admits completion with **at most one strict increase and two equal transfers** before insertion. In particular this covers the entire one-helper case under density at most one. One strict increase can be necessary.

Indeed, density gives
$$
 \frac1d\le\frac2D-\frac1a=\frac{2a-D}{aD},
 \qquad d-D\ge\frac{D(D-a)}{2a-D}>D-a.
$$
Integrality gives the required extra day. Having zero helpers is impossible under density since $1/a+(D-1)/D>1$.

The main target has $X=(1,r,D+1)$ and long tail pairs $D+i+1,2D+i$ at positions $i=1,\ldots,b$. At position $k$ the earlier tail date is $D+r$, which can itself start $H$. Moving its previous first to $T$ frees a date. The proof constructs this arrangement from the given rows. Section 5 handles one endpoint separately. The companion [two-deadline result](hall_unit_helpers.md) treats any number of helpers of deadline $D+1$.

## 1. Prefix counts and two ordered rounds

Call $[1,D]$ the prefix. Each ordinary row needs a prefix date. If $y\le D$, exactly the $D-2$ ordinary rows start there, each once, with both $H$ and the hole outside. If $y>D$ and $H$ occurs there, every long row starts there exactly once, with the hole outside.

Suppose $y>D$ and $H$ misses the prefix. While the hole $h>D$, there is exactly one duplicate ordinary row $Q=(f,s,t)$ with $s\le D<t$. Put $p=h-D$. If a long label repeats in $[p,h)$, move its rightmost visit there to $h$, covered by its predecessor. Otherwise $Q$ must be represented there. Indeed, if absent, the $D$ dates would have to contain both short dates and the other $D-2$ labels once each. Then $s<p\le x\le D$ and $t\le s+D<h$, contradicting $t>D$ and absence. Move $f$ to $h$. Here $f<p$. If $s<p$ then $p\le t<h$ and the row becomes $(s,t,h)$. Otherwise $t>h$ and the row becomes $(s,h,t)$. These pulls preserve representation and strictly decrease the hole. Once $h\le D$, put the last of $H$ there. This gives one prefix first per long task.

In either case move the last at $T$ into the tail hole if necessary. This is legal since replacing a last visit by an earlier date is always legal after sorting. The hole is now $T$.

**Ordering.** Omit a single date $c$ from $[D+1,T-1]$. For $y>D$ omit $y$. For $y\le D$ omit the first of $H$. List the remaining $2b$ dates as $v_i$, so
$$
 D+i\le v_i\le D+i+1.
$$
Use the [tail ordering lemma, Section 2](https://github.com/tonyfettes/pinwheel-scheduling/blob/4b3814596ee159ca7fa95892e2e21a2032892d31/3-Visits/notes/hall_exchange/hall_one_short.md). Bound final rank gaps by $b$ by exchanging later visits, sort inverted later visits, then separate the rounds. A gap of $b$ ranks costs at most $b+1=D$ days. The earlier selected visit of each row never moves later. Position $i$ ends with $v_i,v_{b+i}$.

When $c$ belongs to $H$, its selected pair may cross $c$. Before crossing, the earlier selected visit is within $d$ of $c$ because it never moves later. After crossing, $c\le d$ covers the initial part and $c$ either splits the selected gap or follows both dates. If $c>D+b$, the new minimum on $H$ is at most $D+b$ since the first $b$ slots precede $c$. Omit that minimum and repeat the ordering once. We now have $c\le\min(d,D+b)$ whenever $c$ belongs to $H$. The new omission was a legal first of $H$ when selected, and is kept fixed during the second ordering.

**First dates.** For fixed tail pairs one can reach any feasible assignment of the same prefix firsts to full rows. In decreasing order of the lower bounds (second minus actual deadline), swap each desired first into place. The displaced first fits the weaker bound. Only full rows with a prefix first participate. To replace a short visit $u$ by a long first $z$, test the sorted assignment with $\min(u,z)$ substituted for $z$. Restore $z$ in the same position before rematching and then swap $u,z$. This works whenever the tested assignment and the new short triple fit.

## 2. Moving the helper across the deficiency

Once an ordinary first is taken, its row keeps the ordered tail pair. To put the defect at the last ordinary position $q$, let the deficient row take that position's first, unless it is already there. This is an equal transfer since the donor reaches a later second at the same deadline. We will use $q=b$ unless $H$ is at $b$, when $q=b-1$. In Section 4 one adjustment happens before this step.

Move $H$ one full position at a time to $k$. Since $b-k=a-1\ge5$, the only jump over $q$ is a left move from $b$ to $b-2$. The following rules implement each crossing with a full ordinary row.

* Moving left, exchange prefix firsts if both exist, then the earlier selected visits, then the later ones.
* Moving right, reverse this order. Keep any separate omitted date of $H$ fixed throughout.

The ordinary row's intermediate final gap only shrinks before it receives its new pair. On $H$ the selected gap is at most $b+2$ ranks, hence at most $D+2\le d$ days. If $H$ has a prefix first, the firsts at the two positions each reach their own assigned second with deadline $D$. During a crossing $H$ may temporarily use the earlier first with the later second. In that application the seconds are consecutive and at most two positions apart, so its extra two days suffice. If $H$ instead holds the omitted $c$, any selected earlier visit beyond $c$ is at most $2D$ and the gap from $c>D$ fits. For the ordinary row in this latter case Section 3 checks its first at either position. No crossing moves a deficient visit.

## 3. Both short dates in the prefix

The omitted date $c$ belongs to $H$. Take any prefix extension of $X$. The pair conditions supply one in every case (for a gap or exceptional pair use $y-a$). All such donors are ordinary. Compress the completed short triple to $(1,2,3)$ by replacing its last with the earliest missing day. This delays each displaced long first through $D$ and never touches the deficient pair.

Put the defect at the last ordinary position as in Section 2. Assign the available firsts $e_j=j+3$ in order to the ordinary full positions before moving $H$ to $k$. The $j$th such position is at most $j+2$ even after a crossing. Thus $e_j$ reaches its second through $D+j+3$. When $H$ passes an ordinary row the latter retains its rank among full ordinary rows. If the defect is now at $b-1$, let it take the first of $b$, the second and last possible equal transfer. Rematch in order.

Bring the omission $c$ left to $D+1$ by exchanging it with each preceding visit in turn. If that visit is on $H$, simply designate it as the new omission. The crossed ranks are at most $b-1$ since $c\le D+b$. Thus only full earlier visits move later, by one day to $D+i+1$, covered by the same firsts. On $H$ the omission is through $d$ and moving earlier, and the selected gap is at most $D$. We have
$$
 H=(D+1,D+r,2D+k).
$$

Prepare $X=(1,r,D)$. For $r=2$ replace 3 by $D$. For $r=3$ replace 2 by $D$. For $r>3$ replace 2 by $r$ first, then 3 by $D$. The intermediate $(1,3,r)$ fits since $r\le a$, and $D-r=a-1$. These replacements use the first-date test of Section 1. Indeed, with $X=(1,2,3)$, $(1,3,r)$ for $r>3$, or $(1,r,D)$, the sorted long firsts reach $D+i+1$ at every full ordinary index $i\ne k,b$. For $i<k$ they are at least $i+1$. For $k<i<b$ the $(i-1)$st first is also at least $i+1$ since a second short day through $r=k+1$ is excluded.

Move $D+1$ on $H$ to $T$. The resulting waits are $D+r,D-1,D-k$. Move $D$ on $X$ to $D+1$ and insert $D$ at $b$, whose two remaining dates are $2D,3D-1$. This completes the prefix case.

## 4. One short date in the tail, with $D<y<2D$

Write $j=y-D\le b$. In Section 1 the omission was $y$. Position $i$ has second $D+i+\mathbf1_{i\ge j}$ and third $2D+i$.

**Promotion.** Use $u=1$ for a legal or late pair, and $u=y-a$ for a gap or exceptional pair. These dates are distinct from $x,y$ and through $D$ (the exceptional case here has $D\ge a+2$). If $u$ is ordinary, take it. If it belongs to $H$ and $u<D$, take a larger prefix extension and swap it with $u$. Such an extension exists. For $u=1$ use a day through $a$ different from $x,1$, and otherwise use $u+1$. If $H$ holds $u=D$, first swap it with the largest prefix date other than $D,x$. This ordinary first is at least $D-2$ and reaches any second through $2D$ on $H$. Now take $D$.

For a gap, exchange $x$ with day 1 if $x>1$. The middle $u=x+1$ is at most $a+1$. For an exceptional pair exchange $x=a$ with day 2, giving $(2,a+2,2a+2)$. All these swaps delay long firsts through $D$. Thus $X$ holds day 1 except in the exceptional case.

**Pull the last of $X$ down to $D+1$.** Each adjacent exchange delays a second from $D+i$ to $D+i+1$ and reduces its final gap. Generally put the defect at the last ordinary position $q$ by Section 2 and assign the remaining firsts in increasing order. For indices before $q$, the first at $i$ is at least $i+1$ when day 1 is short. If $H$ is at $b$ and $q=b-1$, its first is at least $D-1$, sufficient even at second $2D$.

There are two details.

* If $H$ is at $b$ and $j=b$, the first required exchange would move position $b-1$. This occurs only at $D=a+1$ with $X=(1,D,2D-1)$ after promotion. Put the defect at $b-2$ first. A deficient position below $b-2$ can directly take the first at $b-2$, since that first already reaches a later second. If $b-1$ is deficient, sort the firsts with $b-1$ skipped. Position $b-2$ gets $D-2$, enough for the second $2D-2$ at $b-1$. After this possible transfer, give $D-1$ to $b-1$, $D-2$ to $H$ and the remaining firsts in order to the first $b-3$ positions. Swap $2D-2$ with $2D-1$. Now $b-2$ takes $D-1$ from $b-1$. This puts the defect at $q=b-1$, spending at most two equal transfers altogether. Sort the remaining firsts and continue.
* For the exceptional pair $3\le j\le b-1$ since $D<2a$ and $D\ge a+2$. With day 2 short, sorting may give first 1 to position 1. That position still has second $D+1$. All other positions before $q$ have their usual bounds. Make the first exchange at $i=j-1\ge2$, below $q$. Now $(2,a+2,2a+1)$ can change to $(1,a+1,2a+1)$ by swapping $a+2$ with $a+1$, then 2 with 1. Re-sort and continue.

No remaining exchange reaches $q$. We end with seconds $D+i+1$, thirds $2D+i$ and $X=(1,s,D+1)$. Here $s\ge r$. Replace $s$ by $r$ if needed, using the first-date test. The sorted firsts satisfy the same bounds since day 1 stays short.

**Release.** Move $H$ to $k$ by Section 2, keeping $q$ deficient. The sorted firsts now omit $1,r$. At full positions $i<q$ they are at least $i+1$. If $q=b-1$, the first at $b$ is $D$ since $r\le a<D$. These are the bounds needed on both sides of each exchange. Rematch to give first $i+1$ to every full ordinary position $i$ and give $q+1$ to $H$. This uses exactly the prefix outside $1,r$. Move $q+1$ to $T$ on $H$ as in Section 3, then insert $q+1$ at $q$.

## 5. The endpoint $y=2D$

Necessarily $D=a+1$ and $X=(D-1,2D)$. The long seconds are $D+i$, the thirds $2D+i$. Assign firsts $1,\ldots,D-2,D$ in order. Bring $H$ to position 1 by left exchanges as in Section 2 with no deficient long position. An intermediate last gap on $H$ is at most $D+1$, and each ordinary first at its new index $i$ is at least $i$.

1. Move 1 from $H$ to $T$. The triple $(D+1,2D+1,T)$ fits. Take $D+1$ from $H$ into $X$, the only transfer.
2. Move $2D$ from $X$ to the free day 1. Exchange $D-1$ on $X$ with 2 at position 2. The new $X=(1,2,D+1)$ has last gap $D-1=a$.
3. Exchange the firsts $D-1,D$ of positions 2 and $b$. Both reach their seconds. Move the second $D+2$ of position 2 to the hole $2D$, leaving $(D,2D,2D+2)$ there.
4. Insert $D+2$ into the deficient pair $(2D+1,T)$ of $H$. This fits since $d\ge D+2$.

This proves the theorem. $\square$

## 6. A strict transfer can be necessary

For each $a\ge6$ take $D=a+2$, $d=2D$, $X=(1,D)$, hole $D+1$, $H=(2D,2D+1,3D)$ and ordinary rows
$$
 (i,D+i,2D+i),\qquad 2\le i\le D-1.
$$
The density is $1/a+1-3/(2D)\le1$. The relaxed triple $(1,D,D+1)$ is legal at $a+1$ and fails at $a$. Any extension preserving $(1,D)$ is strictly between its two dates. That would give $X$ three prefix places, leaving only $D-3$ for the $D-2$ ordinary firsts. Without a strict transfer the pair cannot change. Thus the strict bound is sharp even for genuine tightenings. No necessity claim is made for equal transfers.

## Reproduction

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_single_helper.py
~~~

The checker validates every elementary operation and replays each chronological trace independently. It checks the transfer bounds separately on each trace. Counts are retained runs, with possible overlaps between families.

| Family | Runs |
|---|---:|
| Necessary-transfer family, $6\le a\le40$ | 35 |
| Generated partial calendars with arbitrary holes | 615 |
| Generated failed tightenings with standard pair preparation | 449 |
| Earliest feasible helper first in ordered tails, $6\le a\le12$ | 10,269 |
| Ordered inputs with sorted ordinary firsts, $a=6,7$ | 47,122 |

The generated families filter by feasibility, use density at most one and perturb legal rows before repair. In the last two families the hole is $T$. The earlier-helper family tries tail pairs with $y>D$ and gives the helper the least feasible first with the others sorted. The last family tries all short pair types and helper positions, inserting a designated helper date at every possible omission for $y\le D$, and using sorted prefix firsts for $y>D$. It retains the legal inputs. These two checks use the theorem's numerical conditions directly. They do not enumerate arbitrary calendars.
