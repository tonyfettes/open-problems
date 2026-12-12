# How many rows must change to repair an overloaded day?

Let $A$ denote the canonical reserved dates and $T$ the vacant slots. Assign each row $p$ a deadline $f(p)\ge p$ with fixed multiplicities for all classes. For $1\le u\le2n$, let $C(u)$ be the number of vacant slots through day $u$ and $L_f(u)$ the number of rows satisfying $p+f(p)\le u$. Starting from any legal deadline assignment, can we repair the earliest overloaded day $s$ by reducing $L_f(s)$ while respecting capacity on every earlier day $u<s$? [Model and date capacities](flow_rounding.md#1-when-is-the-calendar-one-slot-short)

If a round may relabel arbitrarily many rows simultaneously, possibly using several exchange cycles, this existence statement is equivalent to the density conjecture. Given a complete schedule, its deadline assignment immediately repairs $s$. Conversely, begin by assigning deadlines in order. Repeatedly decrease the number due on the earliest overloaded day while preserving all earlier capacities. After finitely many steps all vacant slots can be matched. The following two results address how local a repair can be.

## 1. A lower bound on changed rows for three deadlines at density exactly one

**Theorem.** For every integer $k\ge1$ there is a density-one instance with three deadlines and a legal deadline assignment for which reducing the number due on the earliest overloaded day while respecting all earlier capacities requires changing exactly $2k+1$ rows in the best case. With pairwise exchanges the minimum is $k+1$ swaps. The first $k$ swaps can leave the number due on that day unchanged, and the last can yield a complete schedule. Initially no day is overloaded by more than one row.

Take $g=8k+2$. There are $n=D-1$ tasks with deadlines and multiplicities as follows.

| Deadline | Multiplicity |
|---|---:|
| $a=8g$ | $4$ |
| $b=D-2$ | $b/4=18k+4$ |
| $D=9g$ | $n-4-b/4=54k+9$ |

The density is exactly one, since $D\rho-n$ equals $4g/a+2(b/4)/b=1=D-n$. In increasing deadline order every task deadline $d_i$ satisfies $d_i\ge i+1$, and the last is $D=n+1$. Working backward, the canonical reserved dates are $2,\ldots,D$ and the vacant slots are $\{1\}\cup[D+1,2n]$.

Temporarily label every row $D$. On day $D+v$, for $1\le D+v\le2n$, there is one unit of spare capacity when $v\le0$ and two when $v\ge1$. Indeed, in the latter range there are $1+v$ vacant slots and $v-1$ rows due. Changing row $p$ to label $a$ uses one more slot than baseline at integer coordinates $[p-g,p)$. Changing its label to $b$ uses one more slot only at $v=p-2,p-1$.

Give rows $2,a-2,a-1,a$ label $a$. For every multiple of eight $v$ with $1\le v<7g$, give rows $v+1,v+2$ label $b$. These $7k+1$ row pairs are disjoint, and each uses both spare slots on day $D+v$. Place the remaining $4k+2$ labels of type $b$ at rows $8j+3$ for $1\le j\le4k+2$. All these $b$ rows lie in $[9,7g-4]$. Label the other rows $D$.

The earliest overloaded day is $s=D+7g=2a$. The leftmost $a$ row no longer consumes an extra slot by $v=2$. Considering only $b$ rows, every coordinate $v$ is covered by at most two. The intervals of the three rightmost rows begin at $7g-2,7g-1,7g$ respectively, by which time all $b$ intervals have ended. Thus overload occurs precisely for $7g\le v<8g-2$, by one row each day.

**Lower bound.** In any assignment respecting capacity on $s$ and all earlier days, at least two of the four $a$ labels must lie at $p\le7g$. Indeed, each row with $7g<p\le a$ carrying $a$ uses one spare slot on $s$, which has only two. Day $D$ has only one, so at most one $a$ label can lie at $p\le g$. Some $a$ label must therefore lie at $g<p\le7g$.

The $g$ coordinates newly occupied by this row, $p-g,\ldots,p-1$, all lie in $[1,7g-1]$ and include at least $k$ multiples of eight. For each such $v$, if the original rows $v+1,v+2$ both keep label $b$, they and the new $a$ row overload day $D+v$. If the new $a$ label itself occupies one of the two rows, that row has already changed. Thus each of these disjoint pairs must change at least one row. At least $k$ former $b$ rows take a different label, and multiplicity forces equally many new rows to take $b$.

Now consider the original label of $p$. If it had label $D$, moving it to $a$ adds a changed row beyond the at least $2k$ already counted. If it was an extra row numbered $8j+3$ carrying $b$, it is outside the affected pairs, so at least $k+1$ former $b$ rows must change. Finally, if $p=8j+1$ or $8j+2$, the interval $[p-g,p)$ contains the multiples of eight from $8(j-k)$ through $8j$, totaling $k+1$ of them, and therefore affects at least $k+1$ pairs. These cases exhaust the original labels on $g<p\le7g$ and all require at least $2k+1$ changed rows. The initial overload at $s$ is only one, so any assignment strictly reducing $L_f(s)$ already meets capacity on that day.

**A schedule attaining the bound.** Row $6g$ starts with label $D$ and will finish with label $a$. Its interval $[5g,6g)$ contains exactly $k$ multiples of eight. Whenever two $b$ rows consume spare capacity simultaneously on that interval, they arise from one such $v$ and its rows $v+1,v+2$. The last coordinate at which an extra row numbered $8j+3$ overlaps another row of its group is $8(4k+2)+1<5g$.

From each pair take the label on row $v+1$, namely $b$. Swap the first $k-1$ of these with distinct rows in $[2g,3g]$ congruent to four modulo eight and carrying label $D$. That interval has at least $k$ such rows. Swap the last with row $6g$'s label $D$. These $k$ swaps move $b$ labels outside the four original $a$ intervals. Any coordinate can be covered by at most two adjacent $b$ rows. Thus each step preserves all earlier capacities and leaves $L_f(s)$ unchanged.

Finally swap the labels of rows $6g$ and $a$. In the new $a$ interval $[5g,6g)$ every adjacent pair of $b$ rows has been split. The other $a$ intervals are disjoint from it. The new $b$ row numbered $a$ occupies only $a-2,a-1$, and the two remaining rightmost $a$ rows together use at most one slot at each of those coordinates. Now all days are feasible. Assign vacant slots to rows in increasing due-date order. The two assignments differ on exactly $2k+1$ rows. Each swap changes at most two, so $k+1$ swaps are also minimal.

For example, at $k=1$ the deadlines are $(80,88,90)$ with multiplicities $(4,22,63)$, and the first conflict is on day 160. The deadline-88 labels on rows 57 and 58 already fill the two spare slots on day 146. Swap the labels on reserved dates 57 and 60 first, moving row 57's due date from 145 to 147 and freeing one slot on day 146. Now swap deadline 80 from row 80 to row 60, repairing day 160 while keeping enough capacity on day 146. At $k=3$ the deadlines are $(208,232,234)$ with multiplicities $(4,58,171)$, the first conflict is on day 416 and at least seven rows must change. [Day-by-day check and schedule certificate](../../scripts/check_strict_exchange.py)

## 2. With two deadlines one swap always improves the selected day

**Theorem.** Suppose the instance has only two deadlines $a<b$ and density $\rho\le1$. Starting from any legal assignment, choose any overloaded day $s$. One short label and one long label can be exchanged so that $L_f(s)$ decreases by one while the excess $(L_f(u)-C(u))_+$ on every day is nonincreasing. At most as many swaps as there are short tasks yield a complete schedule.

Let $x$ be the number of short tasks and $n$ the total. If only $x$ reserved dates are at most $a$, the assignment is unique. Density guarantees a fractional schedule in which every eligible row must take the short deadline. Hence this assignment already meets every date capacity. If more than $x$ rows are eligible, the canonical reserved dates must be consecutive. Computing them backward, a gap can occur only at the last row of the short group, which would give exactly $x$ eligible rows. If $b\ge2n$ and the reserved dates are consecutive, all vacant slots precede all reserved dates and every legal assignment is schedulable. Only the consecutive case with $n<b<2n$ remains. Here $b>n$ follows from $x>0$ and $\rho\le1$. [Fractional feasibility](../special_cases/cycle_rounding.md#5-return-to-2-visits) · [Canonical reserved dates](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

Write $h=b-n$ and $g=b-a$. Reserved dates form $[h+1,b]$ and vacant slots form $[1,h]\cup[b+1,2n]$. Let $S\subseteq[h+1,a]$ denote the rows with short labels and add $h$ fixed marks $H=\{1,\ldots,h\}$. Day $u$ corresponds to the length-$g$ integer window

$$
W_u=[u-b+1,u-a].
$$

Each $p\in S\cap W_u$ uses one more slot on that day than if it carried $b$. For any window meeting a row eligible for a short label, the all-$b$ assignment has slack $h+\min(h,(u-b)_+)$, and the window contains $h-\min(h,(u-b)_+)$ fixed marks. Thus **at most $2h$ marks per window** is exactly the daily capacity constraint. Other dates impose no restriction on the placement of short labels. The density condition is exactly

$$
xg\le ha .
$$

**Insertion lemma.** Given $R\subseteq[h+1,a]$, if some row is empty and $g|R|<ha$, one can mark an empty row so that every window of length $g$ containing the new mark has at most $2h$ marks after insertion. Count the fixed marks $H$ as well. The lemma allows pre-existing overloaded windows.

If $g\le2h$, choose any empty row. Now suppose $g>2h$. Assume every empty row is covered by a window already containing at least $2h$ marks. Remove redundant windows to obtain an irredundant cover $W_1,\ldots,W_m$ of all empty rows, ordered by left endpoint. The odd-indexed windows are pairwise disjoint on the eligible rows $[h+1,a]$, as are the even-indexed ones. Otherwise $W_i$ and $W_{i+2}$ would intersect there, allowing the intervening equal-length window $W_{i+1}$ to be removed. Only the first window can meet $H$, since any two windows meeting $H$ cover prefixes of the eligible rows.

If $m$ is even, the even-indexed windows contain at least $hm$ real marks in total. If $m$ is odd, the odd-indexed windows contain at least $h(m+1)$ marks. Deduct at most $h$ fixed marks to leave at least $hm$ real marks. Thus $|R|\ge hm\ge h$. Each selected window covers at most $g-2h$ empty rows, giving

$$
a-h-|R|\le m(g-2h)\le (|R|/h)(g-2h).
$$

Rearranging yields $a\le h+(g/h-1)|R|\le (g/h)|R|$, contradicting $g|R|<ha$.

Now choose a short-labeled row in the overloaded window $W_s$ and temporarily remove its short label. At least $2h$ marks remain in the window. The remaining short labels form a set $R$ of size $x-1$, so density allows the insertion lemma. The new position must lie outside $W_s$, and exchanging the deadlines with that row decreases the number due on $s$ by one. All windows whose load increases under insertion still respect capacity. No window containing the newly inserted point can become overloaded later, because daily excess never increases. Thus each step moves a previously unmoved short label and the process finishes in at most $x$ steps.

## 3. An alternative to bounding the number of changed rows

In the three-deadline example only one shortest task needs moving, but freeing a consecutive run of slots for it requires rearranging many medium-deadline tasks. This suggests an operation that can be solved exactly. Enumerate the old and new reserved dates for one shortest label, fix the other shortest labels and allow all medium and long labels to be reassigned together. Once the two movable deadlines $b<D$ are fixed, subtract the other rows and their due counts. This also works for two selected classes among more deadlines.

Specifically let $r_1<\cdots<r_m$ be the rows eligible for relabeling between $b,D$ with $r_i\le b$, and let $F_i$ count those among the first $i$ assigned to $b$. All other rows are fixed, $F_0=0$, the multiplicities determine $F_m$, and $0\le F_i-F_{i-1}\le1$. Write $I(t)=|\{i:r_i\le t\}|$ and let $L_0(u)$ be the total number due in the entire graph when every movable row has label $D$. After relabeling the actual due count is

$$
L(u)=L_0(u)+F_{I(u-b)}-F_{I(u-D)} .
$$

For $u<s$ impose $L(u)\le C(u)$, and for $s$ impose $L(s)\le L_f(s)-1$. The result is a system of difference constraints with integer weights. Represent each $F_j-F_i\le w$ by an edge of weight $w$ directed $i\to j$. A negative cycle gives infeasibility. Otherwise shortest-path distances from a common source give an integer solution, and successive differences identify all required rows. This step searches directly for a rearrangement making room for the specified move. For the first three members of the family above, the checker found infeasibility with the four original $a$ rows fixed. After moving an $a$ task from $a$ to $6g$, the same program found a complete schedule. For the general four-deadline density conjecture, it remains to prove that a feasible move can always be chosen or that a guaranteed feasible starting assignment can be found. [Interval program for a two-deadline block](../special_cases/matching.md#5-interval-matrices-and-dual-certificates-for-two-deadline-blocks) · [Difference-constraints checker](../../scripts/check_strict_exchange.py)
