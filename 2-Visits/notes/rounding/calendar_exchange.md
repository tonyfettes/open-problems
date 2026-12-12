# Choosing exchanges on the full graph using the earliest overloaded date

Fix canonical reserved days $A$, slots $T$, and deadline multiplicities. Let $f(p)$ denote the deadline currently assigned to reserved day $p$, requiring $p\le f(p)$. Write

$$
L_f(u)=|\{p\in A:p+f(p)\le u\}|,\qquad C(u)=|\{t\in T:t\le u\}|.
$$

If $L_f(u)\le C(u)$ for every date, the sorted row due dates can be matched to the sorted slots. Below, $s$ is the first integer day with $L_f(s)>C(s)$. [Calendar Hall condition](flow_rounding.md#1-when-is-the-calendar-one-slot-short)

## 1. Exactly which dates does a swap change?

Suppose $p<r$ and $a<b$. If two rows initially receive $a,b$ respectively and $r\le a$, they can exchange labels. Set

$$
u=p+a,\quad v=\min(p+b,r+a),\quad w=\max(p+b,r+a),\quad z=r+b.
$$

The two due dates are $u,z$ before the swap and $v,w$ afterward. Thus the swap decreases $L$ by one on $[u,v)$ and increases it by one on $[w,z)$, leaving it unchanged elsewhere. Both intervals have length $\min(r-p,b-a)$. Swapping back from $b,a$ to $a,b$ exactly reverses the changes, and row eligibility holds automatically in that direction.

When enumerating pairs of rows, first check whether $s$ lies in the decreasing interval, then inspect the part of the increasing interval earlier than $s$. If $C-L_f\ge1$ on each of those days, the swap reduces the excess at $s$ while preserving all earlier Hall inequalities. Conversely, a tight date earlier than $s$ in that interval becomes overloaded. Precomputing prefix counts of tight dates leaves only a constant number of comparisons per pair. In $O(n^2)$ time we can find such a two-row swap or determine that none is currently available.

More generally, if every step preserves earlier feasibility and strictly decreases $L_f(s)$, the earliest overloaded day can only stay put or move later. Let $k_s=|\{j:s-d_j\in A,\ s-d_j\le d_j\}|$. When day $s$ first becomes the earliest overloaded day, $L_f(s-1)\le C(s-1)$. At most $k_s$ rows can be due exactly on $s$, so the excess is at most $k_s$. Since $\sum_{s=1}^{2n} k_s\le nq$, there are at most $nq$ such strict improvements in total, where $q$ counts distinct deadlines. Existence of a next step requires a separate proof.

## 2. A relabeling chain that protects earlier dates row by row

Choose a row $r$ satisfying $r+f(r)\le s$ and seek to push its due date beyond $s$. For each row set

$$
g_p=\max(p,s+1-p),\qquad b_p=\min(f(p),g_p).
$$

With a legal label of at least $g_p$, the row is not yet due at $s$. For a row already due, a new label of at least $f(p)$ protects all its earlier due indicators. For a row not yet due, at least $g_p$ suffices. Combined, $f'(p)\ge b_p$ gives exactly these two rowwise protection conditions.

**Criterion.** A relabeling that protects every row's due indicator at every $u\le s$ and pushes the due date of $r$ past $s$ exists if and only if for every integer $f(r)<\lambda\le g_r$,

$$
H(\lambda)=|\{p:f(p)\ge\lambda\}|-|\{p:b_p\ge\lambda\}|>0.
$$

Protection allows a formerly due row to become not yet due. Necessity follows by raising the lower bound on the label of $r$ from $f(r)$ to $g_r$, increasing the number of required labels by one at each relevant threshold.

Sufficiency gives a direct construction. Start with $r$'s original label $d=f(r)$. As long as $d<g_r$, we have $H(d+1)>0$, equivalently some row $p$ satisfies $b_p\le d<f(p)$. Give $d$ to $p$ and continue with its original larger label. This produces a strictly increasing sequence of labels until the final label can go to $r$. Every donor was originally due after $s$ and remains so after receiving its new label. Strict increase prevents reusing a donor, so the chain involves at most $q$ rows. Alternatively, start with $r$ and swap successively with the donors at most $q-1$ times. All rows are eligible after each swap, and the due date of $r$ only moves later. For $u\le s$, the entire chain decreases $L$ by one exactly on $[r+f(r),s]$. For $u>s$, some donors become due earlier. Neither the criterion nor the construction assumes a density bound.

If $H(\lambda)=0$ at some threshold, every label at least $\lambda$ already belongs to a row with lower bound at least $\lambda$. Borrowing such a label to push the due date of $r$ past $s$ must make some other row newly due at some $u\le s$. Section 4 gives a unit-density example.

## 3. A short cycle always improves a conflict at one date

Suppose there is a legal fractional assignment $y_{pj}$ whose row sums equal one, whose class column sums are the prescribed multiplicities, and which satisfies $L_y(s)\le C(s)$. Use the $q$ deadline classes as vertices. For each row $p$ currently labeled $d_i$ and every legal target class $j$, add a directed edge $i\to j$ marked with row $p$ and cost

$$
{\bf1}_{p+d_j\le s}-{\bf1}_{p+d_i\le s}.
$$

Give this edge flow $y_{pj}$. The equal class multiplicities of the two assignments make this a circulation. Its total cost is $L_y(s)-L_f(s)<0$. Decomposing it into simple directed cycles yields at least one negative-cost cycle. A simple cycle visits at most $q$ classes, with outgoing edges belonging to distinct rows. Relabeling simultaneously along it preserves row eligibility and multiplicities and reduces $L_f(s)$ by at least one. We can also search the graph directly for a negative cycle without knowing $y$ in advance. Density at most one guarantees the existence of such a fractional assignment $y$. [Fractional feasibility](../special_cases/cycle_rounding.md#5-return-to-2-visits)

The negative cycle may overload earlier dates. At any date the increase in $L$ is at most the number of cycle rows receiving a shorter deadline. At least one receives a longer deadline, giving an upper bound of $q-1$. From any assignment with two deadlines and density at most 1, one swap always suffices even when all earlier dates must be protected. With three deadlines a strict improvement can require arbitrarily many rows. [Proofs for two and three deadlines](strict_exchange.md)

## 4. Even two deadlines can force an improvement to consume much earlier slack

Take an integer $k\ge3$ and set $n=4k-1$. There are three tasks with deadline $a=3k$ and $4k-4$ tasks with deadline $b=4k$. The density is $3/(3k)+(4k-4)/(4k)=1$. The canonical reserved days are $A=[2,4k]$ and the slots are $T=\{1\}\cup[4k+1,8k-2]$, with interval endpoints included.

First assign the three short labels to the last three eligible rows $3k-2,3k-1,3k$. Use the counts with every row assigned $b$ as the baseline $L_b$. Changing row $p$ to a short label adds one to the due count exactly on $[p+3k,p+4k)$. All original short-label intervals lie within $[4k+1,8k-2]$, where baseline slack $C-L_b$ is exactly two. The three intervals first cover the same day at $s=6k$. This is the first overloaded date and its excess is one.

At $s$ only short labels in $2k<p\le3k$ raise the due count above baseline. No matter how many rows change, any assignment improving $s$ must move at least one short label to a row $p\le2k$. This row is at least $k-2$ from every original short label. The new short label contributes throughout $[p+3k,p+4k)$, whereas the old short labels start contributing no earlier than $6k-2$. Since $p+4k\le6k$, for at least the first $k-2$ consecutive days of this interval $L$ must exceed its previous value, starting no later than $s-k$. This holds under arbitrary relabeling of the full graph.

One step repairs the instance. Exchange the labels on rows $2k$ and $3k-2$. The new short label affects only $[5k,6k)$, so the three intervals have overlap at most two. They all lie on dates of baseline slack two, giving a complete schedule.

The smallest family member $k=3$ has 11 tasks. The short label 9 originally occupies rows $7,8,9$ and the long label 12 the other eight rows. Day 18 is the only overloaded day. Swapping rows 6 and 7 increases $L(15)$ by one and decreases $L(18)$ by one, satisfying all dates. Swapping rows 6 and 9 instead also improves day 18 but introduces a new conflict on the formerly tight day 17.

## 5. The 81-task unit-segment full flow needs only one relabeling

In the existing five-deadline instance, `unit_flow` of the unit-segment graph gives the eight internal rows the following labels. External rows retain their original labels. [Instance and flow graph](flow_rounding.md#3-different-outcomes-for-the-two-original-16-cycles)

| Reserved day | 34 | 35 | 38 | 41 | 44 | 43 | 40 | 37 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Deadline | 69 | 68 | 72 | 69 | 71 | 72 | 68 | 71 |

The only overloaded days are $103,104,110$, each with one excess row. Internal row 34 receives 69 and external row 42 receives 85. Swapping them changes their due dates from $103,127$ to $119,111$. By Section 1, $L$ decreases by one on $103,\ldots,110$ and increases by one on $119,\ldots,126$. Original slack on the latter interval is $1,2,2,3,4,4,5,6$ in order, so after the swap all 81 tasks can be matched to slots. In the other, 37-task instance every unit-segment full flow already satisfies all calendar cuts. [Both original datasets and verification script](../../scripts/check_flow_rounding.py)

## 6. With fractional feasibility alone, three deadlines can require arbitrarily many preparatory steps

Take an integer $h\ge3$ with $n=2h+2$ tasks in total. The three deadlines $2h,2h+2,2h+3$ have multiplicities $h,h+1,1$ respectively. The density is

$$
\rho=\frac h{2h}+\frac{h+1}{2h+2}+\frac1{2h+3}=1+\frac1{2h+3}.
$$

The canonical reserved days are $A=[2,n+1]$ and the slots are $T=\{1\}\cup[n+2,2n]$. Row $n+1$ must use the only longest deadline, while the other rows use the first two deadlines only. Let $S\subseteq[2,2h]$ be the $h$ rows assigned short deadlines.

For comparison, temporarily take $S$ empty and assign medium deadline $n$ to every row $2,\ldots,n$. From $u=n$ through $2n$ the baseline has exactly one unit of slack. At $u<n+2$, $C(u)=1$ and no rows are due. At $u\ge n+2$, $C(u)=u-n$ and $u-n-1$ rows are due. Relative to baseline each short row $p$ increases $L$ by one on just the two days $p+2h,p+2h+1$, both in that interval. Thus $S$ gives a complete schedule exactly when it contains no adjacent integers.

Take the current short rows to be $3,5,\ldots,2h-1,2h$. The only conflict comes from the final pair $2h-1,2h$ on day $s=4h$, with excess one. Each possible adjacent short pair $j,j+1$ conflicts on day $j+1+2h\le 4h$. Thus repairing $s$ and preserving all earlier dates requires that $S$ already have no adjacent integers. The unique way to choose $h$ nonadjacent short rows among $2h-1$ positions is $2,4,\ldots,2h$. Hence any single relabeling preserving all earlier feasibility and improving $s$ must change labels on at least $2h-2$ rows. A complete integral solution exists here and also directly supplies a fractional solution satisfying all dates.

If only two rows may be swapped at once, first move a short label from $3$ to $2$, then from $5$ to $4$, and continue through the final $2h-1\to2h-2$. Every step protects earlier dates. The first $h-2$ swaps leave $L(s)$ unchanged and the last reduces it by one. Each swap changes at most two rows, so $h-1$ is also the minimum number of steps. At $h=3$ there are eight tasks with deadlines $(6,8,9)$ and earliest overloaded date $12$. The short rows must change from $\{3,5,6\}$ to $\{2,4,6\}$. First swap rows 2 and 3, then rows 4 and 5.

Thus even with a known complete schedule, fractional feasibility alone gives no bound in terms of the number of distinct deadlines on how many rows a strict improvement of the earliest overloaded date must change while preserving earlier feasibility. This family's density always lies just above one. Another three-deadline construction gives an unbounded lower bound at density exactly 1. [Unit-density construction](strict_exchange.md#1-a-lower-bound-on-changed-rows-for-three-deadlines-at-density-exactly-one)
