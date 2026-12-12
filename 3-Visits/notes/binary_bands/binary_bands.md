# Scheduling two deadline bands near a base period and its double

**Theorem.** Suppose there are $m$ short tasks and $2r+\epsilon$ long tasks, where $\epsilon\in\{0,1\}$. Put $h=m+r$ and $R=2h+\epsilon$. Each short deadline $d_i$ differs from $h$ by at most $W$, and each long deadline $e_i$ differs from $2h$ by at most $W$, where $W\ge1$. If
$$
 \rho\le1,\qquad \min(m,r)\ge85(W+3)^2,
$$
then a 3-Visits schedule exists. The multiplicity of each deadline is arbitrary, even when only one task differs from its group center.

There is a corresponding result with any integer $g$ as the center in place of $h$. Suppose the deadlines lie in $g\pm w,2g\pm w$, assume $g>w$, and suppose both groups have size at least a fixed positive fraction of $g$. If $R\le2(g-w)$, tighten the deadlines to $g-w,2(g-w)$, assign the short tasks distinct residues modulo $g-w$, and assign long tasks the remaining residues modulo $2(g-w)$. Otherwise, comparing $R$ with $2g\rho$ task by task gives $R-2g\rho\le2w\rho$. Hence $|h-g|\le w$, and with centers $h,2h$ we may take $W=3w$. In particular, if $w=o(\sqrt g)$, all sufficiently large such instances are schedulable.

## Slack for permuting dates

Put $G=W+3$. Each ordinary short task appears once per row in a three-row permutation and is called a real symbol. Split the long tasks into two groups. Each member of $X$ occupies a cell in both the first and third rows and is called a virtual symbol. Each member of $Y$ takes one vacancy in the second row. It suffices that both successive rank increases of each real symbol are at most $s_i$ and that the first-to-third rank increase of each virtual symbol is at most $v_i$. When all rows have the same symbols and these displacement bounds have absolute value at most $U$, the [three-row construction in decreasing capacity order](binary_rank_sweep.md) requires only
$$
 2\sum s_i+\sum_{i\in X}v_i\ \ge\ 80U^2. \tag{1}
$$
Below we place a few tasks at the beginning and end of each row and apply (1) to the remaining columns. Write
$$
 S=\sum_{\rm short}(2d_i-R),\qquad V=\sum_{\rm long}(e_i-R).
$$
The tangents to the reciprocal function at $R/2$ and $R$ give $2S+V\ge0$, since $2m+(2r+\epsilon)=R$.

## Starting one short task a day later

Choose $C$ with $d_C\ge h+1$ and another task $A$ with $d_A\ge h$. Reserve two disjoint lists of $G$ remaining short tasks, with deadlines at least $h$ at the beginning and at least $h+\epsilon$ at the end. Assume for now that such tasks exist. Let $X$ consist of the $r$ longest-deadline long tasks, and let the remainder form $Y$. Use three rows $I_1,I_2,I_3$ to permute the short tasks other than $A,C$ together with $X$, with $h-2$ cells per row. Put the fixed lists at the ends. Assign distinct $Y$ tasks to the virtual positions in row two. If $\epsilon=1$, insert an additional task immediately before the final $G$ entries, taking it from $Y$. Write $I'_2$ for this actual second row. After the three rows, use the lists $Y,X,Y$ in their respective orders from rows two, three and two. The schedule is

```text
A A  I₁  |  C A  I'₂  |  C  I₃ C  |  Y X Y
```

The first three segments have lengths $h,h+\epsilon,h$. Task $A$ is visited on days $1,2,h+2$ and task $C$ on days $h+1,R+1,R+h$. For ordinary real symbols take $s_i=d_i-h$. Before the insertion in row two, their two gaps equal the corresponding rank increases plus $h,h-1+\epsilon$ respectively. Only the fixed suffix follows the insertion, and its first return gap is $h+\epsilon$. The final $G$ cells of row one are protected, so every first visit is on time. For $X$ take $v_i=e_i-(R-1)$. The actual inter-row gap is exactly $R-1$ plus the rank increase.

If the $j$th member of $Y$ occurs in $I'_2$ at cell $x$, its first visit is on day $h+2+x$ and its first return gap is $R-2+j-x$. At least $G$ fixed real symbols precede and follow the entry, so both quantities are at most $2h-W$. The final gap for $Y$ is $2r+\epsilon$. The final gap for $X$ is at most $h-1+r+\epsilon$. Both are also at most $2h-W$.

Since $X$ takes the largest half, $\sum_X(e_i-R)\ge(V-(W+1))/2$. For an odd count, first discard the median. Before removing $A,C$ and the fixed ends, the slack computed with the present $s_i,v_i$ is at least
$$
 S+\epsilon m+V/2-(W+1)/2+r\ge r-(W+1)/2.
$$
Removing them costs at most $2W(2G+2)$ slack. For (1) with $U\le W+2$ it suffices that $r\ge80(W+2)^2+(W+1)/2+2W(2G+2)$. The right-hand side is at most $85G^2$.

## Starting one or two long tasks after the second segment

Put $t=2-\epsilon$, choose a short task $A$, and reserve the $t$ longest-deadline long tasks as a list $D$ sorted by increasing deadline. Their first-visit dates to be checked are $R+2-t,\ldots,R+1$. Divide the remaining long tasks equally between $X,Y$ with $r'=r-1+\epsilon$ tasks per group. Each of the three rows contains $b=h-t$ ordinary symbols. Use the order

```text
A A A  I₁ I'₂  |  D  I₃  |  Y D D X Y
```

where $I'_2$ simply substitutes tasks from $Y$ for virtual symbols and keeps row length $b$. For the remaining short tasks take $s_i=d_i-h$, since their two actual gaps equal their rank increases plus $b,h$ respectively. For $X$ take $v_i=e_i-(2h-t)$. For $D$ the first return gap is $t+b+r'=h+r'$ and the final gap is $t$. The final gap for $X$ is at most $b+r'+2t$, and that for $Y$ is $2r'+2t$. Both are at most $2h-W$.

Choose a shortest-deadline short task as $A$ and use the $G$ longest-deadline remaining short tasks at the beginning. Denote their minimum deadline by $h-k$. If the minimum exceeds $h$, take $k=0$. Thus $0\le k\le W$. Put $G$ fixed positive-offset virtual symbols at the end of every row so that all real symbols start by $3+b-G\le h-W$. Together, the beginning and end below use at most $P=(2k+2)G$ positions.

If $k=0$, fix all $G$ initial tasks. Otherwise sort available positive-offset virtual symbols by increasing capacity $v_i=e_i-(2h-t)$. Take batches of $2k$, split into lists of $k$ entries called $L,Z$. Each batch accommodates a list of initial short tasks $F$ of size at most its minimum capacity. Use the row orders $LZF,LFZ,FLZ$. Each member of $F$ moves left by $k$ twice, and each virtual symbol moves right by $|F|$ only once. Each batch takes at least one task, so the initial segment contains at most $2kG$ virtual symbols. Their total capacity is at most
$$2kG+4k(W+2).$$
where $2kG$ is the actual total displacement to the right. Unused capacity in the final batch is at most $2k(W+2)$. Capacity exceeding the within-batch minima also totals at most $2k(W+2)$, since the batches are disjoint intervals in sorted capacity order. The fixed suffix uses another $G$ entries. For the virtual position of rank $j$ in row two, at column $x$, the corresponding $Y$ task starts on day $3+b+x$ and has first return gap $2h-t+j-x$, both at most $R$. If either exceeds $2h-W$, the position lies in the designated beginning or end. Thus at most $P$ tasks with deadlines at least $R$ are needed from $Y$.

After removing $D$, initially assign the larger-deadline half to $X$ and the other half to $Y$. Put $z_i=e_i-R$ and $\Delta=\sum_X z_i-\sum_Y z_i\ge0$. The next section proves that originally at least $8P+t$ tasks satisfy $e_i\ge R$ and that $r'\ge8P$. If $Y$ needs $u$ more such tasks to reach $P$, select from $X$ the $u$ smallest qualifying tasks and swap them with the largest $u$ nonqualifying tasks in $Y$. Both sides have at least $4u$ candidates, since $u\le P$. Choose a real separator $\tau$ between the original halves such that $z_X\ge\tau\ge z_Y$ throughout. For the selected $X$ tasks, the quantities $z_i-\tau$ are the smallest $u$ among qualifying tasks, so their sum is at most $\sum_X(z_i-\tau)/4$. The same argument applies to $Y$. The exchange therefore decreases the sum of deadlines in $X$ by at most $\Delta/4$. After the exchange $X$ still has at least $P$ tasks satisfying $e_i\ge R$. Without an exchange it held the largest half. If an exchange occurred, the two halves together had at least $8P$ qualifying tasks and $Y$ now holds exactly $P$. Their virtual capacities $v_i=z_i+2$ are positive, supplying the required ends.

Before allocating the ends, the initial halves give net capacity at least $S+\epsilon m+V/2+2r'-2W-t(W+1)/2+\Delta/2$. Removing $A$ costs at most $2W$, and the average loss across halves from removing $D$ is at most $t(W+1)/2$. By $2S+V\ge0$, the net capacity after the exchange and after allocating the ends is still at least
$$2(r-1)-3W-1-(3W+2)G-2kG-4k(W+2).$$
where $(3W+2)G$ pays for the suffix and the real symbols at the beginning. Substituting $k\le W$ and $r\ge85G^2$ gives a value above $80(W+2)^2$, so (1) applies.

## Existence of the required tasks

Try the short-task case first, and suppose it fails. At most $2G+2$ short tasks have deadlines exceeding $h$. Otherwise those tasks alone supply $A,C$ and both fixed ends. Since $P\le(2W+2)G$ and $r\ge85G^2$, we have $r'\ge8P$. We must find at least $8P+t$ long tasks with deadline at least $R$, including at least one strictly exceeding $R$ for the last day of $D$. In the even case with all offsets zero, the baseline periodic schedule works directly.

If $k\ge1$, at least $m-G$ short tasks have offset at most $-k$. By $2S+V\ge0$, writing $H_+$ for the number of long tasks with deadline strictly above $R$ gives
$$ WH_+\ \ge\ 4k(m-G)-4(2G+2)W+2\epsilon m.$$
Since $m\ge85G^2$, dividing the right-hand side by $W$ yields more than $8P+t$. For example, $(m-G)/W\ge84G$, $G+1\le2G$ and $P\le4kG$ suffice.

If $k=0$, then $P=2G$. If fewer long tasks reach deadline $R$ than the required $8P+t$, then $V\le (8P+2)W-(2r-8P-2)$. We also have $2S\le4(2G+2)W-2\epsilon m$. The sum of those two bounds is negative, contradicting density. It remains to exclude the case in which enough deadlines equal $R$ but none exceeds $R$. In the odd case $V\le0$ and $2S\le4(2G+2)W-2m<0$, which is impossible. In the even case, if some short deadline exceeds $h$ but the short-task case fails, at most $2G+2$ short tasks have deadline at least $h$ (otherwise select $A,C$ and the two ends from them). Thus $\sum(d_i-h)\le(2G+2)W-(m-2G-2)<0$, contradicting $V\le0$. If no short deadline exceeds $h$ either, density forces every deadline to equal its center, a case already handled.

The [construction and day-by-day check](../../scripts/calendars/check_binary_bands.py) exercise both parities through the normal entry point, both forms of the initial segment, rare large deadlines, the case where all initial tasks must move left, and the explicit multiplicity bound itself.
