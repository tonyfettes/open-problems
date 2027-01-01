# Monotone repair at $D=2a-1$ and $\Delta=m$

Reviewed 2 January 2027. Base [992f1e5](https://github.com/tonyfettes/pinwheel-scheduling/commit/992f1e5979ab7059338c43916d03523d6efe6177).

## Result

Let $m,r\ge1$ and put
$$
 a=m+r,\qquad b=2r-1,\qquad n=m+b=a+r-1,\qquad
 D=2a-1=2m+b,\qquad T=3n=D+2b+m .
$$
There are $m$ short rows of deadline $a$ and $b$ long rows of arbitrary integer deadlines $d_i\ge D$. Thus $\Delta=n+2m-D=m$ when the least long deadline is $D$. The density is at most $1-m/(aD)$.

On days $1,\ldots,T$ there is a hole $h$, a deficient short row $X$ with dates $x<y$, and full triples elsewhere. A triple is legal if its three successive waits from day zero are at most its deadline. Full rows may exchange two dates or move one to the hole, remaining legal. The deficient row may take a completing date. Taking the hole finishes. Otherwise the donor becomes deficient, with the removed date witnessing extendibility. We require its deadline to be at least that of the previous deficient row.

Write $A_i=i$, $B_i=a+i$, $C_i=2a+i$ for $1\le i\le a$. Use the starting pairs of [induction on missing long rows](hall_missing_induction.md), abbreviated M.

* Through day $2a$, allow $x\le a$ and $y-x\le a+1$, or $x=a+1$.
* For $y>2a$, allow $(A_k,C_l)$ or $(B_k,C_l)$ with $1\le l\le k\le a$.

**Theorem.** At most **one transfer** before insertion suffices. No transfer is needed if $x\equiv y\bmod a$ or if $n=a$. For $m\ge2$ any transfer used is between short rows. For $m=1$ it goes to a long row. The uniform bound is sharp in each regime.

Sections 1–6 are constructive for $n>a$. Section 7 uses a finite computer check after reducing the endpoint $n=a$ to at most seven rows. The examples in Section 8 explain why fixing the original pair throughout, as in [one spare prefix date](hall_prefix_slack.md), abbreviated P, would be too strong.

## 1. The day just outside the prefix

For now $r\ge2$, so $T>3a$. Use prefix $[1,D]$ and tail $(D,T]$. Write
$$
 B_0=A_a,\qquad Z=B_a=C_0=2a.
$$
The offset of $C_i$ from $D$ is **$i+1$**. A full short row is a prefix triple or has the form
$$
                (A_f,B_j,C_l),\qquad 0\le l\le j\le f\le a,
$$
with distinct increasing dates. Call these latter rows ordinary, including the following endpoints.

* For $j=0$ the row is $(A_f,A_a,Z)$ with $f<a$. Write $\chi$ for its presence indicator.
* For $j=a$ the row is $(A_a,Z,C_l)$ with $l>0$. Call this the bridge and write $\eta$ for its presence indicator.

These rows cannot coexist. Write $Q$ for the number of short prefix triples, $\delta$ for the number of dates of $X$ in the tail, and $t,u,w$ for the numbers of long rows with zero, two and three prefix visits. A long row with zero is missing, one with at least two is a duplicate. Counting the prefix gives
$$
                Q+u+2w=t+\delta+\eta-\mathbf1_{h\le D}.       \tag{1}
$$
The bridge has only one prefix date. A pair with $\delta=2$ must be $(Z,C_l)$.

While $t+\eta>0$, get a prefix hole by Sections 2–3 unless already there or finished. If a missing row remains, move its last into the hole. Otherwise, if the bridge remains, move its last there. Both moves replace a last by an earlier date. The bridge becomes an ordinary row ending at $Z$. The pulls never create a bridge or a missing row. In particular, if a bridge loses its last in the duplicate pull, it keeps $A_a,Z$ and takes a prefix date, so it no longer has two tail dates. Hence $t+\eta$ decreases, including when a pull itself removes the bridge. The same pulls will be used for $\delta=2$ after this loop.

## 2. Getting a prefix hole

**With duplicates.** Use M, Section 2, with the following counts. For a tail hole put $p=h-D$. Take a duplicate $(f,s,v)$ with largest $v$. If it meets $[p,h)$, move $f$ to $h$. The retained $s$ is through $D$ and the new visit either splits a gap or is within $D$ of $v$. If a long row repeats in the window move its rightmost visit there to $h$ and restart. This decreases the hole without removing a first.

Otherwise $p\le a$, since a window avoiding $A$ contains at most $2m$ short visits and would force every long label to occur, including the chosen duplicate. If $v>D$, release $f$ as above, since $v<h$ gives $h-v<a$. We are left with $u=0$ and $v<p\le a$. Exchange $v$ with a larger last of a short prefix triple if possible and restart with a larger endpoint.

Otherwise $3Q+3w$ prefix triple dates lie through $v$. Inspect $C_0,\ldots,C_{v-1}$, all inside the window. A full short **last** there can trade with $f$, since the new long last is reached from $v$. The resulting double releases a prefix date. A represented long row starting above $v$ and occurring there has its second there, since no long label repeats in the window. Exchange its first with $v$, increasing the maximum triple endpoint. If neither choice exists, the inspected dates number at most
$$
       \delta+\eta+t+v-3Q-3w=v-2Q-w<v.
$$
Here $\eta$ allows the bridge's middle visit and (1) gives the equality. This proves termination by decreasing $h$ or, for fixed $h$, increasing the endpoint.

**Without duplicates.** We call this pull only when $Q=t+\delta+\eta\ge1$. Move day $T$ to the hole if necessary and freeze the current first of each missing row. Select the two remaining tail visits per long row. Apart from the terminal hole the number of omitted tail dates is
$$
                 (m-1-Q)+\eta+\delta+t=m-1 .                 \tag{2}
$$
Order the selected pairs in two rounds and move missing rows to the right of represented ones as in M, Section 3. For clarity, the [two-round ordering](hall_one_short.md) shortens excessive pair spans, sorts later visits to agree with earlier ones and separates the rounds. Interchange adjacent missing and represented pairs by swapping earlier visits first, then later visits. The represented earlier visit moves left. An enlarged span of at most $b+1$ selected ranks costs at most $b+m\le D$ days, also during the shifts below.

A frozen visit $c$ remains on its original row throughout this ordering and the subsequent shift. It satisfies $D<c\le d_i$. If both selected visits follow it, the earlier one never moves later during ordering, and in the interchanges and shift is at most $D+b+m\le2D$. If a selected visit precedes $c$, waits through $c$ fit and $c$ splits any crossing gap. An unchanged or shortened selected gap was legal when both visits followed $c$. After ordering, the rank bound always applies. Thus a change of the first visit on a missing row is harmless.

Use the following operations also in later sections.

1. Let $E$ be the ordinary middle indices strictly between $0$ and $a$. In increasing $j\in E$ exchange $A_f$ for $A_j$ if the latter belongs to a long first, a prefix triple, the hole or the first of the zero-index row. A displaced first moves later in $A$. In the zero-index case $A_a$ is already occupied so $f<a$. A later ordinary row cannot undo coverage of a smaller index. Now $A_j$ is held by $X$ or a positive-index ordinary first.
2. Sort ordinary lasts in middle order by inversion swaps. In reverse order delay each to the latest index at most its middle index and below the previously settled last, skipping $X$, frozen dates and the bridge's middle. The old date is a candidate. Trade successively with the next selected date, so its rank stays fixed. Each such date moves earlier and the rank bound pays for any enlarged pair gap. The omitted $C$ indices contain $E$ and also $a$ if there is a bridge. Indeed for an absent target the last row in increasing order settling below it could have used it.
3. Move the zero-index first, if present, to the earliest $A$ available to it, trading with a prefix triple, long first or hole. Compress the prefix triples by exchanging their latest date for the earliest long first or prefix hole while this moves the last earlier. They now hold the earliest $3Q$ prefix dates outside $X$ and ordinary rows.

## 3. Paying for the shift and releasing a prefix visit

Write $I=[1,a]\setminus E$ in increasing order. Let $C_q$ be the first selected date. With $L$ the indices of omitted dates among $C_0,\ldots,C_a$, put
$$
 W=E\cup\{\text{first }Q+1+\chi\text{ indices of }I\}
       \cup\{a\text{ if }\eta=1\}.
$$
Indeed $|E|=m-1-Q-\chi-\eta$, $|I|=r+1+Q+\chi+\eta$, and $|W|=m$. All $A$ dates in $W$ are short by compression. At most $Q+1$ of them are on triples, since if $\chi=1$ its first takes the earliest available place before compression. For $1\le z\le a$,
$$
          |W\cap[1,z]|\ \ge\ |(L\cup\{q\})\cap[0,z-1]| .      \tag{3}
$$
In fact $E$ is covered, the bridge pays separately for index $a$, and there are at most $Q+1+\chi$ further indices to count. Taking the earliest available indices in $[1,z]$ suffices since the right side is at most $z$. If $q>0$, all indices $0,\ldots,q-1$ are omitted, so its rank in $I$ is at most $Q+\chi$.

Here is the general shift test. Order the represented firsts $g_i$ by date and assign them in pair order. For $g_i\le a$, (3) gives at least $i$ selected offsets through $g_i$ even after removing $q$. For $g_i>a$ we have $g_i\ge i+m$, enough for the shifted rank $i+1$ by (2). Thus shift selected visits one slot to the right in reverse order into the terminal hole. This leaves the hole at $C_q$. The same test works for a partial shift down to any selected $C_q$ when (3) holds for that deletion. For an unshifted assignment omit $q$ from the test and use $i+m-1$ above $a$.

These are actual swaps. A first reaching a tail date $v$ has lower bound $v-d_i$. Place desired firsts in decreasing order of the **actual** bounds. The displaced first fits the weaker position. Include a prefix hole as a position of bound zero if needed. For a proposed exchange with a long first, test the smaller of the old and new dates at the same position, then restore the old value before rematching. It is enough for both sets to pass the sorted test, as the set with the smaller date is one of them.

Let $\alpha,\beta$ count the dates of $X$ in $A$ and in $B_1,\ldots,B_{a-1}$. A prefix date outside $X$ and the ordinary rows is available. There are $r+1+Q-\alpha-\chi$ available $A$ dates, all indexed by $I$. The largest, $A_f$, has rank at least $r+1+Q-\alpha$ in $I$, because the zero-index first, if present, precedes it. Choose the first $j\in I$ at least $\max(1,q)$ with $B_j$ available and $j<a$. Its rank is at most $Q+\chi+\beta$. This bound is below $|I|$ and at most the lower bound for $f$ since $\alpha+\beta=2-\delta$ and $r\ge2$. Thus $q\le j\le f$.

Prepare a triple containing $A_g,B_j$ with $g\ge j$, preserving $W$, as in M, Section 5.

* If $A_f$ is on a long row, all triple dates are in $A$. Exchange their latest for $A_f$. The latest is outside $W$ since $3Q>Q+1$. Let $R$ hold $A_f$.
* If $B_j$ is on a triple, use it if it has a suitable $A_g$. Otherwise $B_j$ is its last and removing it leaves a legal $A,B$ pair. Exchange it for the latest date of $R$ other than $A_f$.
* If $B_j$ is on a long row, all triple dates precede it. Replace the last of $R$ if in $B$. If only another triple has a $B$ date, first trade that last for an $A$ date of $R$ other than $A_f$. If all triples lie in $A$, permute them freely to give $R$ a spare outside $W\cup\{f\}$ and exchange that spare for $B_j$. For $Q\ge2$ one exists since $3Q>Q+2$.

With no spare we have one triple $A_i,A_s,A_f$ with $i<s<f$ and $i,s\in W$. If $j\le s$, replace $A_f$ by $B_j$. Otherwise $s$ has rank $2+\chi$ in $I$ because the zero-index first, when present, precedes $i$. Every index from $\max(1,q)$ through $s$ in $I$ is blocked in $B$ by $X$. There are at least two, hence $X=(B_1,B_s)$ by the starting rule. Let $X$ take $A_f$, shift, move $B_1$ from that completed row to $C_q$ and insert $B_1$ on $A_i,A_s$. This is one equal transfer on an incongruent start.

In all ordinary exits shift and move the third date of the prepared triple to $C_q$. The retained pair reaches it by $q\le j\le g$. This gives a prefix hole with $X$ unchanged.

## 4. Finishing with at least two short rows

Now $t=\eta=0$. Suppose $m\ge2$.

**Two tail dates.** For $X=(Z,C_l)$ obtain a prefix hole by the preceding pulls. Equation (1) now gives one prefix triple or one long double. Convert a double into a short prefix triple by trading its first for any ordinary last. The short last moves earlier. The double keeps a prefix visit and its new tail visit either splits a gap or lies within $a$ of the old last. Order the long pairs, cover $E$, delay lasts and compress the one triple, treating the hole as available. There is no zero-index row. The $m-2$ positive first indices now equal $E$ and $A_a$ is outside the compressed triple since $r+2\ge4$ dates of $A$ were available.

Expose $A_a$ as the hole by the first assignment of Section 3. Indeed the $m$ short tail indices include $E$ and the short dates in $A$ cover $E$ and the first two indices outside it. There is no terminal shift here. Take the union of the long prefix dates and the hole, remove $A_a$, and assign the remaining dates to the ordered pairs. The same cutoff comparison counts the omitted offsets, and the bound above $a$ is $i+m$. Pair gaps cost at most $b+m$. Insert $A_a$.

**At most one tail date.** If the hole is in the prefix then $\delta=1$ and (1) gives only ordinary full short rows. Move any such last there. With a tail hole, eliminate a possible long double as above. Now $Q=\delta$. Put the hole at $T$ and order the pairs. There are $m-1$ omissions.

For $X=(A_k,B_k)$ with $k<a$, cover $E$, delay lasts and move the possible zero-index first as early as possible. The positive indices align exactly since $k\notin E$. Each ordinary last is now at its own middle index. Shift down to $C_k$ and insert. Indeed $E$, $k$ and, if needed, the earliest further available $A$ index for the zero-index row pay for $E$, $k$ and the possible omission at $0$ in (3). There are at least $m$ short $A$ dates. This argument also works with no other short row.

For any other $\delta=0$ pair, delay all ordinary lasts to their own middle indices. Take any ordinary first completing $X$, if possible. The donor retains $(B_j,C_j)$ or $(A_a,Z)$. If none works, the pair must be $(A_x,B_{x+1})$ and every ordinary first $A_f$ has $f<x$. Indeed for two $A$ dates, a legal first and second, or a pair starting at $B_1$, any free $A$ date suffices. In decreasing $f$ move every middle to $B_f$. The target is a long first since smaller firsts cannot use it and larger targets are settled. The swaps of $B$ dates preserve the current feasible set of long $A$ dates, which can still pay the smallest actual bounds. Indeed the ordered tail dates are unchanged by these swaps, and the $i$th smallest actual bound is at most the $i$th smallest leading offset, at most $i+m-1$. Sorted firsts above $a$ have rank bound $g_i\ge i+m-1$ from the full short firsts. When an old middle $A_a$ enters the long set this same bound holds at $a$ as well. Thus the smaller-date test applies. Delay lasts again and take any resulting $B_f$. It lies between the dates of $X$ and the donor retains $(A_f,C_f)$.

Either donation uses one equal transfer. The completed row is a prefix triple and the new deficient pair is a congruent one-tail pair. No further transfer is needed by the next section.

## 5. One tail date and one prefix triple, $m\ge2$

Let $R$ be the prefix triple. For $(A_a,Z)$ or $(A_a,C_a)$ cover $E$, delay lasts and compress $R$. Shift down to the other of $Z,C_a$ and insert. There is no zero-index row. The $m$ indices consisting of $E$, $a$ and the first outside $E$ other than $a$ are short in $A$. They pay for $E$, $0$ and $a$ by (3).

Otherwise write $X=(A_k,C_l)$ or $(B_k,C_l)$, allowing $l=0$ and requiring $k<a$ in the second case. We will put three dates on $R$,
$$
                       A_q,\quad B_q,\quad z,                \tag{4}
$$
where $q<a$, and $z$ completes $X$.

### Choosing an available mate

For $X=(B_k,C_l)$ put $j=k$, $z=A_k$. For $X=(A_k,C_l)$ first compress $R$ against the long firsts. We seek $z=B_j$, with $\max(1,l)\le j\le\min(k,a-1)$ and $j\notin E$.

* If $k<a$ and some index from $k$ through $a-1$ is outside $E$, take the least such $p$. Sort ordinary firsts into middle order by swapping inversions. If a zero-index row exists all firsts are below $a$. For $k\le h<p$ the first on middle $h$ is at least $h+1$, starting with the obstruction at $A_k$ and using strict order. Move middles $B_h$ to $B_{h+1}$ in decreasing $h$, freeing $j=k$.
* Otherwise let $p$ be the largest positive index below $a$ outside $E$, which exists since $|E|\le m-2$. If $p\ge l$ take $j=p$. If $p<l$, sort ordinary lasts into middle order. The last index at middle $l$ is strictly below $l$ since $X$ holds $C_l$. By strict order the last index at each $h=p+1,\ldots,l$ is at most $h-1$. Move these middles to $B_{h-1}$ in increasing $h$, stopping at $l$. This frees $j=l$. No inequality for the last indices above $l$ is needed.

Each swap with a long first uses the unchanged $A$ dates and $i+m-1$ bound of Section 4. On the upward chain a displaced middle on $R$ moves earlier in $B$, so the least $B$ index there does not increase. On the downward chain $\chi=0$. Indeed $k=a$ uses $A_a$, and otherwise the middle $a-1$ needs $A_a$ when $k=a-1$, or the whole interval $k,\ldots,a-1$ forces firsts $k+1,\ldots,a$. Thus $R$ had at least $r+1$ available $A$ dates at compression and lies entirely there.

In particular for a congruent pair $k=l$ we have $j=k$. Whenever $j\ne k$, $j$ is now the largest index below $a$ outside $E$. The extra occupied $A$ index outside $E$ due to $X$ and the positive ordinary firsts is then $a$, by the same forced interval or $k=a$.

### Preparing (4)

Cover $E$, delay lasts and compact the zero-index first and $R$ as in Section 2. When $z=A_k$ and the zero-index row holds it, exchange it for the earliest date of $R$. This is an $A$ date below $a$ since that row holds $A_a$.

Here are the counts justifying the choice of $q$ and the intermediate swaps. We have $|E|=m-2-\chi$ and $|I|=r+2+\chi$. Outside $E$ the positive ordinary firsts together with $X$ use no extra $A$ index for $X=(B_k,C_l)$, and exactly one for $X=(A_k,C_l)$, namely $k$ if $j=k$ and $a$ otherwise. The zero-index row uses $a$ and one early index when present. Thus the number of available $A$ dates before placing $R$ is
$$
                      r+2-\chi-\mathbf1_{X\text{ holds }A_k}.
$$
This is at least three except when $r=2,\chi=1$ and $X$ holds $A_k$. In that case $R$ has two $A$ dates and the earliest available $B$ date.

Choose the least $A$ index $q$ on $R$ other than $j$ and the index of $z$ if $z\in A$. We have $q<a$ and $q\ne k$. Indeed if $j=k$ we exclude only $k$, and in the two-date exception $k$ and $a$ are already occupied. If $j\ne k$, $a$ is occupied and $j$ is the last remaining positive index in $I$ below $a$. Thus $q$ is available before $j$ in this case.

* For $z=A_k$, bring $z$ to $R$ if necessary by replacing its latest date other than $A_q$. Exchange the remaining third date for $B_q$.
* For $z=B_j$, of the other two dates replace the later by $B_q$ unless already there, then replace the earlier by $B_j$. If $B_j$ was on $R$ it was first sent to the long set. The pair $A_q,B_q$ accepts any third prefix date.

All targets outside $R$ in these exchanges are long firsts. For the unshifted test, $E$ and the first $1+\chi$ indices in $I$ stay short in $A$ throughout. To see this, for $j=k$ those earliest indices are covered by $k$ if early enough, the zero-index first if present, and $q$. Before importing $A_k$ when necessary, $R$ already covers the earliest available indices and $k$ was later. For $j\ne k$ the first index of $I$ is $q$. This covers the $m-1$ omissions, consisting of $E$ and at most $1+\chi$ further indices. There are at least $m-1$ short $A$ dates, as needed for the upper ranks.

If $k=l$, the omitted indices are precisely $E$, $k$ and possibly $0$. The protected $A$ indices now include $E,k,q$ and, if present, the earliest remaining index for the zero-index first. They pay for deleting $q$ as well. Shift to $C_q$, move $z$ from $R$ there and insert $z$ on $X$. Otherwise let $X$ take $z$. This gives a full ordinary row and leaves the deficient pair $(A_q,B_q)$, completed directly by Section 4. This proves the bound for $m\ge2$.

## 6. A single short row

Now $m=1$, $a\ge3$, $b=D-2=2a-3$. All long rows are represented. Use tail offsets from $D$, so $Z$ has offset 1. Whenever we take a date from a long row, freeze its remaining pair until insertion. Other exchanges involve only full rows and the hole.

**Both dates through $D$.** By (1) there are no duplicates. Order the long pairs with hole at $T$. Their two rounds have offsets $1,\ldots,b$ and $b+1,\ldots,2b$. Use the direct shift of Section 4 for a congruent pair.

* For two $A$ dates or a gap $y=B_{x+1}$, set $z=B_x$. Shift down to $C_x$, deleting offset $x+1$. The sorted first of rank $i$ is at least $i+1$ for $i\ge x$ since $x$ is absent. This holds also after replacing $z$ by $y$. Use the smaller-date test to put $z$ on a donor accepting $y$. Let $X$ take $z$, move $y$ to $C_x$ and insert $y$ on the donor.
* Otherwise the pair is $\{B_j,v\}$ with either $v=A_x$, $j<x$, or $j=1$ and $v$ a later $B$ date. In both cases $v>j$. Assign sorted firsts in pair order and shift only the later round one step right. The first on row $j$ is $j$. Let $X$ take it and exchange $v$ for $j+1$ if distinct. The short row is now $(j,j+1,B_j)$. The firsts of rows above rank $j$ are all at least $j+2$ and can be sorted again on those rows. Shift their earlier round right to leave the hole at $C_j$. Move $j+1$ from the short row there and insert it on row $j$. Its second has offset $j$ and its last has offset $b+j+1$.

These shifts cost at most $b+1$ in the final gaps. All transfers here are on incongruent starts.

**At least one tail date.** Obtain a prefix hole by the duplicate pull if necessary. For $\delta=1$ there are just pairs. For $\delta=2$ there is one double with a singleton in the tail and $b-1$ pairs. Order the pairs and move the singleton left over adjacent pair lasts until the first $b$ tail visits of long rows are their leading tail visits, as in P, Section 5. Pair gaps cost at most $(b-1)+1+2=b+2=D$ in the latter case. For assigning prefix dates, a double needs just one position reaching its tail visit. Treat its other position as unrestricted. Either designation works because the later of the assigned dates can only help.

**One tail date $C_l$.** The long leading offsets are $i+\mathbf1_{i\ge l+1}$ for $1\le i\le b$.

* For $x=a,l=0$, assign $[2,D]\setminus\{a\}$ in order, leaving hole 1. Each assigned date is at least $i+1$. The last row has first $D$ and second of offset $b+1$. Move its last $T$ to 1, giving $(1,D,D+b+1)$. Shift the consecutive tail dates down to $C_a$ one step right. The new singleton reaches offset $b+2=D$ from $D$, and all shifted pair leaders have indices $i\ge a$ and firsts $i+2$. Insert $C_a$.
* For $l=a$, necessarily $x=a$. Expose $D$ using the sorted firsts $[1,D-1]\setminus\{a\}$. Move $Z$ there and insert $Z$ on $X$. The long row's last has offset at most $b+2=D$.
* Otherwise put $p=\max(1,l)$. Aim for $(p,B_p,C_l)$. The sorted set $[1,D]\setminus\{p,B_p\}$ pays all leading offsets because it omits $p$. If $x$ is either prefix date of the target, expose the other and insert. If $x\in A$ and $x>p$, restore $B_p$ in place of $x$ in that sorted assignment, leaving hole $p$. This only increases that first. Take $B_p$, move $x$ to $p$ and insert $x$ on the donor. If $x=B_k$ with $k>p$, expose $p$ by the same bound. Take $k$, trade $B_k$ for $B_p$ (the long first moves later), move $k$ to $p$ and insert $k$ on its donor.

**Two tail dates $Z,C_l$.** The leading offsets are $i+1+\mathbf1_{i\ge l}$. For $l\ge a-1$ expose $a$, assigning 1 to the unrestricted position and the remaining dates in order. The assigned dates are $i+1+\mathbf1_{i\ge a-1}$, so insert directly.

For $l\le a-2$, assign hole 1, unrestricted date 2 and firsts $i+2$ in order. The leader of rank $a-2$ has offset $a$ and receives $a$. Let $X$ take $a$, move $C_l$ to 1 and shift $C_{l-1},\ldots,C_1$ successively one step right. Each shifted visit has rank $i<l$ and first $i+2$, enough for its new offset. The hole is $C_1$.

If the donor was the double, it retains $2,D+a$ and accepts $C_1$. Otherwise move the double's 2 to $C_1$. Its other prefix date is at least 3, and its old tail visit has offset at most $b+2$. Reorder the $b-1$ full pairs while leaving the deficient donor alone. The omissions are $Z$ and the two donor dates, so pair gaps cost at most $(b-1)+3=D$. Assign $[2,D-1]\setminus\{a\}$ in order and leave hole $D$. The first two omitted offsets are $1,a$. The donor last originally followed all $b$ leaders. After deleting the donor leader and adding $C_1$ there are still at least $b$ full tail dates before the donor last, so it lies beyond the new leading round. Thus the $i$th required offset is at most $i+1+\mathbf1_{i\ge a-1}$, exactly the available sorted date. Insert $D$ on the donor, whose first retained offset is $a$. This completes the constructive proof.

## 7. The endpoint $n=a$

Here $r=1$, $m=a-1$ and there is just one long row. If its deadline is at least $2a$, apply P with $s=1$. Assume its deadline is $2a-1$. In this section alone group days into the three full columns $A,B,C$ of length $a$, starting their indices at one.

Call a full short triple early if it ends through $2a$. All others have the form $(A_f,B_j,C_l)$ with $l\le j\le f$. Let $Q'$ count early triples and $\epsilon=\mathbf1_{y>2a}$. The lone long row starts through $2a-1$. Counting visits through $2a$ gives
$$
             2(a-2)+Q'+2-\epsilon+1\le2a,\qquad Q'\le1+\epsilon .
$$

For each non-early row with middle $B_j$, move its first to $A_j$ unless that date is on $X$. A displaced $A$ date moves later within $A$. This preserves legality on any row, since all waits through $A$ fit and the next gap can only shrink after sorting. Likewise move its last to $C_j$ unless that date is on $X$. A displaced $C$ date moves earlier within $C$, with all subsequent waits at most $a$. These moves can use the hole. Distinct middle indices give distinct targets, so no settled date is disturbed.

Delete any resulting periodic full short $(A_j,B_j,C_j)$ with $j<a$ and close up the calendar. **Keep the last column index $a$**, even if periodic. To see why the reduction and lifting are exact, view days as block and index, with day zero at the end of the preceding block. For two surviving days, a wait at most $a$ means either the same block or consecutive blocks with end index at most start index. A wait at most $2a-1$ allows up to one block change freely, or two block changes with end index **strictly** below start index. These tests use only order and equality, preserved in both directions including day zero. Thus every reduced swap and insertion lifts, with deleted triples left fixed. The starting pair rule also survives. A wait $a+1$ crossing to the next block has consecutive indices, and the wrap from $A_a$ to $C_1$ preserves both endpoints. If $B_1$ is on $X$, index 1 survives.

After deletion there are at most two early triples, at most two non-early rows blocked by $X$ in $A$ or $C$, and at most one additional periodic row at the final index. Including $X$ and the long row leaves $2\le a'\le7$.

The finite part of the proof uses the functions **kernel_starts** and **kernel_distance** in the [checker](../../scripts/hall_exchange/check_hall_odd_saturation.py). For each reduced $a'$ enumerate every starting pair and each $Q'\le1+\epsilon$, then choose $a'-2-Q'$ distinct middle indices among the blocked indices and $a'$. For each such $j$, set $f=j$ and $l=j$ on unblocked sides, allowing all legal choices on blocked sides. Enumerate disjoint early triples in increasing lexicographic order, then each possible hole, testing the remaining triple at deadline $2a'-1$. This includes every reduced state.

Use breadth-first search with $X$ fixed. Exchange one date on two different full rows, or a full date and the hole, testing both resulting rows. Stop when the hole completes $X$. Sorting the full short labels after each move quotients by relabeling. Any path lifts by following the current owners of its dates. The counts by minimum number of exchanges before insertion are as follows.

| $a'$ | 0 | 1 | 2 | 3 | 4 | 5 | Total |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 18 | 21 | 0 | 0 | 0 | 0 | 39 |
| 3 | 74 | 238 | 123 | 8 | 1 | 0 | 444 |
| 4 | 102 | 774 | 1,326 | 202 | 13 | 3 | 2,420 |
| 5 | 37 | 963 | 3,078 | 903 | 25 | 3 | 5,009 |
| 6 | 1 | 390 | 2,373 | 1,217 | 43 | 0 | 4,024 |
| 7 | 0 | 17 | 394 | 534 | 21 | 0 | 966 |

All 12,902 searches succeed. An [independent C++ check](../../scripts/hall_exchange/check_hall_odd_endpoint.cpp) enumerates legal triples directly without imposing the early count bound, tests extendibility by trying every third day, and searches with labeled rows by iterative deepening. It reproduces every entry of the table. The bound of five is on reduced states after alignment. This proves the endpoint with no transfer. $\square$

## 8. Sharpness and reproduction

**One equal transfer can be needed when strict transfers are disallowed.** Take $m=2,a=5,D=9$, $X=(3,9)$, the other short row $(1,6,11)$ and hole 13. Give all five long rows deadline 9 and triples
$$
 (2,10,17),\ (4,12,18),\ (5,14,19),\ (7,15,20),\ (8,16,21).
$$
Keeping the pair would force its third visit strictly between 3 and 9. Each long row needs a prefix visit. This leaves just one prefix visit for the other short, forcing the bridge $(5,10,C_l)$. Each long now has exactly one prefix visit. Day 1 must be long, but its next visit is required by 10 and the bridge uses 10. Thus zero transfers are impossible.

**A strict transfer can be needed with one short row.** Take $a=3,D=5$, $X=(1,2)$, hole 6 and long rows $(3,7,10),(4,8,11),(5,9,12)$ of deadline 5. Keeping $X$ forces all three short visits through 5, leaving only two prefix places for three long rows. In both examples putting the original hole on $X$ gives a legal triple at $a+1$ failing at $a$, so these are genuine tightening starts.

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_odd_saturation.py
c++ -O2 -std=c++17 3-Visits/scripts/hall_exchange/check_hall_odd_endpoint.cpp -o /tmp/odd-endpoint
/tmp/odd-endpoint
~~~

Besides the finite proof in Section 7, the checker constructs elementary moves, checks legality after each step, and independently replays the chronological word with the [penultimate checker](../../scripts/hall_exchange/check_hall_penultimate.py). It asserts the transfer bound, including zero for congruent pairs.

| Constructive family | Replays | Zero | One equal | One strict |
|---|---:|---:|---:|---:|
| $m=1,a=3$ date patterns | 70,000 | 30,800 | 0 | 39,200 |
| $m=2,a=4$ short layouts and holes | 13,050 | 5,600 | 7,450 | 0 |
| $m=2,a=5$ short layouts and holes | 72,096 | 25,248 | 46,848 | 0 |
| Downward chain and two sharp examples | 3 | 0 | 2 | 1 |
| Generated partial calendars | 2,260 | 787 | 1,043 | 430 |
| Generated failing tightenings | 2,409 | 811 | 1,140 | 458 |
| **Total** | **159,818** | **63,246** | **56,483** | **40,089** |

The first family enumerates all layouts up to permuting long labels. The next two enumerate all allowed short layouts and holes, assigning the remaining dates cyclically in increasing order to the long rows. These families use the least admissible deadline at least $D$ on each long triple. The last two are filtered samples with fixed seeds. Counts refer to this construction and can include the same input across families. Only the reduced search in Section 7 is used as a proof by computation.

The omission count (2) depends on $D=2m+b$. The proof allows long deadlines above the common lower bound, but it does not settle arbitrary $\Delta$ or the density-one conjecture.
