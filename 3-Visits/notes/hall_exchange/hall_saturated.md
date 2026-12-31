# Saturation at D = 2a and Δ = m: exactly zero or one transfer

Reviewed 31 December 2026. Base [27faa09](https://github.com/tonyfettes/pinwheel-scheduling/commit/27faa090d2528a23020b2d9131786a27f4116afa).

## Statement

Consider the obstruction to the prefix preparation in [the tail-hole induction, Section 7](hall_delta_induction.md). Let $m\ge2$ short tasks have integer deadline $a=m+r$ with $r\ge1$. There are $b=2r$ long tasks, all of deadline $D=2a$. Write
$$
 n=m+b,\qquad T=3n=D+2b+m,\qquad \Delta=n+2m-D=m.
$$
Density is exactly one. Conversely, the two parameter equalities force $b=2r$, and density one then forces every long deadline to be $2a$. The equalities alone allow larger long deadlines at smaller density.

On $[1,T]$ there is one hole anywhere and one deficient short task $X$ with visits $x<y$. All other tasks have legal triples $f<s<t$ with $\max(f,s-f,t-s)$ at most their deadline. Full rows may exchange two visits between them or move a visit to the hole, with all affected triples legal after each move. A deficient row may take a date completing its pair. Taking the hole finishes. Otherwise the donor loses that visit and becomes deficient, at a weakly larger deadline. Its removed date is an extension witness. Count transfers before final insertion.

Allow the four usual initial types from the [equal-donor theorem](hall_equal_donors.md).

| Type | Conditions |
|---|---|
| Legal | $x\le a,\ y-x\le a$ |
| Gap | $x\le a,\ y=x+a+1$ |
| Late | $x=a+1,\ y\le 2a+1$ |
| Exceptional | $r+1\le x\le a,\ y=2a+2$ |

**Theorem.** Every such start has a monotone completion. No strict transfer is needed, and the minimum number of transfers is
$$
 \boxed{\quad \mathbf{1}_{x\not\equiv y\pmod a}.\quad}
$$
If needed the single transfer is between short tasks. The theorem also permits **every extendable pair with $y>2a$**. We do not require $r\ge5$.

The proof first shows rigidity of the completed short rows. In a partial calendar a full short triple confined to the prefix can hold the visit missing on another short row. When both deficient dates are in the prefix and have different residues, we create this triple by a single equal transfer after preparing the donor. No long task ever becomes deficient.

## 1. Three columns and rigidity

Write $A_i=i$, $B_i=a+i$, $C_i=2a+i$ for $1\le i\le a$. Call $A,B$ the prefix and every date after $D$ the tail. There are further days after column $C$.

Every full short row needs at least two prefix visits and every full long row at least one. In a completion, the prefix length $D=2m+b$ forces equality on every row. A full short row with just two prefix visits has the form
$$
              (A_f,B_j,C_l),\qquad 1\le l\le j\le f\le a. \tag{1}
$$
Call these rows ordinary short rows. Their second visits exceed $a$, since their thirds exceed $2a$.

For a set of indices $U$, put $U(i)=|U\cap[1,i]|$. Let $F,L$ be the sets of first and last indices of short rows in a completion. The $i-F(i)$ long rows starting through $A_i$ need seconds in $C_1,\ldots,C_i$. There are at most $i-L(i)$ places. Thus $F(i)\ge L(i)$, whereas $l\le f$ on each row implies the reverse. Equality for all $i$ gives equality of the sums of first and last indices. Hence on each short row
$$
                          f=j=l. \tag{2}
$$
Without a transfer the two dates of $X$ persist until insertion. This proves the lower bound. It remains to reach (2) by allowed moves.

## 2. Operations with the long rows

We will work with one prefix first on each long row, exactly $m-1$ short dates in the tail, all in $C$, and the hole at $T$. The hole can always move there from another tail date by replacing the last at $T$ by an earlier visit. Indeed $T>3a$, so the occupant is a long last.

Write the occupied long tail dates as $D+u_1<\cdots<D+u_{2b}$. Put $D+u_{2b+1}=T$. Order long pairs to hold offsets $u_i,u_{b+i}$ at position $i$. The [two-round ordering](hall_one_short.md) works with these omissions. In occupied ranks, first shorten a gap above $b$ by exchanging its later visit with the later visit of a row appearing twice among the preceding $b$ positions. This decreases the sum of excesses over $b$. Then sort later visits to agree with earlier visits and swap adjacent later-before-earlier inversions until the two rounds separate. The earlier dates never move later. Each enlarged final gap spans at most $b$ ranks and costs at most $b+m-1\le D$ days.

There are exactly $a-(m-1)=r+1\le b$ long visits in $C$, all seconds. This also holds when $r=1$.

### Which long firsts can be used?

Let $H$ be the indices of short visits in $A$, and $L$ those in $C$, including visits on deficient rows. With the long tail ordered, the available prefix dates can be matched to the long pairs if and only if
$$
                        H(i)\ge L(i)\qquad(1\le i\le a). \tag{3}
$$
Indeed the sorted long firsts $e_i$ must satisfy $e_i\ge u_i$. For $e_i\le a$, the number of second offsets through $e_i$ is $e_i-L(e_i)\ge e_i-H(e_i)=i$ by (3), so $u_i\le e_i$. Necessity follows from the same count at every cutoff as in Section 1. For a first above $a$, all $|H|$ short dates of $A$ have been skipped, and $|H|\ge |L|=m-1$ by the endpoint test. Thus $e_i\ge i+m-1\ge u_i$.

Any feasible assignment of these dates is reachable. Fix positions in decreasing order of required first $u_i$ and swap the desired first into each. The displaced date fits the weaker position. In particular, to exchange a short prefix visit $s$ with a long first $v$, it suffices that the short replacement be legal and (3) hold afterwards. Sort the firsts with $\min(s,v)$ substituted for $v$. Restore $v$ in that position without re-sorting, reach this assignment and perform the exchange. That position accepts both dates. Swaps wholly in $B$ leave (3) unchanged.

### Moving short dates

Among any chosen ordinary short rows, order by $B$ and sort the $A$ visits to agree by swapping inverted pairs. For $j_1<j_2$ and $f_1>f_2$, both firsts reach both seconds since $f_1>f_2\ge j_2$. Similarly, inverted $C$ visits can be sorted in $B$ order since the larger last index fits even the earlier second.

Two useful ways to align the first two columns are as follows. The applications below specify who can hold a target.

* **Keep $A$.** After sorting firsts, in decreasing order of $f$ delay $B_j$ to $B_f$. Later targets are settled and smaller rows have smaller second indices. A displaced long first can be handled by (3). If a prefix triple with two $A$ visits holds the target, it accepts the earlier $B_j$ in place of its last.
* **Keep $B$.** After sorting firsts, in increasing order of $j$ move $A_f$ to $A_j$. A displaced long first moves later through its deadline. A displaced date on a prefix triple entirely in $A$ also moves later through its deadline.

**Delaying lasts.** Sort the chosen lasts in order of their $B$ indices. In decreasing order of those indices, delay each last to its own $B$ index in column $C$. If a fixed short visit $C_l$ is in the way, use the largest index at most the target, strictly below the previously settled last and different from $l$. These instructions are applied with either no outside short visit in $C$ or just that one. The old last is a candidate since it is distinct from the fixed date and precedes the old last of the next row, which has only moved later. Thus each change is a delay.

To implement a delay, exchange the short last successively with the next long second in $C$, jumping over the fixed short date if needed. Higher short lasts are settled beyond the destination and all lower ones precede the moving last. The second on the long row moves earlier and retains its rank among long visits. Its final gap still costs at most $b+m-1$. All intermediate short lasts fit their second.

If the chosen targets form a set $E$ and $C_l$ is fixed, the resulting set $L$ of **all** short last indices contains $E$. If $l\notin E$ each target is reached. If $l\in E$, only the consecutive run of targets ending at $l$ is shifted down by one. The fixed visit occupies $l$ itself. In either case $L$ is $E$ plus one extra index.

## 3. Obtaining a prefix triple

We reduce to the following configuration, or go directly to Section 5.

* A short row $Q$ has a legal triple entirely in the prefix.
* A different short row $S$ is deficient with either $(A_k,C_l)$ or $(B_k,C_l)$, where $l\le k$.
* The other $m-2$ short rows are ordinary. The long rows and hole are arranged as in Section 2.

### The second visit of X is in the tail

Here $X$ itself has the form required of $S$. Indeed an extension must have form (1), so $l\le k$. Conversely the other prefix visit of phase $k$ always extends such a pair.

The minimum prefix demand leaves exactly one extra place. Either a full short row is already confined to the prefix, the hole is there, or a long row $(f,s,v)$ has $s\le D<v$. In the second case move an ordinary short last $t$ to the prefix hole. In the third case exchange $t$ with $f$. This gives a prefix short triple and leaves the long row with dates $s,t,v$. If $t<v$, the new date splits the legal gap from $s$ to $v$. If $v<t$, the gap from $v$ to $t$ is less than $a$ because $D<v<t\le3a$. In either order $s\le D$. The needed ordinary short row exists since $m\ge2$.

Move the hole to $T$ and order the long pairs. There have been no transfers.

### Both dates of X are in the prefix

The prefix is full. Every other short row is ordinary, every long row starts once in the prefix, and the hole is in the tail. Move it to $T$ and order the long pairs.

If $x\equiv y\bmod a$, the pair is $(A_x,B_x)$. Keep $A$ and align $B$ on the ordinary short rows. The fixed $B_x$ is never a target since $A_x$ is held by $X$. Delay all their lasts to the aligned indices. Go to Section 5 with $q=x$ and $X$ awaiting $C_q$.

Otherwise we use one equal transfer.

* If any ordinary short first $A_f$ extends $X$, keep its row as donor. Sort and delay the ordinary lasts to their $B$ indices, leaving $A$ and $B$ unchanged. Let $X$ take $A_f$. The donor retains $(B_j,C_j)$.
* Otherwise the pair must be a gap, since legal and late pairs accept every available first in $A$. Now $y=a+x+1$, and every ordinary first has $f<x$ because $f>x$ would be accepted. Keep $A$ and align the seconds to it, avoiding the held $B_{x+1}$. Delay the lasts to match. Let $X$ take any resulting $B_f$. Indeed $x<a+f\le x+a$ and $y-(a+f)=x+1-f\le a$. The donor retains $(A_f,C_f)$.

In either branch $Q=X$, the donor is $S$, and $k=l$. This last equality will prevent a second transfer.

## 4. Using the prefix triple to supply the missing visit

Pull the last of $Q$ into $A$ by exchanging it with a long first there while possible. The long first is delayed through $D$. The $m-2$ ordinary short rows each occupy one $A$ date. With $S$ holding $B_k$, at least $r+2\ge3$ dates in $A$ are left for $Q$. With $S$ holding $A_k$, at least $r+1$ are left. So $Q$ is now entirely in $A$, except possibly when $r=1$ and $S$ holds $A_k$. In that case $Q$ has two $A$ dates and one $B$ date.

If $S$ holds $A_k$, keep $A$ on the ordinary short rows and align their $B$ visits. A target is free of $S$ and can only require a long first or the possible $B$ visit of $Q$. If $S$ holds $B_k$, keep $B$ and align their $A$ visits. Here $Q$ lies entirely in $A$. These are the two procedures of Section 2.

Let $E$ be the $m-2$ common indices of the ordinary rows in $A$ and $B$. We have $k\notin E$. Delay their lasts with $C_l$ fixed. The resulting $L$ contains $E$ and one extra index. Set
$$
                R=E\cup\{k\},\qquad q=\min([1,a]\setminus R),\qquad
                W=R\cup\{q\}.
$$
The choice of the **first** unused index guarantees
$$
             W(i)\ge L(i)\qquad(1\le i\le a). \tag{4}
$$
For $i<q$, $W(i)=i$. For $i\ge q$, $W(i)\ge E(i)+1\ge L(i)$. Thus every arrangement with $H\supseteq W$ passes (3).

We will make $Q$ hold $A_q,B_q$ and the missing prefix mate of $S$. First ensure that $Q$ holds $A_q$. If absent, $A_q$ is a long first. Exchange it with the last of $Q$, which is later since the only possible $A$ index below $q$ on $Q$ is $k$. The long visit moves later through $D$.

**When $S$ holds $A_k$.** We want $Q=\{A_q,B_q,B_k\}$. Write its current triple as $A_q,v,w$ with $v<w$ the two remaining dates. The other $A$ dates on $Q$ exceed $q$ and $v$ is in $A$. Replace $w$ by $B_q$ if needed, then replace $v$ by $B_k$. The intermediate triple is legal since $v$ lies between $A_q$ and $B_q$. The final triple is legal in either order of $B_q,B_k$. The required $B$ dates are long firsts when used. In particular if $w=B_k$ initially, the first exchange releases $B_k$. All these exchanges preserve $H\supseteq W$.

**When $S$ holds $B_k$.** We want $Q=\{A_q,A_k,B_q\}$. If necessary exchange a date of $Q$ other than $A_q$ for the long first $A_k$. The result is entirely in $A$ and now $H\supseteq W$. Exchange the remaining unwanted date for $B_q$. The result is legal in either order of the first two dates. Both desired assignments satisfy (3), so use the preparation of Section 2 before each exchange.

Write $p$ for the mate now on $Q$, either $B_k$ or $A_k$. There are two exits.

1. If $k=l$, leave $p$ on $Q$. The other short lasts have reached $E$, since $k\notin E$. The deficient row $S$ can finish at $p$.
2. If $k\ne l$, let $S$ take $p$. This completes it as $(A_k,B_k,C_l)$. The pair $(A_q,B_q)$ on $Q$ becomes deficient. Sort and delay the $m-1$ full short lasts to their aligned indices, now without a fixed obstruction. This transfer occurs only when the original pair had its second date in the tail, with different residues.

At both exits the short dates in $A$ and $B$ have index set $W$, and in $C$ they have index set $R=W\setminus\{q\}$.

## 5. Final shift and transfer count

The direct branch from Section 3 has the same sets, with $R$ the ordinary indices and $q=x$. In every case $C_q$ is a long second. Rematch the long firsts in increasing order. Move the long tail visits in decreasing date order into the hole, stopping as soon as $C_q$ becomes the hole.

To verify all shifted seconds, consider their final positions. In the new list of $2b$ occupied long tail dates, column $C$ omits precisely $W$. The first $r$ seconds therefore have offsets equal to the $r$ long first dates in $A$. The order of the long visits has been preserved throughout the shift. For $1\le j\le r$ the remaining seconds have offsets $a+j$, reached by the $j$th long first in $B$. Each second moves at most once and has the same predecessor throughout. While the thirds shift before the seconds, every final gap spans at most $b+1$ of the original ranks including the hole, so costs at most $b+1+m-1=b+m\le D$ days.

If $p$ was left on $Q$, move $p$ to $C_q$, making $Q$ periodic, and insert $p$ into $S$. Otherwise insert $C_q$ directly. This finishes the calendar.

For both dates in the prefix the transfer count was decided in Section 3 and no further transfer occurred. For a tail pair, the only possible transfer was in Section 4, precisely when $k\ne l$. Together with (2) this proves the exact minimum. $\square$

## 6. Checks and limits

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/hall_exchange/check_hall_saturated.py
~~~

The script checks every elementary operation and replays the resulting chronological word independently. It checks the final periods and the exact list of transfers on every run.

| Family | Replays | One equal transfer |
|---|---:|---:|
| All four-type starts with $m=2,a=3$, up to long-row labels | 1,308 | 745 |
| Duplicate long row, including $m=32,64$ | 21 | 21 |
| Generated auxiliary states including additional tail pairs | 2,065 | 1,341 |
| Generated four-type partial calendars | 2,680 | 2,505 |
| Generated failing tightenings | 511 | 382 |
| **Total** | **6,585** | **4,994** |

The small exhaustive check chooses the pair, the other short triple, the hole and the long triple containing the least remaining date. The last long triple is forced. The other families are retained tests, with possible overlaps. They include a last that passes a fixed short date, the $r=1$ exchange with a $B$ date on $Q$, and duplicate long rows whose old third precedes the incoming short last.

The single-short boundary $m=1$ is already treated for the usual parameters by [the equal-donor theorem](hall_equal_donors.md). The zero-strict conclusion cannot extend there in general. For example take $a\ge6$, $X=(1,2)$, $b=2(a-1)$, long rows $(i+2,D+i,D+b+i)$ for $1\le i\le b$ and the hole at $T$. The pair violates (2), and only a long task could donate.

The proof relies on having every long first through $D$ and every early long second forced by its first through the same offset. A longer deadline can break both counts. The result leaves open the mixed-deadline case with the same $b,D$ and density below one.
