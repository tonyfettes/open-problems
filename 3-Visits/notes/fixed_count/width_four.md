# Density at most one and deadline span at most four for 3-Visits

**Theorem.** Given $n$ tasks each requiring three visits, if $\sum_i1/d_i\le1$ and $\max d_i-\min d_i\le4$ then they are feasible.

If the minimum deadline is at least $n-1$ use the [minimum-deadline theorem](../density_bounds/three_visits.md). If the maximum is at most $n+1$ use the [maximum-deadline theorem](upper_deadline.md). Otherwise the endpoints are exactly $n-2$ and $n+2$. If these are the only deadlines, the two-deadline virtual clocks give a schedule. Write the offsets as $s_i=d_i-n$ and the multiplicities of the five classes $-2,-1,0,+1,+2$ as $a,b,z,c,d$, with $a,d\ge1$.

We give a day-by-day construction. For $n\ge25$ we prove directly that density supplies the tasks needed. For $n\le24$ we enumerate all 35,074 multiplicity vectors with both endpoints present and density at most 1, and independently check the first visit, both return gaps and the count for each task in every schedule. Enumeration uses the least common multiple of the five deadlines as common denominator. [Finite boundary checks and constructor](../../scripts/calendars/check_width_four_all.py)

## Positive offsets available from the density bound

Write
$$
 K=\sum_i s_i=c+2d-2a-b,\qquad Q=\sum_i s_i^2=4n-3(b+c)-4z.
$$
Using $1/(n+s)=1/n-s/n^2+s^2/[n^2(n+s)]$, density at most one gives
$$
 K\ge\sum_i\frac{s_i^2}{n+s_i}\ge \frac{Q}{n+2}>0.
$$
In particular $K\ge1$. When $z\le2$, the bound $Q=n-z+3(a+d)>n+2$ gives $K\ge2$. Two cases give stronger integer conclusions. If $b=z=0$ then $K\ge3$, since
$$
 0<\frac{4d}{n+2}=\sum_i\frac{(s_i+2)(s_i-1)}{n+s_i}
 =K+n-n^2+(n-2)(n+1)\rho\le K-2.
$$
Symmetrically, if $c=z=0$, using numerator $(s_i-2)(s_i+1)$ gives $0<4a/(n-2)\le K-2$.

## Reserving an early retirement in the first two rounds

Use three rounds of $n$ days. The table gives two prefixes. Task $A$ appears twice in round one, and $C$ first appears in round two. Choose $C$ of offset $+2$. For prefix two, take $X$ to be a remaining positive task of smallest offset.

| Prefix | Offset of $A$ | Round one | Round two | Total offset charged |
|---|---:|---|---|---:|
| One | $-1$ | $A\ A$ | $A\ C$ | $1$ |
| Two | $-2$ | $A\ X\ A$ | $A\ C\ X$ | $s_X$ |

Outside the prefix, if a $-1$ task remains, reserve one nonnegative-offset task at the end of both rounds. Put a segment containing $-1$ before it and arrange for that segment to end round one with $-1$. Otherwise reserve two nonnegative-offset tasks at the end. Thus all $-2$ tasks start by day $n-2$ and all $-1$ tasks by day $n-1$. In both prefixes $A$ meets its own deadline. For terminal reservations choose the smallest remaining nonnegative offsets.

We check that the combined prefix and terminal cost is at most $K$. When $z\le2$ and $n\ge25$, at least $(n-z)/3$ tasks have positive offset. Indeed the number of negative tasks is at most the total positive offset, which is at most twice the positive count. Thus the positive tasks needed can be chosen. For large $z$ use neutral terminal tasks. With prefix two, $X$ exists since having only the single positive task $C$ would give $K\le0$.

* For $b\ge2$ use prefix one with one terminal task. With a neutral task the cost is 1. If $z=0,c>0$ it is 2. If $z=c=0$ it is 3, covered by the symmetric inequality above.
* For $b=1,z\ge3$ also use prefix one, reserving two neutral terminal tasks. One more neutral task remains to provide spacing below.
* For $b=1,z\le2$ use prefix two. If $z\ge1$ or $c\ge2$ the cost is at most 2. Otherwise $z=0,c\le1$, so $Q\ge4n-6>3(n+2)$ and hence $K\ge4$, enough for $X$ and one terminal task.
* For $b=0$ use prefix two. If $z\ge2$ both terminal tasks can be neutral and the cost is $s_X$. When $c=0$, $K$ is a positive even integer. If $z=1,c\ge2$ the cost is 2. If $z=1,c\le1$ we have $Q\ge4n-7>3(n+2)$, and $K\ge4$ suffices. Finally consider $z=0$. For $c\ge3$ the cost is 3 and the preceding section gave $K\ge3$. For $c=2$ the cost is 4 and $Q=4n-6>3(n+2)$. For $c=1$ the cost is 5, with $Q=4n-3>3(n+2)$ and $K$ odd. For $c=0$ there are only two deadlines.

## Arranging the two round transitions for the remaining tasks

After the reservations, total positive offset is at least the sum of absolute negative offsets. Reduce some positive offsets from 2 to 1 or 0, or from 1 to 0, to obtain equality. Meeting the new offsets meets the original deadlines. Call the positive-offset tasks positive tasks. A zero-offset task can separate a positive-negative pair when needed. Place remaining neutral tasks after the exchange segments and before the terminal reservations. Every segment has the same length in rounds one and two.

Split the remaining positive and negative tasks into minimal zero-sum groups. Cancel $+1,-1$ and $+2,-2$ pairs first. The rest can only form $(+2,-1,-1)$ or $(-2,+1,+1)$ groups. Give distinct labels to tasks with the same offset. Table columns start at one. Place each task in round two at its round-one column plus its offset. This directly verifies the lists and determines labels in round two even for repeated offsets.

| Offsets used | Round-one offset order | Round-two offset order |
|---|---|---|
| Ordinary pair or group | $+1,-1$ | $-1,+1$ |
| | $+2,-1,-1$ | $-1,-1,+2$ |
| | $+1,+1,-2$ | $-2,+1,+1$ |
| Two copies of $(+2,-2)$ | $+2,+2,-2,-2$ | $-2,-2,+2,+2$ |
| One $(+2,-2)$ with $(+1,-1)$ | $+1,+2,-2,-1$ | $-2,+1,-1,+2$ |
| One $(+2,-2)$ with $(+2,-1,-1)$ | $+2,-1,+2,-2,-1$ | $-1,-2,+2,-1,+2$ |
| One $(+2,-2)$ with $(-2,+1,+1)$ | $+1,+2,-2,+1,-2$ | $-2,+1,-2,+2,+1$ |
| One $(+2,-2)$ with a borrowed zero | $+2,0,-2$ | $-2,0,+2$ |

If there is an odd number of $(+2,-2)$ pairs, combine the last pair with another type of group or use the final row. Every table row containing $-1$ can end its first round with $-1$, so the single terminal reservation works. Each table row ends round two with a positive task.

For round three remove $A$ from round two, then append $C$. Every ordinary task following $A$ has already moved one column earlier, enough for the $-1$ tasks. Each $-2$ must move one more column earlier. In the round-two entries above, move each $-2$ or consecutive pair of $-2$ tasks past the immediately preceding positive task. At a segment start of the form $-1,-2$, move both together past that positive task. The table shows that every consecutive group to be advanced has length at most 2. A positive task precedes the first segment at the end of the prefix ($C$ in prefix one and $X$ in prefix two). At later segment boundaries use the positive task ending the preceding segment. Each crossed positive task moves right by at most two slots and, after its initial left shift, has net right shift at most one. In prefix one $C$ moves from column one to at most column three of round three. Its previous visit was in column two of round two, so its gap is at most $n+1$, and its last visit on the final day is timely. In prefix two $C$ occupies column two of round two and column one of round three, then appears on the final day. The dates for $A$ are $(1,2,n+1)$ and $(1,3,n+1)$ in the respective prefixes. This verifies all returns.

## An odd number of $+2,-2$ pairs with no neutral task to borrow

This occurs only after prefix two. Prefix one leaves either a $-1$ task or a neutral task. If prefix two leaves a $-1$ task, the table applies directly. Thus two nonnegative tasks $U,V$ have been reserved at the end. The remaining offsets are all $\pm2$, with $2k+1$ tasks of each sign.

Absorb one pair into the prefix. Let $G,F$ be two $-2$ tasks, $E,D$ two $+2$ tasks, and $C$ the positive task originally charged as $X$ (at least $+1$). Form the remaining $2k$ pairs into $k$ segments using the table row for two copies of $(+2,-2)$. Let their round-one and round-two lists be $H_1,H_2$. Place the three blocks of length $4k$ as follows.

| Round | Beginning | Middle | End |
|---|---|---|---|
| One | $G,E,G,G,F$ | $H_1$ | $U,V$ |
| Two | $C,D,F,E,F$ | $H_2$ | $U,V$ |
| Three | $C,D,E$ | $H_2$ | $U,V,C,D$ |

Middle tasks shift by their offsets from round one to two and all move two places earlier from round two to three. Task $G$ retires with visits on days $1,3,4$. The dates of $F$ are $5,n+3,n+5$ and the dates of $E$ are $2,n+4,2n+3$. Task $C$ starts on $n+1$ and $D$ starts on $n+2$. Each occupies the same column in round two and early in round three, and their third visits occupy the last two days. Both terminal tasks meet their deadlines. This settles the final case.

The [general construction and day-by-day checker](../../scripts/calendars/check_width_four_all.py) implements the proof. An independent [arithmetic classification at density exactly one](width_four_density_one.md) uses deadline shares to give a short endpoint classification and explicit constructions for its two parameter families.
