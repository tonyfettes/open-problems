# Density shares at equality with deadline span at most four

The [general span-four theorem](width_four.md) covers all densities up to one. At equality, the argument below also classifies the possible density shares when both extreme offsets occur and constructs schedules directly from them.

**Theorem.** For any $n$ tasks satisfying $\sum_i1/d_i=1$ and $\max_i d_i-\min_i d_i\le4$, a 3-Visits schedule exists.

If $d_{\max}\le n+1$ use the [maximum-deadline theorem](upper_deadline.md). If $d_{\min}\ge n-1$ use the [minimum-deadline theorem](../density_bounds/three_visits.md). Remaining instances must have $d_{\min}=n-2$ and $d_{\max}=n+2$ since these endpoints are already four apart. Assume this case below. In particular $n>2$.

## Four possible combinations of density shares

Write $e=d-n$ for the deadline offset and $m_e$ for its multiplicity. The reduced denominator of each class density $m_e/(n+e)$ divides $n+e$. It also divides the least common multiple of the other deadlines, since the share is one minus the sum of the others. Thus it divides the least common multiple of the values $\gcd(n+e,n+f)$, each of which divides $|e-f|\in\{1,2,3,4\}$. Hence there are nonnegative integers $k_e$ satisfying

$$
\frac{m_e}{n+e}=\frac{k_e}{12},\qquad
\sum_e k_e=12,\qquad \sum_e e k_e=0.
$$

The last identity follows from $\sum m_e=n$. Conversely, if every $k_e(n+e)$ is divisible by 12, shares satisfying the two equations give integer multiplicities. In the order $e=-2,-1,0,1,2$, and requiring both endpoints to occur, the table lists all solutions. The congruence conditions may overlap.

| Share numerators $(k_{-2},k_{-1},k_0,k_1,k_2)$ | Congruence condition on $n$ |
| --- | --- |
| $(6,0,0,0,6)$ | $n$ even |
| $(3,0,6,0,3)$ | $n\equiv2\pmod4$ |
| $(5,0,0,4,3)$ | $n\equiv2\pmod{12}$ |
| $(3,4,0,0,5)$ | $n\equiv10\pmod{12}$ |

This takes at most $12\binom{16}{4}$ integer checks. Enumerate five-part nonnegative compositions of 12, discard any with a zero endpoint or $\sum e k_e\ne0$, and for each $r=0,\ldots,11$ test $12\mid k_e(r+e)$. For row one put the two classes on odd and even days and cycle each class. For row two cycle deadline-$n$ tasks on odd days, and use residues 0 and 2 modulo 4 for the other two classes separately. Each task has visit period equal to its deadline. Keep the first three visits and delete empty days.

For the last two rows write the $3n$ days as three rounds of $n$ positions. If a task changes its within-round position by $s$ between successive rounds, its actual gap is $n+s$. Each letter denotes a labeled task. Assign fresh labels each time a small block is used.

## Construction for $n=12k+2$

Here $k\ge1$, and the multiplicities of offsets $-2,+1,+2$ are $5k,4k+1,3k+1$ respectively. Take a task $A$ of offset $-2$ and five tasks $C,U_1,U_2,V_1,V_2$ of offset $+1$. Start round one with $A,U_1,U_2,A$ and round two with $C,A,U_1,U_2$. End both rounds with $V_1,V_2$. Fill the middle with the blocks below. Within a block $S$ denotes offset $-2$, $D$ denotes $+1$, and $E$ denotes $+2$.

| Round one | Round two | Groups moved left an extra slot in round three |
| --- | --- | --- |
| $D_1,D_2,S$ | $S,D_1,D_2$ | $(S)$ |
| $E_1,E_2,S_1,S_2$ | $S_1,S_2,E_1,E_2$ | $(S_1,S_2)$ |
| $D_1,E,S_1,D_2,S_2$ | $S_1,D_1,S_2,E,D_2$ | $(S_1)$ and $(S_2)$ |

If $k$ is odd use $2k-2,(3k+1)/2,0$ copies of the three block types respectively. If $k$ is even use $2k-3,3k/2,1$. These counts are nonnegative and use exactly the remaining $5k-1$ tasks of offset $-2$, $4k-4$ of offset $+1$, and $3k+1$ of offset $+2$. The last two positions of round one are already assigned, so all $S$ first visits are by $n-2$. From round one to two each $S$ moves two slots left, and each $D,E$ moves right by at most its offset.

To start round three, delete $A$ from round two and append $C$. Swap each designated group with the positive task immediately before it. The swaps are disjoint. Each block ends round two in a positive task. Before the first block there is $U_2$, and inside the third block the second group is preceded by $D_1$. Thus each $S$ moves one slot left when $A$ is deleted and one further slot in the swap. Each crossed task moves past at most two tasks, giving a net right shift of at most one after the left shift from deleting $A$. The tasks $U_1,U_2,V_1,V_2$ also respect their $+1$ bound. The dates of $A$ are $1,4,n+2$ and those of $C$ are $n+1,2n+1,3n$, all legal.

## Construction for $n=12k+10$

Here $k\ge0$, and the multiplicities of offsets $-2,-1,+2$ are $3k+2,4k+3,5k+5$ respectively. Take one $-2$ task $A$, one $-1$ task $U$ and three $+2$ tasks $X,C,V$. Start round one with $A,X,A,U$ and round two with $A,C,U,X$. End both rounds with $V$. In the remaining blocks $S,N,E$ denote tasks of offsets $-2,-1,+2$ respectively.

| Round one | Round two | Groups moved left an extra slot in round three |
| --- | --- | --- |
| $E_1,E_2,S_1,S_2$ | $S_1,S_2,E_1,E_2$ | $(S_1,S_2)$ |
| $E,N_1,N_2$ | $N_1,N_2,E$ | None |
| $E_1,N_1,E_2,S,N_2$ | $N_1,S,E_1,N_2,E_2$ | $(N_1,S)$ |

Set $b=(3k+1)\bmod 2$. Use $\lfloor(3k+1)/2\rfloor,\,2k+1-b,\,b$ blocks in table order, exhausting the remaining $3k+1,4k+2,5k+2$ tasks. At least one of the second and third block types occurs, and both end round one with $N$, so the last two positions of round one are some $N$ and $V$. Every $S$ starts by $n-2$, and every $N$ by $n-1$. From round one to two each $S$ moves two slots left, each $N$ at least one left and each $E$ at most two right.

For round three again remove $A$ from round two, append $C$ and swap each designated group with the preceding positive task. The preceding item is $X$ or the previous block's final $E$, so all swaps are possible. Each $S$ moves two slots left from its round-two position, each $N$ at least one left and each crossed positive task at most one right net. The dates for $A$ are $1,3,n+1$ and for $C$ they are $n+2,2n+1,3n$. Task $U$ occupies slots 4 and 3 in rounds one and two and slot 2 in round three. Task $X$ occupies slots 2 and 4 in rounds one and two and at most slot 5 in round three. The terminal $V$ also meets its deadline. This completes the constructions for all share combinations.

The [checker](../../scripts/calendars/check_width_four.py) independently verifies the share classification and the resulting day-by-day schedules. Running `python3 scripts/calendars/check_width_four.py` enumerates all twelve congruence classes and checks $1\le k\le100$ in the first family and $0\le k\le100$ in the second. The within-round position argument proves both constructions for all $k$.
