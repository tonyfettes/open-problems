# Perturbing all three deadline bands near $2g,3g,6g$

**Theorem.** Let $g,w$ be positive integers with $w<g$. The deadlines in the three groups lie respectively in
$$
[2g-w,2g+w],\qquad [3g-w,3g+w],\qquad [6g-w,6g+w].
$$
Let their multiplicities be $a,b,c$. If $a,c\ge200w$ and the density satisfies $\rho\le1$, there is a 3-Visits schedule. The middle multiplicity $b$ is arbitrary and may vanish.

Put $H=6g$ and $T=3a+2b+c$. Sort the deadlines in the longest group as $e_1,\ldots,e_c$. The schedule first completes three visits per shortest task, at least two per middle task, and one per longest task. Long tasks due before $T$ may need earlier visits. We free dates for them by reserving positions near day $T$.

## How many positions must move?

Put
$$
K=\max\left(0,\max_{1\le j\le c}(3a+2b+j-e_j)\right).
$$
Each shortest task contributes three copies of $3d_i$, each middle task two copies of $2d_i$ and each longest task one $e_j$. The sum of the reciprocals of these $T$ numbers is precisely $\rho$. Their maximum $M$ therefore satisfies $T\le M\le H+3w$. Thus $K\le4w$. If $K=0$, proceed to the next section. For now suppose $K>0$ and put $k=T-e_1$, so $1\le k\le4w$.

Count shortest tasks satisfying $3d_i\ge T$ and middle tasks satisfying $2d_i\ge T$ together as $S$ tasks. Choose an index attaining $K$, say $j$, and put $t=c-j$ and $\delta=K+t=T-e_j\le4w$. At least $j\ge c-4w\ge196w$ long deadlines are at most $T-\delta$. Write $z=M-T+1\le4w+1$. Sum over the entries $D$ of the list:
$$
1\le T-(T-1)\rho
=\sum_D\left(1-\frac{T-1}D\right)
\le (3S+t)\frac zM - j\frac{\delta-1}{T-1}.
$$
Positive terms come only from $D\ge T$, and every long deadline $D\le T-\delta$ incurs a deficit of at least $(\delta-1)/(T-1)$. Hence $3S+t\ge (M+j(\delta-1))/z$. For $\delta\ge2$, using $j/z\ge196w/(4w+1)\ge 6$ gives
$$
3S+t\ge 6(\delta-1)\ge3\delta\ge3K+t.
$$
If $\delta=1$, then $K=1,t=0$ and the positive lower bound on the sum gives $S\ge1$ directly. Thus always $S\ge K$.

Choose from these $S$ tasks any $K$, assigning each a distinct integer $t\in[T-K+1,T]$. For a shortest task take $P=\lceil T/3\rceil$ and reserve $t-2P,t-P,t$. For a middle task take $Q=\lceil T/2\rceil$ and reserve $t-Q,t,t+Q$. Their first visits and gaps meet the deadlines. All reserved dates are distinct. Indeed, the five segments are translates of the final segment of width $K$ by the amounts $-2P,-Q,-P,0,Q$ in order. Adjacent offsets differ by at least $T/6-1>K$, and the earliest date is at least $T/3-K-1>0$. These inequalities use $T>H-w$, $K\le4w$ and, from $a/(2g+w)\le1$, the bound $g\ge199w/2$. The shortest and middle groups use their assigned positions separately within the shared final segment.

## Allocating periods to the remaining tasks

Let the two groups contribute $s_A,s_B$ reserved tasks respectively and put $a'=a-s_A,b'=b-s_B$. Delete all $3K$ reserved dates to obtain a virtual calendar. By the end of original day $T$ the number of virtual days elapsed is exactly
$$
N=T-3s_A-2s_B=3a'+2b'+c.
$$
Take $G=\lfloor\min(T,H-60w)/6\rfloor$, $H_0=6G$ and $\Delta=N-H_0$. Then $0\le\Delta\le63w$. If $T\le H-60w$, we have $K=0$ and $\Delta=T-6\lfloor T/6\rfloor\le5$. If $T>H-60w$, then $H_0=H-60w$, with the upper bound following from $N\le T\le H+3w$. Now if $K=0$ we have $N=T\ge H_0$, and if $K>0$ we have $N\ge T-3K>H-13w\ge H_0$.

Split the virtual calendar by date modulo $G$ into $G$ subcalendars. Assign the ordinary shortest group $\lceil a'/2\rceil$ of them, each holding two tasks of period $2G$. Assign the ordinary middle group $\lceil b'/3\rceil$ of them, each holding three tasks of period $3G$. Enough subcalendars exist because
$$
6\lceil a'/2\rceil+6\lceil b'/3\rceil
\le 3a'+2b'+7=H_0-(c-\Delta)+7\le H_0.
$$
We may also give the first $\Delta$ virtual days to the ordinary shortest group. Indeed $\lceil a'/2\rceil\ge (200w-4w)/2\ge\Delta$, so choose residues $1,\ldots,\Delta$ first and assign a shortest task to the first cell of each. Keep only the first three visits of both ordinary groups. The real first-visit times and gaps exceed their virtual lengths by at most $3K$. Since $G\le g-10w$ we have $2G+3K\le2g-w$ and $3G+3K\le3g-w$.

The ordinary middle group's earliest first visit is on virtual day $\Delta+1$, so its third visits are strictly later than $6G+\Delta=N$ and hence later than real day $T$. The reserved middle tasks' third visits likewise occur strictly after day $T$.

## Three visits to the long tasks

On the remaining dates cycle through the longest group in order $e_1,\ldots,e_c$. By day $T$ the first two groups have used at most $3a+2b$ dates, so all long tasks have started. If $e_j<T$, among the final segment's $K$ reserved dates at least $\min(K,T-e_j)$ are later than $e_j$. Thus when $3a+2b+j>e_j$, by day $e_j$ the long group has at least the following number of available dates:
$$
e_j-(3a+2b)+\min(K,T-e_j)\ \ge\ j.
$$
When $3a+2b+j\le e_j$, the overall bound for the first two groups suffices. This proves every first-visit deadline.

Finally, in every run of $H_0$ virtual days the first two groups' extended periodic schedules already leave $R=H_0-3a'-2b'$ vacancies. If a long visit occurs on virtual day $x$, then $x\ge\Delta+1$. The interval $(x,x+H_0]$ also contains, modulo $H_0$, one date in each residue $1,\ldots,\Delta$, all after $H_0$. These residues were reserved for ordinary shortest tasks that have already completed three visits by virtual day $H_0$, so $\Delta$ additional slots are free. Thus the interval has at least $R+\Delta=c$ vacancies, enough for the visited long task to return. In the real calendar its gap is at most $H_0+3K\le H-48w\le e_1$. Keep each task's first three visits and compress unused dates to obtain the schedule.

Run `python3 -B scripts/calendars/check_fully_perturbed_tiers.py` to independently check the first visits and gaps of the output words. The program covers 176 instances, 71 using end-segment reservations. Cases include only middle tasks eligible for reservation, both groups used together, exact unit density and an empty middle group. [Scheduling program](../../scripts/calendars/check_fully_perturbed_tiers.py)

The construction uses dates released by the shortest group after its third visits within the first period. The earlier [theorem with fixed shorter deadlines and only long deadlines perturbed](three_harmonic_tiers.md) allows arbitrary multiplicities. Here all groups may vary, with lower bounds on the two outer multiplicities.
