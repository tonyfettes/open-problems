# Evenly spaced vacancies can fail at both critical multiplicities

Let the ordinary deadlines be $d,f$ with multiplicities $m,n$, and let the exceptional task with deadline $e$ be $X$. Assign each short task a residue modulo $d$ for its first three rounds of visits. Put $r=d-m$. If vacancies during the first $3d$ days are spaced as evenly as possible, allowing any cyclic shift and releasing all dates once the short tasks finish, the [balanced-calendar theorem](../harmonic/separated_period_outlier.md) covers $n\le C-3$, where $C=\lceil fr/d\rceil$. Density gives $n<C$. The following constructions explain the difficulty at the two remaining multiplicities.

## An infinite family with $n=C-1$

For any integer $h\ge1$, take

$$
  d=10h,\quad m=10h-2,\quad f=19h,\quad n=3,\quad
  e=\lceil95h/4\rceil .
$$

This is the tightest integer $e$ allowed by density for these ordinary tasks, since $1-m/d-n/f=4/(95h)$. When $4\mid h$ the density is exactly one. Here $r=2$ and $C=4$. The short tasks finish by day $30h$. Until then, any two evenly spaced vacant columns give dates $u_j=p+(j-1)5h$ with $1\le p\le5h$ and $1\le j\le6$.

All three long tasks must start by vacancy 4, and $X$ must start by vacancy 5. A long task visited at vacancy 1 or 2 that needs another visit must return within three vacancies since $4\cdot5h>19h$, and in either case day $30h+1$ is already too late. Split according to the vacancy used by $X$ for its first visit, indexed by $i$.

* If $i=2,3,4$, the other three of the first four vacancies must start distinct long tasks, and the task at vacancy 1 also needs a return by vacancy 4.
* If $i=1$, the three long tasks start at vacancies 2, 3 and 4. The task at vacancy 2 also needs vacancy 5. Since $e\le24h<25h$, $X$ too must return by vacancy 5.
* If $i=5$, all three long tasks have started by vacancy 4 and none has finished, as that would require at least five visits. At least one task was last visited at or before vacancy 2 and cannot wait until vacancy 6.

Moving the vacant columns to $2h,3h\pmod{10h}$ gives a schedule for the same instance. Name the long tasks $B,C,D$ and fill the six vacancies in the first three rounds with $B,C,D,B,C,X$ in order. Use the six days after the short tasks finish for $D,B,C,D,X,X$. The first return gap for $C$ is exactly $19h$, and for $D$ it is $18h+1$. The two return gaps for $B$ are $11h,17h+2$. Task $X$ starts on day $23h$ and has return gaps $7h+5,1$. These dates and bounds also hold for $h=1$.

## An infinite family with $n=C-2$

Take $d=24h,m=24h-4,f=39h,n=5,e=26h$ with $h\ge1$. The three deadlines are distinct, the density is exactly one and $C=7$. The balanced calendar spaces its twelve vacancies before the short tasks finish by $6h$ days. The five long tasks must start by vacancy 7 and $X$ by vacancy 5. Thus by vacancy 7 the long tasks have received at most one return visit and all five are unfinished.

Consider the three windows of vacancy indices $[2,7],[3,8],[4,9]$. Each must contain all five long tasks. Indeed, an absent task must have started before the window and still be unfinished. Returning after the window would give a gap of at least $7\cdot6h>39h$. All these windows precede completion of the short tasks. Each therefore contains at most one visit to $X$. Yet $26h<5\cdot6h$, so consecutive visits to $X$ are at most four vacancy indices apart. If its first visit is at vacancy 2 through 5, one of these windows contains its first two visits. If it starts at vacancy 1, one contains its last two visits. Every balanced phase therefore fails.

Instead, modulo $24h$ take the four vacant columns $4h,8h,11h,15h$ and give the first three vacancies to $X$. The five long tasks can use the dates

$$
\begin{aligned}
 &(15h,52h,56h), &&(28h,59h,72h+1), &&(32h,63h,72h+3),\\
 &(35h,72h+2,72h+4), &&(39h,72h+5,72h+6).
\end{aligned}
$$

The listed dates in the first $72h$ days exactly fill these four columns for three rounds. All five long tasks start within $39h$ days, and the largest return gap is $\max(37h+2,33h+5)\le39h$.

## A small example and finite verification

Take $d=6,m=2,f=10,n=5,e=7$ with density $41/42$. Here $r=4,C=7$. Balanced vacancies require the two short-task columns to be three positions apart, leaving just the three possibilities $\{1,4\},\{2,5\},\{3,6\}$. In each case enumerate the dates for $X$ and allow the five long tasks any legal triples. No solution exists. Put the short tasks in columns 5 and 6 instead and visit $X$ on days 7, 14 and 21. The five long tasks can use

$$
(1,2,3),\quad(4,13,15),\quad(8,16,22),\quad(9,19,23),\quad(10,20,24).
$$

The finite check can allow arbitrary idle days. It suffices to enumerate the first $3(n+1)$ vacancies. If a schedule skips a vacancy $s$ in this prefix, let $t>s$ be the latest date used by any non-short task. Take the first two visits of the task occupying $t$, add $s$, and sort the three dates. The resulting visits are legal. If $s$ precedes the old first visit, the new gap is bounded by the old first-visit date. Between the first two visits it splits a legal gap, and after the old middle visit it shortens the last gap. Repeating this replacement fills the prefix. [Exhaustive check and schedule verification](../../scripts/calendars/check_balanced_obstruction.py)

One more endpoint can be excluded directly. Suppose $f<3d$ and $n=3r-1$. Write $f=3d-s$ with $s$ a positive integer. Density gives $rs<d$ and

$$
 e\ge\frac{3d-s}{1-rs/d}=3d+\frac{(3r-1)s}{1-rs/d}.
$$

If $s\ge2$, the right-hand side is at least $3d+6r-2=3(m+n)+1$. Schedule both ordinary classes first, then visit $X$ on three consecutive days. The case $s=1$ follows from the [near-integer-ratio construction](../harmonic/near_harmonic_outlier.md). On the other hand, if $n\le r$, then $m+n\le d$, and every deadline except that of $X$ is at least the total number of tasks minus one. The [second-smallest-deadline theorem](../fixed_count/second_minimum.md) applies. The remaining candidates with two ordinary deadlines and one exception must therefore satisfy $f<3d$, $r+1\le n\le3r-2$ and $n\in\{C-2,C-1\}$ simultaneously.
