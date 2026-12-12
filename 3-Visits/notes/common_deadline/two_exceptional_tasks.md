# One common deadline and two arbitrary deadlines

**Theorem.** If $m$ tasks share a positive integer deadline $D$, two other tasks $A,B$ have deadlines $a\le b$, and

$$
\frac mD+\frac1a+\frac1b\le1,
$$

then the tasks admit a 3-Visits schedule. The deadline ratios and the common multiplicity $m$ are arbitrary. With zero or one exception there are at most two distinct deadlines, so apply the [two-class virtual clocks](../fixed_count/upper_deadline.md).

Let $n=m+2$ and $r=D-m$. The density condition is equivalent to $1/a+1/b\le r/D$, hence $r\ge1$, $D\ge n-1$ and $rb\ge2D$. The two-class construction covers $a=b$. Assume $a<b$ below.

If $b\ge n-1$, at most one task has deadline less than $n-1$, so apply the [second-smallest deadline theorem](../fixed_count/second_minimum.md). In particular, when $r=1,2$ we have $b\ge 2D/r\ge D$. If $r\ge6$, start with $ABABAB$, then visit the $m$ common tasks in fixed order for three rounds. Both exceptional deadlines are at least 2. The common tasks receive their first visit by day $6+m\le D$ and then have gaps exactly $m$.

It remains to consider $r=3,4,5$ with $b<n-1$. Then $b\le D-r$. Reserve the same $r$ residues in each of the first three consecutive blocks of $D$ days, numbering positions $1,\ldots,D$. Visit the common tasks in fixed order in the other $D-r=m$ slots of each block. Their first visits are by $D$ and both return gaps equal $D$. The days for the exceptional tasks are given below. Delete unused days at the end. Each of the three gaps, including the wait from day zero, can only decrease.

### Three free slots

From $b<D$ and $1/a+1/b\le 3/D$ we get $a>D/2$. Also $(a+b)(1/a+1/b)\ge4$ implies $a+b\ge4D/3$. Since $a<b$, we get $a+2b>\tfrac32(a+b)\ge2D$, hence $a+2b\ge2D+1$.

Let $q=D-a,\ s=D-b$. Reserve

$$
x=1,\qquad y=1+q,\qquad z=1+q+s .
$$

The integer inequality above gives $z\le b$. Visit $A,A,B$ in these three positions in block one and $A,B,B$ in block two. Thus $A$ first appears on day 1 and has return gaps $q,a$, where $q\le a$. Task $B$ first appears on day $z\le b$, and its return gaps are $b,s$, where $s\le b$.

### Four free slots

From $a<b$ and the density bound we get $2b>D$, so $D+1-b\le b$. Also $b\le D-4$, hence $b\ge4$. Reserve residues $1,2,3,z$, where $z=\max(4,D+1-b)\le b$. On days $1,2,3$ visit $A$ and on days $z,D+1,D+2$ visit $B$. The first wait and both return gaps for $B$ are at most $b$.

### Five free slots

From $5b\ge2D$ and $b\le D-5$ we obtain $3b\ge10$, so $b\ge4$ and $3b\ge D+1$. Reserve residues $1,2,3,u,v$, where

$$
u=\max(4,D+1-2b),\qquad v=\max(u+1,D+1-b).
$$

We have $u\le b$ and $u<v\le u+b$. Also $u+1\le b+1\le D$ and $D+1-b\le D$ give $v\le D$. On days $1,2,3$ visit $A$ and on days $u,v,D+1$ visit $B$. The choice of $v$ ensures $D+1-v\le b$. This covers all cases.

For example, with $D=30,m=27,a=18,b=24$ we have $r=3$ and use residues $1,13,19$. The visit days for $A$ are $1,13,31$, and for $B$ they are $19,43,49$. Each of the other 27 tasks occupies an arithmetic progression with step 30.

Run the [construction and day-by-day checker](../../scripts/calendars/check_two_exceptional_tasks.py) with `python3 -B scripts/calendars/check_two_exceptional_tasks.py` to verify all 89,946 schedules it produces.
