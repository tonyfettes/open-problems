# 3-Visits is schedulable at unit density when the second-smallest deadline is at least n−1

**Theorem.** Let $n$ tasks have sorted positive integer deadlines $d_1\le\cdots\le d_n$ with $\sum_i1/d_i\le1$. If at most one task has deadline below $n-1$, there is a schedule of length $3n$ visiting each task exactly three times, with its first visit and both return gaps at most its deadline.

When $d_1\ge n-1$ use the [minimum-deadline construction (Theorem 2)](../density_bounds/three_visits.md). Use the empty schedule for an empty instance and three consecutive visits for a singleton. Consider $a=d_1<n-1\le d_2$. Let $A$ be the first task and write $h=n-a\ge2$. Positivity of the other tasks' density gives $a\ge2$ and hence $n\ge4$. Each table row represents $n$ consecutive days. Each string lists tasks in visit order.

## Finishing A first

If $d_{n-2}\ge n$, $d_{n-1}\ge n+1$, and $d_n\ge n+2$, visit $A$ three times consecutively, then cycle through the remaining tasks three times in increasing deadline order. Task $j$ ($j\ge2$) first appears on day $j+2$ with gaps $n-1$. For $j\le n-3$ we have $j+2\le n-1$. The three assumptions cover the remaining three tasks. Assume henceforth that at least one condition fails.

## Maximum deadline at most n+1

Besides $A$ suppose $r$ tasks have deadline $n-1$, $\ell$ have deadline $n+1$, and the remaining ones have deadline $n$. Comparing with density when all deadlines equal $n$ gives
$$
\ell\ \ge\ (n+1)\left(\frac h a+\frac r{n-1}\right)>h+r.
$$
Also $1/a+(n-1)/(n+1)\le1$ gives $a\ge(n+1)/2$, equivalently $a\ge h+1$.

Among tasks of deadline $n+1$ choose one $C$, choose $h$ to form list $U$, and for each task $S_i$ of deadline $n-1$ choose a partner $P_i$. Let $V$ contain all remaining tasks. In fact $V$ is nonempty. Otherwise $n=h+2+2r$ and $\ell=h+r+1$. Substitution in the density inequality gives
$$
1\ \ge\ \frac{h(h+1)}a+\frac{2r}{n-1}
=\frac{h(h+1)}a+\frac{a-2}{n-1},
$$
implying $h(n-1)\le a=n-h$, contrary to $h\ge2$. Use the following schedule.

```text
A  U  A  (P₁ S₁) ... (Pᵣ Sᵣ)  V
C  A  U  (S₁ P₁) ... (Sᵣ Pᵣ)  V
C  U     (S₁ P₁) ... (Sᵣ Pᵣ)  V  C
```

Task $A$ uses days $1,h+2,n+2$ with gaps $h+1,a$. Task $C$ uses days $n+1,2n+1,3n$. Since $V$ is nonempty, every $S_i$ first appears by day $n-1$ with both gaps $n-1$. The tasks in $U$ and the $P_i$ move one slot right from round one to two, giving gap $n+1$. The tasks in $V$ keep their positions in this round. Then all move one slot left.

## Only one deadline above n

Now suppose the maximum deadline is at least $n+2$. If $d_{n-1}\le n$, write $C$ for the longest task and $M$ for its deadline. List the $r$ tasks of deadline $n-1$ in $S$. Another $n-2-r$ tasks have deadline $n$. Set $u=h/a+r/(n-1)$. Density gives $1/M\le(1-u)/n$, so $u<1$, $a>h$, and
$$
M\ge\frac n{1-u}>n+nu>n+h+r.
$$
We also have $r<(n-1)(a-h)/a\le a-1$, with the last inequality from $a(a-1)-(n-1)(a-h)=h(h-1)$. Thus $r\le a-2$, so we may choose $h-1$ tasks of deadline $n$ for $U$. List the remaining tasks of deadline $n$ in $V$.

```text
A  U  A  S     V
A  U     S  C  V
   U     S  C  V  C
```

Task $A$ uses days $1,h+1,n+1$ with gaps $h,a$. Tasks in $S$ first appear by day $h+1+r\le n-1$ and subsequently move left one slot twice. Task $C$ first appears on day $n+h+r+1\le M$ with both gaps at most $n$. The first visits and gaps of $U,V$ are also at most $n$.

## Two other tasks with longer deadlines

The remaining case satisfies $d_n\ge n+2$ and $d_{n-1}\ge n+1$ but $d_{n-2}<n$. Let $P=n-1$. Besides $A$ and the two longest tasks, exactly $P-2$ tasks have deadline $P$. Denote the two longest tasks by their deadlines $X\le Y$. From
$$
\frac1X+\frac1Y\le\frac2P-\frac1a
$$
we get $a>P/2$. Put $K=Pa/(2a-P)$. Then $X>K$ and $Y\ge2K$. Since
$$
K=P+\frac{P(P-a)}{2a-P}>2P-a,
$$
the integer deadlines satisfy $X\ge2P-a+1$ and $Y\ge2P+1$.

In each of the first three blocks of length $P$ reserve positions $1$ and $y=P-a+1$. Assign the other $P-2$ positions in fixed order to the tasks of deadline $P$. Their first visits and return gaps are at most $P$. Fill the six reserved positions and the final three days as follows.

| Day | $1$ | $y$ | $P+1$ | $P+y$ | $2P+1$ | $2P+y$ | $3P+1$ | $3P+2$ | $3P+3$ |
|---|---|---|---|---|---|---|---|---|---|
| Task | $A$ | $A$ | $A$ | $X$ | $Y$ | $X$ | $X$ | $Y$ | $Y$ |

Task $A$ has gaps $P-a,a$. Task $X$ first appears on day $2P-a+1$ with subsequent gaps $P,P+1-y$. Task $Y$ first appears on day $2P+1$ with subsequent gaps $P+1,1$. Total length is exactly $3P+3=3n$. The four constructions cover all cases.

The [Python construction and daily checker](../../scripts/calendars/second_minimum.py) accepts unsorted input and returns zero-based task IDs in original input order. Run `python3 -B scripts/calendars/second_minimum.py` to check examples, finite deadline ranges, and boundary instances with very large tail deadlines.
