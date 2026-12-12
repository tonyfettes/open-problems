# Three visits when at most one deadline is below $n-1$

**Theorem.** Let $n$ tasks have sorted positive integer deadlines $d_1\le\cdots\le d_n$ with $\sum_i1/d_i\le1$. If at most one task has deadline below $n-1$, there is a schedule of length $3n$ visiting each task exactly three times, with its first visit and both return gaps at most its deadline.

For $n\ge2$ the condition is equivalent to $d_2\ge n-1$. Both constructions work at density at most one.

- [First construction](#first-construction) tries to finish the shortest task immediately, then handles the remaining cases by the largest deadlines.
- [Second construction](#second-construction) counts the tasks with deadline $n-1$ and uses the excesses of deadlines above $n$.

Run the companion checks from `3-Visits/`.

## First construction

When $d_1\ge n-1$ use the [minimum-deadline construction (Theorem 2)](../density_bounds/three_visits.md). Use the empty schedule for an empty instance and three consecutive visits for a singleton. Consider $a=d_1<n-1\le d_2$. Let $A$ be the first task and write $h=n-a\ge2$. Positivity of the other tasks' density gives $a\ge2$ and hence $n\ge4$. Each table row represents $n$ consecutive days. Each string lists tasks in visit order.

### Finishing A first

If $d_{n-2}\ge n$, $d_{n-1}\ge n+1$, and $d_n\ge n+2$, visit $A$ three times consecutively, then cycle through the remaining tasks three times in increasing deadline order. Task $j$ ($j\ge2$) first appears on day $j+2$ with gaps $n-1$. For $j\le n-3$ we have $j+2\le n-1$. The three assumptions cover the remaining three tasks. Assume henceforth that at least one condition fails.

### Maximum deadline at most n+1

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

### Only one deadline above n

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

### Two other tasks with longer deadlines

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

### Python replay

The [Python construction and daily checker](../../scripts/calendars/second_minimum.py) accepts unsorted input and returns zero-based task IDs in original input order. Run `python3 -B scripts/calendars/second_minimum.py` to check examples, finite deadline ranges, and boundary instances with very large tail deadlines.

## Second construction

Write $N=n$ in this construction. By the [construction for deadlines at least $N-1$](unit_short_deadlines.md), it suffices to handle one task A with deadline N−h, h≥2.

Let r count the short tasks, including A. Let S₁,…,S_(r−1) be the other short tasks, each with deadline N−1. Let b be the number of long tasks and c_j=d_j−N their positive excesses. All remaining tasks have deadline N. The density inequality is

    h/(N−h) + (r−1)/(N−1) ≤ Σ_j c_j/(N+c_j).               (1)

In particular b≥1, and r+b≤N.

### One long task

Write c for its excess. By (1), h<N−h and h+r≤c. Also h/(N−h)+(r−1)/(N−1)<1 implies (h+r−1)/(N−1)<1, giving h+r≤N−1. Choose the block columns 1,1+h,2+h,…,h+r. In three successive N-day rows place

    A A S₁ … S_(r−1)
    A S₁ … S_(r−1) Z
    S₁ … S_(r−1) Z Z

where Z denotes the long label. Keep all other labels in fixed columns. A's dates are 1,1+h,N+1, with gaps h and N−h. Every other short starts by N−1 and moves left by at least one column per row. Z first visits at N+h+r≤N+c and its remaining gaps are at most N. This is the unit-companion case of the [one-long construction](https://github.com/tonyfettes/open-problems/blob/a5d54532786d54af72559de3204faa37822411ac/3-Visits/notes/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline).

### All long tasks have deadline N+1

By (1), h<N−h, since b/(N+1)<1. Multiplying by N+1 shows b>r+h−1, so at least r+h longs are available. The construction uses length T=2r+h. We have T≤N. If T=N, the population bound forces b=r+h. But the same density lower bound becomes

    b ≥ r+h−1 + 2(r−1)/(2r+h−1) + h(h+1)/(2r) > r+h.

For the strict inequality, the amount by which the first fraction falls below 1 is (h+1)/(2r+h−1), which is smaller than the second fraction. Hence T≤N−1.

Use h early longs L₁,…,L_h, s=r−1 suffix longs B₁,…,B_s, and one additional long Z. Let the first two rows be

    A L₁ … L_h A B₁ S₁ B₂ S₂ … B_s S_s
    Z A L₁ … L_h S₁ B₁ S₂ B₂ … S_s B_s

For the third row, start Z,Z,L₁,…,L_(h−1). If s>0, place S₁,L_h, then Sᵢ,B_(i−1) for i=2,…,s, and end with B_s. If s=0, append L_h. Fill outside the block with any other tasks in fixed columns.

A's two gaps are h+1 and N−h. The first meets the deadline because h<N−h. The other shorts move left one position each row and start by T≤N−1. Each previously visited long moves right at most one position per row. Z's first date is N+1 and its two gaps are N and 1.

### Two or more long tasks, with one deadline at least N+2

If r≤N−3, select two long tasks X and Y with deadlines at least N+1 and N+2 respectively. These can be any qualifying pair. Use this block in the first r+2 columns of the N-day rows:

    A A A S₁ … S_s
    X Y S₁ … S_s X
    Y S₁ … S_s Y X

A is finished on day 3 with unit gaps. The other shorts start by r+2≤N−1 and their gaps are N−1. X starts on N+1 and has return gaps r+1,N. Y starts on N+2 and has return gaps N−1,r. All remaining tasks have deadlines at least N and stay in fixed columns.

The only other possibility is r=N−2 and b=2. Write P=N−1, D=N−h and label the two long deadlines M_X≤M_Y. Density gives

    1/M_X + 1/M_Y ≤ 2/P − 1/D = (2D−P)/(PD).

So D>P/2. Writing s₀=P−D=h−1>0, put Q=PD/(2D−P)=P+P s₀/(P−2s₀)>P+s₀. Then M_X≥Q and M_Y≥2Q. In particular M_X≥P+h and M_Y≥2P+1. Here use three P-day frames. Give the N−3 unit-short labels fixed columns other than 1 and h. Fill columns 1 and h respectively with AA, AX, and YX, then append XYY. A visits on days 1,h,P+1 and its gaps are h−1 and D. Both long first dates fit by the bounds just derived. X's return gaps are P and P+1−h. Y's return gaps are P+1 and 1, which fit. The calendar has 3P+3=3N days.

In particular, a density-at-most-one counterexample must have at least two deadlines at most N−2. The proof is for the specified family. The general 3-Visits conjecture remains open.

### JavaScript replay

Run `node scripts/fixed_count/check_one_deep_short_deadline.mjs` to replay this construction.

The four construction branches passed 687,803 eligible profiles, including 389 at exact density one. The exhaustive part used N≤17, at most five long labels, and excesses 1 through 9. Another 22,000 seeded inputs used N≤500 and excesses up to 20N. Density was evaluated with exact integers. The replay then counted every visit and checked every first and return gap independently.

| Construction | Eligible | Exact density one |
|---|---:|---:|
| One long task | 1,506 | 7 |
| All long deadlines N+1 | 1,219 | 6 |
| Two selected long tasks with at least one slot outside their block | 682,851 | 372 |
| Two long tasks and N−2 short tasks | 2,227 | 4 |

For (3,4,6,6,12), with labels A through E in that order, an exact-density calendar is `AAABDCEBCDEBECD`. For the last branch, (2,3,12,12) has the calendar `AABADBCDBDCC`.

[Executable verifier](../../scripts/fixed_count/check_one_deep_short_deadline.mjs) · [Generalization of the two-long case to any number of shorter deadlines](two_long_deadlines.md)
