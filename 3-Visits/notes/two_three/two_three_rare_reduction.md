# Reducing two standard deadlines and one arbitrary deadline to a smaller calendar

Suppose $a,b,k$ tasks have deadlines $2g,3g,e$, respectively, where $g,e,k$ are positive integers. Write $R=6g-3a-2b$. Density at most 1 means exactly $R>0$ and $e\ge\lceil6gk/R\rceil$. When looking for a counterexample it suffices to take this minimum allowed $e$.

**Theorem 1.** For fixed $k$, if any counterexample exists then one exists with $1\le g\le R<9k$. Thus for every $k$ the density-one conjecture can be decided by a finite search over all ordinary multiplicities and exceptional deadlines.

If $R\ge9k$, cycle the exceptional group three times first and use the two-deadline clocks tightened by $3k$ days. [Scheduling the exceptional group first](two_three_one_rare.md)

To reduce $g$, take $h=cR\le g$ for any positive integer $c$. Suppose we can retain $a_0\le a,b_0\le b$ tasks satisfying
$$
 3a_0+2b_0=6h-R,\qquad a_0\equiv a\pmod2,\qquad b_0\equiv b\pmod3 .
$$
In each row of length $g$ retain $h$ equally spaced cells. Their actual dates in order are $F(t)=\lceil tg/h\rceil$, $t=1,2,\ldots$, with $F(0)=0$. Give the remaining $g-h$ columns to short pairs or long triples, which need exactly $(a-a_0)/2+(b-b_0)/3=g-h$ columns. Cycle each column in fixed order, keeping the first three visits.

Schedule $(2h)^{a_0},(3h)^{b_0},(6ck)^k$ in the retained cells. Its density is exactly 1. A gap of $v$ becomes at most $\lceil vg/h\rceil$ actual days. Thus $2h,3h$ revert to $2g,3g$ respectively, and $6ck$ reverts to exactly $\lceil 6gk/R\rceil$. The same bound holds from day zero. Merge the columns and delete empty days.

For Theorem 1 take $c=1$. If $g>R$ we can always remove $g-R$ columns. The number available for removal is $\lfloor a/2\rfloor+\lfloor b/3\rfloor$. The required lower bound is equivalent to
$$
 3(a\bmod 2)+2(b\bmod 3)\le5R.
$$
For $R\ge2$ the left side is at most 7. For $R=1$ the remainders must be $1,1$ and equality holds. If the original instance is infeasible the retained cells must give a counterexample with $g'=R$. This proves Theorem 1.

**Completed finite checks.** For $k=2,3,4,5,6$, enumerate $1\le R<9k$, $1\le g\le R$ and all $a,b\ge0$ satisfying the count equation, and fix the minimum allowed $e$. This gives 737, 2,428, 5,660, 10,966 and 18,818 instances respectively. Each yielded a labeled day-by-day schedule. The checker verified exactly three visits per task, a timely first visit and both return gaps. Some words were expanded from smaller schedules and the rest found by deterministic search. Each is a positive certificate, so the conclusion is independent of search completeness. Together with the [direct one-exception proof](two_three_one_rare.md), this gives feasibility for arbitrary $g,a,b,e$ and $1\le k\le6$. [Verify all 38,609 schedules](../../scripts/calendars/check_two_three_rare_bases.py)

## Ordinary densities bounded below with an unbounded number of exceptions

**Theorem 2.** Given a positive rational $\sigma$, in the subclass $a/(2g)\ge\sigma$, $b/(3g)\ge\sigma$, the density-one conjecture for arbitrary $e,k,g$ also admits a finite decision procedure. No lower bound on exceptional density is required.

It suffices to consider $0<\sigma<1/2$ and $R<9k$. Thus the minimum allowed $e$ exceeds $2g/3$ and $k/e\ge R/(12g)$ because $6gk/R\ge1$. Take an integer $c\ge4/(1-2\sigma)$ and let $h=cR$.

* If $g\le h/\sigma$ then $k/e\ge\sigma/(12c)$. All three classes have density bounded below by a fixed positive constant and the minimum deadline is at least $2g/3$. The [positive-density class theorem](../counterexamples/rare_deadline_class.md) gives an effective bound on $g$ beyond which every instance is feasible. If deadlines coincide, their combined density shares satisfy the same lower bound.
* If $g>h/\sigma$, take the least integer satisfying $a_0\ge2\sigma h$ and having the parity of $a$, then set $b_0=(6h-R-3a_0)/2$. This gives $a_0<2\sigma h+2$ and $b_0/(3h)>1-\sigma-1/(6c)-1/h\ge\sigma$. The original count equation supplies the congruences. The counts are at most $2h,3h$ respectively and the original groups have at least $2\sigma g,3\sigma g$ tasks respectively, so both choices are available. The reduced groups remain in the specified subclass, the exceptional density is $1/(6c)$, and its deadline is $6ck>2h/3$. The same positive-density theorem gives an effective upper bound on the reduced $h$ in a counterexample.

In both cases search only bounded scales for a counterexample satisfying the original subclass conditions. For bounded $g$, both $a,b$ are bounded, and $k$ can also be bounded. Indeed $e\ge k/(1-2\sigma)$. If $k\ge9g/(2\sigma)$ then $e\ge 3(a+b)+k$. Schedule the two ordinary classes first, then cycle the exceptional class three times. This leaves finitely many parameters. Theorem 2 establishes termination. The enumeration with unbounded $k$ has yet to be run.

Moreover under Theorem 2 **all sufficiently large $g$ are feasible**. If $4k\le\min(a,b)$ use the [direct four-schedule construction](sparse_exact_two_three.md). Otherwise $k>\sigma g/2$. If $e\ge3(a+b)+k$, schedule the ordinary classes first. Otherwise $e<9g+k$, hence $k/e>\sigma/(18+\sigma)$. Since $e\ge k>\sigma g/2$ the minimum of the three deadlines grows with $g$. Apply the positive-density class theorem directly to the original instance.

## Arbitrarily many fixed period ratios

**Theorem 3.** Fix positive integers $p_1,\ldots,p_j$ and $k\ge1$. Ordinary deadlines are $p_1g,\ldots,p_jg$ with arbitrary multiplicities $m_i$. A further $k$ tasks share any deadline $e$. Set $P=\operatorname{lcm}(p_1,\ldots,p_j)$ and $p=\min_i p_i$. If this family contains a density-one counterexample then it has one satisfying
$$
 1\le g\le j R,\qquad 1\le R<P\bigl(\lceil3k/p\rceil+j\bigr),\qquad
 e=\lceil Pgk/R\rceil,\qquad
 R=Pg-\sum_i(P/p_i)m_i .
$$
In particular the ordinary multiplicities need no a priori bound. For $p_1=2,p_2=3$ the earlier bound is smaller.

Write $t=\lceil3k/p\rceil$. If $R\ge P(t+j)$ then $g\ge t+j$ and
$$
 \sum_i\lceil m_i/p_i\rceil < g-R/P+j\le g-t .
$$
First cycle the exceptional group through all three visits. In the remaining calendar use rows of $g-t$ days. Assign at most $p_i$ tasks of one class to each column in rotation, leaving unused phases empty. Ordinary return gaps are at most $p_i(g-t)$, and even with the initial $3k$ days first visits are within $p_i g$.

If $R<P(t+j)$ and $g>jR$ set $h=jR$. The number of complete removable columns is
$$
 \sum_i\lfloor m_i/p_i\rfloor=g-R/P-\sum_i\{m_i/p_i\}.
$$
This is at least $g-jR$. Indeed $\sum_i\{m_i/p_i\}\le j(1-1/P)$ and $jR-R/P\ge j(1-1/P)$. Remove exactly $g-h$ columns with $p_i$ tasks of a common deadline per column. Put the remaining tasks in $h$ evenly spaced cells, set the ordinary deadlines to $p_i h$ and the exceptional deadline to $Pjk$. The reduced instance has density exactly 1. Any schedule embeds by $F(t)=\lceil tg/h\rceil$ and meets the original deadlines as in Theorem 1. If the counterexample already has $g\le jR$, check that range directly. Since each ordinary multiplicity is at most $p_i g$ the bounds leave only finitely many checks.
