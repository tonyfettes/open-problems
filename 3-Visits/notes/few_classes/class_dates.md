# Assigning dates to tasks of the same deadline in 3-Visits

Fix a positive integer deadline $d$ and the set of $3m$ distinct positive integer dates $S$ already assigned to this class. The three dates of a task, $a<b<c$, must satisfy

$$
a\le d,\qquad b-a\le d,\qquad c-b\le d.
$$

## A greedy theorem for the latest date

Put $t=\max S$. Among all legal triples $(a,b,t)$, maximize $b$ first, then $a$. Delete the three dates and repeat. If no candidate triple exists at some step, declare infeasibility.

**Theorem.** The algorithm succeeds exactly when $S$ can be partitioned into $m$ legal triples. It also returns such a partition.

For example, take $d=3$ and $S=\{1,2,3,4,5,8\}$. Alternating dates between the two tasks gives $(1,3,5)$ and $(2,4,8)$, with $8-4=4$. The greedy algorithm pairs day 8 with day 5 as the middle visit and day 2 as the first visit. The remaining triple $(1,3,4)$ is legal too.

### Proof

Suppose a legal partition exists. Sort the first, middle and last visits separately in increasing order, and match the dates of equal rank across the three columns into tasks. This partition is still legal. Indeed, if two original columns satisfy $x_i+1\le y_i\le x_i+d$ row by row, then their dates of rank $j$ satisfy $x_{(j)}+1\le y_{(j)}\le x_{(j)}+d$ because coordinatewise inequalities preserve the order of the corresponding order statistics. The first-visit bound is also preserved.

Thus the triple containing $t$, say $(a,b,t)$, contains the greatest date in each column. Write the greedy choice as $(a',b',t)$. Then $b'\ge b$ and $a'\ge a$. For the latter inequality, if $b'-a\le d$, the old date $a$ is still a candidate first visit. Otherwise every candidate first visit is at least $b'-d>a$.

If $b'>b$, then $b'$ must be the last visit of another triple $Q=(x,y,b')$ since every first visit is at most $a$ and every middle visit is at most $b$. Exchange the last date of $Q$, namely $b'$, with the target's $b$. The resulting $Q=(x,y,b)$ is legal since $y<b<b'\le y+d$. Temporarily write the target triple as $(a,b',t)$. The next step installs its selected first visit. If $b'=b$, go directly to that step.

If $a'=a$, the exchange is complete. Otherwise $a'>a$ and it cannot be the first visit of another triple. Consider the triple containing it in the adjusted partition.

1. **$a'$ is a final visit.** All dates in its triple lie in $[1,d]$ since $a'\le d$. Replace $a'$ by $a$ and sort again to obtain a legal triple. This includes $a'=b$, where the old middle visit $b$ is now the final visit of the adjusted $Q$.
2. **$a'$ is the middle visit of $R=(u,a',c)$ and $c\le a+d$.** Replace that triple by $(u,a,c)$. This is legal since $u<a<a'<c$, $a\le d$ and $c-a\le d$.
3. **$a'$ is the middle visit of $R=(u,a',c)$ and $c>a+d$.** Then $c>b$ because originally $b\le a+d$. Also $a'<c<t$, $c-a'\le d$ and $t-c<t-b\le d$, so $(a',c,t)$ was a candidate. Maximality of the selected middle visit implies $c\le b'$. The dates are distinct and the target already uses $b'$, hence $b<c<b'$. Thus the preceding step did adjust $Q$, and the last date of $Q$, namely $b$, differs from the last date of $R$, namely $c$. Replace the two triples by $(x,y,c)$ and $(u,a,b)$. The former satisfies $y<b<c<b'\le y+d$, and the latter satisfies $u<a<b\le a+d$ and $a\le d$, so both are legal.

In each case we use precisely the original dates and transform the target into $(a',b',t)$. The remaining dates still have a legal partition, so induction on $m$ proves the claim. The converse follows because every chosen triple is legal. The empty set corresponds to zero tasks.

### Cost of finding a candidate

Temporarily remove $t$. Let $p$ be the largest remaining date at most $d$. If $p$ does not exist, no first visit is legal. For a middle visit greater than $p$, say $b$, a legal first visit exists exactly when $b\le p+d$, and then $p$ is the largest one. Find the largest remaining date at most $p+d$ and call it $v$.

- If $v>p$ and $v\ge t-d$, choose $(p,v,t)$.
- Otherwise every candidate middle visit is at most $p$. If $p\ge t-d$ and $p$ has predecessor $u$, choose $(u,p,t)$. All other cases are infeasible.

Maintain dates in a balanced search tree with predecessor queries. Each round uses a constant number of queries and deletions. Including construction of the tree, the time is $O(m\log(m+1))$ and space $O(m)$.

## The first two intervals of length $d$

When all dates are at most $2d$, a sorted condition suffices. Write $E=S\cap[1,d]$ and $M=S\cap[d+1,2d]$ and put $r=\lceil|M|/2\rceil$. Write the largest $r$ dates of $E$ in increasing order as $e_1,\ldots,e_r$, and the smallest $r$ dates of $M$ in increasing order as $d+z_1,\ldots,d+z_r$.

**Corollary.** The set $S$ is feasible exactly when $|E|\ge r$ and every $j$ satisfies $e_j\ge z_j$.

For necessity, each task uses at most two dates in $M$, so at least $r$ tasks cross from $E$ to $M$. Choose any $r$ of them and take, for each, the last date before it enters $M$ that lies in $E$. That date must be at least the task's first date in $M$ minus $d$. Compare order statistics in these $r$ inequalities. Replacing the left side with the largest $r$ dates in $E$ and the right side with the smallest $r$ dates in $M$ gives the condition.

Conversely, match each $d+z_j$ with $e_j$. The remaining $\lfloor |M|/2\rfloor$ dates in $M$ are larger. Put each into a different pair to obtain legal triples, since two dates in $M$ differ by less than $d$. If $|M|$ is odd, one pair still lacks a date. Add any remaining $E$ date and sort the two $E$ dates. There must be a spare $E$ date since $|E|-r\equiv1\pmod 3$ and $|E|\ge r$. The remaining $E$ dates have count divisible by three and can be grouped arbitrarily.

For general $S$ any date above $3d$ immediately gives infeasibility. Otherwise each final visit beyond $2d$, on date $t$, requires a first visit in $E$ and a middle visit in $M$. Handle these final visits one at a time by the greedy theorem and apply the corollary to the remaining dates.

## Exact counts for three intervals

The greedy theorem recovers the triples. To characterize feasible date sets alone we can eliminate all variables selecting first, middle and last visits. Suppose $S\subseteq[1,3d]$. Translate the dates of each interval back into $[1,d]$, obtaining the three residue sets

$$
E=\{x:x\in S,\ 1\le x\le d\},\qquad
M=\{x:d+x\in S,\ 1\le x\le d\},\qquad
L=\{x:2d+x\in S,\ 1\le x\le d\}.
$$

Write $A_{\ge z}=|A\cap[z,d]|$, $A_{<z}=|A\cap[1,z)|$ and $A_{[v,z)}=|A\cap[v,z)|$. Put $s=|M|$ and $\ell=|L|$.

**Theorem.** Suppose $|S|=3m$. Then $S$ is feasible exactly when both families of inequalities below hold.

$$
2(E_{\ge z}+M_{<z}) \ \ge\ s+\ell
\qquad (1\le z\le d+1). \tag{1}
$$

$$
E_{\ge z}+M_{[v,z)} \ \ge\ L_{\ge v}
\qquad (1\le v\le z\le d+1). \tag{2}
$$

In the first family the parenthesized quantity on the left counts the dates assigned to the class in the original calendar window $[z,z+d-1]$. The second expresses that each third-interval date $2d+x$ needs a distinct chain $(e,d+y,2d+x)$ with $e\ge y\ge x$.

Both families can be written using only windows of length $d$. Put $W(u)=|S\cap[u+1,u+d]|$. Since $|S|=3m$, the equivalent conditions are

$$
\begin{aligned}
W(0)+2W(j) &\ge 3m && (0\le j\le d),\\
W(0)+W(j)+W(d+i)&\ge 3m && (0\le i\le j\le d).
\end{aligned}
$$

The first uses $W(0)=|E|$ and $W(j)=E_{\ge j+1}+M_{<j+1}$. In the second, subtracting $3m$ from the left yields exactly $E_{\ge j+1}+M_{[i+1,j+1)}-L_{\ge i+1}$. Given window counts, scan in increasing $j$ and maintain $\min_{0\le i\le j}W(d+i)$ to check every window inequality in time $O(d)$.

**Necessity.** The chains for the third interval already consume $\ell$ dates of the second interval. The remaining $s-\ell$ second-interval dates require at least one task per two dates. Hence at least $w=\ell+\lceil(s-\ell)/2\rceil=\lceil(s+\ell)/2\rceil$ distinct tasks cross from the first to the second interval. For each crossing, if the second residue is below $z$, count it in $M_{<z}$. Otherwise it requires a first-interval date at least $z$, counted in $E_{\ge z}$. These dates are distinct, giving (1). For chains with last residue at least $v$, those with middle residue below $z$ count in $M_{[v,z)}$. Each other chain uses a first-interval date at least $z$, giving (2).

**Sufficiency.** First match each residue in $L$ with a distinct no-earlier residue in $M$. Scan residues $p=1,\ldots,d$. If $p\in L$, add it to a queue. If $p\in M$ and the queue is nonempty, match it to the first entry. Let $q_p$ count entries waiting after residue $p$. From $q_0=0$ and

$$
q_p=\max\bigl(0,q_{p-1}+\mathbf 1_{p\in L}-\mathbf 1_{p\in M}\bigr)
$$

induction gives $q_{z-1}=\max_{1\le v\le z}(L_{[v,z)}-M_{[v,z)})$. Inequality (2) at $z=d+1$ implies $q_d=0$, so all $\ell$ third-interval dates have middle visits. Denote the chosen $M$ residues by $Y$. The number still needing matches from $z$ onward is $q_{z-1}+L_{\ge z}$, so (2) gives

$$
Y_{\ge z}=\max_{1\le v\le z}(L_{\ge v}-M_{[v,z)})\ \le\ E_{\ge z}.
$$

Now $s\ge\ell$. From $M\setminus Y$ take the smallest $r=\lceil(s-\ell)/2\rceil$ residues as $B$. Matching every residue in $Y\cup B$ to a distinct no-smaller $E$ date requires precisely that for every $z$ we have $(Y\cup B)_{\ge z}\le E_{\ge z}$. This criterion follows by sorting $Y\cup B$ and the same number of largest $E$ dates and comparing them coordinatewise. Since $B$ was taken from the lower end,

$$
(Y\cup B)_{\ge z}
=Y_{\ge z}+\max(0,r-(M_{<z}-Y_{<z}))
=\max(Y_{\ge z},\,r+\ell-M_{<z}).
$$

The bound on the first term was just proved. The second is also at most $E_{\ge z}$ since (1) and integrality give $E_{\ge z}+M_{<z}\ge\lceil(s+\ell)/2\rceil=r+\ell$. After assigning these $E$ dates, the triples corresponding to $Y$ are complete. All remaining second-interval dates exceed every residue in $B$. Add them to distinct pairs corresponding to $B$. If $s-\ell$ is odd, fill the one incomplete pair with any remaining $E$ date and sort its first two dates. The number of remaining $E$ dates is congruent to the number of vacancies modulo three, and at most one vacancy remains, so there are enough. Group the rest of the first interval arbitrarily.

## Consequences for multiple deadline classes

For the classes with multiplicities $m_j$ and deadlines $d_j$, the full 3-Visits problem is equivalent to partitioning the dates $1,\ldots,3n$ into sets of size $3m_j$, denoted $S_j$, such that each $S_j$ passes this page's criterion. A complete schedule gives such a partition. Conversely, run the greedy algorithm independently on each class and label the resulting triples with its task IDs to recover a schedule. For [two deadline classes](two_classes.md) one can eliminate the date sets entirely, even above density one. Existence of a simultaneous date partition under the density hypothesis for arbitrary numbers of classes remains to be proved.

Specifically, let $x_{j,t}\in\{0,1\}$ indicate assignment of day $t$ to class $j$. Require $\sum_jx_{j,t}=1$ for each column and $\sum_t x_{j,t}=3m_j$ for each class, and when $t>3d_j$ set $x_{j,t}=0$. Add (1) and (2) for each class, replacing every count with the sum of $x_{j,t}$ over the corresponding dates. This is an exact integer program indexed only by dates and deadline classes. Even when $d_j>3n$, the nonzero counts change only at dates actually present. Exactness proves equivalence of integer solutions and schedules. The density-one conjecture still requires existence of an integer solution under its hypotheses.

Extend the calendar to $1,\ldots,3\max_j d_j$ and replace the daily constraint by $\sum_jx_{j,t}\le1$ to allow idle days. The integer models are equivalent since deleting idle days only advances first visits and shortens gaps. On this longer calendar, if $\sum_jm_j/d_j\le1$, take the fractional solution $x_{j,t}=m_j/d_j$ for $1\le t\le 3d_j$ and zero elsewhere. Every tested window of length $d_j$ has mass exactly $m_j$, so both window inequalities hold with equality.

Strengthening rounding to require $W(u)\ge m_j$ separately for every window loses density-one instances. For example, deadlines $(3,4,4,6)$ have schedule `AABCADBCBCDD`. The stronger condition forces each class to receive exactly $m_j$ dates in each of its first three intervals, since the three disjoint windows each need $m_j$ and only $3m_j$ dates are available. Its window conditions then amount to triples of the form $(a,d+b,2d+c)$ with $d\ge a\ge b\ge c\ge1$ for every task. Match dates of the same class by rank within each interval.

The following ten triples for $A$ verify infeasibility of the stronger condition. Fix the dates of $A$. Among the $\binom{6}{3}=20$ triples of this form for deadline four choose any two disjoint triples avoiding $A$ as tasks $B,C$. Find $u\in[1,6]$ and $v\in[7,12]$ among the remaining dates. The table gives the minimum over all $B,C,u,v$ of $v-u$.

| Three dates of $A$ | Minimum attainable $v-u$ |
| --- | --- |
| $(1,4,7),(2,4,7),(3,4,7),(3,6,9)$ | No candidate pair |
| $(2,5,7),(2,5,8),(3,5,7),(3,5,8),(3,6,7),(3,6,8)$ | $8$ |

Deadline six requires $v-u\le6$. Thus even with idle days the ideal count cannot hold separately in every window. The exact conditions allow extra visits in the first window to compensate for deficits elsewhere.

The window relaxation of even one deadline class can have nonintegral vertices. Take $m=1,d=2$ and assign days 1 through 6 the values $x=(1,1,1/2,0,1/2,0)$. The window counts $W(0),\ldots,W(4)$ are $2,3/2,1/2,1/2,1/2$ respectively, satisfying all window inequalities and the total. Yet every legal integer solution satisfies $x_1+x_2+x_5\le2$ because visiting dates $(1,2,5)$ in order gives a gap of three. The fractional point has left-hand side $5/2$, putting it outside the convex hull of integer solutions. For the unit-density question the special structure of the uniform fractional solution above may still yield an integer solution.

**Finite verification.** For each $1\le d\le7$ enumerate subsets of $[1,3d]$ with size divisible by three. An independent subset dynamic program tries deleting each legal triple containing the greatest date and declares success if any remainder is feasible. Of 798,914 pairs $(d,S)$ (including the empty set for each $d$), 122,810 were feasible. Predecessor-query greedy, handling $t>2d$ first followed by the two-interval sorting test, and checking (1) and (2) together all agreed with dynamic programming throughout.

The source reproduces the comparison of window counts, lexicographic greedy and subset dynamic programming. Run `c++ -std=c++20 -O2 scripts/anchors/check_class_dates.cpp -o /tmp/check_class_dates && /tmp/check_class_dates`. [Checker](../../scripts/few_classes/check_class_dates.cpp)
