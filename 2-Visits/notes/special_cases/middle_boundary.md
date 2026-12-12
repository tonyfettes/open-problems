# Scheduling four deadlines with at most three spare rows at the middle boundary

Let the four deadlines be $a<b<c<d$, with multiplicities $x,y,z,w$ and total task count $n=x+y+z+w$. Denote the sorted task deadlines by $s_i$. Compute the canonical reserved days by the backward recurrence $p_i=\min(s_i,p_{i+1}-1)$ from $p_{n+1}=2n+1$. Write $Q=x+y$. The number of surplus reserved days at the second deadline is

$$
k=|\{i:p_i\le b\}|-Q.
$$

**Theorem.** If the density satisfies $\rho=x/a+y/b+z/c+w/d\le1$ and $k\le3$, an integral schedule exists. Since $p_i\le s_i$, we always have $k\ge0$. The surplus at the third deadline is unrestricted.

An exact boundary ($k=0$) splits directly into blocks. There is also a proof for $k=1$ using three-level rounding. The construction below handles $k=1,2,3$ together. It schedules all long-deadline tasks on early rows as if they had deadline $b$. Once the dates are paired, we can decide which early rows receive $c$ and which receive $d$. [Earlier block and one-surplus proofs](../rounding/fractional_start.md#4-choosing-a-starting-point-by-deadline-blocks)

## 1. Scheduling consecutive reserved days

First apply the existing reductions for four deadlines. If $d\ge2n$, schedule the first three classes, then place both rounds of visits to the longest class on the last $2w$ days. If the number of eligible reserved days at any nonfinal deadline equals the cumulative multiplicity, split there into two blocks with at most three distinct deadlines each. Henceforth suppose $n<d<2n$ and there is no exact boundary. Density ensures $d>n$. A gap between consecutive reserved days would force the preceding row to equal its task's deadline, creating an exact boundary. Thus write $h=d-n$. The reserved days are $h+1,\ldots,d$ and the slots are $1,\ldots,h$ and $d+1,\ldots,2n$. Here $Q=b-h-k$. If $x\le h$ or $a\ge n-h$, pair the earliest $x$ rows with the earliest $x$ slots in order and give them all to the shortest class. The three-level rounding theorem handles the other three classes. [Shortest-class reduction](../rounding/fractional_start.md#5-the-shortest-class-with-four-deadlines)

The remaining case has $x>h$ and $a<n-h$. Set

$$
N=n-h,\qquad X=x-h,\qquad \alpha=N-a,\qquad
\beta=b-N,\qquad U=a-h-x .
$$

**Sufficient condition for rotation.** If $\beta>0$ and

$$
\alpha\left\lceil X/\beta\right\rceil\le U, \tag{1}
$$

then there is an explicit integral schedule. The condition itself allows arbitrary $k$ and any number of distinct deadlines after $b$.

First pair the earliest $h$ reserved days with $1,\ldots,h$ in order and give them all to the shortest tasks. These pairs are legal since $h<x$ and $p_x=h+x\le a$. Write the remaining $N$ rows and $N$ columns as $p=2h+i$ and $t=d+j$, where $1\le i,j\le N$. The gap of the ordered pair $j=i$ equals $N$. An edge can serve deadline $s$ exactly when $p\le s$ and $N+j-i\le s$.

Divide the remaining $X$ shortest tasks into $\lceil X/\beta\rceil$ groups of size $v\le\beta$ each. Starting at the first row and column, take the next $\alpha+v$ consecutive rows and corresponding columns for each group. Match the first $\alpha$ rows to columns $v$ positions later and the last $v$ rows to columns $\alpha$ positions earlier. Each column is used exactly once. The former pairs have gap $N+v\le b$ and the latter have gap exactly $N-\alpha=a$. Give the shortest tasks to these $v$ rows. By (1), the last reserved day among the groups satisfies

$$
2h+X+\alpha\lceil X/\beta\rceil\le a
$$

so the rows of each group also satisfy the reserved-day bound. Pair all remaining rows in order.

It remains to allocate the other tasks. The rotation has designated exactly $x$ rows for $a$, all no later than $a$. On the remaining rows in $p\le b$, each edge has gap at most $b$. Place the $y$ tasks with deadline $b$ and the $k$ smallest later-deadline tasks on those rows in order. The remaining rows all satisfy $p>b$. Keep the labels $s_i$ at the same positions in the sorted deadline list. They satisfy $p_i\le s_i$ and the ordered pairs have gap $N<b$. Together these two parts use every class in full.

## 2. Why density suffices for the rotations

Let $L=2a-d$ and $C=d-b$. Relax all deadlines other than $a$ to $d$. From $x/a+(n-x)/d\le1$ we obtain

$$
X(d-a)\le hL,\qquad d-a=2h+\alpha.
$$

Since $X,\alpha\ge1$, we have $L\ge3$. We will also use $N=2h+2\alpha+L$ and $\beta=2h-C$.

**First prove $b\ge n$.** Relax the final two classes to $d$ and simplify using $Q=b-h-k$ to obtain

$$
bd(\rho-1)\ \ge\ \frac{xd}{a}(b-a)+Q(n-b)-h(h+k). \tag{2}
$$

Suppose $T=n-b\ge1$. By $xd/a\ge h+1$ and $k\le3$ the right-hand side is at least

$$
(h+1)(n-a)-h(h+3)+T(Q-h-1)
= h(\alpha-2)+\alpha+T(Q-h-1).
$$

Here $Q\ge h+2$, so the right-hand side is positive when $\alpha\ge2$. If $\alpha=1$, then $b>a$ gives $1\le T\le h$, and

$$
Q-h-1=h+L+1-k-T\ge h+1-T .
$$

Hence $T(Q-h-1)\ge T(h+1-T)\ge h$, where the last inequality is equivalent to $(T-1)(h-T)\ge0$. The right-hand side is at least $1$. Both cases contradict $\rho\le1$. Thus $C\le h$ and $\beta\ge h>0$.

**Next show that every group fits.** Use $n-Q=C+k$ to rewrite the density bound with the last two classes relaxed to $d$, obtaining

$$
x(\alpha+\beta)\le a(\beta-h)+(a/d)C(C+k).
$$

Substituting $U=a-h-x$ and $X=x-h$ gives

$$
\begin{aligned}
\beta U-X\alpha
&\ge h(N-\beta)-(a/d)C(C+k),\\
\beta U-X\alpha-\beta(\alpha-1)
&\ge hL+\beta+C(\alpha+h)-(a/d)C(C+k).
\end{aligned}
$$

Since $a/d<1$, $C\le h$, $k\le3$, and $\alpha\ge1$, the last line is strictly greater than
$hL+\beta+C(\alpha+h-C-k)\ge hL+\beta-2C>0$. The remainder upon dividing $U$ by $\alpha$ is at most $\alpha-1$, so

$$
\beta\alpha\lfloor U/\alpha\rfloor\ge\beta(U-\alpha+1)\ge X\alpha .
$$

or $\lfloor U/\alpha\rfloor\ge\lceil X/\beta\rceil$, establishing (1).

## 3. How to distribute two surplus rows at the middle boundary

Take deadlines $(35,40,41,42)$ with multiplicities $(8,27,2,2)$. We have $n=39$ and $\rho=34439/34440$. The reserved-day surpluses at deadlines 40 and 41 are 2 and 1 respectively. Only reserved days 41 and 42 lie after deadline 40, and day 42 cannot serve deadline 41. Thus at least one deadline-41 task must use an early row.

In the construction $h=3,N=36,X=5,\alpha=1,\beta=4$. First pair days 4, 5, and 6 with 1, 2, and 3. The first rotation pairs reserved days 7 through 11 with slots $47,43,44,45,46$ in order. The second pairs 12 and 13 with $49,48$. Thus the five rows on days 8 through 11 and day 13 all have gap 35. Together with the first three pairs they use all eight shortest tasks. From day 14 onward, pair each row with the day 36 days later. The other 29 rows through day 40 can hold 27 tasks of deadline 40 and two of deadline 41. Days 41 and 42 receive the last two tasks of deadline 42.

There are also instances of density exactly 1 with the same surpluses $(2,1)$ at the second and third boundaries. Deadlines $(62,85,90,93)$ with multiplicities $(18,51,6,4)$ have density $9/31+3/5+1/15+4/93=1$.

When $k=3$, equality in $b=n$ is possible. For example, deadlines $(111,115,117,118)$ with multiplicities $(4,105,1,5)$ give $n=b=115$ and density $11748899/11748906$. Here $h=3$ and one shortest task remains. It only needs to exchange slots with the preceding row. [Task-by-task verification of the schedules above](../../scripts/check_fractional_start.py)

When $k$ is larger, the early block can require gaps exceeding $b$. Take deadlines $(45,48,50,52)$ with multiplicities $(3,16,5,26)$, giving $n=50,h=2,N=b=48,k=27$. After allocating the earliest two pairs to the shortest class, placing another deadline-45 task requires moving at least three columns earlier. If all other early rows use only deadline 48, each can match at most its own column index. Every bijection between a block of rows and the same block of columns satisfies $\sum_i(j_i-i)=0$, so it cannot offset the three-column move. An integral schedule for this instance uses edges of gap 50. [Explicit 10-cycle exchange](../rounding/fractional_start.md#1-maximizing-the-sum-of-cumulative-counts-can-give-a-half-integral-optimum)
