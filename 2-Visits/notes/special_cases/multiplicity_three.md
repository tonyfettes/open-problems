# The density-one theorem when each deadline occurs at most three times

**Theorem.** Let $d_1\le\cdots\le d_n$ be positive integers, with each value occurring at most three times, and suppose $\sum_i1/d_i\le1$. Set $p_{n+1}=2n+1$, compute $p_i=\min(d_i,p_{i+1}-1)$ backward, and list the remaining dates in increasing order as $t_1,\ldots,t_n$. Scheduling task $i$ on $p_i,t_i$ gives a complete schedule. The number of distinct deadlines is unrestricted. We analyze the existing ordered canonical matching construction. [ICALP 2026, Lemmas 42 and 43](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## Three groups of tasks from a failing row

The density gives $d_j\ge j$, hence $p_j\ge j$. If ordered matching fails, then $t_i>p_i+d_i$ for some index. Write $h=p_i-i$, and let $k$ count the reserved days no later than $p_i+d_i$. At most $i-1$ slots are available by that day, so

$$
0\le h\le i-1,\qquad k\ge h+d_i+1>i,\qquad p_k-k\le i-1.
$$

By the backward recurrence, $p_j-j=\min(n,\min_{r\ge j}(d_r-r))$. Let $m$ be the earliest index at which $d_r-r$ attains its minimum on $r\ge i$, and $\ell$ the latest index at which it attains its minimum on $r\ge k$. Both minima are smaller than $n$, and $i\le m\le\ell$. Indeed, if $m\ge k$, it also attains the latter minimum. Thus

$$
d_i\le\min(\ell-h-1,m+h),\qquad d_m=m+h,\qquad d_\ell\le \ell+i-1 .
$$

For $z>0$ integers bounded above by $M$, with each value occurring at most three times, the mean is at most $M-(z-3)/6$. In descending order, the $j$-th value lies at least $\lfloor(j-1)/3\rfloor$ below $M$. Writing $z=3a+r$ shows that these lower bounds sum to $z(z-3)/6+r(3-r)/6$. Thus this group's deadlines contribute density at least $z/(M+1/2-z/6)$.

Set $u=i,\ v=h+1/2,\ w=m,\ L=\ell$, so that $0<v<u\le w\le L$. The sizes and upper bounds on the means of the three groups are given by

$$
(z_1,z_2,z_3)=(u,w-u,L-w),\qquad
(a_1,a_2,a_3)=(\min(L-v,w+v),w+v,L+u).
$$

The actual upper bounds on the means are $a_j-z_j/6$. For the third group we have also discarded half a unit to simplify the formula. Each nonempty group has a positive upper bound, and $a_j$ is positive for an empty group as well. Thus $P_j=6a_j-z_j>0$, and the three groups already contribute density at least $\sum_j 6z_j/P_j$. The next section shows that this quantity strictly exceeds 1, a contradiction.

## A positivity certificate for a cubic polynomial

Clearing the three positive denominators leaves us to prove

$$
K=6(z_1 P_2P_3+z_2 P_1P_3+z_3 P_1P_2)-P_1P_2P_3>0.
$$

In each of the following cases we express $v,u,w,L$ using four nonnegative variables. The third variable is always the strictly positive $B=u-v$.

- If $L-w\ge2v$, set $v=X,\ u=v+B,\ w=u+Z,\ L=w+2v+Y$, giving $a_1=w+v$.
- If $L-w\le2v$, set $Y=(L-w)/2,\ X=v-Y,\ Z=w-u$, giving $a_1=L-v$. Within $jX\le Z\le(j+1)X$ ($j=0,1,2,3$), set $X=P+Q,\ Z=(j+1)P+jQ$, where $P=Z-jX,\ Q=(j+1)X-Z$. Finally, in $Z\ge4X$ set $X=P,\ Z=4P+Q$.

Substitute each of these six linear changes of variables into the expression above and multiply term by term to verify the following table. Each row counts all 20 monomials of a homogeneous cubic in four variables, with missing coefficients counted as zero.

| Region | Minimum coefficient | Positive coefficients | Coefficient of $B^3$ |
|---|---:|---:|---:|
| $L-w\ge2v$ | 0 | 16 | 72 |
| $0\le Z\le X$ | 72 | 20 | 72 |
| $X\le Z\le2X$ | 72 | 20 | 72 |
| $2X\le Z\le3X$ | 72 | 20 | 72 |
| $3X\le Z\le4X$ | 72 | 20 | 72 |
| $4X\le Z$ | 24 | 20 | 72 |

Thus $K\ge72B^3>0$ in every row. This finite certificate is independent of the number of tasks and requires only integer polynomial expansion to verify. [SymPy verification script](../../scripts/check_multiplicity_three.py)

## The same construction can fail at multiplicity four

Take four copies of each of the deadlines $16,20,21,22,23$, with density $105857/106260<1$. The canonical reserved days are $4,\ldots,23$. The fourth task receives the ordered pair $(7,24)$, with gap $17>16$. Simply swapping the reserved days assigned to tasks 4 and 5 gives them $(8,24)$ and $(7,25)$ respectively, while all other ordered pairs remain valid. Thus three is the largest multiplicity that guarantees ordered canonical matching succeeds at density at most 1. Allowing reserved days to be reassigned gives schedules for arbitrary multiplicities. [General density theorem](../../density_one.md)
