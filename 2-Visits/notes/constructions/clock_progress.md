# A single-machine timeline and a construction for minimum deadline at least the task count minus two

Let $d_i$ denote the integer deadlines, listed in increasing order. There are $n$ tasks, $D=d_n$, and $\rho=\sum_i1/d_i\le1$. Compute the canonical reserved days $p_i=\min(d_i,p_{i+1}-1)$ backward from $p_{n+1}=2n+1$. The remaining $n$ slots in order are $t_1,\ldots,t_n$. If $t_i\le p_i+d_i$ holds for each $i$, assigning $p_i,t_i$ to task $i$ gives a valid schedule.

## Maximum deadline $n+1$

**Theorem.** If $D=n+1$, density at most 1 suffices to construct a complete schedule for any number of distinct deadlines.

If every deadline is at least $n$, schedule the same permutation of tasks twice. Henceforth suppose some deadline is less than $n$. For $i<n$, if $d_i\le i$, the first $i$ tasks already exhaust the density, hence $d_i\ge i+1$. The last term is $D=n+1$, so $p_i=i+1$, and the slots are $\{1\}\cup[D+1,2n]$.

As a baseline, assign $D$ to every row. On date $D+v$, where $0\le v\le 2n-D$, the number of rows due is $\max(0,v-1)$ and the number of slots available is $1+v$. There is at least one unit of slack. Changing row $p$ from $D$ to $d_i$ adds demand at exactly the integer coordinates $v\in[p-g_i,p)$, where $g_i=D-d_i$. [Equivalent calendar capacity condition](../rounding/flow_rounding.md#1-when-is-the-calendar-one-slot-short)

Regard all $g_i>0$ as jobs on one machine, with processing times $g_i$ and completion deadlines $d_i$. Density gives

$$
\sum_{i:g_i>0}\frac{g_i}{d_i}=D\rho-n\le1 .
$$

Starting at coordinate 0, schedule these jobs consecutively in increasing order of $d_i$. The completion coordinate $e_j=\sum_{i\le j}g_i$ of job $j$ is at most $d_j$ because $e_j/d_j\le\sum_{i\le j}g_i/d_i\le1$. The first $g_i$ is at least 2, so all completion coordinates are distinct legal reserved days. Assign row $e_j$ to deadline $d_j$ and give all remaining rows $D$. The intervals of additional demand are exactly the consecutive jobs on the machine. They lie in $v\ge0$ and are pairwise disjoint, satisfying the capacity at every date. Matching the rows to slots in increasing order of due date gives a schedule.

## Minimum deadline at least $n-2$

**Theorem.** If $d_1\ge n-2$, then $\rho\le1$ guarantees a complete schedule for any number of distinct deadlines. It suffices to try ordered pairing and use the preceding construction when $D=n+1$.

If $d_1\ge n$, two identical rounds still suffice. Otherwise $D\ge n+1$, since $D\le n$ would exceed the density bound. As in the previous section, each $d_j\ge j+1$, hence $p_i\ge i+1$.

Suppose ordered pairing fails at task $i$. Since $t_i\le n+i$, we obtain

$$
 n+i\ge t_i>p_i+d_i\ge i+1+n-2=n+i-1 .
$$

Hence $t_i=n+i$, $p_i=i+1$, and $d_i=n-2$. There are already $n$ reserved days before $t_i$, so $p_n\le n+i-1<2n$ and hence $p_n=D\le n+i-1$.

Starting at $p_i$, take the longest run of consecutive reserved days to the right and let $l$ be its last index. If $l=n$, then $D=p_n=n+1$. If $l<n$, then $p_{l+1}\ge p_l+2$, and the backward recurrence gives $d_l=p_l=l+1$. Write $m=n-l$. If $m\ge2$, the first $l$ and last $m$ terms give

$$
\rho\ge \frac{l}{l+1}+\frac{m}{n+i-1}>1 .
$$

The final strict inequality follows from $i\le l$ and $m(l+1)-(n+i-1)\ge(m-2)l+1$. Only $m=1$ remains. Then $d_{n-1}=n$, and the first $i$ terms are at most $n-2$, giving

$$
n\rho\ge n-1+\frac{2i}{n-2}+\frac{n}{n+i-1}>n,
$$

since $2i/(n-2)>(i-1)/(n+i-1)$. Here $d_i=n-2$ is positive. Both cases yield contradictions, so ordered pairing always succeeds when $D\ne n+1$.

## A single block of consecutive reserved days of arbitrary length

**Theorem.** If $n<D<2n$ and all canonical reserved days are consecutive, then $\rho\le1$ suffices to construct a complete schedule for any number of distinct deadlines.

Write $h=D-n$. The canonical reserved days are $[h+1,D]$, the slots are $[1,h]\cup[D+1,2n]$, and the $i$-th smallest deadline satisfies $d_i\ge h+i$. If all deadlines equal $D$, the capacity slack at date $u=D+v$ on $h\le u\le2n$ is

$$
h+\min(h,\max(0,v)).
$$

No task is due on date $u<h$. Giving row $p$ deadline $d_i$ adds demand on the integer interval $[p-g_i,p)$, where $g_i=D-d_i$. Sort all tasks by decreasing $g_i$. Take the prefix $1,\ldots,r$ satisfying $g_i>h$ and set

$$
S_i=\sum_{j\le i}g_j,\qquad e_i=\lceil S_i/h\rceil,\qquad
P_i=\max(h+i,e_i).
$$

By $\sum g_j/d_j=D\rho-n\le h$ we have $e_i\le d_i$, hence $P_i\le d_i$. Since each $g_j>h$, the $e_i$ are strictly increasing and $e_i\ge i$. The actual $P_i$ are therefore strictly increasing, with $0\le P_i-e_i\le h$. These are all legal reserved days.

First consider the original intervals $[e_i-g_i,e_i)$ with endpoints $e_i$. If $i>h$, the last $h$ terms sum to at least $h g_i$, so $e_i-e_{i-h}\ge g_i$. Grouping the intervals by index modulo $h$ gives pairwise disjoint intervals in each group. Thus at most $h$ original intervals cover any coordinate.

When shifting the endpoint back from $e_i$ to $P_i$, all additional coordinates lie in $[P_i-h,P_i)$. Place the remaining tasks on the remaining rows in increasing deadline order. Every assigned row meets its task's deadline, since the $r$ previously assigned rows are no later than these tasks' deadlines and the $j$-th task originally had at least $j$ eligible rows. The remaining tasks satisfy $g_j\le h$, and each additional interval is contained in its corresponding $[p-h,p)$. All actual row indices $p$ are distinct and at least $h+1$, so at most $\min(h,\max(0,v))$ of these short intervals cover coordinate $v$. Adding the bound $h$ on overlaps of original intervals gives precisely the capacity slack above. Match rows in final due-date order to the slots to complete the construction.
