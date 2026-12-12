# Scaling deadlines and multiplicities together, and retiring one class early

## All sufficiently large integer dilations of a fixed instance are schedulable

Let class $i$ consist of $m_i>0$ tasks with deadline $d_i$ and assume $\sum_i m_i/d_i\le1$. For every sufficiently large **integer** $k$, replace each deadline by $kd_i$ and each multiplicity by $km_i$. Each task can then be assigned an infinite arithmetic progression of dates with its deadline as common difference, with all progressions pairwise disjoint. Keep each task's first three visits and delete idle days to obtain a 3-Visits schedule. The original instance need not itself have an infinite schedule.

First assume density exactly one. For each prime $p$ occurring in a deadline, let $s_p$ count deadline classes divisible by $p$ and put

$$
H=\sum_{p}(s_p-1).
$$

Every dilation factor satisfying the following bound is schedulable.

$$
k\ \ge\ \max\!\left(1,\left\lceil H\max_i\frac{d_i}{m_i}\right\rceil\right).
$$

### Assigning tasks by date modulo $k$

Split the calendar into $k$ subsequences, the one indexed $h$ being $h,h+k,h+2k,\ldots$ for $1\le h\le k$. Assigning a task one residue modulo $d_i$ within a subsequence gives it period $kd_i$ on the original calendar and a first visit within $kd_i$ days.

We prove a slightly stronger statement. Given base deadlines $d_i$ and task counts $N_i\ge H d_i$, if $L=\sum_iN_i/d_i$ is a positive integer, the tasks fit in exactly $L$ such subsequences. Each uses one or two deadline classes, and each task has period $d_i$ within its subsequence. Taking $N_i=km_i$ proves the theorem.

A dedicated subsequence for class $i$ holds $d_i$ tasks. If $q$ is a common divisor of $d_i,d_j$, the residues modulo $q$ of one subsequence can also be split in two. Give any $c$ residues to class $i$ and the others to class $j$. Class $i$ then receives $c\,d_i/q$ residues modulo $d_i$, one per task. Likewise class $j$ receives $(q-c)d_j/q$ residues modulo $d_j$. Together these cover the whole subsequence, with density shares $c/q$ and $1-c/q$.

It suffices to use a few two-class subsequences first so each remaining class count is divisible by $d_i$.

1. Decompose each $N_i/d_i$ modulo one into components $\theta_{ip}\in[0,1)$ with prime-power denominators. Specifically, if $q=p^a$ is the largest power dividing $d_i$ of the prime $p$, take $\theta_{ip}=c/q$ with $c\equiv N_i(d_i/q)^{-1}\pmod q$ and $0\le c<q$. Then $N_i-\sum_{p\mid d_i}d_i\theta_{ip}$ is divisible by each $p^a$ and hence by $d_i$. The decomposition over distinct primes is unique modulo one. After clearing denominators, reduction modulo each prime power recovers its component.
2. For each prime $p$ choose a class with maximal $p$-adic exponent, say $j$. For every other nonzero component $\theta_{ip}=c/q>0$ belonging to class $i$, use one two-class subsequence, giving $i$ the share $c/q$ and $j$ the share $1-c/q$. Since $q\mid d_j$ the preceding construction applies. As $\sum_i N_i/d_i$ is an integer, uniqueness of the decomposition implies $\sum_i\theta_{ip}\equiv0\pmod1$. The total share received by class $j$ is therefore also congruent modulo one to $\theta_{jp}$.
3. This uses at most $H$ two-class subsequences. Each takes fewer tasks from each participating class $i$ than its deadline $d_i$, so the budget $N_i\ge H d_i$ suffices. Since the allocated share agrees modulo one with $N_i/d_i$, the remaining multiplicity is a nonnegative multiple of $d_i$ and fits in dedicated single-class subsequences. Each subsequence has density one, so exactly $L$ are used.

If the original density is $\rho<1$, add an auxiliary class of deadline $D=\operatorname{lcm}_i d_i$ and multiplicity $D(1-\rho)$ to reach density one, merging if that deadline already occurs. Apply the theorem to the augmented instance and leave the auxiliary dates idle. The genuine tasks retain their assigned progressions. Keep their first three visits and delete idle days to obtain a contiguous finite schedule.

**Example.** The dilations of $(2,3,6)$ have infinite schedules for all $k\ge2$. For $k=2$ choose base task-count vectors $(2,0,0)$ and $(0,2,2)$ in the two subsequences. For $k=3$ use $(0,3,0)$, $(1,0,3)$ and $(2,0,0)$. Each triple gives the counts of the three classes in its subsequence, which has density one. Any $k\ge2$ can be written $2u+3v$, so take the corresponding numbers of copies of these two allocations.

## Fixing one deadline class and releasing dates after its third visits

Choose a class of deadline $a$ and multiplicity $m\le a$. During the first $3a$ days, whenever

$$
\left\lfloor tm/a\right\rfloor-\left\lfloor(t-1)m/a\right\rfloor=1
$$

holds, occupy day $t$. This pattern repeats every $a$ days with exactly $m$ selected residues, each assigned to a distinct task. The class retires by day $3a$. For each other task of original deadline $e$ set

$$
g(e)=\max\!\left(\left\lfloor(1-m/a)e\right\rfloor,\ e-3m\right).
$$

**Lemma.** If replacing all other deadlines by $g(e)$ gives a 3-Visits schedule, the original instance is schedulable.

In any $e$ consecutive days the chosen class occupies at most $\lceil em/a\rceil$ dates because the difference of the endpoint floors is at most this value, and truncating reservations after day $3a$ can only decrease occupancy. Only $3m$ dates in total are used. Every window of length $e$ on the original calendar thus contains at least $g(e)$ free days. Place the remaining schedule in order on these days. First visits and return gaps then meet the original deadlines. This includes windows beginning on day one.

### A three-deadline family with a coprime pair

For any positive integer $t$ use the following table.

| Class | Deadline | Multiplicity |
| --- | ---: | ---: |
| $A$ | $8t$ | $4t$ |
| $B$ | $12t+1$ | $3t$ |
| $C$ | $24t+2$ | $6t+1$ |

Total density is $1/2+(6t+1+6t)/(24t+2)=1$. Reserve for $A$ the even days of the first $24t$ days. On the remaining dates the two tightened deadlines are

$$
g(12t+1)=6t,\qquad g(24t+2)=12t+2.
$$

The last equality uses the fact that only $12t$ days in total are occupied before retirement. Alternate the free dates between classes $B,C$ and cycle through the tasks of each class. Each $B$ task is visited every $6t$ free days, and each $C$ task every $12t+2$ free days. Retain the first three visits to obtain the schedule.

At the same time $\gcd(8t,12t+1)=1$, and this family has no **infinite** pinwheel schedule. An infinite schedule would yield a repeatable cycle among the finitely many states recording time since each task's last visit. Each task's cycle frequency is at least its reciprocal deadline. Total density one forces equality for each task, so every cyclic gap equals its deadline exactly. Choose any task of class $A$ and any task of class $B$. The Chinese remainder theorem forces their two residue classes to intersect, causing a date conflict. Thus the three-visit construction uses retirement after three visits. The common divisor of the deadlines also rules out this family arising as integer dilations of a smaller instance.

**Verification.** For up to four distinct base deadlines from $2,\ldots,9$, enumerate all vectors satisfying $0\le r_i<d_i$ with integral $\sum_i r_i/d_i$ and take $N_i=H d_i+r_i$. For all 631 vectors the check verifies exact daily coverage by two-class subsequences over a common period, the final total and all class multiplicities. For the three-deadline family it generates schedules day by day for $t=1,\ldots,50,101,521$ and checks each first visit and gap. Run [check_dilations.py](../../scripts/counterexamples/check_dilations.py) to reproduce the checks.
