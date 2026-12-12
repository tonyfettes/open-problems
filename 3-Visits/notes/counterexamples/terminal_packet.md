# Reserving visits on consecutive days at the end

Assign each task $i$ a visit index $p_i\in\{1,2,3\}$. On each of the last $K$ consecutive days we want to place visit $p_i$ of a different task, while assigning distinct days to all their other visits as well. The construction may select from all tasks, so any group may be small or empty. The [schedule for three perturbed deadline groups](../harmonic/fully_perturbed_tiers.md) uses this reservation idea, with a simpler direct count when both extreme groups are large.

## Terminal reservation lemma

Let $n$ tasks have positive integer deadlines $d_i$ and density $\rho=\sum_i 1/d_i\le1$. Write

$$
T=\sum_i p_i,\qquad Y_i=p_i d_i,\qquad M=\max_i Y_i.
$$

Choose any $1\le K\le n$. Sort the **tasks** by decreasing $Y_i$ and let $Y_{(K)}$ be the $K$-th value. Each task appears just once in this ordering. Set

$$
\theta=\min(T,Y_{(K)}),\qquad \ell=T-\theta.
$$

If $\theta>3(M-\theta)+9K$, choose the first $K$ tasks so that their visits of index $p_i$ occupy exactly $T-K+1,\ldots,T$. All $3K$ visits of these $K$ tasks use distinct positive integer dates. Each first visit is by $d_i$ and each return gap at most $d_i$. The conclusion reserves dates throughout the calendar for the selected tasks. Other tasks still need their own schedule.

### Which tasks take the last days

If $\ell>0$, at least $\ell$ tasks satisfy $Y_i\ge T+2\ell=\theta+3\ell$. Indeed $\theta=Y_{(K)}$, so at most $K-1$ tasks have $Y_i>\theta$. By the density condition,

$$
\ell\le T-\theta\rho=\sum_i p_i\left(1-\frac{\theta}{Y_i}\right).
$$

Discard nonpositive terms. Suppose fewer than $\ell$ tasks satisfy $Y_i\ge\theta+3\ell$. Each corresponding positive term is at most $3(M-\theta)/\theta$. Of the other positive terms there are at most $K-1$ and each is smaller than $9\ell/\theta$. The right side is therefore at most

$$
\ell\,\frac{3(M-\theta)+9K}{\theta}<\ell,
$$

a contradiction. Thus $\ell<K$ and all $\ell$ required tasks can be taken from the first $K$ positions. Give them $\theta+1,\ldots,T$ and the other selected tasks $T-K+1,\ldots,\theta$. If $\ell=0$, assign the $K$ selected tasks arbitrarily to the terminal segment.

### Placing all three visits

Let $D_p=\lceil\theta/p\rceil$. If task $i$ is assigned day $t$, write $p=p_i$ and use the dates

$$
t+(r-p)D_p,\qquad r=1,2,3
$$

for its three visits. All selected tasks satisfy $p d_i\ge\theta$, so $D_p\le d_i$. When $t\le\theta$, we have $d_i+(p-1)D_p\ge\theta\ge t$. When $t>\theta$ the selected tasks also satisfy $p d_i\ge\theta+3\ell$, so

$$
d_i+(p-1)D_p\ge\frac{\theta+3\ell}{p}+(p-1)\frac{\theta}{p}
=\theta+\frac{3\ell}{p}\ge T\ge t.
$$

In both cases the first visit is by $d_i$. Even the earliest date is at least $T-K+1-2D_3\ge\theta/3-K-1/3>0$, using the hypothesis $\theta>9K$.

Translating the terminal segment puts the dates for the three task types in the following intervals. Each table entry gives the translation in days.

| Visit placed in terminal segment | First visit | Second visit | Third visit |
| --- | ---: | ---: | ---: |
| $p=3$ | $-2D_3$ | $-D_3$ | $0$ |
| $p=2$ | $-D_2$ | $0$ | $D_2$ |
| $p=1$ | $0$ | $D_1$ | $2D_1$ |

The distinct translations in order are $-2D_3,-D_2,-D_3,0,D_2,D_1,2D_1$, with consecutive differences at least $\lfloor\theta/6\rfloor\ge K$. For the two closest differences use $2D_3-D_2\ge\theta/6-1/2$ and $D_2-D_3\ge\theta/6-2/3$ and integrality. Each interval has length $K$, so different translations give disjoint intervals. Within one translation the original assigned days $t$ are distinct, hence remain distinct. This includes the zero translation shared by all three groups.

## Consequence for three perturbed deadline groups

Let $w\ge1$ be integral. Suppose the three groups have deadlines in the $\pm w$ bands around $2g,3g,6g$ and use $p=3,2,1$ respectively. In the range $T\ge6g-3w$, if $g\ge13w$ the lemma applies for every $1\le K\le\min(n,6w)$ without requiring a particular multiplicity in any group. Indeed all $Y_i$ belong to $[6g-3w,6g+3w]$, hence $\theta\ge6g-3w\ge75w$ and $3(M-\theta)+9K\le72w$.

Checking only that each task individually can reach its assigned day may miss collisions. For example let $h\ge6$ and assign six tasks to make their third visits on $3h-2,\ldots,3h+3$. The first three have deadline $h$, the last three deadline $h+1$. Each satisfies $3d_i\ge t_i$ and the density is at most one. Yet all six first visits must fall in just four days $[h-2,h+1]$. Even reordering the terminal days still leaves the last three days available only to deadline-$h+1$ tasks. The lemma's density count and selection by $Y_i$ together permit common gaps within each group.
