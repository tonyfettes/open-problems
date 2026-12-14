# Three rows using cumulative capacities

[Fixed task counts](README.md) · [Earlier narrow band](../single_band/single_cluster_frame.md) · [Construction and checks](../../scripts/fixed_count/check_cumulative_rows.py)

**Theorem.** Suppose $n\ge3$, $d_1\le\cdots\le d_n$ are positive integers
and $\rho=\sum_i1/d_i\le\beta_n=1+2/(n^3-n)$. Put
$$
 U=\max(0,n-d_1),\qquad V=\max(0,d_n-n).
$$
If
$$
 n\ge\max(7U,5V+U), \tag{1}
$$
the instance has a three-visit schedule except for
$E_n=(n-1,n^{n-2},n+1)$. In particular, at density at most one the
whole band
$$
 6n/7\le d_i\le8n/7
$$
works with arbitrary multiplicities. Equivalently the symmetric
sufficient condition is $n\ge7W$ for $W=\max_i|d_i-n|$.

This proof is analytic. It uses the existing
[unit-width boundary results](fixed_count_threshold.md) when
$U\le1$ or $V\le1$. No enumeration is required. A single extremal
deadline may put an instance outside (1).

## 1. Placing moving tasks

The construction finishes $t$ tasks in the first $3t$ days, then
uses three rows of length $m=n-t$. Repeating a task in the same
position in each row gives return gap $m$. Write $b_i=d_i-m$.
A task with $b_i=-q_i<0$ has to move at least $q_i$ positions left
at each transition. A task with $b_i=p_i\ge0$ can move up to $p_i$
positions right. We use the latter tasks as an ordered list of
columns. Insertion after column $e$ means there are exactly $e$
of these tasks before the inserted task. This counts only the
columns, independently of other insertions.

**Insertion lemma.** Let the capacities be nonnegative integers
$p_1\ge\cdots\ge p_M$. Let the demands be positive integers
$Q=q_1\ge\cdots\ge q_r$. Put
$$
 A(v)=\sum_{j=1}^v p_j,\quad S_i=\sum_{j=1}^i q_j,\quad
 \delta=A(2Q-1)-Q+1.
$$
Assume at least $2Q$ capacities are positive. If the available
limits $L_i\in[2Q,M]$ satisfy
$$
 A(L_i)\ge S_i+\delta, \tag{2}
$$
put $e_i=\min\{v:A(v)\ge S_i+\delta\}$. In row $a=0,1,2$ insert
task $i$ after $e_i-aq_i$ columns, resolving ties by increasing $i$.
This gives the required movements, and the first row puts task $i$
in position $e_i+i\le L_i+i$.

**Proof.** We have $e_1\ge2Q$ and $e_1\le\cdots\le e_r$. All three
lists of insertion positions are nonnegative and nondecreasing.
Hence each inserted task moves exactly $q_i$ places per step.

On the first step the tasks crossing column $j$ are those with
$e_i-q_i<j\le e_i$. If there were more than $p_j$, take the
least and greatest such indices $u,v$. Then
$$
 p_j q_v\le S_v-S_u < A(e_v)-A(e_u-1)\le p_j q_v.
$$
Indeed $v-u\ge p_j$, the middle strict inequality follows by
minimality of $e_u$, and $j\le e_u\le e_v<j+q_v$.
The contradiction proves the first-step bounds.

On the second step suppose column $j$ is crossed and let $v$ be the
largest index crossing it. Every such $i$ has
$$
 e_i-q_i\le e_v-q_v<j+q_v,\qquad e_i\ge j+q_i\ge j+q_v .
$$
Thus all these tasks crossed column $j+q_v$ on the first step.
Its capacity is at most $p_j$. This proves the lemma. $\square$

The cumulative construction is related to the
[proportional blocks for two visits](../../../2-Visits/density_one.md#4-blocks-of-length-greater-than-half-their-final-day).
Here the monotonicity of capacities makes **the same order** certify
a second move. The offset $\delta$ ensures the left boundary is
respected even by the first task.

## 2. Retirements and the end of row one

We may take $U,V\ge2$. In particular $n\ge14$. Write $s_i=d_i-n$.
We have $\sum_i s_i\ge1$, since
$$
 \sum_i s_i=n^2(1-\rho)+\sum_i s_i^2/d_i
 \ \ge\ -\frac{2n}{n^2-1}+\frac4{n-2}>0.
$$
If just one task has $s_i>0$, the total $H$ of the absolute negative
offsets is at most $V-1$. Use the increasing columns starting at 1
and then adding those deficits in nonincreasing order in rows of
width $n$. Write $X_1,\ldots,X_b$ for the corresponding short labels
and $Y$ for the unique longer one. On these columns put
$$
 (X_1,X_1,X_2,\ldots,X_b),\quad
 (X_1,X_2,\ldots,X_b,Y),\quad
 (X_2,\ldots,X_b,Y,Y).
$$
All other columns stay fixed. The last chosen column $1+H$ is at
most $V\le d_1$, so first visits and the extra short visit fit.
Each short cross-row gap saves at least its own deficit.
The longer task starts by $n+V$ and returns within $n$.

Hence there are at least two positive offsets. At least three offsets
are nonnegative since otherwise $\sum_i s_i\le2V-(n-2)<0$.
Take the largest $t\ge1$ satisfying
$$
 s_{n+1-j}\ge 2t+1-j\qquad (1\le j\le3t). \tag{3}
$$
The case $t=1$ is possible. We have $2t\le V$ and
$3(t+1)\le n$ by (1). Finish the first $t$ tasks by giving each
three consecutive days in order, all by $3t\le n-U$. Reserve the
last $3t$ labels in sorted order at the end of each of the next
three rows of width $m=n-t$. The $j$-th from last first appears on
day $n+2t+1-j$, as required by (3), and all have deadline at least
$m+1$. The other positions of row one are on days $3t+1,\ldots,m$.

Let $Q=m-d_{t+1}$. If $Q\le0$, identical rows now suffice.
Otherwise $1\le Q\le U-t$. Among the remaining tasks outside the
fixed end, let $r$ have negative $b_i$, with demands
$q_1=Q\ge\cdots\ge q_r>0$. Use the other $M=m-3t-r$ tasks in
nonincreasing capacity order $p_1\ge\cdots\ge p_M\ge0$.
To apply the insertion lemma we need
$$
 L_i=\min(M,m-3t-i-q_i), \tag{4}
$$
since an inserted task first appears on day $3t+e_i+i$.

## 3. A lower bound on available capacity

Put $B=V+t$ and $C=3t+2Q-1$. By maximality in (3), there is some
$0\le h\le3t+2$ with
$$
 s_{n-h}\le2t+1-h.
$$
Consequently at most $h$ offsets $b_i$ exceed $P=3t+1-h$.
In fact $h\le3t$. Otherwise $\sum_i s_i>0$ implies
$$
 n<h+\frac{hV}{h-2t-1}.
$$
For $h=3t+1,t=1$ this upper bound is $4+4V\le5V+2$.
For $h=3t+1,t\ge2$ it is at most $3t+1+7V/2\le5V+1$.
For $h=3t+2$ it is at most $3t+2+3V\le5V+2$.
All contradict (1). Thus $P\ge1$, and the top $3t$ reserved labels
include any exceptions to the cap $P$. When $h>0$ we have $B\ge P$.

We claim
$$
 t(m+P)>CP-Q+h(B-P). \tag{5}
$$
Equivalently $tn>t^2+(C-t-h)P-Q+hB$. The right hand side is
convex in $h$ since $P=3t+1-h$. At $h=0$ dividing by $t$ gives
$$
 t+(2Q+2t-1)(3+1/t)-Q/t
 \le t+6U-2+(U-1)/t\le7U-2.
$$
Here $1\le t\le U-1$ implies $t+(U-1)/t\le U$.
At $h=3t$ the quotient is
$$
 4t+(Q-1)/t-1+3V<5V+U.
$$
This proves (5).

For $b>-m$ define $g(b)=mb/(m+b)$ and let
$$
 Z=\sum_{i>t}g(b_i),\qquad E=h(g(B)-g(P)).
$$
The density bound, and $d_i\le m-Q$ for the $t$ retired labels, give
$$
 Z=m^2\left(1-\sum_{i>t}1/d_i\right)
 \ge\frac{tm^2}{m-Q}-\varepsilon,\qquad
 \varepsilon=\frac{2m^2}{n^3-n}<\frac14.
$$
By (5) this implies
$$
 Z>\frac{m^2(CP-Q)}{(m-Q)(m+P)}+E . \tag{6}
$$
Indeed multiply by $(m-Q)(m+P)/m^2$. The contribution of $E$ becomes
$h(B-P)(m-Q)/(m+B)\le h(B-P)$. The error is less than one because
$P<m$. Inequality (5) has integral margin at least one.

## 4. Every insertion fits

If fewer than $2Q$ of the $M$ capacities are positive, there are
at most $C$ positive $b_i$ after the retirements, including the fixed
end. Task $t+1$ contributes $-mQ/(m-Q)$, so
$$
 Z\le Cg(P)+E-\frac{mQ}{m-Q}
 \le \frac{m^2(CP-Q)}{(m-Q)(m+P)}+E,
$$
contrary to (6). Thus $A(2Q-1)$ is defined and the insertion lemma's
positivity assumption holds.

Fix $i$ and put $q=q_i$, $S=S_i$, $K=L_i-(2Q-1)$,
$y=M-L_i\ge0$. Suppose $K\le0$ or (2) fails for this $i$.
After the first $2Q-1$ columns there remain $K+y$ columns.
When $K>0$, let $z$ be the average of the first $K$ of those
capacities. Failure of (2) gives $Kz\le S-Q$ by integrality.
Every subsequent capacity is at most $z$, so by concavity and
monotonicity of $g$ the last $K+y$ columns contribute at most
$(K+y)g(z)$. For $K\le0$ take $z=P$, which satisfies the same
bounds since $S\ge Q$. The first $i$ negative offsets contribute
at most $-mS/(m-q)$ since their demands are at least $q$. We obtain
$$
 Z\le Cg(P)+E+(K+y)g(z)-\frac{mS}{m-q}. \tag{7}
$$

For $y=0$ the last two terms are at most $-mQ/(m-q)$, using
$g(z)\le z$ and $Kz\le S-Q$. We will combine this with the other bound below.

For $y>0$, (4) says $K=m-C-q-i$ and $y=q+i-r\le q$.
Write $J=S-Kz\ge Q$. Then
$$
\begin{aligned}
 (K+y)g(z)-\frac{mS}{m-q}
 &=g(z)\left(y-\frac{K(q+z)}{m-q}\right)-\frac{mJ}{m-q}\\
 &\le\frac{g(z)}{m-q}(Cq+iq-Kz)-\frac{mJ}{m-q}\\
 &\le\frac{g(P)Cq}{m-q}-\frac{m^2 Q}{(m-q)(m+P)}.
\end{aligned}
$$
The last line uses $iq\le S$, $g(z)\le g(P)$ and
$m-g(P)=m^2/(m+P)$. This last bound also holds in the $y=0$ case.
Substitution in (7) yields
$$
 Z\le E+\frac{m^2(CP-Q)}{(m-q)(m+P)}
 \le E+\frac{m^2(CP-Q)}{(m-Q)(m+P)}.
$$
This again contradicts (6). Thus $K\ge1$ and (2) holds at every
rank. The insertion lemma and (4) now prove all first and return
constraints, completing the theorem. $\square$

After sorting, a monotone scan for the $e_i$ takes linear time.
Feasibility in (3) is monotone in $t$ and can be checked by binary
search. The resulting construction uses $O(n\log n)$ comparisons
in the new range $U,V\ge2$.

## 5. Finite tests

Run with assertions enabled from the repository root.

~~~sh
python3 -B 3-Visits/scripts/fixed_count/check_cumulative_rows.py --all 23 --trials 10000
~~~

The [checker](../../scripts/fixed_count/check_cumulative_rows.py)
implements the construction for $U,V\ge2$. For every sorted input
in this range satisfying (1) and $\rho\le\beta_n$ through $n=23$,
it checks the compact word against the original deadlines. The
enumeration uses least common multiples. The seeded trials also
check (5) and (6) with exact fractions where applicable.

| Input range | One longer task | Fixed rows | Moving rows | Total |
| --- | ---: | ---: | ---: | ---: |
| All inputs in the test range through 23 | 12 | 963,435 | 759,870 | 1,723,317 |
| Seed 382 | 0 | 2,095 | 7,905 | 10,000 |

In 3 exhaustive and 11 seeded cases some $e_i$ attains the limit
in (4). For example, take $(18^9,24^{12})$, using exponents for
multiplicities. Then $n=21$, $t=1$, $Q=2$, $M=9$ and the eight
moving tasks all have demand 2. The last insertion gives
$e_8=\lceil(16+11)/4\rceil=7=L_8$, a first visit on day 18.
The exhaustive inputs include $(12^5,14,15^3,16^5)$ at density
$1681/1680>1$. The proof of (1) uses no finite case check.
