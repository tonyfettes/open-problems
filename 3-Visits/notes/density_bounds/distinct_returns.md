# Three visits with distinct deadlines, including density one

[Density bounds](README.md) · [Earlier two-slot bound](distinct_anchors.md) · [Constructor and checks](../../scripts/density_bounds/check_distinct_returns.py)

**Theorem.** Suppose all deadlines are distinct positive integers.
There is a three-visit schedule whenever
$$
 \rho=\sum_i 1/d_i\ \le\ \log(71/25)=1.043804\ldots .
$$
The logarithm is natural. This is a sufficient bound. Its optimality
is unknown. The [earlier counting rule](distinct_anchors.md) has
sharp guarantee $\log(8/3)<1$. The change here is to reserve one
further date as late as possible **before** assigning the last
remaining visit of each label.

The proof does not use finite enumeration. First assume
$2\le d_1<\dots<d_n$. The case of a deadline equal to 1 is at the end.

## 1. Three sets of dates

Reserve every date $d_i$ for task $i$. Put
$$
 H(t)=|\{k:d_k\le t\}|,\qquad F(t)=t-H(t),
$$
and call dates outside this first reservation free. For each $s$ put
$$
 L_s=F(2d_s)-s,\qquad l_i=\min_{s\ge i}L_s.
$$
We will show $L_s\ge0$. In decreasing order of $i$, choose for task
$i$ the latest remaining free date $Q_i\le2d_i$. They are strictly
increasing with $i$ and $Q_i$ has rank $i+l_i$ in the **original**
list of free dates. Indeed, the rank at $n$ is $F(2d_n)$ and the rank
at $i<n$ is the smaller of $F(2d_i)$ and the next rank minus one.
Nonnegative $L_s$ make all these choices possible.

Give task $i$ the $i$-th earliest date left over. We need only show
that this date is at most
$$
 M_i=d_i+\max(d_i,Q_i).
$$
The two reservations $d_i,Q_i$ already meet the initial and return
bounds in sorted order. A third date through $M_i$ either precedes
them, splits their gap, or gives a final gap at most $d_i$.
In particular $Q_i$ need not be the chronological middle visit.
Once all tasks have three dates, delete any idle days.

For example $(3,4,5,9,10)$ violates the earlier counting rule at 5.
The $Q$ dates are $6,7,8,18,20$, leaving $1,2,11,12,13$ as the
other visits. In particular task 3 can use day 11 because its reserved
day 8 is later than its first reservation on day 5.

## 2. Lower bounds on free ranks

Use the constants
$$
 K=\frac{71}{25},\quad h=\frac{13}{24},\quad
 \delta=\frac8K-2=\frac{58}{71},\quad
 \gamma=h(1+2/K)=\frac{1573}{1704},\quad
 c=3+\delta=\frac{271}{71}.
$$
We use the elementary strict bound
$$
 \frac1r>\log\frac{r+h}{r-1+h}\qquad(r\ge2,\ r\text{ integral}). \tag{1}
$$
At 2 the sum $\sum_{j=0}^5(1/2)^j/j!$ exceeds $61/37$.
For real $r\ge3$ the difference on the two sides decreases to zero,
as the derivative has sign $h(1-h)-(2h-1)r<0$.

Fix $s$, set $D=d_s$ and $J=H(2D)-s$. Among the deadlines through
$D$, the smallest possible density contribution is from the largest
$s$ integers through $D$. Likewise use the largest $J$ integers
through $2D$ for the next interval. All these integers are at least
2. By (1) and telescoping,
$$
 \log K\ge\rho>
 \log\frac{(D+h)(2D+h)}{(D+h-s)(2D+h-J)}. \tag{2}
$$
Here $2D+h-J=2s+L_s+h$. We obtain
$$
 L_s>\delta s-\gamma. \tag{3}
$$
Indeed, writing $P=D+h$, subtract the proposed lower bound from
$P(2P-h)/(K(P-s))-2s-h$ and multiply by $K(P-s)$. The result is
$$
 (P-2s)(2(P-2s)+h)\ge0.
$$
If $P-2s$ is negative it is at most $h-1$ by integrality, and
$3h\le2$. This proves (3), in particular $L_s\ge0$, and also
$l_i>\delta i-\gamma$.

## 3. What a late third date would cost

Suppose the $i$-th remaining date is later than $M=M_i$. Let $j$
count the $Q$ dates through $M$, so $j\ge i$ and
$$
 j+l_j=F(Q_j)\le F(M)\le i+j-1.
$$
Choose $I\ge j$ attaining $L_I=l_j$. From here on put
$$
 D=d_I,\quad J=H(2D)-I,\quad L=L_I,\quad
 E=I-L=3I+J-2D .
$$
We have $i\ge L+1$, $E\ge1$ and $3I\ge D+1$ since $J\le D$.

There are two possible extra costs on top of the packed sets in (2).
Write
$$
 g=D-(I-i)-d_i\ge0,\qquad
 b=\max(0,H(M)-H(2D)).
$$
The first $i$ deadlines are each at least $g$ earlier than in the
packed set of $I$ deadlines through $D$. This follows from
$d_k\le d_i-(i-k)$ for $k\le i$. Each reciprocal increases by at
least $g/D^2$. The $b$ additional deadlines after $2D$ but through
$M$ each cost at least $1/(3D)$ since $M\le3d_i\le3D$.
Consequently
$$
 \rho>\log\frac{(D+h)(2D+h)}{(D+h-I)(2I+L+h)}
        +\frac{i g}{D^2}+\frac{b}{3D}. \tag{4}
$$

We have $\max(Q_i,d_i)\ge 2i+l_i$. If $Q_i>d_i$, its rank $i+l_i$
on the free dates must be augmented by at least $i$ reserved dates.
If $Q_i\le d_i$, use $F(d_i)=d_i-i\ge i+l_i$ instead. Thus
$$
\begin{aligned}
 M &\ge D-(I-i)-g+2i+l_i,\\
 M &\le i+I-1+H(2D)+b
     =2D-(I-i)+E-1+b .
\end{aligned}
$$
For the second line use $F(M)\le i+j-1$ and $j\le I$.
Subtracting and using (3) gives
$$
 g+b\ \ge\ 2i+l_i-D-E+1\
 >\ c(L+1)-D-I-\gamma. \tag{5}
$$

## 4. The contradiction

Define
$$
 U=2I+L+h,\qquad
 U_0=\frac{(D+h)(2D+h)}{K(D+h-I)},\qquad L_0=U_0-2I-h.
$$
Then $U>U_0>D$. The first comparison is (2), and the second follows
from $K<3$, $3I\ge D+1$ and
$(D+h)(2D+h)>3D(2D/3+h-1/3)$.

We claim
$$
 c(L_0+1)>D+I+\gamma. \tag{6}
$$
Set $p=D+h-I$. The difference of the two sides equals
$$
 \frac{c(D+h)(2D+h)}{Kp}+(2c+1)p
 -2(c+1)D-(2c+1)h+c(1-h)-\gamma .
$$
By the arithmetic-geometric mean inequality it suffices that
$$
 2\sqrt{c(2c+1)(D+h)(2D+h)/K}>
 \frac{684}{71}D+\frac{2187}{568}.
$$
For $D\ge1$ the difference of the squares is positive
$$
 \frac{6824}{357911}D^2+\frac{885241}{715822}D
 -\frac{248838491}{206156736}.
$$
This proves (6).

In particular $i\ge L+1>L_0+1>D/3$ by $3I>D$ and $c<4$.
Combining (5) and (6) yields $g+b>c(U-U_0)$. Equation (4) now
gives
$$
 \rho>\log K-\log(U/U_0)+\frac{c}{3D}(U-U_0)>\log K.
$$
Indeed $\log(U/U_0)\le(U-U_0)/U_0$ and $c>3$, $U_0>D$.
This contradiction proves the construction. On sorted input both
reservations and the final assignment use a linear number of date
comparisons. For $Q$ scan the first reservations backwards as the
candidate date decreases. For the last assignment scan the sorted
union forwards. Merge the three sorted lists to compact the dates.

If deadline 1 occurs, use its three visits first and decrease all
remaining deadlines by 3. Their original density is at most
$\log K-1<1/20$ since $\sum_{j=0}^4(21/20)^j/j!>K$.
Consequently all remaining deadlines were at least 21, and decreasing
them by 3 increases their density by a factor of at most $21/18$.
Apply the result already proved to the remaining distinct deadlines.
The initial three visits fit, and afterwards every first wait has the
necessary three-day allowance.

## 5. A consequence for repeated deadlines

Suppose now $\rho\le1$ and let $a$ be the minimum deadline. Sort
the deadlines with repetitions and form
$$
 p_n=d_n,\qquad p_i=\min(d_i,p_{i+1}-1).
$$
Whenever the new deadlines have density at most $\log K$ and are
positive, the preceding theorem applies. This also gives a uniform
condition in terms of numbers of tasks in deadline intervals.

**Corollary.** Suppose every interval of $k$ consecutive integers
contains at most $k+\lfloor a/16\rfloor$ tasks, counting all the tasks
whose deadlines belong to that interval. Then density one suffices.

Indeed
$$
 h_*=\max_i(d_i-p_i)=\max_{i\le j}(j-i-d_j+d_i)\le a/16 .
$$
Apply the interval hypothesis to $[d_i,d_j]$. If $h_*=0$ we are done.
Otherwise write $h=h_*\ge1$ for the rest of this section. The $p_i$
are distinct integers at least $a-h$. Put $L=a-h-1/2\ge29h/2$
and $M=\exp(1)L$. Then
$$
 \frac1{p_i}-\frac{1+h/M}{d_i}
 \ \le\ \frac{h(1-p_i/M)}{p_i(p_i+h)}
 \ \le\ h f(p_i),\qquad
 f(t)=\max(0,t^{-2}-1/(Mt)).
$$
The first comparison uses $d_i\le p_i+h$. The function $f$ is convex
on the positive half-line. Before $M$ it has positive second
derivative, its slope increases at $M$ and thereafter it is zero.
Bound each $f(p_i)$ by its integral on the unit interval centered at
$p_i$. The interiors of those intervals are disjoint, giving
$$
 \sum_i\frac1{p_i}
 \le 1+\frac hM + h\int_L^\infty f(t)\,dt
 =1+\frac hL(1-\exp(-1))
 \le1+\frac2{29}(1-\exp(-1))<\log K .
$$
For the last comparison use $\exp(1)<68/25$ by its Taylor series and
$\log K>2\sum_{j=0}^4(23/48)^{2j+1}/(2j+1)$ by integrating the
geometric series for $1/(1-t^2)$. This proves the corollary.

Thus any density-one counterexample must have an interval exceeding
this count, regardless of the number of distinct deadlines. For
example, having at most $\lfloor a/16\rfloor$ tasks beyond the first
copy of each deadline, summed over all deadlines, already suffices.

**Limitation of the ordered reservations.** One might reserve the
$p_i$ above, use the original $d_i$ and then choose $Q_i$ as late as
possible through $p_i+d_i$. This can fail at density one. For
$(2,4,4)$ the two date lists are $(2,3,4)$ and $(1,7,8)$. The first
task would have to finish by day 4 and the first unreserved date is
5. The instance itself has the word $ABACABCBC$. This is a failure
of that particular extension. The proof for distinct deadlines uses
both their spacing and the identity $H(d_i)=i$.
With unrestricted repetitions, the [sharp threshold for prescribing
these dates](ordered_returns.md) is $2/\sqrt3-1/3$, even with an
arbitrary choice of the other two visits per task.

## 6. Reproduction

Run from `3-Visits/` with assertions enabled.

```sh
python3 -B scripts/density_bounds/check_distinct_returns.py --max-D 26 --trials 5000
```

The [checker](../../scripts/density_bounds/check_distinct_returns.py)
verifies the rational comparisons in the proof and computes lower
and upper bounds on the logarithm. Multiplying both bounds by
$\operatorname{lcm}(1,\ldots,26)$ and taking floors gives the same
integer. This permits an exact test of the density condition on all
subsets of $[1,26]$.

**Finite results.** The program found 5,854,661 nonempty distinct
inputs in that range within the bound, including 928,825 above one.
Of the full sample, 2,823 violate the earlier two-slot count.
It also generated 5,000 repeated-deadline inputs subject to the
corollary, with seed 382. Every compact word passed the original
three-visit checks. These runs are separate from the proof.
