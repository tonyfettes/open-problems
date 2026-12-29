# Adjacent triple deadlines through one extra day per hundred

[Mixed horizon](mixed_horizon.md) · [Two extra days](two_extra_days.md) · [Late pairs](late_pairs.md) · [Checker](../../scripts/mixed_horizon/check_adjacent_width.py)

**Theorem.** At density at most one, let $W$ be the minimum deadline
and $T$ the last rank with a strictly smaller entry in the sorted
list of $d,\lceil3d/2\rceil,2d+1$. Suppose the tasks retaining
three visits have deadlines in $\{W,W+1\}$. The original instance
is schedulable if
$$
                         T\le 3W+W/100 .
$$
In fact one may use $T\le 3W+\max(3,\lfloor W/100\rfloor)$ by
the earlier three-day result, which has finite dependencies.
The new argument for $4\le e=T-3W\le W/100$ is analytic.
It permits arbitrarily many distinct pair and single deadlines.

The main issue is $0<c<e$ where $c$ counts retained singles.
Two cuts reserve dates for late singles and late pairs. Early singles
can replace retired triples, or take complete low columns if the
retirement count would be negative. This preserves the number of
paths in the [pair construction](late_pairs.md). In the three
cases where these paths can be too few, we send three long triples
to the tail and use the vacancies left by shifting their neighbours.

## 1. Counts and costs

Assume $W\ge100e$ and $e\ge4$. By [restoration](second_visit_exchange.md)
keep exactly the visits with bound below $T$. Let $a=W-r$ be the
number of triples and $h$ the number with deadline $D=W+1$.
Write $B_1,\ldots,B_b$ and $C_1,\ldots,C_c$ for the pair and
single deadlines in nondecreasing order. We may assume
$$
 1\le h<a,\qquad 0<c<e\le b<3e.
$$
Indeed use [splitting](splitting_pairs.md) for one triple deadline,
[late pairs](late_pairs.md) for $c=0$, [many singles](adjacent_singles.md)
for $c\ge e$ and [the variable cut](mixed_tail.md) for $b\ge3e$.
If $b<e$ then $b+c>3r$ and $2b>3r$, so [long horizons](long_horizon.md)
applies. These results are analytic at the widths in use.

From the ranks of the omitted visits and the retained bounds,
$$
\begin{gathered}
 3r=2b+c-e,\qquad 0<r<2e,\\
 3W+e+i-1\le2B_i,\qquad 3B_i\le 6W+2e-2,\\
 6W+2e+2i-1\le3C_i,\qquad C_i<3W+e. \tag{1}
\end{gathered}
$$
Put $u_i=(2W-B_i)_+$, $f(x)=x/(2-x)$ and
$$
 S=\sum_i f(u_i/W),\qquad
 \psi=\sum_i (B_i-2W)_+/B_i,\qquad
 \chi=\sum_i(1-3W/C_i)_+ .
$$
Charge $6W/d$ per task. Keeping the costs of short pairs and
dropping only the extra costs of singles below $3W$ gives
$$
           3S\le b-2e+6h/D+3\psi+2\chi .                         \tag{2}
$$
In particular $\sum u_i\le 2WS$ and $2u_i\le W-e-i+1$ for $u_i>0$.

### Two cuts

Take the largest $0\le z\le\min(c,e-3)$ with
$C_{c-z+i}\ge3W+2+i$ for $1\le i\le z$.
Next take the largest $L\ge0$ with
$$
 2L+z\le e-3,\qquad 2L\le\#\{i:B_i\ge2W\},\qquad
 B_{b-L+i}\ge2W+2+z+i\quad(1\le i\le L).
$$
Set $Z=z+L$. We have
$$
                    3\psi+2\chi \le .16+.08Z.                   \tag{3}
$$
Indeed, when $2L+z\ge e-4$, (1) gives the bound
$(b+2c/3)e/W\le(11/300)(2Z+4)$.
Otherwise at most $z$ singles exceed $3W+2+z$, by maximality.
Either at most $2L+1$ pairs exceed $2W$, or at most $L$ exceed
$2W+2+Z$. Thus
$$
\begin{aligned}
 2\chi &\le 2c(2+z)/(3W)+2ze/(3W),\\
 3\psi &\le \max((2L+1)e/W,\ 3b(2+Z)/(2W)+Le/W).
\end{aligned}
$$
Substitution gives (3).

When $Z=0$, we will also use $C_c\le3W+2$ and $\psi\le b/D$.
For the latter, all pairs are through $2W+2$ or at most one
exceeds $2W$ (at $e=4$ the upper bound follows directly from (1)).
Since $h\le W-r-1$ and $2\chi\le4c/(3W+2)\le 1.5c/D$, this gives
$$
     3S\le b-2e+6-\frac{b-2e+12+c/2}{D}.                       \tag{4}
$$

## 2. Choosing the number of long triples in the tail

There are three rows of width $W$, then a tail of length $e$.
First try $d=1$ if $h\le u_{b-2L-1}+1$, and $d=2$ otherwise.
The index exists since $b-2L\ge3$. Put
$$
 G=b-2e+2Z+2d,\qquad m=e-z-2L-2d+1,\qquad
 b=2L+2(d-1)+G+2m .
$$
Here $G$ is the number of ordinary guards and $m$ the number of
steps, each step consuming two pairs and one tail date.
Equations (2) and (3) give
$$
            3S\le G+6h/D-2d+.16-1.92Z .                        \tag{5}
$$

* For $d=1$, $G\ge1$ and $S\le .54G$. Indeed $h<D/2$, so at
  $Z\ge1$ this follows from (5), and at $Z=0$ it follows if
  $G\ge2$. Otherwise $u_{b-1}\le2WS/(b-1)$ implies
  $3S\le G-2+.16+6/D+12S/(b-1)$, impossible for $b\ge5$.
  At $b=4$ we have $G\le-2$, already impossible by (5).
* For $d=2$, $Z\ge1$, we get $G\ge0$. If $G=0$ then $Z=1$
  and $S\le.08$. Otherwise $S\le .54G$.
* For $d=2$, $Z=0$, (5) gives $G\ge-2$ and (4) then gives
  $3S<G+2$, so $G\ge-1$. Switch to the **three-triple calendar**
  in Section 5 when $G\le0$ or when $G=1$ and $S>.54$.
  In all other cases $G\ge1$. If $S>.54G$ then $G=2$ or $3$
  and $h\ge u_1+2$ by (5), since $6h/D>4+.62G-.16$.

### How a path works

A guard is a pair with first visit in row two and a provisional
return at offset $q$ in row three. A step uses an available
column $x$ with later offsets $v,w'$ in rows two and three.
For pair losses $A\ge B'$ use
$$
                 (x,2W+q),\qquad (W+v,3W+\tau),
$$
passing the old key $q$ to the tail appointment $\tau$ and
updating the key to $w'$. The guard returns at its final key.
In the first two calendars the $m$ appointments are ordered
by their passed keys and take offsets $d+Z+1,\ldots,d+Z+m$.
All passed keys are distinct and exceed $d+Z$, so $\tau\le q$.
Thus it suffices that
$$
                x\ge q+A,\qquad x\le v\le W-B'.                 \tag{6}
$$
The verification uses $2W-A,2W-B'$ as lower bounds on the two
deadlines. Every initial key and every step's row-three offset
is used exactly once. Section 5 specifies its own tail order.

## 3. Calendars with one or two long triples in the tail

Put $k=c-z$, $s=G+L+d$ and
$$
          t=(s-k)/3,\qquad n=(-t)_+,\qquad
          Q=d+L+\max(z,n),\qquad P=Q+G .
$$
The identity for $3r$ gives $t=2r-b-c+z+L+d$.
We have $P\le5e$ and, when $G\ge1$, $2Q\le e+G$.
For the latter, when $n\le z$ use $b\ge e$. Otherwise it
suffices that $4d+4L-2\le e+5G$ by $c\le e-1$.
By (5), $1.92L\le G+2.16$, which suffices for $G\ge3$.
At $G=2$ use $L\le2$, at $G=1$ use $L\le1$ and $e\ge5$
when $L=1$. Now $G\le b<3e$ gives the bound on $P$,
also immediate for $G=0$.

For $d=1$ take $(W+1,2W+1,3W+1)$ on a long triple and set
$y=W+1$. For $d=2$ take
$$
             (W,2W+1,3W+1),\qquad (W+1,2W+2,3W+2).
$$
The last $z$ singles go in order at tail offsets $d+1,\ldots,d+z$.
For $1\le i\le L$ put $v=d+z+i$ and give pairs of ranks
$b-2L+i,b-L+i$ the dates
$$
             (W+v,3W+v),\qquad (2W+v,3W+e-L+i),
$$
respectively. The definitions of the cuts ensure the first waits and
the gap of $2W$. The other gap is below $W+e$.

For $d=2$ choose two special pairs with consecutive original ranks
$j,j+1$. Use $j=b-2L-1$ unless $G=0$ or $S>.54G$, when $j=1$.
Set $y=W-u_j$ for $G>0$. For $G=0$ instead set
$y=\max(W-h+2,e+u_1,6e)$. In either case
$$
          W-y+2\le h,\quad e+u_j\le y\le W-u_j,\quad y>P.
$$
For $G=0$ use (5) to get $6h/D\ge5.76$ and $u_1\le.16W$,
so $y\le .18W$. The special pairs take
$$
               (W+y,3W+e-L),\qquad (W+2,2W+y).
$$
At $G=0$ use the second as a guard with initial key $y$.

### Low columns and singles

Use initial keys $Q+j$ for $1\le j\le G$ with the same offset in
row two for each ordinary guard. In row one leave available the
$s$ positions
$$
             [1,d],\quad(d+z,d+z+L],\quad(Q,P] .
$$
If $t\ge0$, retire $t$ triples here in consecutive groups of three
available dates and use the other dates for $k$ singles.
If $t<0$, use all $s$ for singles and use $n$ additional full columns
for singles. These columns are the first $\min(n,z)$ after $d$,
then the first $(n-z)_+$ after $d+z+L$. Their largest offset is
at most $d+L+n$, with $3(d+L+n)=2(d+L)+k-G\le2e$.
So even their third-row dates fit the earliest single by (1).
Use every other unassigned full column through $P$ for a fixed triple.
In particular any unneeded columns of $(d,d+z]$ are filled.

Use $m$ distinct step columns in $(P,W-d+1]$. All other columns
of that interval take triples. In both cases the two later offsets
are $x+{\bf1}_{x\ge y}$. Thus for $d=2$ exactly the vacancy $y$
is released in each later row, and the shifted triple columns and
two special triples together require at most $W-y+2$ long labels.
The calendar partitions the three rows and tail. After counting
the $2b+c$ pair and single dates, the number of triples is $a$.
Assign the required long triples first, then the others arbitrarily.

## 4. Placing the steps

After setting aside the $2L$ pairs and the special pairs, order the
remaining losses $\ell_1,\ldots,\ell_{G+2m}$ decreasingly. Use the
first $G$ as guards. For step $i$ use $A_i=\ell_{G+2i-1}$ and
$B'_i=\ell_{G+2i}$. A path fits easily if
$$
              \ell_j+\sum_{\text{its steps}}A_i\le .92W .        \tag{7}
$$
Indeed start no earlier than $P+1$ and take the least unused $x$
at least the current key plus $A_i$. Include an extra unit when
the offset shifts. More explicitly, on the first step start at
$\max(P+1,q+A_i)$ and skip used columns, then use the same rule
with each new key. At most $m$ used columns can be skipped along
one path because it increases strictly. The final key is at most
$P+1+2m+\sum A_i\le W-\ell_j$. This gives (6) at all steps and
the guard's return. For $d=2$ even $x=W$ would have later offset
$W+1$, so all columns fit. Guard first waits fit since $P\le5e$.

**No ordinary guard.** Here the high key $y$ takes the only path.
The total $\sum A_i+u_2\le2WS\le .16W$. Starting from
$y\le .18W$ gives the same conclusion.

**Charging paths.** Suppose $\sum f(\ell_i/W)\le .54G$.
Give each guard in order the longest prefix of remaining steps
satisfying (7). If none fits while a step remains, give it just
one exceptional step. All steps are assigned by the
[closed-path estimate](adjacent_triples.md#51-charging-closed-paths).
For clarity, if a step remained at the end, each guard with
its assigned first losses and the next waiting first loss
would exceed $.92W$. For one assigned step the second loss
dominates the next waiting first loss. For two or more steps,
normalize by $W$ and let $V$ sum the assigned first losses
except the first, plus the next waiting first loss. The losses
on the assigned steps excluding the first step's first loss sum
to at least $3V/2$ by their order. They cost at least $3V/4$,
which covers $f(V)$ for $V\le2/3$. Thus in the one-step case and for $V\le2/3$, by convexity the guard
and its assigned steps alone cost more than
$3f(.92/3)>.54$. For $V>2/3$ the cost is greater than
$.92/2+V/4>.54$. Summation is impossible.

Mark the exceptional columns before the regular paths. On guard
$j$ use $x=\lfloor W/2\rfloor+j$. Its step has index $i\ge j$.
Hence (1) gives $2A_i\le W-e-G-2j+2$ and
$2B'_i\le W-e-G-2j+1$ when the respective loss is positive.
By $2Q\le e+G$ the start is at least $Q+j+A_i$.
Even $x+1\le W-B'_i$, and the guard's final key is at most
$W-\ell_j+Q+j$ by $\ell_j\le(W-e)/2$. These columns exceed $P$.

**Alternation.** Otherwise $G=2$ or $3$, $Z=0$, $d=2$, and
we have removed the largest two losses as special pairs.
Write $v_i=u_i/W$. Since $S<(G+2)/3$,
$$
          2f(v_2)<(G+2)/3-.54G,\qquad v_2<.23 .
$$
Assign successive steps cyclically to the guards. Each path's
normalized first losses sum to at most $\sum v_i/(2G)\le S/G$,
since the first such original rank is at least $G+3\ge2G$
and consecutive ranks differ by $2G$. Hence (7) holds since
$.23+(G+2)/(3G)<.92$.

## 5. Three long triples in the tail

Here $Z=0$. Set $H=G+2$ using the old $d=2$ value. We have
$$
 H\in\{1,2,3\},\quad m=e-3,\quad b=2m+H,\quad
 c=H+3q,\quad r=e-4+H+q,\quad 3S<H .
$$
Indeed $c\equiv H\bmod3$ by (1), and $c>0$. At $H=3$ we
also have $S>.54$. From (2), keeping the single costs above
one in units $3W/d$ when all singles are through $3W$, we get
$$
 h\ge D(6-H+3S)/6-b/2- D\chi/3.
$$
Here $D\chi/3\le 2Dc/(3(3W+2))$. We can use the bound
$$
                    W-h+2\le (H/6-S/2)W+2e                     \tag{8}
$$
because $b\le 2e-3$, $c<e$ and $e\ge4$.

Use the three long triples
$$
 (W-1,2W,3W+1),\quad (W,2W+1,3W+2),\quad
 (W+1,2W+2,3W+3).
$$
In the interval $[\max(3,H+1),W-2]$ use the first $q$ columns
for singles, then all the others for steps and triples. For columns
$x\ge y$ the two later offsets are now $x+1,x+2$ respectively.
Else both remain $x$. The $q$ low columns are below $y$ and
their singles fit by (1), since $3(3+q)\le 2e+1$ whenever
$q\ge1$ and $H\ge2$ (at $H=2,q=1$ use $e\ge6$).
For $H=1$ the last of these columns has offset $2+q$ and
$3(2+q)\le2e+1$ when $q\ge1$.
Before taking step columns, for $H=2,3$ the other free offsets are

| Row | Offsets |
|---|---|
| One | $1,\ldots,H$ |
| Two | $2,\ldots,H$ and $y$ |
| Three | $3,\ldots,H$ and $y,y+1$ |

For $H=1$ these free offsets are the same as for $H=2$.
This follows by listing the special dates and the two shifted
intervals. The number of long labels required is $W-y+2$ minus
the number of step columns at or above $y$.

Use the path rule of Section 2 with the new offsets. Place each
step at the least unused column above the low singles and at
least its key plus its first loss. At $H=3$ add one to this
last lower bound, because the smallest key is 3 and the tail
appointments start at 4, giving $\tau\le q_{\rm key}+1$.
In all cases assign the step appointments in order of passed keys.
Below, controlling the final key plus the guard loss by $W$
suffices. This also ensures (6) for the second losses,
since they are no larger than the guard loss and the row-two
offset never exceeds the new key. All step columns then fit
through $W-2$. Write $v_i=u_i/W$.

### Two or three guards

Put $y=\max(5e,W-h+2)$ and use the first $H$ days for
singles. By (8), $y<.36W$ for $H=2$, and $y<.26W$ for $H=3$.
Use the first $H$ pairs as guards and the rest in consecutive
steps. The first guard starts at $W+y$ and returns at $2W+y$
for $H=2$, or $2W+y+1$ for $H=3$. All guard starts fit.

* For $H=2$ give guard 2 with start $W+2$ the key $y+1$ and
  all $m$ steps. Its normalized loss plus its first losses is
  $v_2+v_3+v_5+\cdots\le S+v_2/2\le S+1/4$, by pairing each
  odd index with its predecessor, including $v_1\ge v_2$.
  The final key plus guard loss is at most
  $y+3e+W(S+1/4)$, allowing two extra positions per step
  and the initial unit. With $y=5e$ this is below $W$ since
  $S<2/3$. Otherwise use (8) to get at most
  $W(1/3+S/2+1/4)+5e<W$.
* For $H=3$, guards 2 and 3 start at $W+2,W+3$ with keys
  $3,y$ and take the odd and even steps, respectively.
  The first path has normalized load
  $v_2+v_4+v_8+\cdots\le v_2+S/2-v_2^2/4\le15/16$.
  Indeed the sampled sum from $v_4$ is at most $\sum v_i/4$,
  and $f(x)\ge x/2+x^2/4$ with $v_1\ge v_2$.
  The other path has load
  $v_3+v_6+v_{10}+\cdots\le S/2+1/4$ by averaging from
  index 3 onwards and removing $v_1,v_2\ge v_3$.
  Allow $5e$ per path beyond its load and, on the second,
  the initial $y$. This covers offsets through $3+q$, up to
  three added units per step, and at most $m$ skipped columns.
  Now $15W/16+5e<W$ and
  $y+W(S/2+1/4)+5e\le3W/4+10e<W$ by (8) and $S<1$.

### One guard

Write $t=C_c-2W$ and $y_0=\lceil(W+4)/2\rceil$. Put
$y=\min(y_0,t)$ and give the last single $2W+y$.
Use one pair on $(W+y,3W+4)$, another on $(1,2)$, and a guard
starting at $W+2$ with key $y+1$. The remaining $m-1$ steps all
lie above $y$, so the long-label requirement is
$W-y+2-(m-1)\le h$. We check this and the waits as follows.

If $y=y_0$, the long-label bound follows from (8). Use pairs
1, 2 and 3 in the displayed order. Both waits on pair 1 fit
by (1) since $e\ge4$. The guard and its steps have load
$v_3+v_4+v_6+\cdots\le S$ by pairing with predecessors.
Thus $y+3e+WS<W$ bounds the final key plus guard loss.

If $t<y_0$ then $t<.51W$. Retaining the extra single costs in
(2) and using $\psi\le b/D$, $h\le W-r-1$ gives
$$
 3S\le 1-(9+6q)/D-2c(W-t)/(2W+t).
$$
Consequently $c=1$, $q=0$, $S\le t/(2W+t)-3/D$ and $t\ge7$.
Solving the same inequality before substituting the upper bound
on $h$ gives $h\ge D(1-t/(4W+2t))-b/2$.
Thus $W-h+2-(m-1)\le 5/2+Dt/(4W+2t)\le t$.
Use the last pair on $(W+y,3W+4)$. Both waits fit since
$u_b\le2WS/b<t/b$, $b\ge3$, and $7\le y=t<y_0$.
Take pairs 1 and 2 for the early pair and the guard.
The load is at most $2S<.41$, giving $y+3e+2WS<W$.
In either branch the tail positions starting at 5 do not exceed
the passed keys, and the remaining rows and tail are partitioned.
This finishes the mixed calendar. Restore the omitted visits by (1).

## 6. Checks and scope

Run from the repository root.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_adjacent_width.py --bound 50 --trials 35000 --stride 150
~~~

All 32 targeted inputs restore to full schedules. They exercise the
high initial key, alternation, exceptional steps, all three values
of $H$ and a tight last single. A seeded sample produced 27,556
eligible calendars, including 12,571 using both cuts, 3,348 using
extra columns for singles and 1,855 using three tail triples.
The checker audits all dates and waits. Every 150th accepted input
starting at zero also had the horizon recomputed and all visits
restored, giving 184 further full schedules. These are finite tests.

Combining with the earlier results leaves, for an adjacent-triple
counterexample at density at most one,
$$
 e\ge4,\qquad W/100<e<W,\qquad 0<c<e\le b<3e,\qquad
 b+c\le3r,\qquad b+c<3a.
$$
The [long-end construction](adjacent_long.md) further requires
$4e<3W$ and excludes a quadratic range below that endpoint.
The middle interval is still open.
