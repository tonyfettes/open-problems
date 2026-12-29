# Starting pairs in row three before the four-row horizon

[Mixed reduction](second_visit_exchange.md) · [Long horizons](long_horizon.md) · [Small relative excess](adjacent_width.md) · [Checks](../../scripts/mixed_horizon/check_adjacent_long.py)

**Theorem.** At density at most one let $W$ be the minimum deadline
and $T=3W+e$ the mixed horizon. If retained triple deadlines lie
in $\{W,W+1\}$, three visits are possible whenever $4e\ge3W$.
The proof uses a finite integer count check below $W=228$ and
three explicit calendars. For $W\ge25$ and $0<e<W$, the following condition also suffices without a new finite check.
$$
                e^2+2We-2W^2\ge3(4W+e).                        \tag{1}
$$
For example $e\ge(\sqrt3-1)W+5$ suffices in this range.

The construction moves the free columns in the
[long-horizon calendar](long_horizon.md#2-at-most-3r-pairs-and-singles)
to the right. A deficit of first dates in row three would force
a whole prefix of expensive pairs. Concavity reduces all potential
failing prefixes to one density test.

## 1. Parameters

Use [restoration](second_visit_exchange.md). By the
[earlier long-horizon result](long_horizon.md), [one triple class](splitting_pairs.md),
[no singles](late_pairs.md), [many singles](adjacent_singles.md),
[two extra days and a third](two_extra_days.md) and the
[count reduction](sparse_reservations.md#when-bcge3a), assume
$$
  4\le e<W,\qquad 0<c<e\le b,\qquad
  a=W-r,\qquad N=b+c<3a .
$$
Here $a,b,c$ count retained triples, pairs and singles. Both triple
deadlines occur, so $a\le W$. With $B_i,C_i$ the sorted pair and
single deadlines, the ranks give
$$
 3W+e+i-1\le 2B_i,\qquad 3B_i\le 2(3W+e-1),\qquad
 6W+2e+2i-1\le3C_i,\qquad C_i<3W+e.
$$

Put
$$
\begin{aligned}
 M&=W-e,\quad d=b-e,\quad 3r=2b+c-e=N+d,\quad s=r\bmod2,\\
 P&=(3r+s)/2,\quad m=P-s,\quad k=b-m=(e-c+s)/2,\\
 Z&=\max(0,\lfloor M/2\rfloor-d-s).
\end{aligned}
$$
Thus $k\ge1$, $k+c=P-d$ and $e=2k+c-s$.
Both ranges in the theorem have $e\ge7W/10$. We will use
$P+Z\le W$. In fact $2N+d<3W$, so $d<W-2e/3$ and
$P<3W/4+d/4+s/2$. If $Z>0$ this gives $P+Z<3W/4+M/2$,
and otherwise $P<W-e/6+s/2\le W$.

## 2. Calendar

Leave the $P$ columns $Z+1,\ldots,Z+P$ free for now.
Give each other column to a triple in all three rows.
Take the free dates in row one, followed by $W+Z+1$ if $s=1$,
and finish the other $P-r$ triples in consecutive groups of three
of these dates. This works by $3(P-r)=P+s$ and the gap across
the row boundary is at most $W$.

Assign the following starts and single dates.
$$
\begin{array}{c|c}
 \text{pair }i,\ 1\le i\le m & W+Z+s+i\\
 \text{pair }m+i,\ 1\le i\le k & 2W+Z+i\\
 \text{single }i,\ 1\le i\le c & 2W+Z+k+i
\end{array}
$$
Use the remaining $d$ dates of row three and then the $e$ tail
dates for all returns in pair order. The row-two starts fit by
$2Z+2s+m\le W+e$, from $P+Z\le W$ and $Z+s\le e$.
The return gaps from row two are $W+m-d$ or $2W-Z-s-d$.
Those from row three are $W+m-Z-d$ since $d<m$.
They fit by $m-d=(e+c-s)/2\le(W+e)/2$ and the definition of $Z$.

The single dates fit if $k+c\ge 3Z+2s+1$ by the ranks.
This is immediate for $Z=0$. Otherwise failure would give
$$
                      e+c+6d+3s\le3M .                         \tag{2}
$$
For $4e\ge3W$ this contradicts $c>0$. For (1), (2) would imply
$r\le M$, $d\le W/30$, hence $p=W-2r\ge .4W$.
But [the density inequality](long_horizon.md#1-counts), with
$z=-d$ there, gives
$$
              (e-4)p\le 2W+e+(W+1)d.
$$
This contradicts $(.7W-4)\cdot .4W>3W+(W+1)W/30$ for $W\ge25$.

## 3. Testing all row-three starts

The only remaining tests are $B_{m+i}\ge2W+Z+i$ for
$1\le i\le k$. All pass by the ranks if
$$
                       N\ge W+s+2Z,                            \tag{3}
$$
since it suffices to check $2(2W+Z+k)\le3W+e+b$, using integrality.
Suppose some test fails. Put $A=2W+Z-1$ and $U=2(3W+e-1)/3$.
The first $m+i$ pairs have deadline at most $A+i$. Thus pair
density is at least
$$
             g(i)=\frac{m+i}{A+i}+\frac{k-i}{U}.
$$
This is concave on $[0,k]$ since $A\ge m$. Also $g(0)\ge g(k)$,
because $mU\ge A(U-A-k)$. This is automatic if $U\le A+k$,
and otherwise $m\ge U-A-k$ follows from $b\ge e\ge U-A$.
Thus every failure implies the same inequality
$$
       \frac1W+\frac{a-1}{W+1}+
       \frac{b}{2W+Z+k-1}+\frac{c}{3W+e-1}\le1 .              \tag{4}
$$

### Large widths

Write $X=W-b=M-d$. Failure of (3) implies $X\ge1$,
$2Z\le X$ and $c\le X+2Z\le 2X$. Set $V=2W+e/2$.
Since $2W+Z+k-1\le V+Z-c/2$ and $V+Z\le 5W/2$,
$$
 \frac{Wb}{2W+Z+k-1}
 \ge \frac{W^2}{V}-\frac{10}{23}X-\frac Z4+\frac{7c}{125}.
$$
Indeed lowering $b$ from $W$ costs $WX/V\le10X/23$.
Adding $Z$ to the denominator costs at most $Z/4$.
Subtracting $c/2$ gains at least $Wb c/(2(V+Z)^2)$, with
$b\ge7W/10$. Now $3r=2W-e-2X+c$. Combining the last bound
with $Wc/(3W+e-1)\ge c/4$, the suffix cost in units $W/d$
minus $r$ is at least
$$
 \frac{e^2+2We-2W^2}{3(4W+e)}
 +\left(\frac23-\frac{10}{23}\right)X
 -\frac Z4-\left(\frac1{12}-\frac7{125}\right)c .
$$
The terms after the fraction sum to a positive number by
$2Z\le X$ and $c\le2X$. The fraction is at least one by (1).
It is also at least $W/228$ for $4e\ge3W$, since
$W^2/V-(2W-e)/3$ increases with $e$.
This contradicts (4) whenever (1) holds or $4e\ge3W$ and
$W\ge228$, since the triples alone cost at least
$Wa/(W+1)>a-1$.

### Small widths and the three exceptions

For $5\le W<228$, $1\le M\le\lfloor W/4\rfloor$,
$0\le d\le M$ and $1\le c\le\min(e-1,2(M-d))$, keep integral
$r$ with $N<3a$ and (3) false. The checker tests (4) by integer
multiplication on 869,378 count tuples. Exactly three survive.

| $W$ | $e$ | $r$ | $b$ | $c$ |
|---|---|---|---|---|
| 8 | 6 | 3 | 7 | 1 |
| 13 | 10 | 5 | 12 | 1 |
| 32 | 24 | 13 | 31 | 1 |

Here $s=1$, $Z=0$, $b=W-1$, $k=e/2$.
Use the first $m$ columns as free columns, giving all other columns
to triples. Finish the other triples in groups of three in days
$1,\ldots,m-1$. Start the pairs in order on day $m$, then all
of $W+1,\ldots,W+m$, then $2W+1,\ldots,2W+k-1$.
Return pair 1 at $2W+k$ and place the single at $2W+k+1$.
Return the remaining pairs in order on the remaining free dates
of row three and in the tail. The checker verifies these three
words at the rank lower bounds alone. This completes the theorem
by restoring omitted visits.

## 4. Replay

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_adjacent_long.py --limit 55 --trials 5000
~~~

In addition to the integer loop and the three exceptional words, the
checker audits 25,623 layouts through width 55 at the lower bounds
used by the construction, including 5,809 with $Z>0$. It tests 1,879
seeded layouts in the quadratic range, including 88 below $3W/4$.
The three exceptions and ten sampled cases restore all visits
on inputs with maximum retained pair and single deadlines.
The synthetic lower-bound layouts need not arise as actual horizons.
