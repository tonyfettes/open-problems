# Two adjacent triple deadlines with arbitrary pairs

[Three visits](../../README.md) · [Pairs through twice the minimum](adjacent_triples.md) · [Long horizons](long_horizon.md) · [Constructor](../../scripts/mixed_horizon/check_late_pairs.py)

**Theorem.** For density at most one let $W$ be the minimum
deadline. At the [mixed horizon](second_visit_exchange.md) suppose
all retained triples have deadlines $W,W+1$ and there are no
retained singles. Then the original instance has a schedule.
The pair deadlines may have arbitrary multiplicities and need
no extra upper bound. The proof is analytic for $W\ge18$ and uses
[fixed-count certificates](../fixed_count/box_counts.md) below that
width. The [earlier case](adjacent_triples.md) with all retained
pair deadlines at most $2W$ has an analytic proof at every width.

A pair of deadline above $2W$ can pay for a deficit elsewhere.
Simply capping its deadline can therefore break the earlier proof.
Here a cut in the pair list lets some pairs start in row three.
The positions for the paths will depend only on the number of
steps with positive loss, which can be far smaller than the total.

## 1. Counts

Use [restoration](second_visit_exchange.md) with the sorted
bounds $d,\lceil3d/2\rceil,2d+1$. By the
[mixed horizon theorem](mixed_horizon.md) and the
[common triple deadline theorem](splitting_pairs.md) assume
$T=3W+e$, $e>0$, and both triple deadlines occur. Write
$$
 \begin{gathered}
 D=W+1,\quad a=W-r=\#\text{triples},\quad h=\#\text{triples of deadline }D,\\
 b=\#\text{pairs},\quad v=2r-b,\quad e=2b-3r=r-2v,\quad b=2e+3v,\\
             T+j-1\le 2B_j,\qquad 3B_j\le 2T-2,                 \tag{1}
 \end{gathered}
$$
where $B_j$ are the pair deadlines in increasing order.
Since $1\le h<a$ we have $a\le W$ by density. Apply the
[long-horizon theorem](long_horizon.md) if $e\ge W$ or $b>3r$,
and the [prefix reduction](sparse_reservations.md#when-bcge3a)
if $b\ge3a$. This leaves
$$
        1\le r,\qquad e<W,\qquad e\le b\le3r,\qquad 9r+e<6W .
$$
There are $W+(r+e)/2<16W/9$ active tasks. For $W\le17$ this
is at most 30. Give them all three visits by the fixed-count
certificates, delete the excess, compact and restore.
Henceforth $W\ge18$.

Use the [one-day theorem](extra_horizon.md) at $e=1$ and the
[variable cut](mixed_tail.md) if $b\ge3e$, or if
$b\ge3(e-1)$ and $6v+4\le W-1$ (one qualifying triple).
Hence $3v<e$, and for $e\le8$ even $3v+4\le e$ since $v\le2$.
In particular $e\ge3$ as $r=e+2v\ge1$.

## 2. A cut on the pair deadlines

Use the following loss and cost notation.
$$
 u_j=(2W-B_j)_+,\quad p=\#\{j:u_j>0\},\quad
 f(x)=x/(2-x),\quad S=\sum f(u_j/W).
$$
By (1), $2u_j\le W-e-j+1$ for $j\le p$.
With $\psi=\sum(B_j-2W)_+/B_j$ and
$\xi=\sum (W/D)(B_j-2D)_+/B_j$, density gives
$$
 \begin{split}
 S&\le v+2h/D+\psi,\qquad \psi\le (b-p)/D+\xi,\\
 S&\le v+2-(v+p+4)/D+\xi .                                    \tag{2}
 \end{split}
$$
Indeed charge each label $2W/d$ and use $h\le W-r-1$.
Each summand of $\psi$ is at most $(e-1)/(3W+e-1)<1/4$.
Each summand of $\xi$ is at most $(e-4)_+/(3D)$.

Take the **largest** $L\ge0$ satisfying
$$
  2L\le b-p,\qquad 2L+3\le e,\qquad
  B_{b-L+i}\ge2W+2+i\quad(1\le i\le L).
$$
Put
$$
       M=e-2L-3,\qquad F=3v+2L+4,\qquad
       b=F+2M+2L+2,\qquad F+M\ge1 .
$$
For $M\ge2$ we use these estimates.

* If $b-p\ge2L+2$, a failed test for $L+1$ gives
  $B_{b-L+j}\le2W+2+j$ for some $0\le j\le L$. By (1)
  $b-L+j\le W-e+2j+5\le W$, so
  $W\ge b+M-2$. The contribution to $\xi$ through this
  index is at most $j/2$ and that after it at most $(L-j)/4$.
  Thus $\xi\le L/2$, strictly for $L>0$.
* If $b-p\le2L+1$, then $p\ge F+2M+1\ge M+2$ and
  $W\ge e+p+1$. Again $\xi\le L/2$ for $L\ge1$ since
  $2e\le3L(W-e)$ and $\xi\le(2L+1)e/(3W+e)$.
  For $L=0$ we have $3D\xi\le M-1$.

### Small guard counts

We record the resulting alternatives
$$
 \begin{array}{c|c}
    F & L\\ \hline
    0 & 1\\
    1 & 0,\ 3\\
    \ge2 & \text{no further restriction needed}.
 \end{array}                                                    \tag{3}
$$
For $M\ge2$ and $L\ge1$ multiply (2) by $3D$ to get
$$
                0\le (F+2-L/2)D-F+2L-8-3p .
$$
For $L\ge4$ this excludes $F\le0$, with the equality
$F=0,L=4,p=0$ excluded by strictness in the first cut estimate.
For $L\ge6$ it excludes $F\le1$: at $L=6$ use
$F\equiv2L+4\bmod 3$, and at $L\ge7$ use $D\ge19$.
At $L=1,2,3,4,5$ use the same congruence directly.
For $L=0$, $F\le0$ means $v\le-2$ which (2) excludes,
since $3D\xi\le M-1$ is needed only for $p\ge M+2$.

If $M\le1$ use $F+M\ge1$. At $F=0$ we have $b=e=3r$,
$M=1$ and $r$ even. The pair cost is at least
$3rW/(W+r)$ in units of $2W/d$. Thus
$r(W-2r)<2W$ by $h/D<(W-r)/W$. Since $W>3r$ and $W\ge18$,
only $r=2$ remains, giving $L=1$.
At $F=1$ the congruence requires $3\mid L$.
Here $b\le2L+5$, $v=-1-2L/3$. For $L\ge6$, (2) requires
$$
 2L/3-1\le \frac{b(e-1)}{3D+e-4}-\frac{2(r+2)}D .
$$
The right side decreases in $D$ since $D\ge e+2$ and
$3b(e-1)/16>2(r+2)$ by $b\ge e\ge15$, $r\le e/3+1$.
For $L=6$ take $D=19$, $b\le17$, $e\le16$, $r\ge5$,
giving at most $255/69-14/19<3$. For $L\ge9$ take
$D=e+2$ to get strictly below
$(2L+5)/4-2(3+2L/3)/(2L+6)\le 2L/3-1$.
This proves (3).

## 3. Calendar with one or two shifted endpoints

Set $U=u_{b-2L-1}$ (here $b-2L\ge3$). Choose $d=2$ if
$h\ge U+2$ and $d=1$ otherwise. Write
$$
 \begin{aligned}
 t&=v+L+d,\quad s=3t,\quad G=3v+2L+2d=s-L-d,\\
 m&=e-2L-2d+1,\qquad b=G+2m+2L+2d-2 .
 \end{aligned}
$$
Thus $(G,m)=(F,M)$ or $(F-2,M+2)$. We show below that $G\ge0$.
In either case $s+m=(3r-m+3)/2<W$. Indeed $9r+e<6W$ suffices
for $e\ge9$. For $e\le8$ we have $r\le10$.

There are three rows of width $W$ and a tail of length $e$.
Retire $t$ triples in consecutive groups of three in the first
$s$ dates. There will be $m$ step columns. Give the following
dates to long triples, of deadline $D$.

* For $d=1$ use $(W+1,2W+1,3W+1)$, and put $y=W+1$.
* For $d=2$ use $(W,2W+1,3W+1)$ and $(W+1,2W+2,3W+2)$.
  We generally put $y=W-U$. Section 5 sometimes changes it.

Use columns $s+1,\ldots,W-d+1$ in all three rows for triples
except for the step columns. For a column $x\ge y$, increase its
offsets in both later rows by one. Use long triples for such
triple columns. The number of triples is
$t+d+W-d+1-s-m=a$. This needs just one long label for $d=1$
and at most $W-y+2$ for $d=2$. We will have $s+m<y$.
For the usual $y=W-U$ with $U>0$ this follows from
$2U\le W-e-G-2m$ by (1), since $b-2L-1=G+2m+1$ at $d=2$.

For $i=1,\ldots,L$ make the following assignments.
$$
 \begin{array}{c|cc}
 \text{pair rank} & \text{first}&\text{second}\\\hline
 b-2L+i&W+d+i&3W+d+i\\
 b-L+i&2W+d+i&3W+e-L+i
 \end{array}
$$
These fit by the choice of $L$ and $e<W$.

When $d=2$ use two special pairs, usually $j=b-2L-1,j+1$.
Give them the dates
$$
      (W+y,3W+e-L),\qquad (W+2,2W+y).                            \tag{4}
$$
We require $e-L+u_j\le y\le W-u_j$, true for $y=W-u_j$
by (1). This gives both waits on each pair. The second date
of the latter pair can change in Section 5. Note the use of
offset 2 for this first visit. The first $L$ crossings need
offsets $3,\ldots,2+L$ when $d=2$.

### Paths

Renumber the remaining $G+2m$ pair losses in decreasing order
as $l_i$. Use the first $G$ labels as guards. Step $i$ takes
$A_i=l_{G+2i-1}$ and $B'_i=l_{G+2i}$. Let $k$ count steps with
$A_i>0$. Guard $j$ starts at $W+d+L+j$ with initial key
$d+L+j$. The starts fit by (1) since
$2(d+L)+G=s+d+L\le W+e$.

From a key $q$, use a step column $x>s$ with later offset
$z=x+{\bf1}_{x\ge y}$. Give its two pairs
$$
             (x,2W+q),\qquad (W+z,\text{tail}),
$$
pass $q$ to the second label and change the key to $z$. Return
each guard in row three at its final key. Zero steps may use
$q=z=x$ on their own, in any of the remaining columns in
$(s,y)$ after placing the positive steps.

Schedule the $m$ tail appointments in increasing order of passed
keys at offsets $d+L+1,\ldots,d+L+m$. All passed keys are
distinct, and a key is at least $d+L$ plus its rank among them.
Thus the following tests suffice, as in the
[earlier paths](adjacent_triples.md#3-the-paths).
$$
 \begin{gathered}
       s<x\le W-d+1,\qquad x\ge q+A_i,\qquad z\le W-B'_i,\\
        \text{final key of guard }j\ \le W-l_j+d+L+j.          \tag{5}
 \end{gathered}
$$
Indeed the tail offset is at most $q\le z-B'_i$.
The row-three keys used are the initial keys and all later
step offsets, each once. This fills the calendar including the
tail, where (4) when present goes just before the last $L$
appointments.

## 4. Placing positive steps

This section handles $d=1$ and also $d=2$ with $G\ge2$.
We first justify the use of $d=1$.

### When the second shift is unavailable

Suppose $h\le U+1$. We claim $G=F-2\ge0$ and, if $k>G$, then
$G\ge1$ and
$$
            3S\le G,\qquad 3S-G\le(8-L)/2\quad(L\ge9).          \tag{6}
$$
For $U>0$, (1) gives $2h\le D-(e+F+2M-1)$.
Only $2L+1$ pairs can contribute to $\psi$, each at most
$e/(3D)$. For $L\ge1$ this gives
$$
         2h/D+\psi\le1+2(L-1)e/(3D)<(2L+2)/3.
$$
It follows that $3S<G$. For the extra bound at $L\ge9$ use
$\psi\le(2L+1)/4$ and $2h/D\le1$ in (2).
For $L=0$, $2h/D+\psi<1$ gives $v\ge0$ and
$W\ge e+b=3e+3v$. We must have $e\ge3v+4$ by the endpoint
test of Section 1 (for $v\ge1$ use $W\ge12v+3$).
Set $Z=2h/D+\psi$. By the first $b-1\ge9v+7$ losses,
$$
 Z\le \frac{4(v+Z)}{9v+7}+\frac2D+\frac19 ,
$$
using $\psi\le e/(3D)\le1/9$. Since $2/19+1/9<2/9$,
substituting $2/3$ on the right gives at most $2/3$ and
the slope is less than one. This gives (6).

Now $U=0$, so $h=1$ and $b-p\ge2L+2$.
When $M\ge2$ the first cut estimate applies, with $b\le W$.
Thus $3S-G\le1+3(1-p)/D-L/2$. Since $G$ is integral,
$G\ge-1$. For $G=-1$ use (3), excluding $L=3$ immediately.
At $L=0$ we have $b=2M+3\le W-2$ by $W\ge3M-1$ and
$W\ge18$. Then $S\le-1+(b+2)/D<0$, impossible.
If $k>G$, then $p\ge G+2k-1$ and
$b-p\le2(m-k)+2L+1$. Since $W\ge b+M-2=G+2m+2L-4$,
$$
                (3S-G)D\le15-6k-2G+2L-LD/2 .
$$
This is strictly negative. For $G=0$ use $L\ge2$, for $G=1$
use $L\ge1$, and otherwise use $k\ge3$. It also gives the
extra bound of (6).

Finally suppose $U=0$, $M\le1$. If $F\le2$ then $b\le2L+6$ and
$$
 2/D+\psi\le2/19+(2L+6)\min\{1/4,(2L+3)/(57+2L)\}<(2L+2)/3 .
$$
Use the fraction for $0\le L\le5$ and $1/4$ thereafter.
This contradicts $G\le0$. If $k>G\ge1$ then $m\le3$ gives
$b-p\le2L+3$, so $3S-G\le6/19+1/4-L/2$. At $L=0,1$
use instead $\psi\le(2L+3)(2L+3)/(57+2L)$ to get (6).
This proves the claim.

### Single steps and charging

If $k=0$ use only zero steps. Otherwise $p\ge G+2k-1$, so put
$$
    K=(W-e-G)/2\ge k,\qquad X=\max(s,\lfloor K\rfloor+d+L).
$$
For $i\le k$, (1) gives
$$
 \begin{gathered}
 A_i\le K+1-i,\qquad B'_i\le K+1/2-i,\qquad l_j\le K+G/2,\\
          X\le W-K-1,\qquad X\le W-K-G/2+2+L.                \tag{7}
 \end{gathered}
$$
For the last line use $W=2K+e+G$ and $G\le2e-m$ by
$3v<e$. For $d=2$, $U\le(K-m)_+$. Hence guard $j$ with
just one step $i\ge j$ can take column $X+j<y$ by (7),
satisfying (5). This covers $k\le G$.

Assume $k>G\ge1$. Set
$$
 R=s+k-1-{\bf1}_{d=1},\qquad \mu=3(W-R)/(5W+R).
$$
Here $0<R<W$. First suppose
$$
                  \sum_i f(l_i/W)\le G\mu .                    \tag{8}
$$
Process the guards in order. Take the longest remaining prefix
of positive steps with total $A_i$ at most $W-R-l_j$ for
guard $j$. If none fit and positive steps remain, take one.
All positive steps are assigned, by the
[closed path estimate](adjacent_triples.md#51-charging-closed-paths).
Indeed, if any remained then each guard would have at least
one step, and its loss, assigned first losses and next waiting
first loss would sum to more than $W-R$. That estimate with
$c=1-R/W$ charges strictly more than $\mu$ to the guard and
its assigned steps alone, contradicting (8).

Mark every one-step path first at $X+j$. On every path with
two or more steps, use a virtual predecessor $s$, then the
least unused column at least the predecessor plus $A_i$, taking
that column as the new predecessor. There are at most $k-2$
other columns to skip on this increasing path. Thus the final
key is at most
$$
         s+k-2+W-R-l_j=W-l_j-{\bf1}_{d=2}.
$$
This suffices in (5) since $B'_i\le l_j$ and $l_j\ge U$ at
$d=2$. It also puts every step below $y$.

### Failure of charging

When (8) fails we will prove
$$
                 k\le3G,\qquad 4K\le3(k+G)+L+1 .              \tag{9}
$$
Write $J=2W-5R$ and $A=2GD/(5W+R)$, so $G/3<A<G/2$.
Then $G(3\mu-1)D=AJ$. Failure implies $AJ<(3S-G)D$.
Using $W\ge e+G+2k$ and $m\ge k$ gives
$$
 \begin{array}{c|cc}
 d&J\text{ at least}&4K\text{ at most}\\\hline
 1 & k-3G-L+7&3(k+G)+L-7+J\\
 2 & k-3G-L+1&3(k+G)+L-1+J .
 \end{array}
$$
For $d=1$ we have $J<0$ by (6). If $k>3G$ then
$J\ge8-L$, so $L\ge9$. Thus $AJ>(8-L)D/2$ by $A<D/2$,
contradicting (6).

For $d=2$ we have $M=m\ge k>G\ge2$. From (2),
$3v=G-2L-4$ and $p\ge G+2k-1$ we obtain
$$
      (A-1)J < G+2-k+7L-(2L-3\xi)D .                           \tag{10}
$$
Indeed $R=G+L+k+1$ and the upper bound on $(3S-G)D$
before subtracting $J$ is
$2W-G+2L-6-3p-(2L-3\xi)D$.

For $L\ge1$ the right side of (10) is at most
$G+2-k+L(7-D/2)<0$. This forces $J<0$ if $G\ge3$.
For $G=2$ we have $L\ge2$ by congruence. At $J\ge0$ (10)
would give
$$
          0<4-k+L(7-D/2)+(2W-5(3+L+k))/3 ,
$$
impossible for $W\ge18$, $k\ge3$, $L\ge2$. Thus $J<0$ in
all cases. If $k>3G$ then $J\ge2-L$ and $D\ge G+14$ by
$W\ge e+G+2k$. The left side of (10) is at least $-LG/2$,
a contradiction.

For $L=0$ we have $G\ge4$. At a deadline cut $\xi=0$, so
the right side of (10) is at most one. If $J\ge0$ then
$R\le2W/5$ gives $A-1>10G/27-1\ge13/27$.
Thus $J\le2$, and $k>3G$ is impossible as then $J\ge2$
and the right side is negative. In the remaining count cut
$p\ge G+2m+1$, $k=m$ and $3D\xi\le m-1$. Substituting
this stronger bound for $p$ reduces the right side of (10)
to at most $G-5$. Here $J\ge k-3G+5$. Again $J\le2$
since $3(10G/27-1)>G-5$, and $k>3G$ is impossible.
This proves (9).

### The batches

Use guard $l$ for steps $i=jG+l$, $1\le l\le G$, in
increasing order of $j=0,1,2$. Use columns
$$
       x_i=i+z_j,\quad z_0=X,\qquad
       z_j=z_{j-1}+(A_{jG+1}-G)_+
$$
on nonempty batches. The columns strictly increase and every
displacement from the preceding key is at least $A_i$.
It suffices to have
$$
           z_j\le W-K-1,\qquad z_j+jG\le W-K-G/2+2+L
$$
by (7), giving $x_i<y$ and both upper bounds in (5).
For $j=0$ use (7). Otherwise $X\le K+d+L$ by $K\ge k>G$,
and the two possible increments are at most
$(K-2G)_+$ and $(K-3G)_+$. By (9) the latter is at most
$(L+1)/4$. Thus
$$
 \begin{split}
 z_j-X &\le (K-2G)_++(L+1)/4\le m+L+d+G-2,\\
 z_j-X+jG &\le
 \begin{cases}
     \max(G,K-G)&j=1,\\
     \max(2G,K)+(L+1)/4&j=2
 \end{cases}
 \ \le m+2L+d+G/2+1 .
 \end{split}
$$
Use $m\ge k>jG$ and $K\le3(m+G)/4+(L+1)/4$.
Since $e=m+2L+2d-1$, these are the required bounds.

## 5. Zero or one ordinary guard after two shifts

Assume $d=2$, $G=F\le1$, $m=M$. We will place all positive
steps on one path. From the actual key $q$ take $x=q+A_i$
and update $q$ to $x+{\bf1}_{x\ge y}$. If its initial key is
$q_0$ and its guard has loss $l$, it suffices to prove
$$
              q_0+k+l+\sum_{i=1}^k A_i\le W                    \tag{11}
$$
for $k>0$. Then even allowing the crossing of $y$, each step
fits by (5), since $l\ge B'_i$. If $x<y$ then $x<W$ and
otherwise $x<z\le W$. Zero steps still have room below $y$.

### No ordinary guard

By (3), $L=1$, $v=-2$, $m\ge1$, $e=m+5$, $b=2m+4$, $s=3$.
We have
$$
                W\ge3m+2,\qquad D\xi\le m+2-p/2
                 \quad\text{or}\quad D\xi\le(m+1)/3 .
$$
Indeed at $m=1$ use $B_i\le2W+3$. For $m\ge2$ in the first
cut estimate, $j=1$ gives the first bound on $\xi$, and
$j=0$ gives the second. The count cut is impossible, since
$p\ge2m+1$, $D\xi\le m+1$ and $SD\le D\xi-p-2$ by (2).
In particular
$$
 SD\le m-p,\qquad
 2h\ge2D-3m-6
$$
by the first line of (2) and $D\psi\le b-p+D\xi$.
Thus $h\ge u_1+2$ by $2u_1\le W-e$ (also if $u_1=0$).
Use (4) with $j=1$ and
$$
                   y=\max(W-h+2,m+4+u_1).
$$
We have $s+m<y\le W-u_1$. Use the second pair in (4) as
the guard, with $l=u_2$ and initial key $q_0=y$. Give it
its return at the final key in row three, freeing $y$ as
a key for the first step when one is needed. This change
preserves the partition of occupied dates.

Each $A_i$ at rank $2i+1$ is at most its predecessor.
Consequently $u_2+\sum A_i\le\sum u_j/2\le WS$.
For $k>0$ we have $p\ge2k+1$ and
$$
       y+k+WS\le\max(5m/2+4,(W+3m+3)/2)+k-p\le W
$$
by $W\ge3m+2$. This gives (11). An empty path leaves (4)
unchanged.

### One ordinary guard

Here $q_0=s=L+3$. We first try $j=1$ in (4), $y=W-u_1$.
Then $l=u_3$, $A_i=u_{2i+2}$, so $l+\sum A_i\le WS$
by pairing with predecessors, and $p\ge2k+2$ when $k>0$.

For $L=3$ we have $v=-3$, $e=m+9$, $b=2m+9$,
$W\ge3m+7$ and $\xi\le3/2$ by the cut estimates. These
last two bounds hold also at $m\le1$ by $W\ge18$ and
$D\xi\le b(e-4)/3$. Thus $s+m<y$ by $y\ge(W+e)/2$.
We have $2h\ge3D/2-b\ge W-e+4$ by (2), so $u_1+2\le h$.
Also $S\le1/2-(p+1)/D$, which gives (11) by $s=6$,
$W\ge18$ and $p\ge2k+2$.

For $L=0$ we have $v=-1$, $e=m+3$, $b=2m+3$,
$W\ge3m-1$ and either $\xi=0$ or
$p\ge2m+2$, $3D\xi\le m-1$. For $m\le1$ use
$B_i\le2W+2$. Thus $s+m< W-u_1$ by $W\ge18$ and
$2u_1\le W-e$. If $u_1+2\le h$, use the indicated choice.
For $k>0$ we have
$$
        S\le1-(p+3-D\xi)/D\le1-(k+4)/D
$$
by (2), giving (11) since $s=3$.

Otherwise $h\le u_1+1$. Then $SD\le m+1-p+D\xi$ by (2),
excluding $p\ge2m+2$. Thus $\xi=0$, $p\le m+1$, and we
use $j=b-1$, $y=W$ in (4). The guard has loss $u_1$.
By pairing each $A_i$ with its predecessor, $\sum A_i\le WS$,
so for $k>0$, using $p\ge2k$,
$$
  3+k+u_1+\sum A_i\le3+k+(W-m-3)/2+m+1-p\le W .
$$
This proves (11), finishing the mixed construction.
Restore all omitted visits by (1). $\square$

## 6. Finite checks

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_late_pairs.py --limit 44 --trials 300000 --stride 200
~~~

The [checker](../../scripts/mixed_horizon/check_late_pairs.py) implements
the construction after the reductions in Section 1, including both
choices of the special pairs. For $18\le W\le44$ it takes all
allowed counts with a common pair deadline and, for each such
deadline, the least and greatest possible $h$. It checks the
resulting 28,324 calendars. A separate seeded sample at
$18\le W\le220$ allows unequal pair deadlines. Of 300,000 trials,
160,782 passed the filters, including 127,408 with $L>0$,
nine using the high initial key in Section 5 with positive steps,
and five using $j=b-1$ there. Every calendar passed the full
date and gap tests. Every 200th accepted index from zero in
each loop also passed recomputation of the mixed horizon and
restoration, 142 and 804 cases respectively. These samples
do not cover all branches of the construction.

Seven separate regressions include two batches, three batches
and the choice of offset 2 in (4). In the last case, at $W=18$,
$r=2$, $h=15$ with six copies of $39$, the earlier rule using
$W+s$ in (4) would use day 21 twice and miss day 20. All seven
corrected calendars passed including restoration.
