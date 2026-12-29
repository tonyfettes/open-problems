# One more day at the mixed horizon

[Mixed horizon](mixed_horizon.md) · [Restoration](second_visit_exchange.md) · [Constructor](../../scripts/mixed_horizon/check_extra_horizon.py)

Let $W$ be the minimum deadline. Sort all the numbers
$d_i,\lceil3d_i/2\rceil,2d_i+1$ into a list $p_j$, and let
$T=\max(\{0\}\cup\{j:p_j<j\})$.

**Theorem.** At density at most one, $T\le3W+1$ suffices for
three visits. The [earlier theorem](mixed_horizon.md) covers
$T\le3W$ without density. The extra day needs a hypothesis, as
shown by $(W^W,2W+1)$.

This proof is analytic. Sections 1 and 2 also give sufficient
conditions for arbitrarily many extra days.

## The surviving tasks

Let $T=3W+e$, $e\ge1$. Keep the first $T$ entries. Later entries
are at least their ranks and hence can be restored by the
[three insertion rules](second_visit_exchange.md). There are
$a$ triples, $b$ pairs and $c$ singles, each group sorted by
deadline. Write their respective deadlines as $D_i,B_i,C_i$.
Put $p=W-a$, $q=p-b$, $v=\lceil T/2\rceil$. Then
$$
  3a+2b+c=T,\qquad c=3p+e-2b,\qquad
  2B_i+1\ge T+i,\qquad 3C_i\ge2(T+i)-1.                  \tag{1}
$$
Indeed the omitted third visits of pairs and second visits of
singles have ranks at least $T+i$ within their respective lists
of omissions added to $T$. In particular $B_i\ge v$, $C_i>2W$.
The minimum task survives as a triple. A column $j$ means
$j,W+j,2W+j$. Assign all unspecified dates to singles in order.

Say $h$ triples qualify if $0\le h\le a$ and
$D_{a-h+i}\ge W+i$ for $1\le i\le h$.

## 1. Using long triples

Suppose $e$ triples qualify and $b+e\le W$.

If $b\ge p$, finish $g=b-p$ shortest triples in consecutive
blocks of three at the start. Use the next $c$ days for the singles.
These opening dates end at $3g+c=b+e\le W$. Give the remaining
$W-b$ triples first dates $b+e+1,\ldots,W+e$ and gaps $W$.
The last $e$ first dates fit by qualification. Pair $i$ uses
$W+e+i,2W+e+i$. The first date fits by (1) and $i+e\le W$.
These blocks partition the calendar.

Otherwise use columns $p+e+1,\ldots,W$ for the first $a-e$
triples. Give the qualifying triples
$(W+i,2W+i,3W+i)$ for $1\le i\le e$.
Put the pair returns at $2W+e+q+i$ in order, and use increasing
free first dates in
$$
                       (v-W+q,v].                            \tag{2}
$$
This interval of length $a+b\le W$ lies through $2W$ and contains
at most one visit per triple. There are at least $b$ dates, and
the gap for pair $i$ is at most $3W+e-v\le v$.
The only singleton slots beyond $2W$ are $2W+e+i$ for
$1\le i\le q$. Their ranks are $c-q+i=b+2q+e+i$, so (1)
gives the required deadlines.

## 2. Splitting the extra dates between triples and pairs

Suppose $h$ triples qualify and
$$
             r=e-h>0,\qquad \min(p,b)\ge2r,\qquad c\ge e .
$$
In particular $2b\le3p$. Set $s=\lceil(W-h)/2\rceil$.
Use the following dates for the qualifying triples and last $r$ pairs.
$$
 \begin{aligned}
   &(W+i,2W+i,3W+i) &&(1\le i\le h),\\
   &(W+h+s+i,3W+h+i) &&(1\le i\le r).
 \end{aligned}
$$
For the pairs the gap $2W-s$ is at most $v$. The first date fits
by $2B_{b-r+i}+1\ge3W+h+b+i$ and $b\ge2r$.

If $q+r>s$, then $p\ge s+r$. Use columns $h+p+1,\ldots,W$
for the other triples. Use (2) for the first $b-r$ pairs,
avoiding the already assigned pair dates. The same count works
after losing at most $r$ slots. Their returns are $2W+q+e+i$,
ending at $2W+h+p$. The late singles at $2W+h+i$ for
$1\le i\le q+r$ have ranks $b+2q+h+i$, sufficient by (1).

Now suppose $q+r\le s$. Put
$$
              L=\max(\lceil p/2\rceil,q+r),\qquad H=p-L .
$$
Then $r\le H\le L\le s$ and $s+H\le W-h$.
Among columns $h+1,\ldots,W$ leave free the columns $h+i$ for
$i\le L$ and $h+s+i$ for $i\le H$, starting both lists at 1.
Give every other such column to a triple. For the following
instructions write $x_i=h+i$, $y_i=h+s+i$.
Always take the $H$ pairs $(W+x_i,2W+y_i)$.

* If $b\le p$, take one more pair ending at $2W+x_i$ for
  $q+r<i\le L$. Start it at $y_i$ for $i\le H$ and at $W+x_i$
  otherwise. This gives $H+L-q-r=b-r$ ordinary pairs.
  The late singles are exactly the same as in the preceding case.
* If $b>p$, put $g=b-p\le H=\lfloor p/2\rfloor$.
  For $1\le i\le H$ take $(y_i,2W+x_i)$ if $i>r$ or $i\le g$,
  and $(x_i,W+y_i)$ if $r<i\le g$. If $L>H$ also take
  $(W+x_L,2W+x_L)$. This adds $H-r+g+(L-H)$ pairs, giving
  $b-r$ ordinary pairs in total. The late singles at $2W+x_i$
  for $g<i\le r$ have ranks $c-r+i=p+h-2g+i$, sufficient by (1).

The ordinary pairs use distinct free dates. In particular
$W+y_i$ for $i\le r$ is reserved for the last $r$ pairs.
All ordinary firsts and gaps are at most
$\max(W+h+s,2W-s)\le v$. This completes both constructions.

## 3. Exhausting the cases for one extra day

Set $e=1$. Since every retained entry is strictly below $T$,
$B_i\le2W$ and $C_i\le3W$. Thus $b\le W$ by (1).
If $D_a>W$ and $b<W$, Section 1 applies. Otherwise either
$b=W$ or all triples have deadline $W$. In the latter case
$$
 1\ge a/W+b/(2W)+c/(3W)=1+(2-b)/(6W),
$$
so $b\ge2$. The case $W=1$ is impossible at density one
with further tasks. If $c\ge1$, $3p=2b+c-1$ gives $p\ge2$,
and Section 2 applies with $h=0$.

It remains to treat $c=0$. Write $p=2g-1$, $b=3g-1$, so
$2g\le W$. Put $m=\lfloor(W-1)/2\rfloor$ and
$q_i=2W-B_i$, in decreasing order. These are in $[0,m]$.
Define
$$
 R_i=q_{2i}\ (1\le i<g),\qquad
 H_i=\max(g-1,q_{2g+i-1})\ (1\le i\le g).
$$
We claim
$$
                    \sum R_i+\sum H_i\le(g-1)W.               \tag{3}
$$
If $q_b\le g-1$, the left side is at most
$(2g-2)m+g-1$. This covers $b=W$, since then $B_b=2W$.
Otherwise all triples have deadline $W$ and no maximum in $H_i$
increases its argument. The harmonic mean bound from
$\sum 1/B_i\le p/W$ gives average $q_i$ at most
$2W-bW/p=(g-1)W/p$. The $p$ selected terms have average no
larger than the full average. Indeed their indices are
$2,4,\ldots,2g-2$ and $2g,\ldots,3g-1$, so in every prefix
their proportion is at most $p/b$ (for $g=1$ the first list
is empty). Sum by parts against the nonincreasing $q_i$.
This proves (3).

Choose integers $Z_i$ for $1\le i<g$ satisfying
$$
      H_i+1\le Z_i\le W-R_i,\qquad \sum Z_i=\sum H_i .
$$
Each interval is nonempty by $2m+1\le W$. The minimum sum
fits since $H_g\ge g-1$ and the maximum suffices by (3).
Use $p$ free columns $x_1,\ldots,x_p$ with
$$
 x_1=m+1-H_1,\quad
 x_{i+1}-x_i=Z_i-H_{i+1},\quad
 x_{g+i}-x_{g+i-1}=Z_i-H_i\quad(1\le i<g).
$$
All spacings are positive. Summation gives $x_g=m+1$ and
$x_{g+i-1}-x_i=H_i$ for $1\le i\le g$, so $1\le x_1\le x_p\le W$.
Use all other columns for the triples.

Pair 1 gets $W+x_g,T$. Both waits are at most $v$.
For $1\le i<g$, give pairs $2i,2i+1$ respectively
$$
       (x_i,W+x_{g+i}),\qquad (W+x_i,2W+x_{g+i}).
$$
The gap $W+Z_i$ is at most $2W-R_i$. Give pair $2g+i-1$
the dates $x_{g+i-1},2W+x_i$ for $1\le i\le g$. The gap is
$2W-H_i$. All first dates fit since $W+x_g\le v$.
These pairs partition the free columns and the extra date.
This proves the theorem.

## 4. Scope and replay

For $e\ge2$ these sufficient conditions need not apply. For
example $(3,4,4,6)$ has density one and demands $(3,3,3,2)$
at $T=11$. Here $p=0$ and neither of the two longer triples
reaches $W+2$. Both constructions miss it, yet the full word
$A,A,B,C,A,D,B,C,B,C,D,D$ works in deadline order.
In particular the proof of (3) uses both the parity imposed by
$c=0,e=1$ and the absence of a longer triple unless $b=W$.
Those deductions do not extend as stated to larger $e$.

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_extra_horizon.py --width 28 --odd 9 --trials 2000 --tasks 7
~~~

The checker tests layouts with the tight rank bounds in (1),
including every qualifying split at these widths. It separately
checks the column construction with the stated density bound
or $B_b=2W$, and 2,000 seeded tests. The profile loop takes
$2\le n\le7$, $2\le W<n$, $d_n\le3n$, $\rho\le1$ and $T>3W$.
It audits every date and replays the restoration rules for
each construction that applies. Of 3,854 such profiles all 1,194
with $e=1$ were covered, plus 903 with larger $e$.
The latter include 588 of 641 with $e=2$. Seven profiles
used both long triples and crossing pairs after the separate
rules failed. These are finite checks only.
