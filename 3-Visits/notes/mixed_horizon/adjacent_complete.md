# Two adjacent triple deadlines at density one

[Three visits](../../README.md) · [Mixed horizon](second_visit_exchange.md) · [Late pairs](late_pairs.md) · [Long end](adjacent_long.md) · [Checker](../../scripts/mixed_horizon/check_adjacent_complete.py)

**Theorem.** Let $W$ be the minimum deadline of an instance of density
at most one, and let $T$ be its [mixed horizon](second_visit_exchange.md).
If every task retaining three visits at $T$ has deadline in
$\{W,W+1\}$, then the original three-visit instance is schedulable.
There is no restriction on $W$, $T$, or the deadlines and multiplicities
of the remaining tasks.

This closes the middle interval left open between
[small relative excess](adjacent_width.md) ($T\le3W+W/100$) and the
[long-end construction](adjacent_long.md) ($4(T-3W)\ge3W$). The
analytic construction below covers the entire remaining region
$W\ge17$, $4\le T-3W<3W/4$, $0<c<T-3W<b<3(T-3W)$. The overall theorem
inherits the existing finite dependencies of [three extra days](two_extra_days.md),
[late pairs](late_pairs.md), [many singles](adjacent_singles.md),
[the long end](adjacent_long.md) and
[fixed-count certificates](../fixed_count/box_counts.md) through 30
active tasks.

Five refinements remove the $e\le W/100$ restriction from
[the small-excess proof](adjacent_width.md):

1. Order the pair cut $L$ **before** the single cut $z$, use the exact
   $d$-dependent thresholds $2W+d+i$ and $3W+d+L+i$, and cap $z$ by
   $\lfloor(W-b+e-L-2d)/2\rfloor$. Whenever that cap binds,
   $G\ge W-e+L-1\ge p$, so every step has zero loss.
2. Split the single-visit excess at $3D=3W+3$ rather than $3W+2$, so the
   linear term $2c/D$ cancels the triple shortfall $-6r/D$ exactly and
   leaves a negative slope in both $L$ and $z$ throughout $4e<3W$.
3. Split early singles at $C_{\rm thr}=\lceil27W/10\rceil$. Only the
   $n_-$ extra full columns forced by short singles ($C_i<C_{\rm thr}$)
   enter the prefix $Q=d+L+\max(z,n_-)$; the remaining $n_{\rm after}$
   full columns take the lowest unused columns after placing the
   positive steps, where $R>2/5$ guarantees $2W+x+1\le C_{\rm thr}$.
   Every short single contributes strictly more than $2/9$ to $2\chi_-$,
   strictly dominating the $n_-$ penalty in closed-path charging.
4. Separate zero-loss steps from positive steps and use both front and
   back single-step guard assignments for $k\le G$, closed-path charging
   and three-batch placement for $k>G$.
5. In the three-tail-triple fallback ($d=3$, $L=z=0$), swap the roles of
   the two guards for $H=2$ at $q=0$, move one low single from $2W+3$
   (or $2W+4$) to $2W+y+1$ for $H\in\{2,3\}$ at $q\ge1$, and place
   excess $H=1$ zero-loss steps consecutively above $y$ via pairs of
   deadline at least $2W+1$.

## 1. Remaining region and cuts

Use [restoration](second_visit_exchange.md) with the sorted bounds
$d,\lceil3d/2\rceil,2d+1$ and keep only visits of bound strictly below
$T=3W+e$. By [three rows](mixed_horizon.md), [three extra days](two_extra_days.md),
[one triple deadline](splitting_pairs.md), [no singles](late_pairs.md),
[many singles](adjacent_singles.md), [long horizons](long_horizon.md),
[the long end](adjacent_long.md), [the variable cut](mixed_tail.md),
[proportional reservations](sparse_reservations.md) and
[fixed-count certificates](../fixed_count/box_counts.md) through 30
active tasks, we may assume
$$
\begin{gathered}
 W\ge17,\qquad 4\le e<\tfrac34W,\qquad 1\le h<a=W-r,\qquad 0<c<e\le b<3e,\\
 3r=2b+c-e,\qquad b+c<3a,\qquad 2(b+c)\le T-2,\qquad a+b+c>30,\\
 \frac{a-h}{W}+\frac{h}{D}>\frac25,\qquad 3b+2c<3W+e, \\
 3W+e+i-1\le2B_i,\quad 3B_i\le6W+2e-2,\qquad
 6W+2e+2i-1\le3C_i,\quad C_i<3W+e, \tag{1}
\end{gathered}
$$
where $D=W+1$, $a,b,c$ count retained triples, pairs and singles, $h$
counts triples of deadline $D$, and $B_i,C_i$ are sorted within groups.
In fact $b\ge e+1$: if $b=e$ then $3r=e+c$ and density gives
$$
 0\ge \frac1{WD}-\frac{e+c}{3D}+\frac{3e}{2(3W+e-1)}+\frac{c}{3W+e-1}
  > \frac{e(3W-2e-2c+11)+8c}{6D(3W+e-1)}>0,
$$
since $2e+2c\le4e-2<3W-2$.

Write $u_i=(2W-B_i)_+$, $p=\#\{i:u_i>0\}$, $f(x)=x/(2-x)$ and
$$
 S=\sum_{i=1}^b f(u_i/W),\quad
 \psi=\sum_{i=1}^b\frac{(B_i-2W)_+}{B_i},\quad
 \chi=\sum_{i=1}^c\frac{(C_i-3W)_+}{C_i},\quad
 \chi_-=\sum_{i=1}^c\frac{(3W-C_i)_+}{C_i}.
$$
By (1), $2u_i\le W-e-i+1$ for $i\le p$, so $p\le W-e-1$. Multiplying
the density bound by $6W$ and substituting $6r=4b+2c-2e$ yields
$$
          3S+2\chi_-\le b-2e+\frac{6h}{D}+3\psi+2\chi.          \tag{2}
$$

### Choosing $d$, $L$ and $z$

Let $L_2$ be the largest integer $0\le L_2\le\min(\lfloor(b-p)/2\rfloor,\lfloor(e-3)/2\rfloor)$
satisfying $B_{b-L_2+i}\ge2W+2+i$ for $1\le i\le L_2$. Since $b>e$ and
$2L_2\le e-3$, we have $b-2L_2\ge4$. Set $U=u_{b-2L_2-1}$.

* If $h\ge U+2$, set $d=2$ and $L=L_2$.
* Otherwise ($h\le U+1$), set $d=1$ and let $L\ge L_2$ be the largest
  integer $0\le L\le\min(\lfloor(b-p)/2\rfloor,\lfloor(e-3)/2\rfloor)$
  satisfying $B_{b-L+i}\ge2W+1+i$ for $1\le i\le L$.

In both cases $b-2L\ge4$, and for $d=1$ we still have
$h\le u_{b-2L-1}+1$ by monotonicity of $u_i$. Next put
$$
 z_{\rm cap}=\left\lfloor\frac{W-b+e-L-2d}{2}\right\rfloor.
$$
We always have $z_{\rm cap}\ge0$. Indeed $3b+2c\le3W+e-1$ and
$2L\le e-3$ give $W-b+e-L-2d\ge(e+4c-13)/6$, which is nonnegative for
$e+4c\ge13$. For $e+4c\le12$ we have $e\le8$: if $e\le6$ then $L\le1$
and either $2e+2c\ge14$ or $b\le14$ with $W\ge17$; if $e\in\{7,8\}$ then
$c=1$, $L\le2$ and $3b+2\le3W+e-1$ forces $b\le W+1$.

Let $z$ be the largest integer $0\le z\le\min(c,e-2L-3,z_{\rm cap})$
satisfying $C_{c-z+i}\ge3W+d+L+i$ for $1\le i\le z$. Define
$$
 G=b-2e+2(L+z+d),\qquad m=e-z-2L-2d+1\ge0,\qquad s=G+L+d.
$$
Since $2b+c-e=3r$, we have $s-(c-z)=b-2e-c+3(L+z+d)\equiv0\pmod3$.
Put $t=(s-(c-z))/3\in\mathbb Z$ and $n=(-t)_+$.

### Splitting early singles

Set $C_{\rm thr}=\lceil27W/10\rceil$. Let $c_-$ count singles among
$1,\ldots,c-z$ with $C_i<C_{\rm thr}$. Put
$$
\begin{gathered}
 n_-=\begin{cases}(c_--s-2n)_+&n>0,\\0&n=0,\end{cases}\qquad
 Q=d+L+\max(z,n_-),\qquad P=Q+G,\\
 n_{\rm before}=\min(n,\max(z,n_-)),\qquad
 n_{\rm after}=(n-\max(z,n_-))_+.
\end{gathered}
$$
Note that $\max(z,n_-)+n_{\rm after}=\max(z,n)$ and $n_{\rm before}+n_{\rm after}=n$.
We record five unconditional inequalities.

1. **$Q\le e-1$.** If $n_-\le z$ then $Q=d+L+z\le d+e-L-3\le e-1$.
   Otherwise $3Q\le3(d+L+n)=2e+c-b-3z\le2e-2<3(e-1)$.
2. **$P+m+n_{\rm after}\le W-d+1$.** If $n\le z$ then $n_{\rm after}=0$
   and $P+m=b-e+L+2z+d+1\le W-d+1$ by $z\le z_{\rm cap}$. If $n>z$ then
   $3(P+m+n_{\rm after})=3(d+L+n+G+m)=3r+3-2L-2d\le3(W-d+1)$ since
   $r\le W-2$.
3. **$2Q+G\le W+e-2$.** If $n_-\le z$ then adding $2z\le W-b+e-L-2d$
   and $2z\le2e-4L-6$ gives $2Q+G=b-2e+4L+4z+4d\le W+e-L+2d-6\le W+e-2$.
   If $n_->z$ then $3(2Q+G)\le3(2d+2L+2n+G)=6d+6L+b-2e+2c$. Since
   $3b+2c<3W+e$ and $b>e$ give $b+2c<3W-e$, this is at most
   $3W+2e+3\le3W+5e-6$ by $e\ge4$.
4. **Low and split single columns fit.** If $n_{\rm before}>0$, then
   $3(d+L+n_{\rm before})\le3(d+L+n)=2e+c-b-3z\le2e-2<2e+1$, so
   $2W+d+L+n_{\rm before}\le C_1$ by (1). If $n_{\rm after}>0$, then
   $n>z$ and any column $x\le P+m+n_{\rm after}$ satisfies
   $3x\le3r+3-2d$, hence $x\le r$. By $(a-h)/W+h/D>2/5$ we have
   $a>2W/5$, so $r\le\lceil3W/5\rceil-1$. Even with a $+1$ shift,
   $2W+x+1\le2W+\lceil3W/5\rceil\le\lceil27W/10\rceil=C_{\rm thr}$ for
   all $W\ge17$.
5. **Short-single credit.** If $n_->0$ then $c_-=s+2n+n_-\ge3n_-+G+L+d$
   singles satisfy $C_i<27W/10$, each contributing more than
   $2(3W/10)/(27W/10)=2/9$ to $2\chi_-$. Thus
   $$
                2\chi_->\frac23n_-+\frac29(G+L+d).               \tag{3}
   $$

## 2. Excess bounds and small guard counts

Write $h=a-1-\Delta_h$ with $\Delta_h\ge0$. Split $\psi$ at $2D=2W+2$
and $\chi$ at $3D=3W+3$:
$$
 3\psi\le\frac{3(b-p)}{D}+3\xi,\qquad 2\chi\le\frac{2c}{D}+2\eta_3,
$$
where
$$
 \xi=\sum_{B_i>2D}\frac{W}{D}\frac{B_i-2D}{B_i},\qquad
 \eta_3=\sum_{C_i>3D}\frac{W}{D}\frac{C_i-3D}{C_i}.
$$
Substituting $6h/D=6-(6r+12+6\Delta_h)/D$ and $6r=4b+2c-2e$ into (2)
cancels $2c/D$ completely. For $d=2$, using $2e-b=2L+2z+4-G$, we get
$$
 3S+2\chi_-\le G+2+\frac{2L+2z-G-3p-6\Delta_h-8}{D}
               +(3\xi-2L)+(2\eta_3-2z).                         \tag{4}
$$
Every summand of $\xi$ and $\eta_3$ is strictly below $1/5$ because
$4e<3W$: $(2e-8)/(6W+2e-2)<1/5$ and $(e-4)/(3W+e-1)<1/5$.

### Boundary cuts

* **$z=z_{\rm cap}$:** Here $2z\ge W-b+e-L-2d-1$, so
  $G=b-2e+2L+2z+2d\ge W-e+L-1\ge p$. Hence all $m$ steps have zero loss.
* **$z=e-2L-3$:** Here $m=4-2d$ and $G=b-2L+2d-6\ge2d-2$. For $d=2$ we
  have $G\ge2$ and $m=0$. For $d=1$ we have $G\ge0$ and $m=2$.
* **$2L\ge e-4$:** Since $b\ge e+1$, $G\ge2d-3+2z$. For $d=2$ we have
  $G\ge1$ and $m\le1$, so $k\le1\le G$. For $d=1$ we have $m\le3$.

### Main cuts ($2L\le e-5$ and $z<\min(e-2L-3,z_{\rm cap})$)

For $d=2$ we bound $3\xi$ and $2\eta_3$ by maximality of $L$ and $z$.

* In the **deadline cut** for $L$, some $0\le j\le L$ has
  $B_{b-L+j}\le2W+2+j$, so (1) gives $b-L+j\le W-e+2j+5\le W+2$.
  Thus $3\xi\le\frac{3W}{D}\frac{(b-L+j)j}{2D+j}+\frac35(L-j)\le\frac32 L$
  (strict for $L>0$), and also $3\xi\le\max(\frac{3b}{2W},\frac35)L$.
* In the **count cut** for $L$ ($b-p\le2L+1$), each of the at most
  $2L+1$ pairs beyond $2D$ contributes at most $\min(3/5,(e-4)/D)$ to
  $3\xi$. For $L=0$, $3\xi\le(e-4)/D\le(m-1)/D$.
* For $z$: if $z=c$ then $2\eta_3<\frac25 z$. Otherwise some
  $0\le j_2\le z$ has $C_{c-z+j_2}\le3W+2+L+j_2=3D+(L-1)+j_2$. The
  prefix contributes at most $\frac{2c}{3W}((L-1)_++j_2)<\frac12((L-1)_++j_2)$
  by $c<e<3W/4$, and the suffix contributes less than $\frac25(z-j_2)$.
  Hence $2\eta_3<\frac{2c}{3W}(L-1)_++\frac12 z<\frac12(L-1)_++\frac12 z$.

Combining $\max(\frac{3b}{2W},\frac35)+\frac{2c}{3W}=\max(\frac{9b+4c}{6W},\frac35+\frac{2c}{3W})<\max(\frac{3(3W+e)}{6W},\frac{11}{10})<\frac{15}{8}$
(by $3b+2c<3W+e$ and $4e<3W$) yields, in the deadline cut for $L$,
$$
        (3\xi-2L)+(2\eta_3-2z)<-\frac18L-\frac32z.              \tag{5}
$$
In particular, since $W\ge17$ gives $2/D<1/8$, (4) gives
$$
 3S+2\chi_-<G+2-\frac{G+3p+6\Delta_h+8}{D}                      \tag{6}
$$
whenever $L$ stops by a deadline cut, and also whenever $L\ge2$ in the
count cut (where $3\xi+2\eta_3-2L-2z<\frac65L+\frac35+\frac12(L-1)+\frac12z-2L-2z=\frac1{10}-\frac3{10}L-\frac32z<-\frac{2L}{D}$).
At $L=1$ in the count cut, $2\eta_3<\frac12 z$ and
$3\xi\le\frac{3(e-4)}{D}<\frac95$ gives $3\xi-2L<-\frac15<-\frac2D$.

### Consequences for $G\le0$

* **$d=2$, $L+z>0$:** We claim **$G\ge0$**, and $G=0$ occurs only for
  $(L,z)\in\{(0,1),(1,0),(2,0)\}$, always with $3S<1$. Indeed (4)–(6)
  exclude $G\le-2$, and also exclude $G=-1$ whenever $z\ge1$ (since
  $1-\frac32z<0$). For $G\le0,z=0,L\ge1$:
  - In the count cut, $p\ge b-2L-1$ and $3\xi+2\eta_3-2L<-1$ for
    $L\ge4$; at $L=1,2,3$ using $3\xi\le\frac{(2L+1)(e-4)}{D}$ against
    $-3p/D$ excludes $G=-1$ and leaves $3S<1$ at $G=0$.
  - In the deadline cut, $b=2e-2L-4+G$ and $b-L+j\le W-e+2j+5$ give
    $3e\le W+3L+j+9-G$. At $L=1$, $2\eta_3=0$ and $3b\le2W+7-G$, so
    $3\xi-2\le-1+\frac{2-G}{D}$ (which contradicts $G=-1$ in (4) since
    $1-\frac{5}{D}+(-1+\frac{2}{D})<0$, and gives $3S<1-\frac{3p+6\Delta_h+4}{D}$
    at $G=0$). For $L\ge2$, maximizing
    $\frac{3(2\alpha-3\beta+\gamma)\gamma}{2+\gamma}+\frac35(\beta-\gamma)+\frac{2\delta\beta}{3+\beta}-2\beta$
    subject to $3\alpha\le1+3\beta+\gamma$, $5\alpha+2\delta\le3+6\beta$
    and $\alpha<3/4$ gives $(3\xi+2\eta_3-2L)/L<-0.52<-1/2$ (and with
    $L-1$ in $2\eta_3$ at $L=2,3$, strictly below $-1$ for $G=-1$ and
    below $-2$ for $L\ge3$ at $G=0$). Thus $G\ge0$, and at $G=0$ only
    $(0,1),(1,0),(2,0)$ survive, all with $3S<1$.
* **$d=2$, $L=z=0$:** (4) forces $G\ge-1$, since at $L=z=0$ either
  $\xi=0$ or $b-p\le1$ with $3\xi\le(e-4)/D<3p/D$.
* **$d=1$:** Because $L$ uses the sharper threshold $2W+1+i$, the
  analogue of (4) at $d=1$ has $G$ in place of $G+2$ whenever $U=0$
  (where $h=1$ and the count cut is inactive since $b-p\ge2L+2$),
  forcing $G\ge0$ and $p=0$ when $G=0$. When $U>0$, $h\le U+1$ and the
  first $b-2L-1$ pairs all have loss at least $U$, so the gain $6U/D$
  from $h$ is strictly exceeded by $3(b-2L-1)U/(2W-U)$ for $b-2L\ge4$,
  giving $G\ge1$ and $3S\le G$ whenever $k>G$ (as in
  [late pairs](late_pairs.md#when-the-second-shift-is-unavailable)).

## 3. Calendars for $d=1$ and $d=2$

Use three rows of width $W$ and the tail of length $e$.

* Take $(W+1,2W+1,3W+1)$ for $d=1$, or $(W,2W+1,3W+1)$ and
  $(W+1,2W+2,3W+2)$ for $d=2$.
* For $1\le i\le L$ put $v=d+i$ and give pairs $b-2L+i$ and $b-L+i$ the
  dates $(W+v,3W+v)$ and $(2W+v,3W+e-L+i)$. Both fit by definition of
  $L$ and $e<W$.
* Put the last $z$ singles at tail offsets $d+L+1,\ldots,d+L+z$.
* In row one, the $s=G+L+d$ holes are $[1,d+L]$ and $(Q,P]$. If $t\ge0$,
  retire $t$ triples in consecutive groups of three holes and assign the
  remaining holes to singles. If $t<0$, assign all $s$ holes to singles
  and assign the $n_{\rm before}$ full columns $(d+L,d+L+n_{\rm before}]$
  to $3n_{\rm before}$ singles; any remaining columns of
  $(d+L+n_{\rm before},Q]$ take fixed triples.
* For $d=2$, pick two special pairs $j_{\rm sp},j_{\rm sp}+1$ (with
  $j_{\rm sp}=b-2L-1$ by default, or $j_{\rm sp}=1$ in the three
  branches noted below) on
  $$
        (W+y,3W+e-L),\qquad (W+2,2W+y),                         \tag{7}
  $$
  where $y=W-u_{j_{\rm sp}}$ when $G\ge1$. Columns $x\in(P,W-d+1]$
  shift their row-two and row-three offsets to $x+{\bf1}_{x\ge y}$.
  When $j_{\rm sp}=b-2L-1$, $P+m+n_{\rm after}<y$: if $U=0$ this is
  Section 1 item 2 ($y=W$), and if $U>0$ then $2U\le W-e-G-2m$ and
  $2Q+G\le W+e-2$ give
  $2(P+m+n_{\rm after}+U)\le W+2(d+L+\max(z,n))+G-e\le2W-2$.

Guard $j$ ($1\le j\le G$) starts at $W+Q+j$ with initial key $Q+j$; its
first visit fits by $2Q+G\le W+e-2$. From a key $q$, a step column
$x\in(P,W-d+1]$ with $z_{\rm off}=x+{\bf1}_{x\ge y}$ assigns its two
pairs $(x,2W+q)$ and $(W+z_{\rm off},\text{tail})$, passes $q$, and
updates the key to $z_{\rm off}$. Tail appointments are ordered by
passed keys at offsets $d+L+z+1,\ldots,d+L+z+m$. All passed keys exceed
$Q\ge d+L+z$, so $\tau\le q$.

Separate the $m$ active steps into $k$ positive steps ($A_i>0$) and
$m-k$ zero-loss steps ($A_i=0$). Place the $k$ positive steps first:

* **$G=0$:** If $d=1$ then $k=0$. If $d=2$ then
  $(L,z)\in\{(0,1),(1,0),(2,0)\}$ and $3S<1$. Take $j_{\rm sp}=1$,
  $y=\max(W-h+2,e-L+u_1,P+1)$, and use the second pair in (7) as a
  single guard with initial key $y$ and loss $u_2$. All positive steps
  follow one path ($x=q+A_i$, $q\leftarrow x+{\bf1}_{x\ge y}$); it
  suffices that $y+k+u_2+\sum A_i\le W$. Pairing with predecessors gives
  $u_2+\sum A_i\le WS\le W/3-2\Delta_h-p$. At $(1,0)$, $3e\le W+15$
  gives $r\le4W/9+3$, so $(W-h+2)+k+WS\le7W/9+6<W$, and
  $u_1\le(W-e)/2$ gives $(e-1+u_1)+k+WS\le5W/6+e/2-1+k-p\le W+3/2-p/2\le W$
  for $p\ge3$. The cases $(0,1)$ and $(2,0)$ have $3S<0.3$ and fit with
  wider margins.
* **$G\ge1$, $k=0$:** No positive steps are placed.
* **$G\ge1$, $1\le k\le G$:** Write $K=(W-e-G)/2\ge k$ and
  $X=\max(P,\lfloor K\rfloor+Q)$. By (1), $A_i\le\lfloor K\rfloor+1-i$,
  $B'_i\le K+1/2-i$ and $l_j\le K+(G-j+1)/2$.
  - If $P\le\lfloor K\rfloor+Q$, put step $i$ ($1\le i\le k$) on guard
    $i$ at column $x_i=\lfloor K\rfloor+Q+i$. Then $x_i>P$,
    $x_i\ge Q+i+A_i$, $x_i+B'_i\le2K+Q=W-e-G+Q\le W-G-1<W$ (using
    $Q\le e-1$, which also gives $x_i<y$), and
    $x_i+l_i-(Q+i)=\lfloor K\rfloor+l_i\le2K+G/2<W$.
  - If $P>\lfloor K\rfloor+Q$, put step $i$ on guard $g_i=G-k+i$
    (initial key $q_i=P-k+i$) at column $x_i=P+\lfloor K\rfloor-k+i$.
    Then $x_i\ge P+1$, $x_i\ge q_i+A_i$,
    $x_i+B'_i\le P+2K-k=W-e+Q-k\le W-2$ (giving $x_i<y$), and
    $x_i-q_i+l_{g_i}\le\lfloor K\rfloor+K+k/2=W-e-G+k/2<W$.
* **$G\ge1$, $k>G$:** Note $G<k\le\lfloor K\rfloor$, so
  $X=\lfloor K\rfloor+Q>P$. Set $R=P+k-1-{\bf1}_{d=1}$. Since $Q\le e-1$
  and $G+2k\le W-e$, we have $R\le W-k-2<W$. Put $\mu=3(W-R)/(5W+R)$.
  - **Charging ($S_{\rm act}\le G\mu$):** Assign steps greedily to guards
    in order with room $W-R-l_j$, taking one exceptional step at $X+j$
    if none fits. As in [late pairs](late_pairs.md#single-steps-and-charging),
    the closed-path estimate assigns all $k$ steps, exceptional columns
    fit by $Q\le e-1$, and every multi-step path ends at most
    $P+k-2+(W-R-l_j)=W-l_j-{\bf1}_{d=2}<y$.
  - **Charging fails ($S_{\rm act}>G\mu$):**
    1. If $d=2$, $L=z=0$, $G=1$, switch to Section 4 ($H=3$).
    2. If $d=2$, $L+z>0$, $G=1$: (4)–(6) allow only
       $(L,z)\in\{(0,1),(1,0),(1,1),(2,0),(3,0)\}$, all with $3S<2$ and
       $Q\le6$ (since $n_->0$ would subtract $>4/3$ via (3)). Use a
       single path from $q_0=Q+1$ with $j_{\rm sp}=1$ if $h\ge u_1+2$
       (giving $q_0+k+l_3+\sum A_i\le Q+1+k+WS\le Q+1+2W/3-k<W$), or
       $j_{\rm sp}=b-2L-1$ otherwise (as in
       [one ordinary guard](late_pairs.md#one-ordinary-guard)).
    3. If $d=2$, $L=z=0$, $G\in\{2,3\}$: charging failure forces
       $h\ge u_1+2$ (otherwise $3S$ drops by at least $3$, below
       $3G\mu$). Take $j_{\rm sp}=1$, $y=W-u_1$, and assign positive
       steps cyclically to the $G$ guards. Removing $u_1,u_2$ leaves
       $u_3/W<0.23$ and each path's first losses sum to at most $WS/G$.
    4. Otherwise ($d=1$ with $G\ge1$, or $d=2$ with $G\ge2$ outside
       item 3): write $J=2W-5R$ and $A=2GD/(5W+R)$, so $AJ<(3S-G)D$.
       By (3) and $3G<W-e$, any positive $n_-$ adds $5n_-$ to $5R$
       (costing $<2G n_- D/W<\frac23 n_- D$ in $AJ$) while subtracting
       $>\frac23 n_- D+\frac29(G+L+d)D$ from $(3S-G)D$; similarly any
       positive $z$ subtracts $>\frac32 z D$ from $(3S-G)D$. Thus the
       exact argument of [late pairs](late_pairs.md#failure-of-charging)
       forces $k\le3G$ and $4K\le3(k+G)+Q+1$, so the **three-batch**
       placement $x_{jG+l}=z_j+jG+l$ ($z_0=X$,
       $z_j=z_{j-1}+(A_{jG+1}-G)_+$) places all $k$ positive steps
       below $y$ and within every guard's return limit.

After placing the positive steps, assign the lowest $n_{\rm after}$
unused columns of $(P,W-d+1]$ to the remaining $3n_{\rm after}$ singles
(Section 1 item 4 ensures every row-three date is at most $C_{\rm thr}$,
so the $n_{\rm after}$ largest early singles fit). Then place the $m-k$
zero-loss steps on unused columns below $y$ (chaining any overflow onto
guards if $j_{\rm sp}=1$), and assign every remaining column of
$(P,W-d+1]$ to a triple. Counting dates confirms that exactly $a$
triples are placed and at most $h$ require deadline $D$.

## 4. Three long triples in the tail ($d=3$, $L=z=0$)

Here $L=z=0$, $d=2$, and either $G\in\{-1,0\}$ or $G=1$ failed charging.
Put $H=G+2\in\{1,2,3\}$, $m_3=e-3$, $b=2m_3+H$, $c=H+3q$ ($q\ge0$) and
$r=e-4+H+q$. Use the three long triples
$(W-1,2W,3W+1)$, $(W,2W+1,3W+2)$, $(W+1,2W+2,3W+3)$. Columns
$x\in[\max(3,H+1)+q,W-2]$ shift to $(x,W+x+1,2W+x+2)$ for $x\ge y$.
Put $3q$ singles in full columns $\max(3,H+1),\ldots,\max(3,H+1)+q-1$
(fitting $C_1$ since $3(H+q)\le2e+1$ as $c=H+3q<e$) and let
$\text{first}=\max(3,H+1)+q$.

* **$H=2$ ($G=0$):** Put singles on $1,2$ and set
  $y=\max(\text{first},W-h+2)$. Choose $(g_a,g_b)=(1,2)$ if $W+y\le B_1$,
  else $(b,1)$ (which satisfies $W+y\le B_b$ since $h\ge U+2$ and
  $B_b\ge B_{b-1}$).
  - If **$q=0$** (swapped guards): put pair $g_b$ on $(W+2,2W+y)$ and
    start pair $g_a$ at $W+y$ with initial key $y+1$, running all $k$
    positive steps above $y$. Because $q=0$ gives $r=e-2$ and the rank
    bound $2(2W+2)\ge3W+3e-5$ gives $e\le W/3+3$, (4) yields
    $WS\le2W/3-2\Delta_h-2k-14/3$. Hence the final key is at most
    $(y+1)+2k+WS\le(W/3+5+\Delta_h)+2k+(2W/3-2\Delta_h-2k-14/3)\le W$,
    and the return gap $W+\text{key}-y\le2W-l_{g_a}$ holds by
    $l_{g_a}+2k+WS\le W$.
  - If **$q\ge1$** (moved single): we claim $C_c\ge2W+y+1$. Otherwise
    all $c=2+3q\ge5$ singles have $C_i\le2W+y$, giving
    $2\chi_-\ge10(W-y)/(2W+y)$; since $r\le4W/9+1$, the sum
    $10(W-y)/(2W+y)+6(y-4W/9)_+/W$ exceeds $2$ on $[0,W]$, contradicting
    (4). Move one single from $2W+3$ to $2W+y+1$. Place pair $g_a$ on
    $(W+y,2W+y)$ and start pair $g_b$ at $W+2$ with the freed initial
    key $3$, running the $k$ positive steps from $\text{first}=3+q$
    (paying no $+2$ shift below $y$).
* **$H=3$ ($G=1$, charging failed):** Put singles on $1,2,3$ and set
  $y=\max(\text{first},W-h+2)$. Pick $g_0=1$ (or $g_0=b$ if $W+y>B_1$)
  for the guard starting at $W+y$, and let $g_1,g_2$ be the first two
  remaining pairs. If $q\ge1$ and $C_c\ge2W+y+1$, move one single from
  $2W+4$ to $2W+y+1$, give $g_0$ the dates $(W+y,2W+y)$, and run the
  $k$ positive steps alternately on $g_1,g_2$ from keys $3,4$ (with
  offset bump $+1$ so passed keys exceed tail offsets $4,\ldots,3+m_3$).
  Otherwise give $g_0$ the dates $(W+y,2W+y+1)$ and alternate from keys
  $3,y$.
* **$H=1$ ($G=-1$):** Set $y_0=\lceil(W+4)/2\rceil$ and
  $y=\min(y_0,C_c-2W)$, placing one single on $2W+y$. As in
  [the small-excess proof](adjacent_width.md#one-guard), assign pairs
  $1,2,3$ (if $y=y_0$) or $b,1,2$ (if $y<y_0$) to $(W+y,3W+4)$, $(1,2)$,
  and the guard starting at $W+2$ with initial key $y+1$. Run the $k$
  positive steps above $y$, then let
  $\text{extra}=\max(0,(W-y+2-k)-h,(m_3-1-k)-(y-\text{first}))$.
  Since every pair with $B_i\le2W$ contributes at most $0$ instead of
  $3/D$ to $3\psi$, (4) gives $p_0+2\Delta_h<D/3$ (where
  $p_0=\#\{i:B_i\le2W\}$), and for $y<y_0$ forces $q=0$ and
  $p_0/2+\Delta_h<y/3$. Thus at least $\text{extra}$ zero-loss steps
  have first pair deadline at least $2W+1$. Place $\text{extra}$ such
  steps consecutively above $y$ at $x=q_{\rm key}-1$ (each meeting its
  $2W+1$ gap and advancing $q_{\rm key}$ by only $+1$ instead of $+2$).

In all three values of $H$, place all remaining zero-loss steps on
unused columns below $y$ (chaining any overflow for $H\in\{2,3\}$), fill
remaining columns with triples, and assign tail returns in passed-key
order. Restore all omitted visits of the original instance by (1).
$\square$

## 5. Checks

Run the quick check from the repository root:

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_adjacent_complete.py
~~~

The extended replay

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_adjacent_complete.py --width 240 --trials 50000 --stride 150
~~~

verifies 20 targeted extreme inputs (19 with full horizon recomputation
and restoration, exercising all branches including large-$e$ moved-single
and swapped-guard $H=2$, consecutive $+1$ stepping in $H=1$, moved-single
$H=3$, high-key $G=0$, alternation, split singles at $W=1000$, and short
singles with $n_->0$) and 21,326 seeded instances across $17\le W\le240$
and $4\le e<3W/4$ (126 with full restoration, 7,295 using both cuts,
1,142 using split singles, 268 charging, 4 three-batch placements, 18
high-key $G=0$, and 153 three-tail-triple calendars). Every calendar
passed the full partition, first-wait and gap audits. These are finite
checks, separate from the proof.
