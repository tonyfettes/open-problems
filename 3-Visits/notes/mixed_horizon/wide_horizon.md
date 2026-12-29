# Linear mixed horizon: derivation and audit

> **Audit status (2026-12-19): the linear mixed-horizon claim below is not yet established.** The corrected density budget and local repairs for Sections 5, 6, 7.2 and 7.3 are recorded in the [audit and repairs](#9-audit-and-repairs). Section 7.1 has a [candidate mixed-column repair](wide_horizon_71.md) pending independent review. The original derivation and checker are retained for comparison; their all-left placements are not valid in general. This does not change the unconditional density bound in the [README](../../README.md).

[Three visits](../../README.md) · [Wider rows](wide_rows.md) · [Earlier linear extension](narrow_horizon.md) · [Four extra days](four_extra_days.md) · [Calendar checks](../../scripts/mixed_horizon/check_wide_horizon.py)

Sort the [restoration bounds](second_visit_exchange.md)
$d_i,\lceil 3d_i/2\rceil,2d_i+1$ into $u_j$ and write
$T=\max(\{0\}\cup\{j:u_j<j\})$ for the mixed horizon,
$W=\min_i d_i$ and $e=T-3W$. Retain the visits with bounds strictly
below $T$, and let $a,b,c$ be the counts of retained triples, pairs
and singles, with nondecreasing deadlines $D_i,B_i,C_i$ in each group.
Put $p=W-a$, $p_+=\max(p,0)$ and $F=e+p_+$.

**Target theorem (analytic; proof incomplete).** Suppose the input has density at most one,
$e\ge5$, and
$$
                W\ge 30{,}000\,e+18{,}000\,p_+ .                  \tag{1}
$$
Then the full three-visit instance is schedulable. There is no
restriction on the pair deadlines, the single deadlines, the triple
slacks, or the retained counts.

**Target corollary 1 (linear mixed horizon; conditional on the target theorem).**
Every instance of density at most one with
$$
              T\le\left(3+\frac{1}{250{,}000}\right)W
$$
admits a three-visit schedule, with no finite dependencies.

*Proof of Corollary 1.* Write $e=T-3W$. If $e\le0$,
[three rows at the mixed horizon](mixed_horizon.md) finish without a
density assumption. If $1\le e\le2$,
[two extra days](two_extra_days.md) finish analytically. If
$3\le e\le4$, then $W\ge250{,}000\,e\ge750{,}000>30$, so
[variable jumps](slack_chains.md) and
[four extra days](four_extra_days.md) apply purely analytically
(their finite box certificates are needed only through 30 active
tasks). Finally, if $e\ge5$, then by the
[variable cut](mixed_tail.md) we may assume $p_+<12e$, so
$30{,}000\,e+18{,}000\,p_+<246{,}000\,e<250{,}000\,e\le W$, and the
theorem applies. $\square$

**Target corollary 2 (at least $W$ triples; conditional on the target theorem).** When $a\ge W$ and $e\ge5$,
the condition $W\ge30{,}000\,e$ suffices analytically with no test on
the pair deadlines. Combined with
[four extra days](four_extra_days.md), $T\le3W+\max(4,\lfloor W/30{,}000\rfloor)$
holds for all $a\ge W$ (with finite dependencies only for $e\le4$ at
small $W$).

Corollary 1 improves the unconditional linear coefficient of
[inserting paths into permutations](narrow_horizon.md) from $10^{-22}$
to $4\cdot10^{-6}$ (more than sixteen orders of magnitude), and the
theorem removes the eleven-pair cost condition (1) of
[wider rows](wide_rows.md) throughout (1).

Four refinements break the feedback loop that forced $10^{-22}$ in
[the earlier linear extension](narrow_horizon.md):

1. **Single pair thresholds.** Fix $\lambda=1/100$, $\delta=19/1000$,
   $\theta=17/2000$ and $F_0=3/10$. When $(r,G)=(2,2)$ and the path
   charge $F_{\rm path}$ falls below $F_0$, pair all $2v$ middle-band
   pairs into $v$ disjoint half-width blocks at $h'=h-1$, $r'=0$,
   $G'=0$. This eliminates the sole configuration where $1-D$ could
   approach zero, avoiding any secondary $\theta_1=10^{-9}$ tier.
2. **Convexity bound for pair-path charges.** Applying strict
   convexity of $f(x)=x/(2-x)$ to each failed path and keeping the
   unused failing step at $G=3$ raises the charge floor from
   $0.49(G-2)$ to $\frac{3(1-\delta)}{5+\delta}(G-2)$ for $G\ge4$ and
   $\frac{2(1-2\lambda)}{3+2\lambda}+(2\lambda-\delta)>0.65$ at $G=3$.
3. **Exact active-interval offsets.** The three active intervals begin
   at exact offsets $0,w,2w$, so consecutive step slots on a path
   incur overhead at most $2p+1=6k+3$ days rather than $10^5e$, and a
   middle $\ell_i$ block from test 2 is crossed at most once per path.
4. **One-sided virtual placement.** Place all $V$ virtual labels in a
   single interval (left of any $\ell_i$ block, or in the bonus prefix
   when $J\ge g_{\rm left}+U_0+V+20$) and reserve the $g_{\rm right}$
   smallest nonnegative ordinary capacities at the right end.

## 1. Bands, path packing and sharp charge bounds

By the [mixed ranks](slack_chains.md#1-mixed-counts-and-slack),
$$
\begin{gathered}
 2b+c=3p+e,\quad 2D_i\le T-2,\quad T+i-1\le2B_i,\\
 3B_i\le2T-2,\quad 2(T+i)-1\le3C_i,\quad C_i<T.
\end{gathered}                                                    \tag{2}
$$
In particular $-e/3\le p$, $b\le(3p_++e)/2\le3F/2$ and
$c\le3p_++e\le3F$. Set
$$
 \lambda=\frac{1}{100},\qquad \delta=\frac{19}{1000},\qquad
 \theta=\frac{17}{2000},\qquad F_0=\frac{3}{10}.
$$
Call the $d$ triples with $D_i\ge W+4F$ **long** and the remaining
$m=a-d$ triples **ordinary**. If $d\ge e$, then since $b+e<W$ we
apply [long triples](extra_horizon.md#1-using-long-triples) directly
and finish. Thus $d<e$.

Split the $b$ pairs into three bands:

* **Short pairs** ($100B_i\le151W$, i.e. $B_i\le(3/2+\lambda)W$):
  combine these with the $d$ long triples into a sorted list $N$ of
  labels needing two dates in the main rows (plus a tail date for each
  long triple). Note $|N|\le d+b<e+(3p_++e)/2=\frac32F$.
* **Near-$2W$ pairs** ($2000B_i>3983W$, i.e. $B_i>(2-\theta)W$): if
  their count is odd, move the smallest one to the middle band. The
  remaining $2V$ pairs will form $V$ virtual labels $(X,Y)$ with
  $B_X\ge B_Y$, where $X$ takes rows one and three and $Y$ takes row
  two and a tail visit.
* **Middle pairs**: all remaining pairs (plus the at most one moved
  near-$2W$ pair), sorted in nondecreasing deadline order as
  $B'_1\le\cdots\le B'_l$. Put $\alpha_i=(2-B'_i/W)_+$, so
  $\alpha_1\ge\cdots\ge\alpha_l$, every $\alpha_i<1/2-\lambda=0.49$,
  and $\alpha_i\ge\theta$ for $1\le i\le l-1$ (and for $i=l$ unless
  one near-$2W$ pair was moved).

Set $f(x)=x/(2-x)$ and $F_{\rm path}=\sum_{i=1}^l f(\alpha_i)$.
As in [the earlier linear extension](narrow_horizon.md#3-paths-in-the-initial-list),
choose the least $G\in\{0,\ldots,l\}$ with $G\equiv l\pmod2$ for which
the greedy rule succeeds: the first $G$ middle pairs are **guards**
with parameters $\alpha_1,\ldots,\alpha_G$, and the remaining
$2P=l-G$ pairs are grouped consecutively into $P$ **steps**
$(A_i,a_i)$ with $A_i\ge a_i$; for $j=1,\ldots,G$ in order, assign as
many consecutive unused steps as possible subject to
$$
       \alpha_j+A_{\rm first}+\sum_{\rm later}a_i\le 1-\delta.    \tag{3}
$$
Every empty path can take a first step since
$2(1/2-\lambda)=1-2\lambda<1-\delta$. Define
$S_j=1-\alpha_j-\sum_{i\text{ on }j}a_i\ge\delta$. Writing $F_j$ for
the sum of $f(\cdot)$ over guard $j$ and its steps, $x-f(x)\le0.172$
on $[0,1/2]$ and $f(A_i)+f(a_i)\ge a_i$ give
$$
                         S_j\ge 0.828-F_j .                       \tag{4}
$$

**Lemma 1 (sharp path charge).** Put
$c_{\rm path}=\frac{3(1-\delta)}{5+\delta}>0.5863$.
* For every $G\ge3$,
  $$
                  F_{\rm path}\ge c_{\rm path}(G-2).              \tag{5}
  $$
* For $G=3$,
  $$
   F_{\rm path}\ge \frac{2(1-2\lambda)}{3+2\lambda}+(2\lambda-\delta)
               > 0.6500 .                                         \tag{6}
  $$

*Proof.* Run the greedy rule with $G-2\ge1$ guards; by minimality of
$G$, it fails, leaving at least one unused step $(A_{\rm next},a_{\rm next})$.
Each of the $G-2$ paths $j$ takes $m_j\ge1$ steps
$(A_{j,1},a_{j,1}),\ldots,(A_{j,m_j},a_{j,m_j})$ and rejects the next
step, so
$$
 \alpha_j+A_{j,1}+\sum_{i=2}^{m_j}a_{j,i}+a_{\rm next}>1-\delta.
$$
Put $x=\alpha_j+A_{j,1}\le1-2\lambda$, $z=\sum_{i=2}^{m_j}a_{j,i}$ and
$u=a_{\rm next}$, so $x+z+u>1-\delta$ and $\alpha_j\ge A_{j,1}\ge a_{j,1}\ge A_{j,2}\ge\cdots\ge u$.
By convexity of $f$, $f(\alpha_j)+f(A_{j,1})\ge2f(x/2)=\frac{2x}{4-x}$,
$f(a_{j,1})\ge f(u)=\frac{u}{2-u}$, and
$\sum_{i=2}^{m_j}(f(A_{j,i})+f(a_{j,i}))\ge\sum_{i=2}^{m_j}a_{j,i}=z$.
Hence the contribution $F_j$ of path $j$ satisfies
$$
 F_j\ge \frac{2x}{4-x}+\frac{u}{2-u}+(1-\delta-x-u).
$$
Since $\frac{\partial}{\partial x}\left(\frac{2x}{4-x}-x\right)=\frac{8}{(4-x)^2}-1<0$
on $[0,1]$, the right side is minimized when $x$ is as large as
possible, namely $z=0$ ($x+u=1-\delta$). Then
$F_j\ge f(\alpha_j)+f(A_{j,1})+f(a_{j,1})\ge 3f((1-\delta)/3)=c_{\rm path}$
by convexity of $f$. Summing over $j=1,\ldots,G-2$ gives (5).

When $G=3$, include the unused failing step $(A_{\rm next},a_{\rm next})$
alongside path $1$. Now the $2m_1+1$ parameters
$a_{1,1},A_{1,2},a_{1,2},\ldots,A_{\rm next},a_{\rm next}$ have sum at
least $2(z+u)$, contributing at least $z+u$ to $F_{\rm path}$ via
$f(t)\ge t/2$. Thus
$$
 F_{\rm path}\ge \frac{2x}{4-x}+(1-\delta-x),
$$
which again decreases with $x\le1-2\lambda$. Evaluating at
$x=1-2\lambda$ yields (6). $\square$

## 2. Scale, four tests and the density budget

Write $q=|N|+G$ and define integers $h$ and $0\le r\le2$ by
$$
 3h-r = 3(m+V+P)+2q+c = T-d-V-P.                                  \tag{7}
$$
There are $d+V+P$ tail visits. Since $0\le d<e$ and
$V+P\le b/2\le(3p_++e)/4$,
$$
 W-\frac{3p_++e}{12}-1\le h\le W+\frac{e}{3}+1.                   \tag{8}
$$
In particular, by (1), $h>W-F/2>0.9999W$.

Consider the largest integer $k\ge0$ passing at least one of the
following four tests, putting $z=3k-r$:

1. At least $3k$ ordinary deadlines are at least $h+2k$.
2. At least $3z$ members of $N$ have deadline at least $3h/2+2k$
   (requiring $z>0$).
3. At least $3z$ singles have deadline at least $3h$ ($z>0$).
4. At least $6k$ of the $2V$ virtual pairs have deadline at least
   $2h+4k$.

**Upper bound on $k$.** In test 1, since fewer than $e$ triples reach
$W+e$, either $3k<e$ or $h+2k<W+e$, giving
$k<\frac{3p_++13e}{24}+1$ by (8). In tests 2, 3 and 4, the counts give
$k\le|N|/9\le F/6$, $k\le c/9\le p_+/3+e/9$, and
$k\le 2V/6\le p_+/4+e/12$ respectively. Hence in all cases
$$
 k\le k_{\max}=\max\left(\frac{3p_++13e}{24}+1,\ \frac{p_+}{3}+\frac{e}{9},\ \frac{F}{6}\right).
                                                                  \tag{9}
$$

For each ordinary label put $x_X=d_X-h$, and for each virtual label
$(X,Y)$ put $x=\lfloor(B_X-2h)/2\rfloor$. Set $\hat x=\min(x,2k+1)$
and define
$$
 U=\sum_{X\in N}\left(\frac{h}{d_X}-\frac23\right)_+
  +\sum_{i=1}^c\left(\frac{h}{C_i}-\frac13\right)_+,
 \qquad
 D=\frac{r}{3}+\frac{G}{6}-\frac12 F_{\rm path}.
$$
Let $E_\lambda(k,r)=(9(k+1)-3r-1)\cdot\frac{4\lambda}{9+6\lambda}$.

**Lemma 2 (density budget).** When all four tests fail at $k+1$,
$$
 h^{-1}\sum_{\text{ord}+V}\hat x
 \ge U-D-E_\lambda(k,r)-\frac{25(k+1)F}{h}.                       \tag{10}
$$

*Proof.* Compare $h\sum 1/d\le h$ against (7) divided by $3$, using
$h/d\ge1-x/h$ on ordinary labels and $h/B_X+h/B_Y\ge1-(x+1/2)/h$ on
virtual labels (by the tangent at $2h$, since $B_X\ge B_Y$). On the
$l$ middle pairs, $W/B'_i=(1+f(\alpha_i))/2$ whenever $B'_i\le2W$, and
if the single moved near-$2W$ pair exceeds $2W$ its tangent error is
at most $e/(4W)$; scaling from $W$ to $h$ via (8) loses at most
$l\cdot(F/3)/(1.5W)<F/2$ days. The reference count on middle pairs is
$2G/3+P=l/2+G/6$.

The remaining losses from failure at $k+1$ (measured in days, after
multiplying by $h$) are bounded as follows:

* Test 1 clips fewer than $3(k+1)$ ordinary labels, each having
  $d_X-h<4F+F/3+1<4.5F$, losing under $13.5(k+1)F$ days.
* Test 4 clips fewer than $3(k+1)$ virtual labels, each having
  $(B_X-2h)/2\le(2e/3+2(W-h))/2<0.8F$, losing under $2.4(k+1)F$ days.
* Members of $N$ below $3h/2+2(k+1)$ save at most $8(k+1)/9$ each
  relative to $2/3$, over $|N|<3F/2$ labels, losing under
  $1.34(k+1)F$ days.
* At most $9(k+1)-3r-1$ members of $N$ reach $3h/2+2(k+1)$. Each
  short pair in $N$ has $B_i\le(3/2+\lambda)W$, so
  $\frac23-\frac{h}{B_i}\le\frac{4\lambda}{9+6\lambda}+\frac{(W-h)_+}{1.5W}$,
  contributing $E_\lambda(k,r)$ plus under $2.5(k+1)F/h$. Each long
  triple in $N$ has $D_i\le T/2-1\le3h/2+0.9F$, contributing under
  $3.6(k+1)F/h$.
* Fewer than $9(k+1)$ singles reach $3h$, each bounded by
  $T<3h+1.8F$, contributing under $1.8(k+1)F/h$.
* Virtual rounding ($V/2<0.4F$) and middle-pair scaling ($<0.5F$) add
  under $F$.

Summing all $O(F)$ terms gives under $25(k+1)F$ days. $\square$

## 3. Virtual-guarded insertion and exact step slots

Two refinements of [the earlier insertion lemmas](narrow_horizon.md#1-inserting-columns-in-three-lists)
eliminate half-splitting and $10^5e$ step errors.

**Virtual-guarded cumulative insertion.** Suppose an active interval
receives ordinary labels with allowances in $[-Q_{\rm ord},P_{\max}]$
and $V$ virtual labels with allowances in $[-U_0,P_{\max}]$, and we
require every virtual label to land at a $0$-based position in
$[g_{\rm left},N-1-g_{\rm right}]$ in row two (where $N$ is the
interval length). Proceed as follows:

1. Reserve the $g_{\rm right}$ **smallest** nonnegative ordinary
   capacities as stationary columns at the right end of the interval.
2. Reduce every nonnegative virtual label's capacity to $0$ and place
   all nonnegative virtual labels stationary immediately to the left
   of those $g_{\rm right}$ columns.
3. Run the [cumulative insertion lemma](../fixed_count/cumulative_rows.md#1-placing-moving-tasks)
   on the remaining ordinary capacities $p_1\ge\cdots\ge p_M\ge0$ and
   all negative demands $q_1\ge\cdots\ge q_r>0$ (both ordinary and
   virtual), replacing the initial offset $\delta=A(2Q-1)-Q+1$ by
   $$
    \delta' = A(\max(2Q,\, g_{\rm left}+Q_{\rm virt})-1)-Q+1,
   $$
   where $Q=\max q_i$ and $Q_{\rm virt}$ is the largest negative
   virtual demand.

Every inserted negative task has $e_1\ge\max(2Q,g_{\rm left}+Q_{\rm virt})$,
so every negative virtual label lands at row-two position
$e_i-q_i\ge e_1-Q_{\rm virt}\ge g_{\rm left}$ and at most $M\le N-1-g_{\rm right}$.
Every nonnegative virtual label sits at $\ge M\ge g_{\rm left}$ and
$\le N-1-g_{\rm right}$. Because the $g_{\rm right}$ reserved columns
are the smallest nonnegative ordinary capacities, this succeeds
whenever the remaining $M$ columns contain at least
$\max(2Q,g_{\rm left}+Q_{\rm virt})$ positive capacities and the total
allowance sum exceeds
$$
 (g_{\rm left}+Q_{\rm virt}+g_{\rm right})P_{\max} + VP_{\max} . \tag{11}
$$
In particular, when $g_{\rm right}=0$ the bound drops to
$(g_{\rm left}+Q_{\rm virt}+V)P_{\max}$.

**Exact step-slot placement.** In any basic layout of width $w$ with
$z$ terminal columns, the opening before active row one has length
$O_1=I+L+z$, while openings two and three each have length $I+L$.
Hence active rows $1,2,3$ begin at exact $1$-based days
$$
 O_1+1,\qquad O_1+w+1,\qquad O_1+2w+1
$$
(shifted earlier by $1$ in row two and $2$ in row three before a
bonus cut $J$ in Section 5). Given three aligned lists of $M_{\rm old}$
ordinary and virtual positions whose rightward rank increases are at
most $p_{\rm shift}$, insert each step $s$ after $c_1(s)$ old entries
in row one, $c_1(s)+p_{\rm shift}$ in row two, and
$c_1(s)+2p_{\rm shift}$ in row three, sorting all $P$ steps
consistently by $c_1$ (breaking ties consistently across rows).

Because every step shifts by the **same** $+2p_{\rm shift}$ from row
one to row three, the relative order of all $P$ steps in row three is
identical to their order in row one. Consequently, for consecutive
steps $i-1$ and $i$ on a path with $c_1(i)>c_1(i-1)$:

* the step rank of $i$ in row one strictly exceeds that of $i-1$ in
  row three, so step counts contribute at most $-1$;
* if an $\ell_i$ block of width $z$ is present, all steps avoid the
  band $(M_1^{\rm lo},M_1^{\rm hi})$ where
  $M_1^{\rm hi}=\lfloor h/2\rfloor-O_1$ and
  $M_1^{\rm lo}=M_1^{\rm hi}-P-2p_{\rm shift}$, so setting
  $M_1=M_1^{\rm hi}-P_{\rm left}$ places the $\ell_i$ block at exact
  days $\lfloor h/2\rfloor+1,\ldots,\lfloor h/2\rfloor+z$ with zero
  steps crossing it;
* hence the gap from step $i$ (row one) to step $i-1$ (row three) is
  at most
  $$
   2w+2p_{\rm shift}-1-(c_1(i)-c_1(i-1))
  $$
  (or $+2$ if a bonus cut $J$ lies between them, absorbed by
  $c_1(i)\ge c_1(i-1)+(2w+2p_{\rm shift}-B_a)_++1$).

Therefore each step after the first adds at most $2p_{\rm shift}+1$
days of overhead (plus at most $P+2p_{\rm shift}$ **once** along the
entire path when jumping over the $\ell_i$ band). Each path has at
most $s_{\max}\le\min(\lfloor1/\theta\rfloor+1,\,(3p_++e)/4)$ steps
(since at most one moved near-$2W$ pair has $\alpha<\theta$). With
$p_{\rm shift}\le 3k+1$ and $k\le k_{\max}$ from (9), the total
overhead along any path divided by $h$ is at most
$$
 \frac{s_{\max}(6k_{\max}+3)+6k_{\max}+20F}{h}.
$$
Let $\alpha=p_+/F\in[0,1]$, so $W/F\ge 30{,}000(1-\alpha)+18{,}000\alpha$.
Checking the maximum over $F\ge5$ and $\alpha\in[0,1]$:
for $F\ge150$, $s_{\max}\le1/\theta+1<118.65$ and
$6k_{\max}+3\le(3.25(1-\alpha)+2\alpha+0.08)F$, giving ratio under
$0.0145$; for $F<150$, $s_{\max}\le(0.25+0.5\alpha)F$, giving an even
smaller ratio. In every case the path overhead is below
$0.0145<0.90\delta=0.0171$, leaving more than $0.0026h$ clearance for
all first waits, tail gaps and guard gaps on every path.

## 4. Positive $k$ and weaker ordinary endpoints

If $(r,G)=(2,2)$ and $F_{\rm path}<F_0$, jump directly to Section 7.
Otherwise, whenever $k\ge1$ (or $k=0$, $r\ge1$, and $z=3-r$ ordinary
deadlines dominate $h,\ldots,h+z-1$, in which case set $k=1$ with
clipping kept at $1$ and $p_{\rm shift}=2$), set $w=h-k$ and
$z=3k-r>0$. Use the passing test to fill the $z$ terminal columns
(and the $\ell_i$ block at $\lfloor h/2\rfloor+1,\ldots,\lfloor h/2\rfloor+z$
in test 2) exactly as in [wider rows](wide_rows.md#3-a-positive-value-of-k)
and [the earlier linear extension](narrow_horizon.md#5-layout-of-the-rows):

* Test 1: $z$ largest ordinary labels stationary at $w+i,2w+i,3w+i$.
* Test 2: $3z$ largest members of $N$ on
  $(\ell_i,w+v_i)$, $(v_i,2w+\ell_i)$, $(w+\ell_i,2w+v_i)$ with
  $\ell_i=\lfloor h/2\rfloor+i$, $v_i=w+i$.
* Test 3: $3z$ largest singles on $w+i,2w+i,3w+i$.
* Test 4: $2z$ largest virtual pairs forming $z$ stationary virtual
  columns at $w+i,2w+i,3w+i$, with their $Y$'s in the tail.

Construct the opening blocks of lengths $I+L+z,I+L,I+L$ using
$s=(I+z-c')_+/3$ retired ordinary labels and $L=(c'-I-z)_+/3$ late
singles, where $I$ counts the remaining members of $N$ and the $G$
guards. By (8) and (9), every unmoved member of $N$ starts by
$w+z+I+L=h+2k-r+I+L<W+4F$, returns after $w$ days, and any long
triple has tail gap $T-(2w+z+1)<W+4F$. The $L$ late singles fit by
(2) since $c'=I+z+3L\implies 2c'-2L-i\ge z+1$.

By Lemma 1 and Lemma 2, adding $k$ to each of the $m+V\ge h-3.5F$
ordinary and virtual allowances yields total sum at least
$h(k-D-E_\lambda(k,r))-(25(k+1)+3.5k)F$. Evaluating over all
$k\ge1$, $r\in\{0,1,2\}$ and $G\ge0$ (excluding $(r,G)=(2,2)$ with
$F_{\rm path}<0.30$):

* $G\le1$: $k-r/3-G/6\ge k-5/6$, worst at $(k,r,G)=(1,2,1)$ with
  $1/6-11\cdot\frac{4\lambda}{9+6\lambda}>0.118$;
* $(r,G)=(2,2)$ with $F_{\rm path}\ge0.30$:
  $k-1+0.15-11\cdot\frac{4\lambda}{9+6\lambda}>0.101k$;
* $G=3$: by (6), $k-r/3-1/2+0.325>k-0.842$, worst at $(1,2,3)$ with
  $0.158-0.0486>0.109$;
* $G\ge4$: by (5), $k-r/3-G/6+0.293(G-2)\ge k-0.75$ for all $G\ge4$.

In every case the available allowance sum exceeds $0.098kh$ (and
for weaker $k=1$, $E_\lambda(0,r)$ has at most $5$ terms so the
available sum exceeds $0.11h$ with $P_{\max}=2$).

For virtual labels, $B_Y>(2-\theta)W$ gives
$g_{\rm left}\le\theta h+5F$, $g_{\rm right}\le\theta h+5F$ and
$Q_{\rm virt}\le\frac12\theta h+F$. Thus the virtual-guarded
requirement (11) with $P_{\max}=3k+1$ (at most $4k$) is
$$
 (2.5\theta h+12F)(3k+1)+O(kF)<(10\theta+0.005)kh<0.090kh,
$$
leaving a strict margin of at least $0.008kh$ in all cases.

* When test 2 did not fire, apply virtual-guarded insertion directly
  with $g_{\rm right}=\max(Q_{\rm ord},g_{\rm right}^{\rm virt})$,
  where $Q_{\rm ord}=(w-W)_+\le e/3+1$ keeps every moving ordinary
  first date at most $W$.
* When test 2 fired, reserve $Q_{\rm ord}$ smallest nonnegative
  ordinary labels at the right end of the right interval (size $M_2$).
  Select the remaining $M_2-Q_{\rm ord}$ ordinary labels for the right
  interval by starting from the smallest available ordinary allowances
  and swapping smallest inside with largest outside until either their
  sum reaches $2Q_{\rm ord}P_{\max}+Q_{\rm ord}+P_{\max}+10=O(kF)$ or
  every selected label is nonnegative. Run plain cumulative insertion
  on the right interval (which has no virtual labels) and
  virtual-guarded insertion on the left interval (which contains all
  $V$ virtual labels and needs $g_{\rm right}=0$ because it ends near
  $h/2$).

Finally, insert all $P$ step slots by Section 3 and assign each path
and its tail visits.

## 5. Complete rows at $k=0$

Now $k=0$ and the weaker ordinary test at $k=1$ failed. In particular
$r\in\{0,1\}$ (for $r=2$, Lemma 2 gives
$\sum\hat x\ge-(D+2\cdot\frac{4\lambda}{9+6\lambda}+25F/h)h>-0.89h$,
forcing at least $0.05h\ge1$ ordinary deadlines $\ge h$, so weaker
test 1 always succeeded). In this section treat $r=0$ (including after
a break-up from $r=1$ in Section 6, which preserves $D=G/6-F_{\rm path}/2\le2/3$
and $F_{\rm path}\ge c_{\rm path}(G-4)$ for $G\ge4$).

If $q=c=0$, then $P=d=0$ and we have $m$ ordinary labels and $2V$
virtual pairs with $B_i>(2-\theta)W$. Use the
[double-period suffix and packet construction](narrow_horizon.md#9-even-number-of-deadlines-near-twice-the-width)
directly (with suffix width $\lceil 0.02h\rceil$ and prefix width
$\lceil 0.02h\rceil$ so every virtual $Y$ fits $(2-\theta)W$).

Otherwise $q+c>0$. Put
$e_{\lambda,0}=8\cdot\frac{4\lambda}{9+6\lambda}<0.0354$,
$$
 \sigma=2.5\theta+0.005+\frac{25F}{h}<0.028,\qquad
 \tau=e_{\lambda,0}+3.1\theta+0.012+\frac{60F}{h}<0.078.
$$

**No-bonus branch ($\sum_{\text{ord}+V}\hat x\ge\sigma h$).** Use the
basic layout with $k=z=0$, $p_{\rm shift}=1$. Since $P_{\max}=1$,
(11) requires at most $(2.5\theta+12F/h)h<\sigma h$, so
virtual-guarded insertion and Section 3 step placement finish directly.

**Bonus branch ($\sum_{\text{ord}+V}\hat x<\sigma h$).** By (10),
$$
            U < D+\sigma+e_{\lambda,0}+25F/h.                     \tag{12}
$$
Put $D'=D$ and $\tau'=\tau$, except when $q=c=G=1$ (so $|N|=0$,
$e_{\lambda,0}=0$), where we set $C_1=(2+v)h$,
$D'=D-(h/C_1-1/3)_+=\frac{v}{4+2v}-\frac12 F_{\rm path}$ and
$\tau'=3.1\theta+0.012+60F/h<0.042$. In that exception, if $v<0.06$
and $F_{\rm path}<0.08$, then every middle pair has $\alpha<0.148$ and
the $P$ steps on guard $0$'s path have total shift under $0.08h$; pair
$(C_1,\text{guard}_0)$ into one slow pair (deleting $C_1$'s surplus
visit at the end) and place the $P$ steps as disjoint half-width
blocks inside the center of
[Section 9's double-period construction](narrow_horizon.md#9-even-number-of-deadlines-near-twice-the-width)
(if all ordinary deadlines are at most $h$, density forces
$H\le0.016h$ and $F_{\rm path}\le0.032$, so every pair exceeds
$1.938h$ and either Case 2 with $C_1$ as qualifying $Y$ or the $v=1$
packets apply directly).

Otherwise set $J=\lceil(D'+\tau')h\rceil$. Move one visit from
opening two and two visits from opening three to cut $J$ (with one
ordinary label of deadline $\ge h$ on days $1,2,h+1$ when
$(q,c)\in\{(1,1),(0,3)\}$), giving base gaps $(h-1,h-1)$ on the first
$J$ columns and $(h,h)$ on the rest. The moved phase is
$b=J/h\le D'+\tau'+1/h$:

* **$G\ge2$**: choose the two guards with largest $S_j$, moving the
  largest's first date and key and the second's key. By (4),
  $S_{(2)}\ge0.828-F_{\rm path}/(G-1)$. For $G=2$, (12) gives
  $F_{\rm path}\le2/3+2(\sigma+e_{\lambda,0}+25F/h)<0.796$, whence
  $S_{(2)}-b\ge0.018>\delta/2+0.005$; for $G=3$,
  $S_{(2)}-b\ge0.828-0.5-\tau>0.25$; for $G\ge4$,
  $F_{\rm path}\ge c_{\rm path}(G-4)$ gives
  $S_{(2)}-b\ge0.828-G/6+(0.5-1/(G-1))c_{\rm path}(G-4)-\tau>0.07$.
* **$G=1$**: move guard $0$'s first date and key
  ($F_{\rm path}\le1/3+2(\sigma+e_{\lambda,0}+25F/h)<0.463$, so
  $S_1-b>0.12$). For the third visit (in row three):
  - if $|N|\ge2$, the largest member of $N$ contributes at most $U/2$
    and has $d\ge h/(2/3+U/2)>1.27h>(1+b)h$;
  - if $|N|=0$ and $c\ge4$, the largest single has
    $C_c\ge h/(1/3+U/4)>2.55h>(2+b)h$;
  - if $|N|=0$ and $c=1$, either $v\ge0.06$ or $F_{\rm path}\ge0.08$,
    and in both cases $v-b=v-\frac{v}{4+2v}+\frac12 F_{\rm path}-\tau'>0.003$;
  - if $|N|=1$, then $q=2$ and $c\equiv2\pmod3$. If $c\ge5$ then
    $L\ge1$ puts $C_c$ in opening three; if $c=2$ and $d(N_0)<(1+b)h$,
    place one ordinary label $R$ of deadline $\ge h$ on days
    $1,2,h+1$, replace $C_2$ in opening one by $R,R$ (and add $R$ to
    opening two), and move $C_2$ to cut $J$ in row three. By (12),
    $d(N_0)<(1+b)h$ and $C_2<(2+b)h$ would force
    $U>(1/(1+b)-2/3)+2(1/(2+b)-1/3)>0.35>0.232$, impossible.
* **$G=0$**: $D=0$, $U<0.064$, $b<0.078$, so every member of $N$
  exceeds $1.36h>(1+b)h$ and every single exceeds $2.51h>(2+b)h$.

**Allocating virtual labels with $J$-cancellation.**
After adding $+1$ to the $J$ prefix positions, the total allowance sum
is at least $(\tau'-e_{\lambda,0}-25F/h)h\ge(3.1\theta+0.011)h$.

* *Prefix virtual placement* ($J\ge g_{\rm left}+U_0+V+20$): put all
  $V$ virtual labels in the prefix $J$ (bonus $+1$, cap $2$). Since
  $J\le(2/3+\tau)h<0.75h$, the suffix has length $>0.25h\gg g_{\rm right}$,
  so $g_{\rm right}^{\rm pre}=0$ and (11) requires only
  $2(g_{\rm left}+U_0+V)<3.02\theta h$. Select the ordinary suffix by
  swapping from smallest toward largest until either its sum reaches
  $2Q_{\rm ord}+Q_{\rm ord}+12$ or every label inside is nonnegative
  (stationary). The prefix retains more than
  $(3.1\theta+0.010)h>3.02\theta h$, which automatically supplies at
  least $1.55\theta h>g_{\rm left}+U_0$ positive capacities.
* *Suffix virtual placement* ($J<g_{\rm left}+U_0+V+20$): select the
  ordinary prefix of size $J$ by swapping from smallest toward largest
  until its sum (after $+J$) reaches $4Q_{\rm ord}+Q_{\rm ord}+12$ or
  every label inside is $\ge-1$ (stationary after $+1$). Put all $V$
  virtual labels in the suffix (cap $1$), where the left clearance is
  $g_{\rm left}^{\rm suf}=(g_{\rm left}-J)_+$. The suffix sum is at
  least $(3.1\theta+0.010)h-J$, while (11) requires
  $g_{\rm left}^{\rm suf}+U_0+g_{\rm right}+V\le\max(1.5\theta h,\,2.5\theta h-J)+O(F)$.
  For $J\le\theta h$, $J$ cancels cleanly leaving $(0.6\theta+0.010)h$;
  for $\theta h<J<1.55\theta h$, the margin is at least
  $(0.05\theta+0.010)h$.

Insert the $P$ step slots by Section 3 with $p_{\rm shift}=2$.

## 6. Short row $r=1$

When $k=0$, $r=1$ and the weaker ordinary test failed, all ordinary
deadlines are at most $h$.

* If $P+V>0$, break up either the first step of any nonempty path or
  one virtual label into two new guards with empty paths. This moves
  one tail visit into the main rows, leaving $h$ unchanged, reducing
  $r$ from $1$ to $0$, and preserving $r/3+G/6$. Keeping the old
  $F_{\rm path}$ preserves (4) and gives $D\le2/3$. Section 5 now
  applies.
* If $P=V=0$, then $G\le2$ (every empty guard can absorb a step).
  Apply the [one-label chain](narrow_horizon.md#8-one-position-left-over)
  using the largest deadline $Z$ from $N$ and the guards (or the two
  largest singles if $q=0$). Let $H=\sum_{\rm ordinary}(h-d_X)$.
  When $q>0$, put $A=d_Z/h$. If $A\le1.5$, then every member of $N$
  has deadline at most $1.5h$, so the $\lambda$-error is **identically
  zero** and the [earlier chain estimates](narrow_horizon.md#8-one-position-left-over)
  hold verbatim (moving all singles after the chain when $A<1.15$).
  If $A>1.5$, at most $5$ members of $N$ exceed $3h/2$, contributing
  at most $5\cdot\frac{4\lambda}{9+6\lambda}<0.023$, while
  $(A-1)^2/A-(2/3-1/A)=A+2/A-8/3\ge1/6>0.166$, giving ample room for
  $O_1+1+H\le d_Z-h$. When $q=0$, $E_\lambda=0$ and the single-pair
  chain works verbatim.

## 7. Eliminating $(r,G)=(2,2)$ with $F_{\rm path}<F_0$

Suppose $(r,G)=(2,2)$ and $F_{\rm path}<F_0=3/10$. Then $l=2v$
($v=P+1\ge1$) is even. Since at most one middle pair has
$\alpha<\theta$ and $\sum\alpha_i\le2F_{\rm path}<0.60$, we have
$v\le\lfloor0.30/\theta\rfloor+1\le36$. Pair the $v$ largest middle
pairs $X_1\le\cdots\le X_v$ with the $v$ smallest $Y_1\le\cdots\le Y_v$
as $(X_t,Y_t)$ ($1\le t\le v$). Moving each $Y_t$'s second visit to
the tail replaces $2$ guards and $P$ steps ($3P+4$ main slots, $P$
tail slots) by $v=P+1$ columns ($3P+3$ main slots, $P+1$ tail slots),
reducing the main length from $3h-2$ to $3(h-1)$. Reset
$h'\leftarrow h-1$, $r'\leftarrow0$, $G'\leftarrow0$, $P'\leftarrow0$.

Run tests 1–4 at $h'$ (test 4 uses only the $2V$ original virtual
pairs). Note that
$f(\alpha(Y_1))+f(\alpha(X_1))\le F_{\rm path}<0.30$ implies
$\alpha(Y_1)+\frac12\alpha(X_1)<0.462$, while for $t\ge2$,
$2f(\alpha(Y_t))<0.30\implies\alpha(Y_t)<0.261$. Moreover,
$\sum_{t=1}^v\alpha(X_t)\le\frac12\sum_{i=1}^{2v}\alpha_i\le F_{\rm path}<0.30$.

**Case 7.1 ($k'\ge1$, or weaker ordinary test at $k'=1$ with $z'=3$).**
Put $w'=h'-k'$, $p_{\rm shift}=3k'+1$ (or $2$ in the weaker case).
For each $t=1,\ldots,v$ define
$$
 q_t^* = \max\left(\left\lceil\frac{(2w'-B(X_t))_+}{2}\right\rceil,\ p_{\rm shift}+1\right).
$$
Then $W_{\rm blk}=\sum_{t=1}^v 2q_t^*\le F_0 h'+O(F)<0.31h'$. Lay out
active rows as
`[Left_out] [Block_1] [ell_block if test 2] [Blocks_2..v] [Right_out]`,
placing the split between `Block_1` and `Blocks_2..v` at day
$\lfloor h'/2\rfloor$. Within `Block_1` (size $2q_1^*$) and
`Blocks_2..v` (size $\sum_{t\ge2}2q_t^*$), interleave $(X_t,Y_t)$ at
the right end of block $t$ in row one, the midpoint in row two, and
the left end in row three:

* $X_t$ has exact gap $2w'-2q_t^*\le B(X_t)$;
* $Y_1$ sits at phase $0.5-q_1^*/h'$, which exceeds
  $\alpha(Y_1)+0.03$ since $\alpha(Y_1)+\frac12\alpha(X_1)<0.462$;
* every $Y_t$ ($t\ge2$) sits in $[0.50h',0.66h']$, well inside
  $[0.27h',0.73h']$;
* because every half-block has width $q_t^*>p_{\rm shift}$, any
  rightward ordinary move of length at most $p_{\rm shift}$ crosses at
  most one point of $\{a_t,m_t,b_t\}$, while any leftward move $y<x$
  satisfies $N_2(y)\le N_2(x)\le N_1(x)+1$ and
  $N_3(y)\le N_3(x)\le N_2(x)+1$ by monotonicity of the inserted-slot
  counts $N_1,N_2,N_3$; hence every ordinary label inside `Block_1` or
  `Blocks_2..v` has its gaps increased by **at most $1$** on both
  transitions.

Thus reducing every ordinary allowance inside `Block_1` and
`Blocks_2..v` by $1$ suffices. At $r'=G'=0$, Lemma 2 gives total
allowance sum at least
$(k'-17\cdot\frac{4\lambda}{9+6\lambda}-25(k'+1)F/h')h'>0.92k'h'$.
Reserve $Q_{\rm ord}$ smallest nonnegative ordinary labels at the
right end of `Right_out`. Select the ordinary labels for `Block_1`
(size $W_1$), `Blocks_2..v` (size $W_2$) and `Right_out` by starting
from the smallest available ordinary labels and swapping upward until
either the sum reaches $W_j+t_{\rm ord}$ (for `Block_1`, `Blocks_2..v`)
or every label inside is $\ge1$ (stationary after subtracting $1$!).
This removes at most $W_1+W_2+O(k'F)<0.31h'$ from the total sum,
leaving `Left_out` (with all $V$ virtual labels and $g_{\rm right}=0$)
more than $0.60k'h'\gg 6\theta k'h'$.

**Case 7.2 ($k'=0$, some ordinary deadline $d_R\ge h'+1$).**
Retire one ordinary label on days $1,2,3$. Place $R$ at day $h'+1$,
$X_1$ at day $h'+2$ (end of row one) and at the midpoint of row three
(gap $\approx 1.5h'<B(X_1)$), and $Y_1$ at the midpoint of row two
(and tail, waits $\approx 1.5h'<B(Y_1)$). The left half before
$Y_1/X_1$ has base gaps $(h'-1,h'-1)$ and the right half has base gaps
$(h',h'-1)\le(h',h')$. Place the remaining $v-1$ pairs
$(X_2,Y_2),\ldots,(X_v,Y_v)$ as disjoint blocks with
$q_t^*=\max(\lceil(2(h'-1)-B(X_t))_+/2\rceil,3)$ at the end of the
left half: their total width is under $\frac12 F_0 h'=0.15h'$, so
every $Y_t$ ($t\ge2$) sits in $[0.33h',0.49h']\subset[0.27h',0.73h']$.
Inside those blocks the $+1$ bonus of the left half cancels the $-1$
block shift. Put all $V$ virtual labels in the free part of the left
half (which gets $+1$ bonus on $\approx 0.35h'$ columns and has
$g_{\rm right}=0$), leaving net sum $>0.30h'\gg3\theta h'$.

**Case 7.3 ($k'=0$, all ordinary deadlines $\le h'$).**
Since $\sum_{\rm ord}\hat x'\le0$, Lemma 2 at $h'$ with $r'=G'=0$
forces
$$
 U+\frac12 F_{\rm path}\le e_{\lambda,0}+\frac{25F}{h'}<0.038.
$$
In particular $|N|+c>0$ (otherwise $e_{\lambda,0}=0$ while
$\frac12 F_{\rm path}\ge\frac12 f(\theta)>0.0042>25F/h'$, impossible).
Also $F_{\rm path}<0.076$ (so $\alpha(Y_1)<0.142$ and total block width
$<0.078h'$), $U<0.038$ (so every member of $N$ exceeds $1.41h'$ and
every single exceeds $2.68h'$), and $H=\sum(h'-d_X)<0.038h'$ (so at
least $0.96h'$ ordinary labels equal $h'$). Use the standard
Section 5 boundary move at $J=\lfloor0.35h'\rfloor$ (with one exact
ordinary label on $1,2,h'+1$ if $(|N|,c)\in\{(1,1),(0,3)\}$). Place
all $v$ blocks at the end of prefix $J$ (in $[0.26h',0.35h']$, fitting
every $Y_t$). Fill the blocks and suffix exclusively with exact
$d_X=h'$ labels (completely stationary!), and place all short ordinary
labels and all $V$ virtual labels in the remaining free prefix of
length $\approx 0.27h'$ with $+1$ bonus (net sum $>0.22h'\gg3\theta h'$).

In every case, [restore all omitted visits](second_visit_exchange.md)
in nondecreasing bound order. This completes the proof. $\square$

## 8. Reproduction

Run the [checker](../../scripts/mixed_horizon/check_wide_horizon.py) from
the repository root with Python 3.10 or later:

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_wide_horizon.py --trials 64
~~~

Unlike the $10^{26}$ compressed test of
[the earlier linear extension](narrow_horizon.md#finite-checks), the
widths here ($W\ge150{,}000$) allow **exact day-by-day calendar
construction and auditing** as well as **full three-visit restoration**
through [`check_second_visit_exchange.py`](../../scripts/mixed_horizon/check_second_visit_exchange.py).
The checker exercises every branch of Sections 4–7 (including
instances violating the eleven-pair condition $R\le1/4$ of
[wider rows](wide_rows.md), all four tests at $k\ge1$, the
$|N|=1,G=1,c=2$ swap, both break-up types, the one-label chain, all
three subcases of the $(r,G)=(2,2)$ conversion, and Section 9
reductions) and runs seeded randomized calendars across $a<W$, $a=W$,
and $a>W$. These finite checks exercise the constructions and are
independent of the analytic proof.

## 9. Audit and repairs

The section numbers below refer to the original derivation above. These are replacement estimates and constructions, not a sign-off on the full theorem. In particular, do not infer Corollary 1 from the repaired branches alone.

### Density and insertion budgets (Sections 2–3)

In Lemma 2 the middle-band rescaling is measured in **days**, not in normalized density. Since $m\ge W-F$, $k\le F$, and all ordinary deadlines are at least $W$, failure of Test 1 at $k+1$ forces $W-h\le2k+1$. Otherwise every ordinary deadline passes its cutoff and there are more than $3(k+1)$ of them. The rescaling cost is at most $(2/3)l(W-h)_+<2(k+1)F$, using $B>1.5W$ on the middle band. Each clipped ordinary loses less than $4F$, so the total ordinary clipping cost is at most $12(k+1)F$. Test 4 counts individual deadlines: up to $6(k+1)-1$ original virtual columns can clip, not $3(k+1)-1$. Since $B_X\le2W+2e/3$, a clipped virtual loses at most $e/3$ using the same $W-h$ bound, for a total at most $2(k+1)F$.

Per $(k+1)F$, the remaining costs beyond $E_\lambda$ are 1.34 for the low $N$ band, 3.6 for the **shared** high $N$ count, 1.8 for singles and .626 for rounding and the one exceptional middle pair above $2W$. Thus the original coefficient 25 in (10) still suffices. At the transformed scale $h'=h-1$, account for the $2v$ original middle labels separately against reference count $v$, retaining the $+F_{\rm path}/2$ credit on the allowance side. The same Test 1 argument applies; $h'\ge W-F/4-2/3$ changes the high $N$ and single costs to at most 3.5 and 1.95, respectively. For the weaker ordinary test apply the bound with cap 1 before adding the unit bonus.

For (11), let $A$ be the positive cap, $Q$ the largest negative magnitude, and $Q_v$ the largest negative virtual magnitude, with zero for a missing type. After reserving the right stationary positions and zeroing positive virtual capacities, use $K=\max(2Q,g_L+Q_v)$. If there is a negative demand, sufficient **net** budget is $A(K-1)-Q+1$, since the initial target is the capacity of the first $K-1$ positive positions minus $Q-1$. This also guarantees at least $K$ positive ordinary positions. Without negatives use stationary columns with the required clearances. Omitting the $2Q$ floor fails even with two capacities $2,2$ and three unit demands: the final target is 5, not 4.

### Complete rows and the bonus cut (Section 5)

Keep a column in the same interval in all three rows. Write $\theta=.0085$ and $U=.5\theta h+.6F$ for a common negative magnitude bound (not the density charge in (10)). In the regular bonus branch the cut satisfies
$$
 (.6\theta+.007)h+10F\le J<.75h,\qquad g_L\le\theta h+2F,\quad
 g_R\le\theta h+1.2F.
$$
The active length is at least $h-1.5F-1$, and the boosted total after removals is at least $(3.1\theta+.012)h+34F$. In particular $J-V>g_L$, and there is room for the right reserve in the suffix. Applying the exact offset, use gross targets $A_L=\max(3U,2g_L+U)+2V$ and $A_R=U+g_R+V$; the suffix has no left clearance because $J>g_L$. The targets plus one swap's overshoot $U+1$ are at most $4.5\theta h+9.45F$. This is smaller than the total.

Start with the $J$ smallest raw allowances of either type; swap toward the $J$ largest until first crossing $A_L$ after adding $J$. If the smallest selection already crosses, it contains a nonnegative raw value, so the right side is stationary. If even the largest selection misses $A_L$, averaging gives $J(1-J/N)$ as a lower bound for its boosted sum, where $N$ is the active length; hence $J<.024h$. Use only ordinary labels on the left in this case. Start with the smallest and stop when all boosted values are nonnegative or their sum reaches $4Q_o+5$, where $Q_o=(h-W)_+$. This costs at most $J$: the initial stationary selection cannot contain a raw $+1$ (otherwise the largest selection gives at least $2J>A_L$); a swap overshoots by at most $Q_o+1$ and $5Q_o+6<J$. The largest ordinary choice cannot still contain a boosted negative and have too small a sum, since then every remaining ordinary raw allowance is at most $-2$, contradicting the positive total after discounting at most $V$ from virtuals. The right budget is then at least the boosted total minus $J$, above $A_R$. In the cap-one no-bonus layout the exact cost is at most $\max(Q,g_L)+g_R+V\le2\theta h+3.95F$.

The active starts before the cut are $O+1,O+h,O+2h-1$ for opening length $O$; the moved slots restore gaps $h,h$ after the cut. The common old-position shifts $0,2,4$ for step insertion cannot increase the number of steps ahead of a column moving right by at most two. For a path of $s$ steps, the final old cut is bounded above by $A_1W+\sum_{i\ge2}a_iW+E$ for an early key, or $\max(A_1W,J+a_1W)+\sum_{i\ge2}a_iW+E$ for a moved key, with $E=1.34F+(s-1)(2(h-W)_++5)$. This follows from the tail lower bound at each step (at most $A_iW+1.25F$), and the increasing-order gap bound between steps. With $s\le119$, opening and step slots included, the phase error is below .014. Use (3) for the $A_1$ envelope and the moved guard margin (at least .018) for the $J+a_1$ envelope. In the $G=1,|N|=1,c=2$ opening, require $d(N_0)\ge h+J+P+O+2$ to move $N_0$; otherwise use $C_2\ge2h+J+P+O+2$ with $O=3$. Both failing would charge $U_{\rm density}>.35$, against (12)'s $<.232$.

#### The single and guard ($q=c=G=1$)

Write $v=C/h-2,\ x=\min(1/6,v/(4+2v))$. Use $D'=x-F_{\rm path}/2$, exactly the positive-part formula; the cap matters for $C>3h$. If $v\ge.06$ the margin $v-J/h$ exceeds .0037. If $F_{\rm path}\ge.08$, the bonus test and (10) give $D'>-.0294$, hence $x>.0106,\ v>.0424$, and $v-J/h>.0301$. Both pay the actual $P+2$ integer allowance for the single. The guard margin exceeds .4235, and the split above applies with the exceptional value of $\tau'$ and $E_\lambda=0$.

For $v<.06,\ F_{\rm path}<.08$, at most nine steps occur. The fixed suffix in the old Section 9 cannot simply be reused. When there is an ordinary $R$ with deadline at least $h+1$, retire another ordinary on days 1–3 and use three rows of width $h-1$. Let $g=\max(\lfloor.02h\rfloor+5,2h-B_g+2)$. In a suffix of length $g+10$, keep $g+8$ ordinary fillers in order. Row one ends with $R,C$; row two inserts the guard after nine fillers and ends with $R$; row three inserts a dummy $C$ after nine fillers and ends with $R$. Delete the dummy. The guard starts at $2h+1-g$ and returns in the tail, $R$ starts at $h+1$ with gaps $h,h-1$, and $C$ starts at $h+2$.

If there is no $R$ but $V>0$, reserve one virtual $X,Y$ and use $g=\max(\lfloor.02h\rfloor+5,2h-\min(B_g,B_X,B_Y)+2)$. Row one ends with guard and $X$; row two inserts $Y$ after nine fillers and ends with $C$; row three inserts guard and $X$ after nine fillers. The guard and $X$ have return gaps $2h-g-1$; $Y$ starts at $2h+1-g$, and $C$ starts at $2h+1$, legal by its retained rank. No dummy is needed.

In both suffix constructions use a stationary $\lfloor.20h\rfloor$ prefix, followed by aligned step blocks, followed by one cumulative-insertion interval for remaining ordinary and virtual columns. A step uses $2s$ ordinary donors, with $s=\lceil(2(h-1)-B_X)_+/2\rceil$: put $X$ after them in row one, $Y$ at the midpoint of row two, $X$ before them in row three, and return $Y$ in the tail. Here $X$ is the shorter step label. The suffix is $<.15h$ and blocks $<.082h$. The raw cap-one sum is at least $-.014564h-12.5F$ by the ordinary/virtual tangents and the exact single cost; the errors are $8.5F,1.25F,.375F,2.375F$ for ordinary clipping, virtual clipping, rounding, and the at most 19 middle labels. Subtract at most $V$ to bound the ordinary sum. This gives $>.49h$ ordinary donors of deadline at least $h$; forced removals take $<.433h$. After the width bonus the center has net $>.11h$, far above the cap-two insertion threshold $3Q$, with $Q<.0043h$. The center's $Y$ dates lie between $1.20h$ and $1.981h$, and their tail gaps are below $1.81h$; no moving column crosses a fixed block.

If neither $R$ nor a virtual exists, use one deadline-$h$ label on $1,2,h+1$. Put each ordinary deficit $b$ in a packet with two private lists $U,V$ of $b-1$ exact ordinary donors, using $UVA,UAV,AUV$. After these packets put $L=P+3+\max_i(2h-B(Y_i))_+$ stationary columns (zero if $P=0$), then the same aligned step blocks. If the early segment has length $E$, insert $C$ at $2h+1+E$ and the guard after $\lfloor h/2\rfloor$ base positions in row two. The tail contains the guard and every step $Y$. For $P>0$, with $H$ the sum of ordinary deficits and $Q_c=vh/(4+2v)$, density gives $H+hF_{\rm path}/2\le Q_c+15$; the correction covers the at most one unit of $W-h$ and the exceptional middle label. The ordered path satisfies $A_1+\sum_i a_i\le4F_{\rm path}/3$, so $E\le(8/3)Q_c+41+15F<.042h$. Since $vh\ge4hf(\theta)-60$, this gives $E+1\le vh$. For $P=0$, the exact tangent gives $H\le Q_c$ and $C\ge2h+1$; the segment length is $2H$ minus the number of positive deficits. Thus the single starts in time in either case. The packets and blocks have baseline gaps $h-1$, donors move right by at most one, and $L$ pays every step $Y$'s tail clearance. The later stationary gaps are at most $h$. This procedure does not drop any step labels.

### Short row (Section 6)

With $r=1$ and at most one ordinary deadline $\ge h$, the cap-one sum is $\le2-m+V\le-h+3.5F+3$, contradicting (10)'s lower bound $>-.691h$. Hence failure to dominate $(h,h+1)$ forces all ordinary deadlines $\le h$. When a column can be broken up, keep the **old** tests and path charge: $r/3+G/6$ is unchanged and breaking a virtual costs at most one in the clipped sum. The extra three error units of the $r=0$ budget absorb this cost. A shortened path still satisfies (3), and the post-break guard margin for $G=5$ is above .0632, not .07, still enough for timing. A broken virtual yields two guards with slack at least $1-\theta$.

When $P=V=0$, Test 2 only bounds the count at or above $1.5h+2$ by five. Charge $(1.5h,1.5h+2)$ separately, at most $4F/(3h)$. The five high terms contribute at most $5(.00442+F/(2h))$, and positive single excess is at most $5F/(9h)$. Their total is $<.023$, and the $N$ excess vanishes if the largest remaining pair/guard deadline is $\le1.5h$. In the one-label chain let $A=d_Z/h$. For $1.15\le A\le1.5$ the reserve is $(A-1)^2/A\ge .01956$; above $1.5$ the reserve after the other guard is at least $A+2/A-8/3\ge1/6$. If $A<1.15$, density excludes any other pair/guard, then integrality gives $H+1\le d_Z-h$ and the singles have deadlines $\ge69h/32$, allowing their columns after the chain. With two singles instead of a real $Z$, put $A=C_c/h$: for $A\ge2.1$ the reserve is $(A-2)^2/A\ge1/210$; otherwise density forces $c=2$, and integrality gives $H+1\le C_c-2h$.

### Conversion (Section 7)

**Section 7.2.** Use $h=h'$, opening length $O$ including the one retirement, and move the $Y_1/X_1$ boundary to $J=\lfloor.534h\rfloor$. Reserve the later converted blocks just before this boundary. Their ordinary donor count $D_b$ and full width are bounded by $F_{\rm path}h+26F$ and $F_{\rm path}h+27F$, respectively: sum the larger labels' $\alpha$'s, add $2(v-1)(h-W)_+$, rounding and the at most one exceptional minimum-size block. There are $>.48h$ deadline-$\ge h$ donors by the transformed allowance bound; fewer than $.31h$ are forced into blocks or openings. The two free segments have lengths $L>.23h$ and $R_f>.46h$. After removals and the left bonus, the sum exceeds
$$
 (.534-E_\lambda-1.5F_{\rm path})h-83F>.044h .
$$
Use the fixed-size first-crossing selection above with $g_L\le\theta h+3F$, $g_R=\max(2h-\min B_Y,(h-W)_+,0)\le\theta h+1.2F$ (omit the virtual term if there are none). Both gross targets plus one swap cost $<.039h$. The largest left subset has boosted sum $>L R_f/(L+R_f)>.105h$ by averaging, so no low-maximum fallback is needed. The smallest-subset stationary-right case is unchanged.

The left base gaps are $h-1,h-1$, the right $h,h-1$. The rightmost free position in row two is $2h$, and in row one $h$, so the reserve pays both first-date constraints. $Y_1$ starts on $h+J$, $X_1$ uses $h+2,2h+J-1$, and the low charge gives $B(Y_1)>1.53846W$. For later $Y_t$, $\alpha(Y_2)+\sum_{t\ge2}\alpha(X_t)<.472$: pair the later labels' disjoint charges to pay the $X$ sum, and pay $\alpha(Y_2)$ with $f(\alpha(Y_1))$ and at most .172 extra. This pays the earliest possible later $Y$ tail wait even charging the entire block width. The aligned blocks pay their $X$ gaps explicitly. Keep ordinary openings unchanged; a late singleton at day $2h+1+i$ is safe by its suffix rank $c-L_s+i=|N|+2L_s+i$.

**Section 7.3.** The inequality here must include possible positive original virtual sum $\le V$; the resulting bound is $E_\lambda+25.75F/h'<.038$. When $N$ and singles are empty, $f(\theta)/2\simeq.002134$, not .0042, and still exceeds $25.75F/h'$, giving the required contradiction. In the nonempty case $v\le9$; the full converted blocks have width $<.078h'$, including the inserted visits. Fill them and the stationary suffix with exact ordinary labels. The left free prefix with $J=\lfloor.35h'\rfloor$ has net $>.2339h'$. Zeroing positive virtual allowances can cost $2V$; the full guarded cap-one requirement is $\max(Q,g_L)+2V<.009h'$, still well within budget. Converted $Y$'s start before $1.36h'$ and return within $1.74h'$, against deadlines $>1.85W$. With opening length at most $2.5F+2$, moved pair waits are $<1.36h'$ and moved single dates $<2.36h'$, against bounds $1.41h'$ and $2.68h'$. Retained long triples last appear in row three at or after $2h'+1$.

**Section 7.1: original gap; candidate repair pending review.** See [mixed-column first crossing](wide_horizon_71.md) for the replacement donor allocation, global date guards and focused checks. All-left fails even when the strong ordinary test passes at $k'=1$. Choosing ordinary donors for the reduced allowances of both converted blocks, then selecting both guarded outer subsets, still requires an argument covering the expensive stationary donor case. The Test 2 middle-block dates also require a separate check. Do not use the claimed all-left surplus to conclude the theorem.

### Compressed regression profiles

Notation $m\times d$ means $m$ tasks of deadline $d$; the profile lists full tasks, not retained visits. These cases test claims about specific constructions, not infeasibility. The sorted group ranks and density can be computed exactly from counts.

| Branch | Profile | Regression |
| --- | --- | --- |
| Lemma 2 units | $36{,}178{,}000\times36{,}180{,}000,\ 3{,}003\times71{,}998{,}200$ | $T=3W+6$; uncorrected scaling loses about 746,967 days, not $<F/2=1{,}003$. |
| Lemma 2 virtual clipping | $311{,}991\times312{,}000,\ 12\times623{,}900,\ 4\times624{,}002$ | Four virtual columns clip although Test 4 at $k+1=1$ fails. |
| Section 5 bonus | $59{,}999{,}767\times60{,}000{,}000,\ 1\times60{,}000{,}100,\ 460\times119{,}491{,}000,\ 3\times180{,}000{,}226$ | Both one-sided choices fail; a 20/210 split gives a valid calendar. |
| Single/guard fixed suffix | $1\times1{,}600{,}000,\ 1{,}571{,}200\times1{,}600{,}002,\ 28{,}800\times1{,}600{,}003,\ 1\times3{,}104{,}004,\ 1\times3{,}216{,}004$ | Fixed .02-width suffix misses the guard; adaptive $g=96{,}002$. |
| Single/guard dropped steps | $1\times2{,}000{,}000,\ 1{,}999{,}999\times2{,}000{,}002,\ 3\times3{,}980{,}000,\ 1\times4{,}100{,}004$ | The old checker fallback omits both step labels. The direct packets pass all 6,000,012 dates after restoration. |
| Single/guard cap | $1\times1{,}500{,}000,\ 1{,}499{,}997\times1{,}500{,}001,\ 1\times2{,}970{,}000,\ 4\times3{,}000{,}002,\ 1\times4{,}500{,}004$ | $C=3h+1$; the capped $D'$ case gives a valid 4,500,012-day calendar. |
| Section 7.2 capacity | $59{,}999{,}772\times60{,}000{,}000,\ 450\times119{,}491{,}200,\ 4\times117{,}840{,}000$ | Original left capacity 55,679,550 vs demand 57,239,550; checked two-sided witness, 210/15. |
| Section 7.2 width | $2{,}999{,}986\times3{,}000{,}000,\ 26\times5{,}940{,}000$ | Later blocks occupy 719,964 columns, not $<.15h'$; adaptive cut passed all 9,000,036 dates. |
| Section 7.3 | $1\times310{,}000,\ 309{,}999\times310{,}003,\ 3\times467{,}790,\ 2\times615{,}350$ | Exact replay with all restored visits passed 930,015 dates. |
| Section 7.1 (open) | $59{,}999{,}769\times60{,}000{,}000,\ 3\times60{,}000{,}001,\ 452\times119{,}491{,}200,\ 2\times115{,}800{,}000$ | $T=180{,}000{,}224$; left capacity 51,599,546 vs demand 57,493,948. A 197/29 split works for this profile, not yet in general. |
