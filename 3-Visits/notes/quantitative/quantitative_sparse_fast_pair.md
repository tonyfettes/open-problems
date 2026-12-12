# A numerical cutoff for sparse third-period and half-period tasks

Let there be $m_0$ ordinary tasks, $q_2$ half-period tasks, $q_3$ faster tasks, and $s$ additional tasks with arbitrary positive integer deadlines. Define
$$q=q_2+q_3,\qquad g=m_0+2q_2+3q_3.$$
Fix $0<\delta\le1$ and put $\eta=\delta/10^7$. Suppose the total reciprocal density is at most one,
$$
q_3\ge\delta q,\qquad q\ge(10^{10}/\delta)^2,\qquad
q/g\le\eta/4000,\qquad s/q\le\eta .
\tag{1}
$$
Suppose that for some $w\le\eta g/4$ the ordinary deadlines satisfy $|d-g|\le w$, the half-period deadlines satisfy $|2e-g|\le w$, and the faster deadlines satisfy
$$ g/5\le e,\qquad 3e\le g+w.$$
Then the whole instance has a three-visit schedule. In particular $\delta=1/10$ gives an absolute cutoff $q\ge10^{22}$ in this branch. The allowed band widths are proportional to $g$ and can exceed $q$.

This makes the construction for a [positive proportion of faster tasks](../single_band/single_sparse_thirds_and_halves.md) quantitative. It leaves other proportions, sparse half-period groups with arbitrary smaller groups, and the unrestricted large-minimum threshold open **as numerical estimates**.

## Removing small secondary deadlines and choosing the horizon

Take the $\ell$ additional tasks with $e<g/5$. Their density is less than $1/2$ because the ordinary group alone has density at least $(g-3q)/(g+w)>1/2$. Round each of their periods down to a power of two. Their new density is at most one, so disjoint residue classes modulo their respective dyadic periods exist by the binary prefix-code construction. Use the first three visits of each and delete all unused dates to obtain a schedule on the first $3\ell$ days.

Shorten every retained deadline by $3\ell$. On ordinary labels the total density increase is at most $3\ell/(g-w-3\ell)<3.1\ell/g$ when $\ell>0$, using their original density at most one. There are at most $q+s$ other retained labels; all began with deadline at least $g/5$. Their total increase is at most $3\ell(q+s)/[(g/5)(g/5-3\ell)]<0.1\ell/g$. Removing the low labels saves more than $5\ell/g$. Thus the tightened density stays at most one, also when $\ell=0$. A tightened schedule can follow the initial $3\ell$ days.

In the rest of the proof keep $s$ as an upper bound on the remaining additional count and write $v=q+s+1$. For every remaining additional deadline set
$$j_e(t)=\min(3,\lfloor(t+1000v)/e\rfloor).$$
Iterate $t\mapsto g+\sum_e j_e(t)$ from $g$. This monotone integer iteration stabilizes at some $g\le H\le g+3s$. Transfer each additional label with $j=j_e(H)>0$ and $je\ge H$ to the band of weight $j$, as $H\le je\le H+1000v$. Write $m,b,f$ for the resulting counts at weights $1,2,3$, $X$ for the remaining additional labels, and $J=\sum_{e\in X}j_e(H)$. Then
$$H=m+2b+3f+J,\qquad f\ge\delta q,\qquad b+f+|X|\le q+s,\qquad J\le3s.$$
All nonordinary deadlines satisfy $e\ge g/5-3s\ge H/6$. Let $W\ge1$ be the largest of 1, the ordinary absolute errors $|d-H|$, the half-period errors $|2e-H|$, and the faster positive errors $(3e-H)_+$. For the original labels these errors are at most $w+9s$, and for transferred ones at most $1000v$. Thus
$$W/H\le\eta,\qquad q/H\le\eta,\qquad m\ge H-3(q+s)\ge 0.99H.\tag{2}$$

## Bounding the ordinary shortfalls

Write $t=b+f+|X|$, $p=\sum_{\rm nonordinary}1/e$, $x_i=(1-p)d_i$ and $y_i=x_i-m$. The $m$ ideal deadlines $x_i$ have reciprocal density at most one. We claim that on a failing instance
$$
 A_0=\sum_{i=1}^m(H-d_i)_+\le mT,\qquad
 T=11L+25\eta q,\qquad L\le\delta q/10^4 .
\tag{3}
$$

For the [sparse reservation rounding](../sparse_bands/sparse_calendar_reservations.md#rounding-triples-while-controlling-every-prefix) take
$$ A=2+12\lceil\log_{4/3}(4t+2)\rceil,\quad K_0=2A+2,\quad B=4A+4,\quad L=B+1.$$
For instance $L\le 300(1+\log(q+2))\le\delta q/10^4$ under (1), using $t\le q+s$. Shorten the exceptional spacing by $K_0$ in the fractional triples and put $p'=\sum1/(e-K_0)$. We have $K_0<H/12$, $p'\le12t/H<1$ and $p'-p\le72tK_0/H^2$. The rounding and queue argument bounds reservations in any interval of length $d\le3H$ by $p'(d+K_0)+2A\le pd+B$, since $2A+228(t/H)K_0\le B$. In particular a schedule for ordinary deadlines $\lfloor x_i-B\rfloor$ would lift.

Let $W'=\max(1,\max_i|\lfloor x_i-B\rfloor-m|)$. From (2), $pH\le6t$ and $0\le H-m\le3(q+s)$, we get $W'\le W+12(q+s)+L\le m/200$. Put $a_i=\lfloor x_i-B\rfloor-m$. The reciprocal tangent at $m$ gives $\sum y_i\ge0$, hence $\sum a_i\ge-Lm$. If at least $12L$ of the $y_i$ reach $10L$, at least $12L$ of the $a_i$ reach $8L$. We recall the [single-band source argument](../large_minimum/finite_exception_cap.md#proof-of-the-scheduling-alternative) in its required form. Take the largest $k$ with at least $3k$ offsets $a_i\ge2k$. Now $k\ge4L$, $2k\le W'$. Truncating at $2k+1$ costs at most $5kW'$ in total. At least $m/6$ truncated offsets reach $-k$, by comparing their sum $\ge-Lm-5kW'$ with $(3k+1)u-km$ when $u$ of them reach $-k$. The early-retirement calendar can therefore choose its $3k$ high labels and its $W'-k$ remaining suffix labels. Its moving prefix has net allowance at least $mk-Lm-15kW'>6(3k+1)W'$. The all-real rank sweep yields the required ordinary schedule. On a failing instance fewer than $12L$ of the $y_i$ can consequently reach $10L$.

Since $\max(y_i)_+\le W+3(q+s)$ and $\sum y_i\ge0$, we obtain $\sum(y_i)_-\le\sum(y_i)_+\le10mL+12L(W+3(q+s))\le11mL$. Here $u_-=\max(0,-u)$. All halves and faster tasks together contribute at least $(2b+3f)/(1+W/H)$ to $pH$. Using $d_i-H=y_i+pH-(H-m)+p(d_i-H)$ gives $d_i-H\ge y_i-25\eta q$ by (1) and (2). This proves (3).

## Terminal dates and the half-period reservations

Sort the ordinary labels by deadline and let $K=\max(0,\max_{1\le i\le m}(H-m+i-d_i))$. At a positive maximum $i\ge m-W$ and each of the first $i$ deadlines is at most $H-K$. Thus $K\le2T$ by (2) and (3).

At least $K$ distinct half-period or faster tasks are eligible for their terminal dates, meaning their weight $j$ satisfies $je\ge H$. Indeed make a virtual list with one entry $d$ for every ordinary label and $j$ copies of $je$ for each other label of weight $j>0$, including those in $X$. This list has length $H$, reciprocal sum at most one and maximum $M\in[H,H+W]$. At a positive maximum above put $i'=m-i$, $a=K+i'=H-d_i$. The sum of $1-(H-1)/D$ over all entries is at least one. The first $i$ ordinary entries contribute at most $-i(a-1)/M$, and any positive term is at most $(M-H+1)/M$. At most $3E+i'$ terms can be positive, where $E$ counts eligible half-period and faster labels, since the nonzero virtual entries from $X$ are below $H$. Hence
$$3E+i'\ge [M+i(a-1)]/(M-H+1).$$
When $a\ge2$, $i/(M-H+1)\ge6$ by (2), and $6(a-1)\ge3K+i'$. For $a=1$ we have $i'=0$, $K=1$, and the right-hand side is positive. Both give $E\ge K$.

Assign these $K$ selected tasks the distinct days $a=H-K+1,\ldots,H$. A selected faster task uses $a-2\lceil H/3\rceil,a-\lceil H/3\rceil,a$. A selected half-period task uses $a-\lceil H/2\rceil,a,a+\lceil H/2\rceil$. Eligibility checks the first waits and gaps. The translated segments at $H/3,H/2,2H/3,H,3H/2$ are disjoint by (1)–(3) except for the shared terminal segment, which has distinct assignments. Finish every unselected faster label consecutively in an initial block of at most $3f<H/6$ days.

For $e\in X$ put $j=j_e(H)$ and $L_0=20v$. Put visit $r\le j$ in $[r(e-2L_0),r(e-2L_0)+L_0-1]$, avoiding terminal dates and previous assignments. These windows follow the initial block, end before $H$, and have more than $3K+3s$ dates. Put the remaining visits in $[H+1,H+3s]$ in task order. These dates avoid the later terminal translations. The first wait and return gaps fit $e$ by the window spacing, and the bridge to the tail uses $(j+1)e>H+1000v$ when $j<3$.

For the $b'$ unselected halves, if $b'>0$ use phases $u_i=\lfloor H/8+iH/(4b')\rfloor$ for $1\le i\le b'$ and periods $P_i=\lfloor\min(e_i,H/2)\rfloor-20v$. Reserve the triples $u_i,u_i+P_i,u_i+2P_i$ in increasing nominal order, delaying each to the first unused date. Their nominal dates follow the initial block, and fewer than $3b'+3K+3s<20v$ other reservations can delay any visit. Thus all gaps fit $e_i$, and the first waits fit because $u_i+20v\le3H/8+20v<e_i$. Exactly two visits per unselected half occur by $H$, using $|2e_i-H|\le W$ and (2).

If all three dates of a half occur in a window beginning at $x$ of length at most $H+W$, then
$$ x-20v\le u_i\le x+2W+40v+2 $$
since $2P_i\ge H-W-40v-2$. The number of such phases is at most $1+4b'(2W+60v+4)/H\le1+1100\eta q$. The same upper bound holds when $b'=0$. Consequently every such window beyond the initial block contains at most
$$ D=2b+E_0,\qquad E_0=3K+3s+1+\lceil1100\eta q\rceil<f $$
reserved visits, by (1) and (3). By day $H$ there are exactly $2b+3f+J=H-m$ reservations.

## Filling the ordinary dates

Run three permutations of the $m$ ordinary labels on free dates. Both return gaps meet the deadline if each rank increase is at most $d_i-D-m$, since any next $d_i$ days contain at least $d_i-D$ free dates. We have
$$d_i-D-m\ge d_i-H+2f.$$
It therefore suffices to use capacities $\min(2f,\,2f+d_i-H)$, of total at least $2fm-A_0$. Keep the largest $W+1$ ordinary deadlines fixed in sorted order as a suffix in all three rows. Each has shortfall at most $A_0/(m-W)\le2T$, so their capacities are nonnegative. The moving prefix has net allowance at least $2f(m-W-1)-A_0>12fW$ by (2) and (3), while its positive and negative bounds are $2f$ and $W$. The [all-real rank sweep](../single_band/single_outlier.md#early-retirements-and-positions-in-three-rows) requires only $6(2f)W$.

Every moving first date is by $H-W$. A suffix task at sorted rank $i$ gets the $i$th free date. If $d_i<H$, at least $\min(K,H-d_i)$ of the $H-m$ reservations through $H$ occur after $d_i$, by the terminal segment. At least $d_i-(H-m)+\min(K,H-d_i)\ge i$ dates are free through $d_i$. The case $d_i\ge H$ follows from the first row ending by $H$. This completes a schedule on the tightened calendar. Restoring the small secondary prefix yields the original deadlines.
