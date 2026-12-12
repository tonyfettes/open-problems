# A finite cutoff for the sparse two-thirds group between two populated binary bands

Let the scale be $g>0$. Designate three disjoint groups of $m,b,f$ tasks at $g,2g,2g/3$, respectively. There are $s$ additional tasks. All three groups have absolute radius $w$, and every deadline is at least $cg$. Suppose $0<c,\beta\le1$, $m,b\ge\beta g$, and the reciprocal density is at most one. Set
$$
 d=\min(1/4,\beta/5,c),\quad u=(d/10^{12})^{10},\quad
 D=\lceil100(s+1)/c\rceil,\quad k=\lceil10^8(D+1)/d^2\rceil .
$$
The instance is schedulable if
$$
           w+f+s+2\le ug,\qquad f\ge (10^8/d)^4(k+1).              \tag{1}
$$
The permissible relative width $u$ is independent of $s$. In particular one may choose a sampling tolerance below $u/10$ first and then use its fixed bound on $s$. The proof makes the [two-thirds calendar with further arbitrary tasks](../binary_bands/resonant_secondary_outliers.md) quantitative.

## Count center and a reservation of the sparse groups

If $3(f+s)+m+\lceil b/2\rceil\le g-w$, finish all sparse triples in the first $3(f+s)$ days, within their deadlines by (1). Write $j=m+\lceil b/2\rceil$ and use $m$ residues modulo $j$ for the shorter genuine tasks and the remaining residues modulo $2j$ for the longer ones. This checks each first visit including the prefix and both returns. Otherwise $2m+b>2g-2w-6(f+s)-1$.

Start at $H_0=3f+2m+b$, and apply the integer map
$$
 t\longmapsto H_0+\sum_{e\ \mathrm{additional}}\min(3,\lfloor(t+1000v)/e\rfloor),
                  \qquad v=f+s+1.
$$
The iterates increase weakly and are bounded by $H_0+3s$. Call the fixed point $H$ and its summands $j_e$. A list with three entries $3a$, two entries $2d_i$, or one entry $l_i$ per corresponding native label has reciprocal sum at most one and entries at most $2g+3w$, so $H_0\le 2g+3w$. Together with the lower bound just obtained this gives $|H-2g|<10ug$. Transfer any additional label with $j_e>0$ and $j_e e\ge H$ into the group of weight $j_e$. Every transfer satisfies $H\le j_e e\le H+1000v$. Write $Q,M,N$ for the new counts in increasing period order, $X$ for the residual labels, and $J=\sum_X j_e$. Then
$$
 H=3Q+2M+N+J,\quad f\le Q,\quad Q+|X|\le f+s,\quad J\le3s .
$$
Use $W=\lceil 2000ug\rceil\le2001ug$ to bound $|3a-H|,|2d_i-H|,|l_i-H|$ on the updated groups. In particular $g/2<a<g$. Every residual $e$ of positive weight satisfies $j_e e<H$, and $(j_e+1)e>H+1000v$ whenever $j_e<3$.

Let $p$ be the density of the $Q$ labels and $X$, and put $t=p+10(s+1)/(cg)$. Then $p\le u/c$ and $t\le11u/c<1$. Mark day $i$ when $\lfloor ti\rfloor$ increases. Reserve the first $3|X|$ marked dates for residual triples. Their effective deadlines $\lfloor te\rfloor$ cover this prefix. On the remaining marked dates give each of the $Q$ labels deadline $E_i=\lfloor ta_i\rfloor-3|X|$. Since $a_i\ge cg$, we have $E_i\ge p a_i$ and the new deadlines have density at most one. They satisfy
$$
               |E_i-Q|\le 3QW/g+20(s+1)/c+3s+2 .
$$
Indeed $|a_i/a_j-1|\le 2W/g$ and the residual contribution to $p a_i$ is at most $s/c$. By (1) the ceiling of the displayed width is less than $Q/(2\cdot10^6)$. The [single-band calendar](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) schedules the $Q$ labels. Marked and unmarked intervals of $e$ consecutive dates have at least $\lfloor te\rfloor$ and $\lfloor(1-t)e\rfloor$ dates, respectively, including initial intervals.

## What failure of the binary source implies

Give the remaining native groups positive real ideal deadlines $(1-p)d_i,(1-p)l_i$ on unmarked dates. These have total density at most one. The unmarked dates accommodate these ideals rounded down after an additive loss of $D$, since $d_i,l_i\le3g$ and $(t-p)3g<D$. Write $N=2r+\pi$, $\pi\in\{0,1\}$, $h=M+r$, $R=2h+\pi$. For the ideal short and long offsets $y_i=(1-p)d_i-h$, $z_i=(1-p)l_i-R$, put
$$
  V=pH-(3Q+J),\qquad |V|\le2QW/g+(3/c+3)s .
$$
This follows by summing $H/a-3$ and $H/e-j_e$. The physical offsets $x_i=d_i-H/2$ and $v_i=l_i-H$ satisfy
$$
     (1-p)x_i=y_i+(V-\pi)/2,\qquad (1-p)v_i=z_i+V.
$$
Consequently $W_1=\lceil 4W+10(s+1)/c+D+20\rceil$ bounds the absolute native offsets both before and after integer tightening. The identities for $H$ give $|h-g|\le10ug$, $h>g/2$, $M,r\ge dh$. Using $c\ge d$ gives $W_1/h\le 10^5u/c<d^4/10^{18}$.

By the [binary additive source theorem](quantitative_populated_sources.md), if either group has at least $20k$ ideal offsets of at least $40k$, the tightened groups can be scheduled. Combined with the marked-date schedule, this finishes the instance. Otherwise, the total positive part of the ideal offsets is bounded by $40k(M+N)+40kW_1<200kg$, since $M+N\le H<2.1g$. The reciprocal tangent about $h+\pi/2,R$ gives $2\sum y_i+\tfrac12\sum z_i\ge\pi M$. Hence the total of the absolute ideal offsets is at most five times their positive part. For the physical offsets this yields
$$
       A=\sum|x_i|+\sum|v_i|
          \le 2[1000kg+3g(|V|+1)] < 10^{-6}d g Q .                \tag{2}
$$
For the last inequality use $k/Q\le (d/10^8)^4$, $s/(cQ)\le (d/10^8)^4$ from (1) and $W/g\le2001u$. The marked dates were used to deduce (2). In the remaining case we construct a schedule on the original dates.

## Terminal days and completion of the ordinary visits

Order the long deadlines $l_1\le\cdots\le l_N$, and put $K=\max(0,\max_i(H-N+i-l_i))$. At a positive maximizer $i\ge N-W$, and at least $i$ long tasks have deficit at least $K$. Thus $K\le A/(N-W)<10^{-5}Q$. The [terminal eligibility count](../binary_bands/resonant_unbalanced_counts.md#reserving-the-last-days-before-the-horizon) supplies $K$ labels in the two shorter groups satisfying $3a\ge H$ or $2d_i\ge H$. Indeed use the scaled list of $H$ entries, adding $j_e$ copies of $j_e e$ for each residual. Its reciprocal sum is at most one and its maximum is in $[H,H+W]$. The residual entries are all strictly below $H$. In the cited inequality $i/(W+1)>6$ by (1) and $N\ge\beta g$, and the separate case $H-l_i=1$ requires just one eligible label.

Give these labels the terminal days $z=H-K+1,\ldots,H$ and the associated days $z-2\lceil H/3\rceil,z-\lceil H/3\rceil$ for a weight-three label or $z\pm\lceil H/2\rceil$ for a weight-two label. The translated blocks are disjoint, with starts at least $H/6-2$ apart. Denote the selected counts by $A_3,C_2$, respectively. Finish the other $Q-A_3$ weight-three labels consecutively in the initial $3(Q-A_3)$ days. These precede the translated blocks and are below their deadlines. For $e\in X$ put each of its first $j_e$ visits in the interval $[i(e-40v),i(e-40v)+20v-1]$ for $i=1,\ldots,j_e$, as in the [residual placement](../binary_bands/resonant_secondary_outliers.md#reserving-the-remaining-additional-tasks). These windows follow the prefix since $cg>100v$ and precede $H$ since $j_e e<H$. Choose free dates greedily, since the windows have length $20v>3K+3s$. Finish the remaining $3-j_e$ visits in $[H+1,H+3s]$. The first gap across $H$ meets $e$ by $(j_e+1)e>H+1000v$. After the initial block the total number of reservations in the entire calendar is at most $D_0=3K+3s<Q/1000$.

Use the [three ordinary rows on the free dates](../binary_bands/resonant_unbalanced_counts.md#two-ordinary-rows-ending-at-the-horizon) of length $L_0=M-C_2+r$, with one extra middle-row date when $\pi=1$. Middle tasks occupy real ranks. The $r$ smallest long tasks occupy virtual ranks as $X'$ in rows one and three. The upper $r+\pi$ occupy them as $Y$ in row two, with the extra date included. Append the three lists $Y,X',Y$, preserving row-two order on $Y$ and row-three order on $X'$. There are exactly $2L_0+\pi=H-3Q-2C_2-J$ free dates through $H$.

A real task has per-step rank allowance $d_i-L_0-D_0-1$, and a virtual task has overall allowance $l_i-2L_0-D_0-1$. Since $H/2-L_0=(3Q+J+\pi)/2+C_2$, after capping positive allowances at $4Q$, each is at least $Q$ minus its corresponding physical deficit. Their weighted sum (weight two for reals and one for virtuals) is at least $L_0 Q-2A>.9gQ$. Fix a common suffix of $L=\lceil 2W+20Q+20\rceil$ virtual symbols of nonnegative allowance. There are at least $r-A/Q$ eligible symbols, exceeding $L$ by (1),(2) and $r\ge \beta g/2-1$. The suffix costs at most $4QL$. The remaining net exceeds $.8gQ$, larger than the [weighted rank sweep](../binary_bands/binary_sublinear_width.md#filling-the-central-permutations) cost $80(4Q)(W+1)$. Each ordinary middle task starts by $3Q+L_0-L+D_0\le H/2-W$, and the row-one long tasks start by $3Q+L_0+D_0<H-W$. The displacement bounds cover their indicated returns.

All $N$ long first visits take place by $H$, with exactly $H-N$ nonlong visits up to that day. At least $\min(K,H-l_i)$ of those nonlong visits lie strictly after each $l_i<H$, so at least $l_i-(H-N)+\min(K,H-l_i)\ge i$ long tasks have started by $l_i$. Every $X'$ starts before the sorted $Y$, proving all their first deadlines. The least $Y$ has deadline at least $H-A/(r+1)>H-Q/100$. Its first return gap is at most $2L_0+\pi+D_0=H-3Q-J-2C_2+D_0$. The final $Y,X'$ gaps are at most $2r+\pi+D_0,L_0+r+\pi+D_0$, respectively, both below $H-W$ since $M\ge\beta g$. This proves (1).
