# Sparse outliers away from the harmonic ratios

Consider three-visit instances of density at most one with an integer scale $g\to\infty$ and width $w=o(g)$. The ordinary deadlines lie in $g\pm w$, or in two bands $g\pm w,2g\pm w$. In the two-band case assume each band has at least $\beta g$ tasks for some fixed $\beta>0$. Let the $q$ remaining tasks have deadlines $e_i$, where $cg\le e_i\le Bg$ for fixed $0<c<B$, $q=o(g)$ and $q\to\infty$.

**Theorem.** For the one-band case use the three candidate sets
$$
\{1,3/2,3\},\qquad \{2/3,1,2\},\qquad \{1/3,1/2,1\}.
$$
For the two-band case use only $\{2/3,1,2\}$. Suppose that for *each* candidate $S$, at least $\delta q$ original outliers satisfy $\operatorname{dist}(e_i/g,S)\ge\varepsilon$, for fixed $\delta,\varepsilon>0$. Then all sufficiently large instances have a schedule. The outliers counted for the different sets need not be the same tasks. All other outliers may have arbitrary deadlines in $[cg,Bg]$. The width $w$ may be larger or smaller than $q$.

In particular, a fixed positive fraction of outliers separated from the entire union $\{1/3,1/2,2/3,1,3/2,2,3\}$ suffices in the one-band case. With two populated bands, separation from $\{2/3,1,2\}$ suffices.

The construction reserves all outlier visits before scheduling the ordinary tasks. Denote the number of reservations in the first window by $I$ and the maximum number in any window of the same length by $J$. Up to $(J-I)/3$ ordinary short tasks can finish at the start. This gives a net cost of $(I+2J)/3$ for the reservations. We show a saving proportional to $q$ against the density contribution of the outliers.

## Prices for the first window and the busiest window

Fix an integer window length $D\ge4$ on an auxiliary calendar. A task of deadline $E$ chooses a triple of positive integer slots with first slot at most $E$ and subsequent gaps between $0$ and $E$. A slot used twice or three times is charged with its multiplicity. We call such a choice a weak triple. Distinct real days will be assigned to all visits in the same slot.

For each task allow a probability distribution on its weak triples, and add their expected loads. Write $I$ for the total load on slots $1,\ldots,D$ and $J$ for the maximum load on $u+1,\ldots,u+D$ over integers $u\ge0$. Only the finitely many windows meeting a possible visit need be considered. Let $U_D$ be the uniform probability on $\{1,\ldots,D\}$. By finite linear programming duality, the minimum of $(I+2J)/3$ over fractional choices is
$$
\max_{\lambda}\ D\sum_i c_{E_i}(p),\qquad
p=U_D*\gamma,\qquad
\gamma=\tfrac13\delta_0+\tfrac23\lambda ,
$$
where $\lambda$ is a probability on the window starts and $c_E(p)$ is the least sum of the three prices on a weak triple of deadline $E$. Indeed, replacing the maximum window load by its maximum over mixtures $\lambda$ gives this bilinear objective. With $\lambda$ fixed, each task independently minimizes its triple price. The convolution is defined on all integers, with values outside the indicated supports set to zero.

For arbitrary probability prices $p$, the $E$ equally spaced triples $(t,t+E,t+2E)$ for $1\le t\le E$ give $Ec_E(p)\le1$. The deficit $b_E=1-Ec_E(p)$ is therefore nonnegative.

## The shared price distribution restricts the compatible ratios

Transfer $q$ ordinary tasks from each occupied band to the set $X$ of tasks for which we will reserve dates. In the two-band case there are enough because $q=o(g)$ and both bands have at least $\beta g$ members. In the one-band case, if the ordinary count is at most $4q$, then the total task count is at most $5q=o(g)$, below every deadline for large $g$. Three rounds suffice in that case. Write $Q=2q$ or $3q$ for the size of $X$ in the one-band or two-band construction. We use $e_i$ also for the deadlines of the transferred tasks and write $\rho_X$ for the density of $X$. Its deadlines remain between fixed positive multiples of $g$.

Fix a compact interval $[c_0,B_0]\subset(0,\infty)$ containing all relevant grid ratios. Suppose the transferred tasks in band $t$ have grid deadline ratios $E_i/D$ within $\eta$ of $t$ ($t=1$, or $t=1,2$). Suppose that for each candidate set at least $\delta q$ original outliers have grid ratios at distance at least $\varepsilon/2$ from that set. There exist $\eta_0,\kappa>0$ and $D_0$ depending only on the fixed parameters such that for $\eta\le\eta_0$, $D\ge D_0$, and any probability prices $p$,
$$
\sum_{i\in X}\frac{D}{E_i}b_{E_i}\ \ge\ \kappa q . \tag{1}
$$

Suppose otherwise. There would be a sequence with $D\to\infty$, $\eta\to0$, and sum $o(q)$. All weights $D/E_i$ are bounded below. From each group of $q$ transferred tasks select a task of smallest deficit. For each candidate set separately, select a minimum-deficit task among its at least $\delta q$ separated original outliers. The deficits of all these selected tasks tend to zero. On a subsequence all selected ratios converge, and the transferred ratios have limits one and, in the two-band case, two as well.

Apply the [common labels for good deadlines](../large_minimum/harmonic_concentration.md#one-set-of-ratios-for-all-good-classes) to the selected deadlines with their shared distribution $p$. The argument there uses the deficits, the divergence of the smallest selected grid deadline, and total price one. Its ratio error for two selected deadlines tends to zero with the sum of their deficits by the [pairwise price bound](../large_minimum/harmonic_concentration.md#ratios-between-two-deadlines-with-small-deficits). Therefore all selected limiting ratios belong to one scaled copy of $\{1,2\}$ or $\{1,3/2,3\}$.

With only the anchor one, the three possible scalings of $\{1,3/2,3\}$ containing it are exactly the three one-band candidate sets. Each scaling of $\{1,2\}$ containing one is a subset of one of these candidates. With anchors one and two, the first template has no third distinct center, and the only pair in ratio two in the second template is $3/2,3$. Its remaining center is $2/3$ on the scale where that pair is $1,2$. In both cases some candidate set must contain every selected limit. This contradicts the inclusion of a selected outlier whose limit is at distance at least $\varepsilon/2$ from that candidate, proving (1).

## Choosing and rounding the reservations

Write $P=g+w$, rounding up if necessary. Let $D$ be a sufficiently large fixed grid length, $h=\lceil P/D\rceil$, and
$$
E_i=\left\lfloor\frac{e_i-6Q-1}{h}\right\rfloor .
$$
With $D$ fixed then $g\to\infty$, we have $E_i/D=e_i/g+O_{c,B}(1/D)+o(1)$ uniformly in $i$, enlarging $[c,B]$ to accommodate the transferred groups if necessary. For large $D$ all grid ratios lie in $[c/2,2B]$ and the separated original outliers for each candidate remain at distance at least $\varepsilon/2$ from it. The transferred groups have ratios within $O(1/D)+o(1)$ of their nominal values. Choose $D$ large enough to meet (1), whose saving $\kappa q$ is uniform in all larger $D$. Also
$$
\frac{D}{E_i}\le\frac{g}{e_i}+O_{c,B}(1/D)+o(1).
$$
First choose $D$ so large, and then $g$ so large, that these approximation errors together cost less than half the total saving. We obtain for some constant $\xi>0$
$$
\min (I+2J)/3\ \le\ g\rho_X-\xi q.
$$

Use the [rounding lemma for weak triples](../counterexamples/multiplicity_growth.md#six-spare-slots-per-block-suffice-for-rounding) to choose one actual triple per task in $X$, preserving the integer number of tasks of each grid deadline and raising each slot load by at most six. Integer triples can be assigned to tasks within each grid class in any order. Every $D$-slot window gains at most $6D$. From now on $I,J$ denote the actual integral first and maximum window loads. As $D$ is fixed and $q\to\infty$,
$$
0\le I\le J\le3Q,\qquad (I+2J)/3\le g\rho_X-\xi q/2 .
$$
A fixed lower cutoff on $q$ depending on the parameters suffices for this last absorption.

Sort the $3Q$ reserved visits by grid slot, breaking ties so that a task's own visits retain their order. Send the visit of rank $j$ in slot $y$ to real day $hy+3Q+j$. All visits are distinct and the first $3Q$ days are vacant. Each first visit and each gap is at most $hE_i+6Q\le e_i$. Two real reservations whose slot indices differ by at least $D$ are at least $hD\ge P$ days apart. Thus any window of $P$ consecutive real days has at most $J$ reservations. The first $P$ days contain only reservations from slots $1,\ldots,D$ and have at most $I$.

## Filling the ordinary calendar

Put $r=\lfloor(J-I)/3\rfloor\le Q$. Give $r$ short ordinary tasks three consecutive days each in the first $3r$ days. In the two-band case at least $\beta g-q$ short tasks are available. In the one-band case the initial count exceeds $4q$, so more than $3q$ remain after the transfer. All early retirements meet their deadlines, as $3Q=o(g)$.

Delete the early retirements and all reservations. Tighten every remaining ordinary deadline $d_i$ to $d'_i=d_i-t_iJ$ with $t_i=1$ in the short band and $t_i=2$ in the long band. Each original $d_i\le t_iP$. For a first visit, the first $d_i$ days lose at most $3r+I+(t_i-1)J\le t_iJ$ dates. This uses the first $P$ days followed, if needed, by a second window of at most $P$ days. For a return, the earlier visit is after the early retirements, so any subsequent $d_i$ days lose at most $t_iJ$ dates. Therefore a schedule for the tightened instance lifts to a legal ordinary schedule on the real calendar.

Let $\rho_o$ be the density of the ordinary tasks outside $X$ before the early retirements, so $\rho_o\le1-\rho_X$. Removing $r$ short tasks frees density at least $r/(g+w)$. For a retained task, $d_i\ge t_i(g-w)$, hence
$$
\frac1{d'_i}-\frac1{d_i}
=\frac1{d_i}\frac{t_iJ}{d_i-t_iJ}
\le\frac1{d_i}\frac{J}{g-w-J}.
$$
The tightened density is consequently at most
$$
1-\rho_X-\frac r{g+w}+\frac J{g-w-J}
=1-\rho_X+\frac{J-r+o(q)}g .
$$
Here $r,J=O(q)$ and $w+J=o(g)$. Moreover $J-r\le (I+2J)/3+1\le g\rho_X-\xi q/2+1$, so the tightened density is at most one.

Its ordinary bands have centers $g'=g-J$ and $2g'$, with the original width $w=o(g')$. When both bands are present, their retained counts are each at least $\beta g/2$ for large $g$. Apply the [two populated bands theorem](binary_sublinear_width.md). When there is only one band, write $m'$ for the retained count. If $m'\le\min d'_i$, use three rounds. Otherwise $\min d'_i<m'\le\max d'_i$, the upper bound following from density. Then $m'$ is of order $g$ and $|d'_i-m'|\le2w=o(m')$ for every retained task. The [single-band theorem](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) supplies the schedule. In either case the lift completes the original instance.

Along a sequence of hypothetical counterexamples with $q\to\infty$, for every fixed $\varepsilon>0$ the smallest fraction of outliers outside the $\varepsilon$-neighborhood of a candidate set must tend to zero. In the two-band case there is only one such set. The theorem leaves open the cases of bounded exceptional counts and of outliers increasingly concentrated near compatible ratios.

## Moving outliers into the two ordinary bands

In the two-populated-band case, consider a hypothetical counterexample sequence with $q\to\infty$. Pass to a subsequence on which the empirical distribution of the $q$ ratios $e_i/g$ converges. Its support is contained in $\{2/3,1,2\}$ by the theorem. Let $\lambda$ be its mass at $2/3$. There are radii $v_g\to0$ such that the fractions in the $v_g$-neighborhoods of the three centers tend to their respective limiting masses. Indeed, take successively smaller fixed disjoint neighborhoods with boundaries outside the support, and let their radii decrease sufficiently slowly along the subsequence. Enlarge the two ordinary bands to width $\max(w,\lceil v_g g\rceil)=o(g)$, moving the outliers near one and two into them.

* If $\lambda>0$, the remaining count $q'$ satisfies $q'/q\to\lambda$, and all but $o(q')$ of the remaining ratios are within $v_g$ of $2/3$.
* If $\lambda=0$, the remaining count is $o(q)$. If this count still diverges, the argument applies to this smaller list and the enlarged ordinary bands.

In the first case an additional bound in *days* lets the [three-band theorem with outliers](../harmonic/three_bands_with_outliers.md) finish the construction. Suppose a common width $W=o(g)$ covers both ordinary bands and all but $s$ of the remaining tasks around $2g/3$. Increase $W$ by at most three days to use the integer center $\operatorname{round}(g/3)$ for the three-band theorem. Its outer counts are $q'-s$ and at least $\beta g$, its residual count is $s=o(g)$, and every residual deadline is at least $cg$. The large-scale hypotheses on $g$, the long count and the residual deadlines therefore hold. A counterexample must satisfy
$$
q'-s<2000(W+s+1),\qquad q'<2000(W+1)+2001s ,
$$
where $W$ includes the integer rounding. In particular $W=o(q')$ and $s=o(q')$ suffice for a schedule. Concentration within $o(g)$ days alone allows $W$ to be much larger than $q'$.

Successively reducing the count to $o(q)$ does not ensure that one band enlargement leaves only a bounded number of outliers. For instance, on scales $g=2^{2q}$ consider ratios $1+2^{-j}$ for $1\le j\le q$. Their distances from one have sum less than one. For any width $o(g)$ and any fixed $k$, the first $k$ ratios eventually lie outside the band around one and away from $2/3$. This is an example about the concentration estimates only, with no claim of infeasibility.

The [construction with a growing sparse band and further exceptions](resonant_secondary_outliers.md) now handles the entire $\lambda>0$ branch: the remaining $q'-o(q')$ tasks near $2g/3$ may have width $o(g)$ independently of $q'$, and the other $o(q')$ deadlines are absorbed as well.
