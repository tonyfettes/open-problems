# Rounding on the daily calendar with four extra fractional visits per deadline

Let deadline $d$ have integer multiplicity $m_d$, with $q$ distinct deadlines. Allow empty days in the calendar $1,\ldots,3\max d$. A **weak triple** for deadline $d$ consists of integer dates $(u,v,w)$ satisfying $1\le u\le d$, $u\le v\le u+d$, and $v\le w\le v+d$. Dates may coincide, with repeated visits counted separately toward day load.

**Theorem.** Suppose weak triples for each deadline $d$ admit a fractional allocation of total weight $m_d+\tfrac43$ with total load at most 1 on every day. Then the original instance has a 3-Visits schedule. The extra $\tfrac43$ tasks per class correspond to four visits. The integer schedule assigns three distinct days to every task and uses at most one task per day.

## Capacity of a deadline class with extra days available

Fix $d$. Intersect the set of available days with $[1,3d]$ and call it $S$, since any later day is too late for any visit in this class. Put $W(j)=|S\cap[j+1,j+d]|$. The maximum number of deadline-$d$ tasks that can be scheduled on $S$ is

$$
\left\lfloor\frac{1}{3}\min\left\{
|S|,\
\min_{0\le j\le d}(W(0)+2W(j)),\
\min_{0\le i\le j\le d}(W(0)+W(j)+W(d+i))
\right\}\right\rfloor . \tag{1}
$$

The upper bound is immediate. Any feasible set of $m$ tasks occupies a subset of size $3m$ satisfying the [exact window theorem for a common deadline](../few_classes/class_dates.md#exact-counts-for-three-intervals), and adding available days can only increase the window counts.

Conversely, if the right side is at least $m$, take the earliest $3m$ days of $S$ to form $S'$. We show that $S'$ satisfies the exact window theorem. Let $E,M,L$ be the residues of the dates of $S$ in three successive intervals of length $d$, represented by $1,\ldots,d$. Subscripts $\ge z$, $<z$, and $[v,z)$ count elements in the indicated ranges. Use primes for the sets of $S'$. If $m=0$ or $S'$ lies entirely in the first segment, group the dates directly.

- **Cutoff in the second segment.** Keep all of $E$ and the smallest $U=3m-|E|$ dates of $M$. For $z=1,\ldots,d+1$ we have $M'_{<z}=\min(M_{<z},U)$. By the first family of window bounds on the original set,
  $2(E_{\ge z}+M_{<z})\ge U$. If $M_{<z}\le U$, replacing the original set by $M'$ leaves the left side unchanged. If $M_{<z}>U$, the term $2M'_{<z}=2U$ suffices on its own. Thus the first family still holds. The second family in residue form requires $E_{\ge z}+M'_{[v,z)}\ge L'_{\ge v}$, and here $L'$ is empty.
- **Cutoff in the third segment.** Keep all of $E,M$. The first family of window bounds is unchanged. Put $\ell'=3m-|E|-|M|$. The retained set $L'$ consists of the smallest $\ell'$ dates of $L$, so $L'_{\ge v}=\max(0,\ell'-L_{<v})$. Expanding $W(0)+W(j)+W(d+i)\ge 3m$ with $z=j+1,\ v=i+1$ gives exactly
  $E_{\ge z}+M_{[v,z)}\ge\ell'-L_{<v}$. The left side is nonnegative and hence at least $L'_{\ge v}$, proving the second family.

Thus $S'$ splits into $m$ legal triples. Selecting the earliest days also has a direct interpretation. If a feasible partition uses a largest day $c$ that can be moved earlier, it is the last visit of its triple $(a,b,c)$. Replace $c$ by any unused earlier day $t$ and sort the triple. It remains legal. If $t<a$ use $a-t\le d$. If $a<t<b$ or $b<t<c$, the original gap being split or shortened was at most $d$. Repeated exchanges let any feasible $m$ use only the first $3m$ days.

## Weak triples also satisfy both window inequalities

Count all three visits of a weak triple separately, even at coincident dates. They yield multisets $E,M,L$ in the three intervals. Both window inequalities have right side 3 for this triple. They are equivalent to the following residue counts for $1\le v\le z\le d+1$,

$$
2(E_{\ge z}+M_{<z})\ge |M|+|L|,
\qquad E_{\ge z}+M_{[v,z)}\ge L_{\ge v}.
$$

A visit in segment two or three requires a crossing from the first to the second segment. The second-segment residue of the crossing is below $z$ or the corresponding first-segment date is at least $z$. The left side of the first inequality is therefore at least 2 and its right side at most 2. A visit in segment three forces one visit per segment, at actual dates $(e,d+y,2d+x)$ with $e\ge y\ge x$. If $x\ge v$ then $y\in[v,z)$ or $e\ge z$, so the second inequality also holds. In all other cases its right side is zero. This verifies that coincident visits may enter the fractional certificate.

## Simultaneous prefix rounding by bipartite matching

Aggregate fractional patterns by deadline class and day. Write $x_{d,t}$ for the mass of visits of a class on day $t$. Every column sums to at most 1 and each row has integer total $3m_d+4$. Let $P_d(t)$ denote cumulative mass in row $d$ over the first $t$ days.

Divide each row's mass axis into unit segments $(r-1,r]$. Each is a left vertex of a bipartite graph whose right vertices are days. Join a unit segment to day $t$ if it has positive-length intersection with $(P_d(t-1),P_d(t)]$. The lengths of intersection give a fractional matching of total incident weight 1 at each left vertex and at most 1 at each right vertex. Hall's theorem gives an integer matching covering all left vertices. Assign each matched day to the class of its unit segment, producing date sets $S_d$. Different classes have disjoint sets and can select only days $t\le3d$.

The first $t$ days must contain the matches for the first $\lfloor P_d(t)\rfloor$ unit segments and cannot contain a match for a segment numbered above $\lceil P_d(t)\rceil$. Thus each class's count on each day prefix is either the floor or the ceiling of its cumulative mass. The initial window $W(0)$ is a prefix with absolute error strictly below 1. Every other window is the difference of two prefixes with absolute error strictly below 2.

For any class, both fractional window sums $W(0)+2W(j)$ and $W(0)+W(j)+W(d+i)$ are at least $3m_d+4$, since every weak triple contributes at least 3. Each sum loses strictly less than 5 after integer matching, so both strictly exceed $3m_d-1$. Being integers, both are at least $3m_d$, and $|S_d|=3m_d+4$ is preserved. By (1) class $d$ can select $m_d$ disjoint legal triples. Combine the classes and remove empty days to obtain the required schedule.

### When one extra task per class suffices

Suppose each class has fractional task quantity only $m_d+1$, but the matching makes each initial window's integer count at least its original $P_d(d)$. Then the other two window terms lose strictly less than 4 in total. Integrality again gives a window sum at least $3m_d$. The condition holds automatically if all $P_d(d)$ are integers. For each noninteger $P_d(d)$, restrict the unit segment straddling it to neighbors no later than day $d$. A matching covering all unit segments in this smaller graph tests and implements the condition.

An arbitrary matching need not make one extra task suffice. For example take $d=4,m_d=1$ and assign the following seven weak triples weights of $1,1,1,2,2,1,4$ sixths respectively,

$$
(1,2,2),\ (1,3,7),\ (2,2,2),\ (3,7,9),\ (3,7,11),\ (4,8,11),\ (4,8,12).
$$

giving total task quantity 2. Daily masses multiplied by 6 are $(2,5,5,5,0,0,5,5,2,0,3,4)$. The six unit segments can be matched in order to days $1,2,7,8,11,12$ with positive overlap on every edge. Then $W(0)=2$ and $W(2)=0$, so by (1) even one task cannot be scheduled on these days. This example rules out the arbitrary-matching claim. Other matchings may still succeed.

## Price error with few deadline classes

If the original instance is unschedulable, the finite linear program with augmented demands must be infeasible. Give days nonnegative prices $p_t$ with $\sum_t p_t=1$, and write $c_d$ for the minimum total price of a weak triple of deadline $d$. By duality for the minimum peak-load program, prices can be chosen such that

$$
\sum_d(m_d+\tfrac43)c_d>1 .
$$

Averaging the $d$ equally spaced patterns gives $c_d\le1/d$. Write $b_d=1-dc_d\ge0$ and $H=\sum_{d:m_d>0}1/d$. For a counterexample of density $\rho=\sum_dm_d/d\le1$ we then have

$$
\sum_d\frac{m_d}{d}b_d
=\rho-\sum_d m_dc_d
<\frac43H-(1-\rho)\ \le\ \frac43H\ \le\frac{4q}{3a},
\qquad a=\min d. \tag{2}
$$

These prices are defined on actual days. Applying [finite price stability](../counterexamples/multiplicity_growth.md#approximating-nearly-uniform-prices-by-nonnegative-window-weights) and [concentration of harmonic ratios](../large_minimum/harmonic_concentration.md) incurs no deadline error from rounding to blocks. In particular fix $q$. If every class deadline is at most $Ba$ and every class contributes density at least a fixed $\sigma>0$, equation (2) gives $b_d=O_{q,\sigma}(1/a)$ for each class. Applying the sine estimate to two classes places their relative ratio within $O_{q,\sigma}(1/a)$ of a rational with bounded numerator and denominator. Thus under these assumptions every deadline of a hypothetical counterexample is within $O_{B,q,\sigma}(1)$ **days** of a common harmonic template. Integer scheduling near that template remains to be addressed.

**Independent finite verification.** For each $1\le d\le7$ enumerate all subsets $S\subseteq[1,3d]$, including sizes not divisible by 3, for 2,396,744 cases. Subset dynamic programming may discard the largest day or remove any legal triple using it and add one to the answer. Every case agrees with the integer value from (1). All 1,092 weak triples in the same range also satisfy the window inequalities. From `3-Visits/` run `c++ -std=c++20 -O2 scripts/anchors/check_class_dates.cpp -o /tmp/check_class_dates && /tmp/check_class_dates` to reproduce both checks. [Checker](../../scripts/few_classes/check_class_dates.cpp)
