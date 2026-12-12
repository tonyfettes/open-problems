# Possible limiting ratios for large deadlines

**Theorem.** Consider a sequence of 3-Visits instances of density at most 1. Suppose their shortest deadlines satisfy $a\to\infty$ and their longest-to-shortest deadline ratios share a constant upper bound $B$. If all instances are unschedulable, then every subsequential weak limit of the density-weighted deadline distributions
$$
\mu_a=\sum_i\frac1{d_i}\delta_{d_i/a}
$$
is a probability measure whose support is contained in one of the following sets for some $s\ge1$.
$$
\{s,2s\},\qquad \{s,3s/2,3s\}. \tag{1}
$$
For example, if all three ratios $1,4/3,2$ retain positive limiting density and the normalized distributions converge along the whole sequence, then all sufficiently late instances are schedulable. The ratio $s$ is the smallest limiting deadline with positive mass. A single shortest task may contribute vanishing density, so $s$ can exceed 1.

We group days into blocks. Integer infeasibility forces fractional schedules to use almost all the capacity. Common day prices then imply (1). See the [time-block theorem](../anchors/phase_prices.md) for the finite linear program and pricing formula.

## From integer daily schedules to block prices

Take integer block length $h=\lfloor a^{5/6}\rfloor$ and put $\epsilon=h/a$. Tighten each deadline $d_i$ to $j=\lfloor d_i/h\rfloor-1$ in block units, grouping identical values of $j$ into quantities $m_j$. It suffices to consider large enough $a$ that $j\ge1$. Use triple patterns that allow multiple visits in the same block. If an integer allocation uses at most $h$ days per block, arrange the visits arbitrarily within each block, maintaining their order for each task. Consecutive visits are at most $(j+1)h-1\le d_i$ days apart, and the first visit is also on time.

There are $O_B(\epsilon^{-4})$ deadline–triple patterns. Round up the count of each pattern in any fractional allocation, then remove excess tasks within each class. This increases the visit count in any block by at most $3$ times the total number of patterns, or $o(h)$. Hence infeasibility of the original instance implies that the minimum fractional peak is at least $h-o(h)$. Take optimal dual prices $p_t\ge0$ with $\sum_tp_t=1$, and let $c_j$ be the minimum price of a legal weakly increasing triple. The phase triples give $jc_j\le1$. Since $hj\ge d_i-2h$, the total block density satisfies
$$
\sum_j\frac{m_j}{hj}\le(1-2h/a)^{-1}\sum_i\frac1{d_i}\le1+o(1).
$$
Using $\sum_jm_jc_j/h\ge1-o(1)$, we obtain
$$
\sum_j\frac{m_j}{hj}(1-jc_j)\longrightarrow0,\qquad
\sum_j\frac{m_j}{hj}\longrightarrow1. \tag{2}
$$
The measure assigning mass $m_j/(hj)$ to $j\epsilon$ has the same weak limit as the original $\mu_a$. The position error is at most $2\epsilon$, and the relative weight error tends to zero.

Pass to a subsequence on which the price measures $\pi_a=\sum_t p_t\delta_{t\epsilon}$ also converge weakly to a probability measure $\pi$. All are supported on a fixed bounded interval. For each $D$ in the support of $\mu=\lim\mu_a$, we can further select deadlines $j$ along a subsequence such that $j\epsilon\to D$ and $jc_j\to1$. Indeed every neighborhood of $D$ has positive limiting mass, whereas (2) implies that the total mass of deadlines with a fixed positive price deficit tends to zero. Choose diagonally from shrinking neighborhoods. The extractions for different $D$ preserve the already fixed $\pi$.

## Density of the limiting price measure

Fix $D$ and the corresponding $j$. Each phase $1\le u\le j$ satisfies $p_u+p_{u+j}+p_{u+2j}\ge c_j$ over the first three periods. The total price after $3j$ is therefore at most $1-jc_j$. Fold all prices by $t\bmod j$. Each residue class has mass at least $c_j$, so the folded distribution is the uniform distribution scaled by $jc_j$ plus a nonnegative measure of mass $1-jc_j$. Evaluate any continuous 1-periodic function $g$ at $t/j=(t\epsilon)/(j\epsilon)$ and pass to the limit. Then $\pi$ modulo $D$ is uniform probability measure on the circle, and $\pi$ is supported on $[0,3D]$. In particular $\pi$ is absolutely continuous with respect to Lebesgue measure, since folding a null set over finitely many periods preserves nullity. Write $\pi=f(t)\,dt$. Almost everywhere,
$$
f(x)+f(x+D)+f(x+2D)=1/D\quad(0<x<D). \tag{3}
$$

For $0<x\le D$, $x\le y\le x+D$, and $y\le z\le y+D$, whenever all three coordinates are positive Lebesgue points of $f$,
$$
f(x)+f(y)+f(z)\ge1/D. \tag{4}
$$
First take small intervals around the coordinates of a strictly feasible triple whose product remains strictly feasible. On a sufficiently fine block grid every triple drawn from these intervals has total price at least $c_j$. Average independently over the grid points in each interval, divide by $\epsilon$, and pass to the limit. The three interval averages of $f$ sum to at least $1/D$ since $c_j/\epsilon\to1/D$. For a boundary triple, move a fraction $\eta$ of the way toward any fixed strictly feasible triple. Around each new coordinate take an interval of radius $c\eta$, with fixed $c>0$ sufficiently small that the product is strictly feasible. The interval lengths are comparable to their displacement from the original coordinates. Those coordinates are Lebesgue points, so letting $\eta\downarrow0$ gives (4). This includes coincident coordinates and gaps of exactly one deadline.

## Recovering the ratios from common interval prices

In a phase triple attaining equality in (3), move the first visit right or the last visit left. By (4), $f$ has a nondecreasing representative on $(0,D)$ and a nonincreasing representative on $(2D,3D)$. For any two good phases $x<y$, compare $(x,x+D,x+2D)$ with $(y,x+D,x+2D)$, then $(y,y+D,y+2D)$ with $(y,y+D,x+2D)$. By (3) the middle segment also has bounded variation. Extend $f$ by zero outside the interval. Its distributional derivative $df$ is a finite signed measure. Write $\tau_D$ for translation to the right by $D$. Set
$$
\nu_D=\sum_{k\ge0}\tau_{kD}\,df.
$$
This sum is locally finite on bounded intervals, and $df=(I-\tau_D)\nu_D$. We claim that $\nu_D$ is a nonnegative measure supported on $[0,2D]$.

On $(0,D)$ this follows from monotonicity on the first segment. On $(D,2D)$, equation (3) identifies it with a translate of $-df$ from the last segment. On subsequent open intervals it vanishes by differentiation of (3). The atom at 0 is $f(0+)$. At $D$ the atom is $f(0+)+f(D+)-f(D-)$. Take legal triples tending to $(0+,D+,2D-)$ in (4) and subtract the limit of (3) at $D-$. The atom is at least $f(3D-)\ge0$. At $2D$ the two endpoint limits of (3) give an atom of $f(3D-)$. At $3D$ and subsequent period boundaries, the jumps sum to zero. Thus
$$
f=\mathbf1_{[0,D]}*\nu_D\quad\text{almost everywhere},\qquad \nu_D(\mathbb R)=1/D .
$$
Both sides of the first identity have the same distributional derivative and vanish on the negative half-line. Integration gives the second identity.

Now take $s=\min\operatorname{supp}\mu$. Let all three coordinates coincide at a good point tending to $0+$. Equation (4) gives $f(0+)\ge1/(3s)$. For any two support values $D,E$, compare
$$
(I-\tau_D)\nu_D=df=(I-\tau_E)\nu_E.
$$
Project onto the circle modulo $E$. The right side vanishes, so the projection of $\nu_D$ is invariant under addition of $D$. The atom at zero modulo $E$ has mass at least $1/(3s)$. If $D/E$ were irrational, its orbit would yield infinitely many equal-mass atoms, contradicting total mass $1/D$. If the orbit has length $v$, then $vD\le3s$, and $vD$ is the least positive common multiple of $D,E$. First take $D=s$ and then compare the remaining support values as in the last step of the [finite price argument](../anchors/phase_prices.md) to obtain (1).

## When the integer deadlines have exactly these ratios

With at most two deadlines, apply the [two-deadline virtual-clock construction](../fixed_count/upper_deadline.md). If all three occur, write them as $2g,3g,6g$ with multiplicities $A,B,C$. The density condition is $3A+2B+C\le6g$. Add dummy tasks of the longest deadline to obtain equality. The residue classes modulo $g$ partition the calendar into $g$ subcalendars with deadlines $2,3,6$. Each can hold two deadline-2 tasks or three deadline-3 tasks. If $\lceil A/2\rceil+\lceil B/3\rceil\le g$, assign separate subcalendars to these two classes and fill each with longest-deadline tasks on a six-day cycle. Otherwise write $A=2u+r, B=3v+t$. Capacity gives $r=t=1, u+v=g-1,C=1$. In the remaining subcalendar, use `AABACBCBC` for deadlines $(2,3,6)$. Discard dummy tasks and compact. Thus exact deadlines in (1) are schedulable. The limit theorem also allows scale-dependent perturbations near these ratios and a vanishing minority of tasks away from them.

## Density 1 is finitely decidable under a multiplicity bound

If each integer deadline occurs at most $M$ times, the density in any normalized interval $[x,x+\delta]$ is at most $M(\delta+1/a)$. The limit as $a\to\infty$ is therefore atomless, contradicting (1). For bounded deadline ratios and fixed $M$, all instances with sufficiently large minimum deadline are schedulable.

This cutoff is computable, although the direct algorithm is large. Choose a counterexample with the fewest tasks among those of multiplicity at most $M$. The [span theorem](../counterexamples/minimal_counterexample.md) still applies, since removing a prefix and subtracting the same integer from all suffix deadlines preserve the multiplicity bound. It suffices to consider $d_n<42a$.

Starting at integer $Q=2$ and increasing it, consider all block quantity vectors $b_j$ for $Q-1\le j\le84Q$ that satisfy
$$
0\le b_j\le M,\qquad \sum_j b_j/(j+2)\le1.
$$
Compute the maximum $Z_Q$ of the minimum fractional peak $z(b)$ over this bounded rational polytope. The dual formula makes $z(b)$ convex in $b$, so it suffices to enumerate the vertices and solve finite rational linear programs. Eventually $Z_Q<1$. Otherwise along $Q\to\infty$ take optimal peaks tending to 1 (they are bounded above by $1+2/(Q-1)$). Put $\epsilon=1/Q$ and assign mass $b_j/j$ to $j/Q$. The preceding proof from the dual prices onward gives (1), yet $b_j\le M$ forces an atomless limit, a contradiction.

For the resulting $Q$ let $P$ count all weakly increasing triple patterns. If $a\ge2Q$, take $h=\lfloor a/Q\rfloor$. The grouped deadlines $j$ are in the specified range and each group contains at most $h$ distinct original deadlines, so $b_j=m_j/h\le M$. The density constraint follows from $d_i<(j+2)h$. When $h(1-Z_Q)\ge3P$, rounding up yields an integer schedule. This gives a computable cutoff for $a$. All remaining $a,n,d_n$ are bounded, so enumerating the finite schedules decides the density-1 statement for this multiplicity bound.

This proves the existence of a terminating decision algorithm. In particular, distinct deadlines correspond to $M=1$. Its finite portion still requires ruling out or finding a counterexample.
