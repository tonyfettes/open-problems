# Two populated binary bands with a sublinear number of arbitrary outliers

**Theorem.** Let the minimum deadline tend to infinity along a sequence of three-visit instances of density at most one. For scales $g$ tending to infinity, suppose at least $\beta g$ tasks have deadlines in each of $g\pm w$ and $2g\pm w$, with $\beta>0$ fixed and $w=o(g)$. If only $q=o(g)$ tasks lie outside these two bands, all sufficiently late instances have a schedule. The exceptional deadlines can vary independently and have no upper bound.

A schedule assigns three distinct positive integer days to each task. The first day and both successive differences must be at most its deadline, and a day serves at most one task. The result includes $q\to\infty$ and density exactly one.

## Reducing to a bounded range of deadlines

Work on a hypothetical sequence of counterexamples. The [extreme-deadline reduction](binary_extreme_outliers.md#scheduling-the-removed-tasks) schedules tasks with $e\le g/3$ first, and those with $e\ge7g$ last. The early group alone has density bounded below one by a fixed margin because of the two ordinary populations. Its minimum tends to infinity, so the [large-minimum density bound](../large_minimum/logarithmic_concentration.md) supplies its schedule. Removing its reciprocal density pays for subtracting the length of this initial schedule from every retained deadline. All retained deadlines are between $g/4$ and $7g$, the ordinary widths are still $o(g)$, and the new density is at most one. It therefore suffices to treat $cg\le e_i\le Bg$ for fixed $c,B>0$. A bounded number of remaining exceptions is covered by the [bounded-outlier theorem](binary_bounded_outliers.md).

## Only finitely many outliers can stay a fixed distance away

For every fixed $\delta>0$, the number of additional tasks whose $e_i/g$ are at distance at least $\delta$ from $\{1,2\}$ must be bounded on the counterexample sequence. The proof needs the following improvement to the [off-resonance reservation argument](off_resonance_outliers.md).

There exists $\theta_0>0$, depending on $\beta$, such that pure two-band instances with centers $g',2g'$, width at most $\theta_0g'$, both populations at least $\beta g'/2$, and density at most one are feasible for all sufficiently large $g'$. Otherwise, for every integer $k$ one could select an infeasible instance with $g'\ge k$ and width at most $g'/k$, contradicting the [pure binary theorem](binary_sublinear_width.md).

Fix $0<\theta<\min(\theta_0/4,1/8)$ and move into the appropriate ordinary group every outlier within $\theta$ of one or two in normalized units. Let $s$ be the number left. Suppose that $s\to\infty$ and at least $\delta_1s$ of them stay distance $\delta_2>0$ from $2/3$. These latter tasks are separated from the entire set $\{2/3,1,2\}$, by at least $\min(\theta,\delta_2)$. Transfer $s$ of the **original** ordinary tasks from each band to the exception calendar, forming a set $X$ of $3s$ tasks in all, with density $p$. Choose the window size $P=\lceil g+w\rceil$ using only the original ordinary width. The [fractional saving and integer placement](off_resonance_outliers.md#choosing-and-rounding-the-reservations) depend only on $X,g,P$. Its transferred tasks approach both centers. It produces reservations for $X$ leaving an initial block of $9s$ free days, with first-window load at most $I$, any $P$-day window load at most $J$, and
$$
 I\le J\le9s,\qquad (I+2J)/3\le gp-\xi s
$$
for a fixed $\xi>0$. This saving can depend on $\theta,\delta_1,\delta_2$. Retire $r=\lfloor(J-I)/3\rfloor$ original shorts at the start. There are enough since $s=o(g)$.

On the remaining calendar tighten an original ordinary deadline $d$ of type $t=1,2$ to $d-tJ$. For the first wait, the retirements and reservations use at most $3r+I+(t-1)J\le tJ$ days in its initial window. For later waits only reservations matter. Tighten each newly reclassified deadline to $d-(t+1)J$. Its length is at most $(t+1)P$, so the same argument uses $3r+I+tJ\le(t+1)J$ in the initial window and at most $(t+1)J$ on a return. Thus a schedule of the tightened tasks lifts to valid dates. The original ordinary tasks incur total density inflation at most $(J/g)(1+o(1))$, since $d=tg+o(g)$ uniformly and their density is at most one. The $o(g)$ reclassified tasks have deadlines bounded below by a fixed multiple of $g$. Even the larger tightening costs them in total $O(qJ/g^2)=o(s/g)$. Retiring $r$ genuine shorts frees at least $r/(g+w)$. The tightened density is therefore at most
$$
 1-p+(J-r+o(s))/g\le1-p+((I+2J)/3+1+o(s))/g\le1 .
$$
Its new centers are $g'=g-J$ and $2g'$. The widths of the reclassified tasks are bounded by $\theta g+J<\theta_0g'$ eventually, and each original ordinary population remaining has at least $\beta g'/2$ tasks. The pure theorem at this fixed relative width supplies the required schedule.

Now suppose there were unboundedly many outliers at some fixed positive distance from $\{1,2\}$. Pass to a sequence on which this count tends to infinity. For every sufficiently small fixed $\theta$, the count $s$ outside the two $\theta$-neighborhoods also tends to infinity. By the preceding argument, for every fixed $v>0$ all but $o(s)$ of these remaining ratios must be within $v$ of $2/3$. Choose $\theta\downarrow0$ and $v\downarrow0$ sufficiently slowly on a diagonal sequence. Then $s\to\infty$, the enlarged ordinary width is again $o(g)$, and $s-o(s)$ of the remaining deadlines are uniformly $(2/3+o(1))g$. The [growing two-thirds-band theorem with further exceptions](resonant_secondary_outliers.md) gives a schedule. This proves the asserted bounded count for each fixed distance.

## Scheduling the remaining sequence

Order the outliers by decreasing distance of $e_i/g$ from $\{1,2\}$, keeping the nearer center with each label. Pass to limiting ratios $\alpha_j$ for each fixed rank, and write $a_j$ for its limiting distance. If only finitely many $a_j$ are positive, all other tasks fit into ordinary bands of width $o(g)$ and the bounded-outlier theorem applies. Otherwise the [profile reduction](binary_outlier_profile.md) gives
$$
 \sum_{j\ge1}a_j<\infty,\qquad n a_{n+1}\longrightarrow0.
$$
Only finitely many of the positive distances are on the upper side of their respective ordinary centers. The remaining limiting ratios therefore approach one from below or two from below. The proof uses the density tangent on the calendar after setting aside a prefix. Infinitely many longer deadlines, or an infinite total normalized deficit in shorter ones, would give enough ordinary tasks with long deadlines to cover the logarithmic error of sparse reservations.

Choose an increasing prefix length $n$ sufficiently slowly. Keep these first $n$ outliers for separate visits and treat every other task as ordinary. The [return dates for the prefix](binary_growing_return_chains.md) use a bounded total difference between the true density weights $\sum_{j\le n}2/\alpha_j$ and their integer charge in the two-band calendar. They leave either no row-three delay or a single day of delay on a union of disjoint intervals. The difference in weights exceeds the normalized length of this union by a fixed positive amount. The construction leaves order $1/n$ between consecutive distinct prescribed columns and both ends of the rows. Adjacent tasks in a chain deliberately share a column, with one visit in the first row and the other in the third.

The profile reduction bounds the absolute ordinary offsets from the charged count centers by $W=o(g/n)$ on the same diagonal. Each fixed-$n$ template has strict exceptional deadline margins. We may slow the diagonal further to accommodate the actual ratios, integer rounding and the ordinary holder blocks. The [ordinary filling argument](binary_many_cuts.md) schedules all ordinary tasks on these rows. In particular, the $O(n)$ prescribed positions and intervals now cost $O(n(W+1))=o(g)$ in total when the positive offsets are capped. The stated density margin covers the one-day delays. The endpoint guards cover all first deadlines and the additional visits near the start of the tail. This contradicts the proposed sequence and concludes the proof.

## A family in which the number outside both bands must grow

For $N\ge3$ take $g=3\cdot2^{N+7}$. Add one task of each deadline
$$
 A_j=g-g/2^j,\qquad M_j=2g-g/2^j\quad (2\le j\le N+1)
$$
and one task of deadline $4g/3$. Write $p$ for the density of these $2N+1$ tasks. Take $m=g/2$ ordinary shorts of deadline $g$ and $b=\lfloor g-2gp\rfloor$ ordinary longs of deadline $2g$. The total density satisfies $0\le1-\rho<1/(2g)$. For every fixed $j$, both exceptional ratios remain a positive distance from the binary centers. Consequently no choice of ordinary widths $o(g)$ leaves only a bounded exceptional count.

The following dates exhibit the shared returns. Give $A_2$ days $1,2,3$. Set $x_2=1$ and, in increasing order of $j\ge3$, let
$$
 x_j=x_{j-1}+2g/2^j+2,\qquad y_j=g+(x_{j-1}+x_j)/2 .
$$
Give $A_j$ the three days $x_j,y_j,2g+x_{j-1}$. Both gaps equal $A_j-1$. Its first visit is timely since $x_j<g/2+2N+1<A_j$. Give the $4g/3$ task days $g+4,2g+2,3g+5$. Its second visit uses another of the returns released by $A_2$. Give $M_j$ first day $g+\lfloor3g/5\rfloor+j$ and last two days $3g+6+2(j-2),3g+7+2(j-2)$. Both its first wait and its first return gap fit even the shortest $M_j=7g/4$.

In the first $2g$ days the exceptional visits occupy $3N+2$ phases. The row-one coordinates $x_j$ increase strictly and each middle coordinate $y_j-g$ lies strictly between two consecutive $x$ coordinates. All these coordinates are below the $M_j$ middle coordinates. Reserve these phases and give the ordinary shorts $m$ distinct columns modulo $g$ avoiding their projections, including columns $5,\ldots,2N+5$. There are enough columns since $3N+2<g/2$ and the marked projections avoid that small initial range. Give each short its first three dates. Enough phases modulo $2g$ remain for the $b$ genuine longs, because $2gp>3N+2$. Indeed the $A_j$ contribute at least $2N+2/3$ to $2gp$, the $M_j$ more than $N$ and the other task $3/2$. Assign arbitrary distinct remaining phases to the longs and use their first three occurrences. The short columns reserved near the start are free for all indicated tail dates after $3g$. This gives every task three visits without conflicts.
