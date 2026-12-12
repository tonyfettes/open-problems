# Bounded offset from twice the deadline, with a fixed number of common-deadline exceptions

**Theorem.** Fix an integer $s$ and a positive integer $k$. Take $a$ tasks of deadline $g$, $b$ of deadline $2g+s$, and $k$ with an arbitrary common deadline $e$. Existence of a three-visit counterexample of density at most one is decidable, with $a,b,g,e$ all unbounded. The proof below gives termination. The procedure has yet to be run for general $s,k$.

For bounded $g$ the multiplicities $a,b$ are bounded, and only the least density-feasible $e$ needs checking. We can therefore assume $g$ exceeds a constant depending only on $s,k$. Put $f=2g+s,\ R=2g-2a-b$. Density gives $2a+b\le M=\max(2g,f)$, hence $R\ge-|s|$. If $R\ge 9k+2|s|$, observe that $M(a/g+b/f)-(2a+b)\le|s|$. Thus the ordinary groups leave density slack at least $(R-|s|)/M\ge 3k/g$. Cycle through the exceptions first, then use the two-deadline clock tightened by $3k$ days. Only finitely many $R$ remain.

## A bounded number of exceptional tasks in the first three rows

Fix $R$ and put $C=1+|R|+|s|+k,\ K=20C,\ J=3(K+k)$. If $a$ or $b$ is below $100C$, only one class has unbounded multiplicity. Guess dates for the bounded number of other labels and test the remaining dates with the [common-deadline window criterion](../anchors/quota_rounding.md). This gives a Presburger schedulability formula in $a,b,g,e$. Assume henceforth $a,b\ge100C$.

Compress a schedule and lay out its first $3g$ days as three rows of $g$ cells. There are enough visits since $a+b+k-g=(b-R)/2+k>0$. By the end of day $2g$ each short task has received at least two visits, and at most $\max(0,s)$ long tasks have yet to start. Relative to a baseline of two visits per short task and one per long task, the total excess is at most $|R|+\max(0,s)$. Mark every ordinary task below or above baseline. Their count satisfies $P\le2C$. Every remaining short task occurs once in each row. Indeed, a second visit in row one would force the third by day $2g$, already marked. Every remaining long task occurs exactly once in the first two rows together.

Let $a_0$ count the unmarked short tasks and $x$ the unmarked long tasks that start in row one. Counting its $g$ cells gives $a_0+x\ge g-3(P+k)$. These $x$ tasks require second visits by day $3g+s$, so row three can miss at most $\max(0,s)$ of them. Mark these separately. Apart from $a_0$ third visits of short tasks and the timely second visits just counted, row three has at most $3(P+k)+\max(0,s)$ cells left. Mark all long tasks taking extra cells there. In total at most $K$ ordinary tasks are marked. Only three patterns remain:
$$
 A:123,\qquad E:13,\qquad Y:2 .
$$
The right-hand side lists only visits in the first three rows. Each ordinary $E$ needs one further visit and each ordinary $Y$ two.

## A finite-state scan of the first three rows

For all marked tasks and the $k$ exceptions, guess the row of each visit or designate it as after row three. Read three rows simultaneously by column, assigning each cell one ordinary pattern or a specified mark. The [counting image of the regular language](../fixed_count/fixed_width.md) records pattern totals, column count $g$ and exact columns of marks within rows. Order and deadline constraints on marked visits, and distinctness of marked tail dates, are linear in these counts and date variables.

For a row prefix write $A_i(t),E_i(t)$ for the corresponding counts in row $i$ through column $t$. Match ordinary tasks by rank. Short tasks follow the same order in all three rows, requiring $A_2(t)-A_1(t),A_3(t)-A_2(t)\ge0$. Early long tasks can increase their columns by at most $s$ from row one to row three, requiring $E_1(t)\le E_3(t+s)$. Extend counts by endpoint values outside the row and require corresponding totals to agree at the end. For $s<0$ forbid entries in the last $-s$ columns of the target row of type $E$ to cover the maximum source column $g$. Testing the equality at $t=g$ also ensures this. Tasks of type $Y$ must start by $f$, so when $s<0$ forbid the last $-s$ cells of row two to $Y$. These conditions are necessary and sufficient because compatible next-visit upper bounds are monotone in the preceding date.

The difference $E_3(t)-E_1(t)$ is at least $-|s|$. Together with the two short-class differences it sums to the difference in unmarked prefix visits between rows three and one, of absolute value at most $J$. Thus each difference has upper and lower bounds depending only on $J,|s|$. For $s\ne0$ additionally retain the last $|s|$ columns. A finite state can then check all three matchings.

## Constraints after row three

Fix the marked dates after row three, of which there are at most $J$. Each $Y,E$ has a known deadline for its first tail return, namely its previous visit plus $f$. If any feasible tail exists, the earliest $y+x'$ available tail dates suffice for these returns in deadline order, where $y,x'$ count unmarked tasks of types $Y,E$ respectively. All previous visits to $Y$ precede those to $E$, so the order is the $Y$ tasks from row two followed by the $E$ tasks from row three, each in row order. Conversely, after this round only the last visits of $Y$ remain. Assign all $Y$ tasks the earliest free dates in the same order. Their gaps are at most $y+x'+J\le b+J\le 2g+s$ since $b=2g-2a-R$ and $a\ge100C$. Only the due dates of the first tail round need checking.

For an $E$ in column $v$ of row three, write its rank as $u\le v$. Its first tail return is by $3g+y+u+J$. Row two contains at least $a-K$ ordinary short tasks, so $y\le g-a+K$ and the return is automatically timely. For a row-two task in column $v$ of type $Y$ and rank $u$, its first tail return is on day $3g+u+z$, where $z$ counts preceding tail marks. The deadline condition is exactly $v-u\ge z-s$. The value $v-u$ counts non-$Y$ cells up to and including this column and can be tracked by a finite counter capped at $J+|s|$.

The guessed $z$ must also agree with the actual dates. Guess tail marks in order $t_1<\cdots<t_l$ with $t_i>3g$. Assign each $Y,E$ symbol a value between zero and $l$ for $z$, nondecreasing in deadline order. Finite state checks monotonicity within each type and that the largest $Y$ value is at most the smallest $E$ value. In the counting image impose for every $i$
$$
 \#\{Y,E:z<i\}=\min(y+x',\ t_i-3g-i).
$$
The right side counts the unmarked first-round visits that fit before day $t_i$, and these piecewise linear constraints enforce consistency of all guesses. If idle tail dates are allowed, compress after checking. Thus for fixed $s,k,R$ the schedulable parameters form an effective semilinear set, whose complement describes unschedulability.

## Filtering density with one quadratic inequality

The value $R$ is already fixed. Substituting $b=2g-2a-R$, write the original density condition as
$$
 e\bigl[g(R+s)-as\bigr]\ \ge\ k g(2g+s).
$$
The parenthesized quantity is $gf-af-bg$, which the inequality forces to be positive for admissible positive parameters. Substitute $v=v_0+\sum_i n_i v_i,\ n_i\in\mathbb N$ for each linear set of unschedulable parameters. This leaves **one** rational quadratic inequality. A theorem of Del Pia, Dey and Molinaro gives decidability of integer feasibility for rational linear constraints and one quadratic inequality. Check the finitely many linear sets in turn to obtain the algorithm. [Mixed-integer Quadratic Programming is in NP, Theorem 1](https://arxiv.org/abs/1407.4798)

## Two of the three deadline classes have density bounded below

**Corollary.** Fix a positive rational $\sigma$ and a positive integer $k$. For ordinary deadlines $d\le f$ and arbitrary exceptional deadline $e$, suppose ordinary densities satisfy $a/d,b/f\ge\sigma$ and the third multiplicity is $k$. The unit-density conjecture is decidable at all scales in this family, and an existing counterexample can be returned. This finite decision procedure has yet to be run.

It suffices to consider $f<9d$. Indeed, when $f\ge9d$, if $e\ge3d$ schedule the $d$ group first, and if $e<3d$ schedule the $d,e$ groups first. In both splits each part has at most two classes, and the minimum deadline $D$ in the latter is at least three times the largest in the former. If the first part has $i$ tasks and density $r$, then $Dr\ge3i$. Tighten all second-part deadlines by $3i$ days. Their density stays at most $(1-r)D/(D-3i)\le1$, so concatenate two-deadline clocks. Thus bounded $d$ leaves bounded $a,b,f$, after which take the least legal $e$.

For sufficiently large $d$, the [restrictions on two positive-density classes and the nine-row construction](two_populated_periods.md) leave only two offsets with effective constant bounds: $f=d+s$ or $f=2d+s$ with $|s|\le C_\sigma$. The double-deadline case is handled above. Enforce the two density lower bounds with two extra linear inequalities.

For the equal-base case fix $R=d-a-b$. Put $s\ge0$. Density gives $R\ge-s$. If $R\ge 6k+2s$ and $d$ is large enough, schedule the exceptions first and the ordinary classes tightened by $3k$ afterward. Indeed, with $M=f$ the ordinary density slack is at least $(R-s)/M\ge3k/d$. The remaining $R$ are bounded, and with $N=a+b+k$ the ordinary deadlines are $N+R-k$ and $N+R-k+s$. The [three-row scan for a single bounded-offset group and a fixed number of marked tasks](binary_band_decision.md) gives an effective semilinear schedulability relation. Retain the number of columns, ordinary counts and marked columns, and use the exceptional deadline $e$ as a free integer variable in the linear constraints for the three marked dates. The cited scan requires specified affine deadlines only for its final density filter. Here take the complement and impose the single quadratic inequality for original density,
$$
 e[d(R+s)-as]\ge k d(d+s),
$$
as in the preceding section. All finite sizes and offsets bounded in terms of $\sigma,k$ can be enumerated, proving the corollary.
