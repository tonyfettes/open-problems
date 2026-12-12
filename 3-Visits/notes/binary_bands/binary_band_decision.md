# Finite decision for fixed-width bands around a deadline and its double

**Theorem.** For each fixed positive integer $w$, a terminating algorithm decides whether an unschedulable instance of density at most one exists with all deadlines in $[g-w,g+w]\cup[2g-w,2g+w]$. The algorithm can produce a counterexample. The integer $g$ and the numbers of short and long tasks are unbounded. All deadlines must be positive.

## One nearly equal-deadline group with a fixed number of exceptions

Fix constants $u,k$. Let the total number of tasks be $n$. Apart from $k$ labeled exceptions, the deadlines are $n+s$ with $|s|\le u$. Write the exceptional deadlines as $d_j=\alpha_j n+\beta_j$ with given rational coefficients, considering only values of $n$ for which all are positive integers. These are decidable linear congruences and inequalities on $n$. We prove decidability of the unit-density assertion for this subclass.

In a schedule of length $3n$, visit $v$ of an ordinary task occurs by day $v(n+u)$ for $v=1,2$. Thus at day $vn$ the total **positive deficit** of ordinary visits relative to $v$ per task is at most $vu$. Each missing visit occupies a distinct day among the next $vu$ days. At most $vn$ ordinary visits have occurred, against a baseline of $v(n-k)$, so the total **surplus** is at most $vu+vk$. Taking the union at both cuts, at most $6u+3k$ ordinary tasks ever deviate from baseline. Each other ordinary task occurs once in each of three rows of $n$ days.

Use the [finite automaton that scans three rows and matches each type by rank](../fixed_count/fixed_width.md). Mark individually these at most $6u+3k$ ordinary tasks and the $k$ exceptions, specifying the visit index, row and ordinary deadline type as applicable. For each unmarked type the prefix conditions between successive rows remain $A_j(t)\le A_{j+1}(t+s)$. Writing $D_s=A_{j+1}(t)-A_j(t)$ gives $D_s\ge-u$, and the sum of the $D_s$ across types has absolute value at most the total number of marks, $3(6u+4k)$. Thus the same finite-state check applies. There are finitely many choices of labels, types and rows. Reject missing guessed visits, conflicts in a row cell and late first visits of unmarked tasks.

The dates of marked visits can all be checked in the counting image, avoiding finite-state comparisons between columns about $n/2$ apart. For each mark, increment an extra counter on every column up to and including the one containing the mark. The increment depends only on the state and column symbol, and its final value is the column index $x$. A marked date in row $j$ is exactly $(j-1)n+x$. The [semilinear representation of the counting image of a regular language](../fixed_count/fixed_width.md#from-the-schedule-language-to-the-density-decision) gives an effective semilinear relation on ordinary multiplicities, the number of columns $n$ and all marked column indices. Impose linear inequalities for the first visit, both returns and visit order of each marked task, then project away the column indices. Ordinary multiplicities must include individually marked ordinary tasks. The correspondence in both directions between legal markings and schedules gives an effective semilinear set of unschedulable parameters by complementation.

For complementation, projection and conversions between effective representations, see [Ginsburg and Spanier, Theorems 1.1 and 1.3](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf).

Finally impose the density condition. Fix a linear set $b+\sum_j a_j v_j$ of unschedulable parameters. Recover $n$ as the sum of ordinary multiplicities plus $k$. For fixed $n$ the total exceptional density is a rational function of $n$ alone. Every remaining nonzero generator has positive ordinary multiplicity sum $|v_j|$ and density per task
$$
 \frac1{|v_j|}\sum_s\frac{(v_j)_s}{n+s}.
$$
These rational functions have a fixed order for all sufficiently large $n$, with a cutoff computable from univariate polynomials. Choose a generator $v$ of minimum density per task. For each other generator $v_j$ replace every $|v|$ copies by $|v_j|$ copies of $v$. This preserves the task count and cannot increase density. When all other coefficients are below $|v|$, only one unbounded parameter remains. Substitute into the entire density condition, including exceptions, and clear positive denominators to obtain a univariate polynomial inequality. Check the finitely many smaller $n$ directly. A linear set without generators contains a single vector. This gives a terminating algorithm.

## Returning to the two deadline bands

Let the short-task count be $m$, the long-task count $\ell=2r+\epsilon$, and put $h=m+r$. For bounded $g$, density also bounds the number of tasks, so check those cases directly. For $g>w$, if $2m+\ell\le2(g-w)$, schedule by residues modulo $g-w$. Otherwise the [two-band construction](binary_bands.md) gives $|h-g|\le w$. Enumerate the finitely many values of $g-h$ and $\epsilon$. If $m,r\ge85(3w+3)^2$, the same construction gives a schedule.

* If $m$ has the stated constant bound, enumerate all offsets of the $m$ short tasks. Since $2h=n+m-\epsilon$, their deadlines equal $n/2$ plus fixed rational constants. Ordinary long deadlines are within bounded distance of $n$.
* If $r$ has that constant bound, enumerate all offsets of the $2r+\epsilon$ long tasks. Since $h=n-r-\epsilon$, their deadlines equal $2n$ plus fixed integers. Ordinary short deadlines are within bounded distance of $n$.

To restrict ordinary tasks to the offsets allowed by the original intervals, forbid all other types. Only finitely many calls to the one-group decision procedure are needed. The algorithm has yet to be run for all $w$ or for any new entire family of fixed width.
