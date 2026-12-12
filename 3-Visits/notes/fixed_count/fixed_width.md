# Finite decision for a fixed deadline band around the task count

Fix a nonnegative integer $W$. For $n$ tasks, let the deadline $n+e$ have multiplicity $m_e$, with $-W\le e\le W$ and $\sum_e m_e=n$. Consider only positive deadlines. Multiplicities may grow with $n$.

**Theorem.** The schedulable multiplicity vectors form an effectively computable semilinear set. For any fixed $W$ a terminating algorithm decides whether a counterexample of density $\le1$ exists in this band and can return one if it does.

When $W=0$, repeat the original order for three rounds. Assume $W\ge1$. For $n\le2W$ there are finitely many inputs, so enumerate them directly. For larger $n$, arrange the compressed $3n$ days into three rows of $n$ columns, executed left to right in each row.

## Only a bounded number of tasks need individual tracking

For $r=1,2$ every task's visit number $r$ occurs by day $r(n+W)$. Thus by day $rn$ the total deficit relative to $r$ visits per task is at most $rW$. Exactly $rn$ visits have occurred, so the total excess is also at most $rW$. Across both cuts, at most $6W$ tasks have a cumulative visit count different from the corresponding baseline $r$ at either cut. Every other task occurs once in every row.

Sort the columns of regular tasks of a given deadline in each row separately and match by rank. Indeed, a move from column $x$ to $y$ across rows is legal precisely when $y\le x+e$. A sorted matching exists exactly when every integer $t$ satisfies
$$
 A_r(t)\le A_{r+1}(t+e), \tag{1}
$$
where $A_r(t)$ counts regular visits of the type in row $r$ through column $t$, taking zero for $t\le0$ and the full row count for $t>n$. Necessity follows because each source column $\le t$ requires a target column $\le t+e$. For sufficiency, take $t$ successively equal to each source column and require equal row totals. Matching by rank across both pairs of adjacent rows gives the triples. Regular tasks in the first row must also satisfy the first-visit bound $x\le n+e$.

## A finite automaton reading columns

Guess up to $6W$ exceptional tasks and label their deadline types. Read one column of three symbols at a time. Each cell denotes an exceptional task and its visit number or a regular type. The following checks need only finitely many states depending on $W$.

* For each exceptional task check that its three marks occur once each in chronological order. A same-row gap must satisfy $y-x\le n+e$, failing only when $x+(n-y)<-e$, which concerns just the first and last $W$ columns. For adjacent rows the requirement is $y-x\le e$. Remember mark order and their distance capped at $W+1$. A gap spanning two rows requires $(n-x)+y\le e$, again involving only the ends. A first visit in row one needs $x\le n+e$ and in row two needs $x\le e$. Row three cannot contain a first visit. Endpoint markers and fixed-length windows recognize these conditions. Apply the same first-row check to regular first visits.
* For each type and pair of adjacent rows, maintain the prefix difference $D_e(t)=A_{r+1}(t)-A_r(t)$ and require it to end at zero. A legal word has $D_e(t)\ge-W$ because all source cells through column $t-W$ have destinations by column $t$. Summing $D_e(t)$ over types gives the difference in exceptional visit counts within the first $t$ cells of the two rows, of absolute value at most $18W$. Thus $D_e(t)\le18W+2W^2$. Reject whenever a counter leaves its bounds. Remembering the last $W$ columns along with these differences suffices for (1). For example, when $e\ge0$ check at column $t+e$ by adding the visits of this type in row $r$ over the last $e$ columns to the same-column difference. Padding both ends with $W$ empty columns completes the boundary checks.

Every legal schedule admits an accepted marking. Conversely recover the exceptional triples from an accepted marking and match each regular type by rank to obtain a legal schedule.

## From the schedule language to the density decision

For each accepted word, tally regular visits in row one and exceptional first visits over all columns to recover its multiplicity vector. This counting image of finite automaton path labels is effectively semilinear. Convert the automaton to a regular expression and compute semilinear representations under union, sum and iteration by arbitrary finite sums. Complements are also effective. Thus the unschedulable multiplicity vectors form a finite union of sets of the form $b+\sum_i\mathbb N g_i$, retaining only the part with $n>2W$. [Ginsburg and Spanier on the equivalence of semilinear sets and Presburger formulas](https://msp.org/pjm/1966/16-2/pjm-v16-n2-p09-p.pdf)

The density denominators still depend on $n$. Write $|v|=\sum_e v_e$ and $c_n(v)=\sum_e v_e/(n+e)$. In each linear set discard zero generators. If there are no generators, just check $b$. Otherwise for all sufficiently large $n$ the same generator $g$ minimizes $c_n(g)/|g|$. Differences of pairs of these ratios are rational functions of $n$, with sign fixed beyond a computable cutoff. Check smaller inputs directly.

Fix a large $n$ and a vector in this linear set with task count $n$. If another generator $h$ occurs at least $|g|$ times, substitute $|h|$ copies of $g$ for $|g|$ copies of $h$. This stays in the same unschedulable set with identical task count and no greater density. Seeking density at most one therefore requires only finitely many choices of residual counts below $|g|$ for all other generators. Each choice leaves only $b'+k g$ for an integer $k\ge0$ and $n=|b'|+k|g|$. Substituting this $n$ into $c_n(b'+kg)\le1$ and clearing positive denominators gives a univariate polynomial inequality. Existence of a suitable integer $k$ is decidable.

This is a finite decision procedure for each fixed $W$ and can produce a counterexample if one exists. Constructing the semilinear complement may be expensive. The decision has yet to be run for general $W$. For an actual deadline span $d_{\max}-d_{\min}\le W$, unit density implies $d_{\max}\ge n$. If $d_{\min}<n$, all deadlines already lie in the stated band. To decide just the span condition, filter by the types present after taking the complement.

## Deadline multiplicities at density exactly one

One further restriction needs no automaton. Suppose $W\ge1$ and put $J=\operatorname{lcm}(1,2,\ldots,2W)$. If $\rho=1$, then
$$
m_e/(n+e)=k_e/J,\qquad k_e\in\mathbb N,\quad \sum_e k_e=J,\quad \sum_e e k_e=0.
$$
Indeed, the reduced denominator of $m_e/(n+e)=1-\sum_{f\ne e}m_f/(n+f)$ divides $n+e$ and also divides the least common multiple of the other positive-multiplicity denominators. It therefore divides the least common multiple of all $\gcd(n+e,n+f)$, each dividing $|e-f|\le2W$. With only one class the share is one. The final two equalities follow respectively from unit density and total task count $n$. Conversely each choice of $k_e$ satisfying both equalities gives a unit-density input whenever all $m_e=k_e(n+e)/J$ are nonnegative integers. Thus at this endpoint there are just finitely many density-share combinations, with $n$ varying in computable residue classes.
