# Exact single and double periods with heterogeneous slower tasks

**Theorem.** Let $a$ tasks have deadline $g$, let $b$ others have deadline $2g$, and let $q$ additional tasks have arbitrary integer deadlines $e_i\ge2g$. All tasks require three visits. A schedule exists whenever

$$
\frac ag+\frac b{2g}+\sum_{i=1}^q\frac1{e_i}\le1,
\qquad g\ge1000q,\quad a\ge3q,\quad b\ge2q.
$$

The slower deadlines may all differ. The proof puts the ordinary tasks in fixed residue classes and reuses their dates after retirement. It shows how several slower tasks can share phases even when the density bound leaves fewer available phases modulo $2g$ than there are slower tasks.

## How many phases must be shared

There are $D=2g-2a-b$ available phases modulo $2g$. For $q=0$, assign each short task a column modulo $g$ and each long task a remaining phase modulo $2g$. Assume $q\ge1$. Set aside the tasks with $e_i>3g+8q$ to start after day $3g$. Write $m$ for the number remaining and $B=\max(0,m-D)$. We will use one phase for each of these $m$ tasks except that each of $B$ disjoint groups will save one phase.

Suppose $B>0$. For a remaining task write $\delta_i=e_i-2g\in[0,g+8q]$ and $f(x)=x/(2g+x)$. Multiplying the density bound by $2g$ gives

$$
B=m-D\le\sum_{i=1}^m\left(1-\frac{2g}{e_i}\right)
=\sum_{i=1}^m f(\delta_i).
$$

Put $z_i=\min(\delta_i,g)$ and $k_i=\lfloor z_i/B\rfloor$. If $k_i\ge8$, put $v_i=B(k_i-4)$, and otherwise put $v_i=0$. Since $g\ge1000q$, we have $z_i\ge 0.99\delta_i$ and $f(z_i)\ge0.99f(\delta_i)$. Moreover $0\le z_i-v_i\le8B$ and the derivative of $f$ is at most $1/(2g)$. Consequently

$$
\sum_i f(v_i)\ge0.99B-4qB/g>11B/12.
$$

Every summand is at most $f(g)=1/3$. Form a group from positive summands by stopping when their sum first reaches $7/12$. Each group uses less than $11/12$, so there is enough for $B$ groups. Each has

$$
\sum_{i\text{ in group}}v_i\ge2g\sum_{i\text{ in group}} f(v_i)\ge7g/6.
\tag{1}
$$

## A chain of first and second visits saves one phase

Number the groups $r=1,\ldots,B$. In group $r$ index the tasks in any order from $0$ and form the increasing integers

$$
t_j=r+v_0+\cdots+v_{j-1},\qquad j\ge1 .
$$

We have $B<t_1\le g$ since a positive $v_0$ lies between $4B$ and $g-4B$. By (1) there is a last $\ell\ge1$ with $t_\ell\le g$, followed by $t_{\ell+1}>g$. Use tasks $0,\ldots,\ell$ in the chain and release any further group members to be scheduled individually. The group's first and second visits are given below.

| Task | First visit | Second visit |
|---|---:|---:|
| $0$ | $2g+t_1$ | after day $3g$ |
| $j$, $1\le j<\ell$ | $t_j$ | $2g+t_{j+1}$ |
| $\ell$ | $t_\ell$ | $3g+r$ |

Task $0$ starts in time because $t_1\le\delta_0$. The interior tasks have first return gaps $2g+v_j\le e_j$. For the last task, $t_\ell+v_\ell>g$ and $\delta_\ell\ge v_\ell+4B$, so its second visit is timely as well. Only $\ell$ phases modulo $2g$ are used through day $3g$ for these $\ell+1$ tasks. Within a chain its phases $t_j$ increase strictly, and after day $2g$ each is used exactly once. Different chains use different residues modulo $B$ for the phase representatives $t_j\in(B,g]$, so their phases are distinct.

If $B=0$, take no chains. Each of the remaining individual tasks among the $m$ starts at $g+8q+i$, using distinct indices $1\le i\le q$. These dates are below $2g$ and above all chain phase representatives. The total number of prescribed phases modulo $2g$ through day $3g$ is $m-B\le D$.

## Filling the ordinary phases and finishing the schedule

Choose the $a$ short-task columns modulo $g$ to avoid the representatives modulo $g$ of the prescribed phases. At most $q$ columns are forbidden, and $g-a\ge b/2\ge q$. We can include columns $1,\ldots,B$, because the chain phases start above $B$ and the individual phases reduce to $8q+i$. Also include enough columns in $[1,4q]$ to have at least $3q$ short-task columns there. At most $q$ of these $4q$ columns are forbidden and $a\ge3q$. Visit each short task on its three dates in the first three rows of $g$ days. The $2g$ phases now exclude $2a$ short-task phases and at most $D$ prescribed phases. Assign each of the $b$ long tasks one of the remaining phases and use its first three occurrences.

After day $3g$, the $3q$ chosen short-task columns in $[1,4q]$ provide at least $3q$ dates free of ordinary tasks by day $3g+4q$. First use days $3g+1,\ldots,3g+B$ for the last chain members as specified. There are at most $3q$ visits in total still to make after day $3g$, including these $B$ visits. Finish all the other visits on the remaining available dates, in order for each task.

The tasks set aside at the outset have deadlines larger than $3g+8q$. Each individually started task has its next visit due at or after $3g+8q+i$. Each chain member has already received a visit after day $2g$ by the end of the $B$ specified visits, so its next visit is due after day $4g$. All subsequent gaps within the final $4q$ days are shorter than $2g$. Thus every first wait and every return gap meets the required deadline. Delete idle days to obtain a contiguous three-visit schedule.

## Allowing short exceptions and deadlines starting near three half-periods

**Corollary.** The same conclusion holds for arbitrary heterogeneous deadlines in

$$
e_i\in[10q,2g/3]\ \cup\ [3g/2+10q,\infty)
$$

if $g\ge1000q$, $a\ge3q$, $b\ge6q$, and the density is at most one.

Call the exceptions in the first interval fast, those in $[3g/2+10q,2g)$ intermediate, and those with $e_i\ge2g$ slow. Reserve three phases per fast task and one per intermediate task from the budget $D$. The sum $\sum 2g/e_i$ pays for at least this many phases from the fast and intermediate tasks alone. The remaining integer budget is therefore sufficient to apply the preceding grouping and chain argument to the slow tasks, retaining the original $q$ in its date bounds.

Choose the actual fast dates after placing the chains. The first $5q$ dates contain at least $3q$ dates outside the first $B$ columns and all chain phases, since $B\le q$ and there are at most $q$ chain phases. Use any three distinct available dates per fast task, disjoint across tasks. Even its last visit occurs before its deadline. Start each intermediate task on a distinct day $\lceil3g/2\rceil+i$, $1\le i\le q$. This fits its deadline and is disjoint from the phases of the chains and the individual slow tasks. Its next visit is due after day $3g+6q$.

Taken modulo $g$, all prescribed phases now forbid at most $3q$ columns and still leave $1,\ldots,B$ free. Choose the short-task columns as above, including at least $3q$ among $[1,6q]$ and all of $[1,B]$. The inequalities $g-a\ge b/2\ge3q$ and $a\ge3q$ allow this choice. Assign the long tasks their remaining phases modulo $2g$. All outstanding visits can now finish by $3g+6q$, again using $3g+1,\ldots,3g+B$ for the urgent last chain members. This meets the intermediate deadlines and the previously proved bounds for all slow tasks.

## Paying for late visits with positions used by early tasks

**Theorem.** Let $H=2g$, $D=H-2a-b$, and $B=(3q-D)_+$. Suppose the density is at most one, $g\ge1000q$, $g-a\ge3q$, and every exceptional deadline is at least $10q$. If $B\le3q/4$, a three-visit schedule exists.

The number $D$ is the available budget in phases modulo $H$. The condition on $B$ always holds if $\sum_i H/e_i\ge9q/4$, since $D\ge\sum_i H/e_i$ by density. It therefore covers every mixture of deadlines in $[10q,8g/9]$. More generally, if all but $o(q)$ exceptions have deadlines $(2/3+o(1))g$ uniformly and $q=o(g)$, the exceptional demand in phases is at least $(3-o(1))q$. The remaining exceptional deadlines have no upper bound.

If $B=0$, schedule every exceptional visit on a distinct day among the first $3q$. Otherwise select exactly $B$ visits to place after $H$. For each exceptional task $i$ make three entries $j e_i$ for $j=1,2,3$, the latest individual dates its visits can reach. Choose the largest $B$ entries across all tasks, breaking ties arbitrarily. The chosen entries of each task form a suffix, since $e_i>0$. In increasing order of chosen entries, assign the $x$th one to
$$
T_x=H_0+6x,\qquad H_0=6\lceil H/6\rceil,\qquad 1\le x\le B .
$$
To verify $T_x\le j e_i$ for the chosen entry, set $p=\sum_i1/e_i\le1/10$. For any integer $t$ the number of entries smaller than $t$ is at most $(t-1)p$. Consequently the number at least $T_x$ is at least
$$
3q-(T_x-1)p\ \ge\ B-(H_0-H+6x-1)p\ >\ B-x .
$$
Here $Hp\le D$, $H_0-H\le4$ and $(6x+3)/10<x$ for $x\ge1$. Thus at least $B-x+1$ entries fit $T_x$ or a later day.

If a task's first selected entry is its $j$th, with assigned day $T_x$, place its preceding visits at $kT_x/j$ for $1\le k<j$. All are positive integers and the first $j$ waits equal $T_x/j\le e_i$. Thereafter all assigned dates lie in the same interval of length at most $6B\le10q$. Distinctness of the preceding visits follows because their only possible ratios $k/j$ are $1/3,1/2,2/3$. Each ratio puts the dates in a separate interval of width at most $6B+4$ near $H/3,H/2,2H/3$, wholly before $H$. Within each interval the rank $x$ uniquely determines the date. These intervals stay clear of the first $10q$ days for $g\ge1000q$.

At least $q-B$ tasks have no selected visit. They supply at least $3(q-B)\ge B$ early dates. Use $B$ of their visits on the distinct days $T_x-H$, so that every late visit reuses an occupied phase modulo $H$. These days are positive and at most $4+6B\le10q$. Place the other visits of these wholly early tasks on any remaining distinct days among the first $10q$. This is possible since they require at most $3q$ dates in total. Sort each task's own dates to give its visits in order. Even its last date is at most its deadline. The $3q$ visits thus occupy at most $3q-B\le D$ phases modulo $H$.

At most $3q$ columns modulo $g$ contain an exceptional visit. The assumption $g-a\ge3q$ leaves $a$ untouched columns, one per short ordinary task. Their $2a$ phases modulo $H$ and the exceptional phases still leave at least $H-2a-D=b$ phases for the long ordinary tasks. Give each task the first three dates in its column or phase. Removing idle days gives the required schedule.

## Reduction to one common deadline for arbitrary outliers

Now allow all $q$ outliers to have arbitrary positive deadlines. If $g-a\ge3q$, replace the $a$ short tasks by $2a$ tasks of deadline $2g$. The auxiliary instance has a single common deadline $2g$ of multiplicity $2a+b$, the same $q$ outliers, and exactly the original density. **Any feasible auxiliary instance gives a schedule for the original one.**

Take a witness for the auxiliary instance and keep all outlier visits on their chosen dates. In the first $3g$ days they touch at most $3q$ columns modulo $g$. Choose $a$ untouched columns. In column $s\in\{1,\ldots,g\}$, put one original short task on days $s,s+g,s+2g$.

Let $S$ be the dates in $[1,6g]$ available outside the fixed outlier visits. The auxiliary witness fits at least $2a+b$ tasks of deadline $d=2g$ in $S$. In the [exact capacity formula](../anchors/quota_rounding.md#capacity-of-a-deadline-class-with-extra-days-available), the numerator is the minimum of $|S|$ and expressions that sum three window counts with multiplicities. Each window has length $2g$. Removing the three dates used by one short task reduces $|S|$ by at most three and any such window count by at most two. Thus the minimum decreases by at most six, and dividing by three and taking the floor decreases the common-task capacity by at most two. After all $a$ removals, the available dates still fit $b$ tasks of deadline $2g$, completing the schedule.

If $g-a<3q$, density at most one implies $b\le2(g-a)<6q$. The original instance then already has a common deadline $g$ and fewer than $7q$ other tasks. Thus for exact periods $g,2g$, a theorem for a single common deadline with arbitrary outliers would cover both cases. For example, the [five-exception theorem](../common_deadline/five_exceptional_tasks.md) applies directly whenever $q\le5$ and $g-a\ge3q$.
