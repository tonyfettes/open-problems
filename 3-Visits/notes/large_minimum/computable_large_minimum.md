# A computable upper bound for the large-minimum threshold in 3-Visits

Let $a_0$ be the least positive integer such that every instance of positive integer deadlines, reciprocal density at most one, and minimum deadline at least $a_0$ admits three visits. Let $B$ be the [uniform exceptional count](ratio_independent_exception_bound.md#a-uniform-bound-at-the-original-entry) and $A_{\rm ent}$ the [threshold for reduction to a single band](general_to_single_band.md). Define the integer $U(B)$ by the finite-prefix coverage algorithm below. It halts for every integer $B\ge1$. Then
$$
 \boxed{\displaystyle
 a_0\ \le\ \max\!\left\{A_{\rm ent},
                  \left\lceil 100\,U(B)/99\right\rceil\right\}.}       \tag{1}
$$
All three integers in (1) are specified by terminating algorithms. The stopping depths and the resulting numerical value have not been evaluated.

## Alternative bounded-depth research route

The [bounded-depth single-band cutoff note](explicit_single_band_cutoff.md) develops a finite-dimensional QE and explicit head-depth alternative to the infinite-profile compactness argument below. The [interface audit](explicit_cutoff_audit.md) checks this route and its binary companion, conditional on the existing finite-profile and quantitative lifting theorems, and gives their composed bound. Neither QE outputs nor the numerical cutoff have been evaluated. The reference stopping-depth proof below remains unchanged.

## Data supplied by the single-band entry

Write $N$ for the total task count of an infeasible output at this entry, $v<B$ for its true exceptional count and $m=N-v$. If $v=0$ the [pure-band schedule](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks) applies. Otherwise the [entry estimates](sampling_template_bound.md#feeding-the-count-into-the-ordinary-offset-bound) give $(1-4\xi)G<m\le(1+\xi)G$, $v+2\le\xi G$ and $G/21\le d_i\le42G$, with $\xi=10^{-42}$. Thus $c=1/50\le d_i/N\le100=R$. The same estimates verify the width and minimum required by the [numerical cap lemma](finite_exception_cap.md#a-bound-on-the-total-faster-task-deficit), which gives
$$
 \sum_i(1-d_i/N)_+<63B,\qquad
 \#\{i:d_i>N+26B\}<37B.                                             \tag{2}
$$
The second estimate controls tasks on the slow side. A deficit bound by itself does not count them.

Set $C=5000(B+1)$. Form $\alpha_i$ from $d_i/N$ by replacing $0<d_i-N\le C$ by the ratio one. Order the resulting ratios by nonincreasing $b_i=|\alpha_i-1|$, with arbitrary tie order, and pad by ones. This clipping is only used to select a certificate. Both scheduling and the reciprocal tangent always use the true deadlines. Each restored ratio differs by at most $C/N$. Moreover,
$$
 c\le\alpha_i\le R,\qquad
 b_1\ge b_2\ge\cdots,\qquad \sum_i b_i\le C,\qquad
 \#\{i:\alpha_i>1\}\le C.                                           \tag{3}
$$
Indeed at most $37B$ positive deviations survive, each at most 99, and the total negative deviation is below $63B$. The original instance has at most $C$ offsets $d_i-N>C$, even when many more small positive offsets were clipped. The filling lemma combines this cap with the reciprocal tangent to count the ordinary labels that can occupy the final ranks.

## The effective single-band tests

A candidate consists of a head length $n$, rational open intervals $I_i$ for its first $n$ ratios, a rational $Z>0$, and an integer physical threshold $L\ge n+2$. Its relative open set in (3) is
$$
        \alpha_i\in I_i\ (1\le i\le n),\qquad b_{n+1}<Z.               \tag{4}
$$
When $N\ge L$, every remaining ordinary offset has absolute value at most $W=\lceil NZ\rceil+C+1$. Each physical head ratio belongs to $\overline I_i+[-C/L,C/L]$ intersected with $[c,R]$. We use closed intervals in the validation, so one successful check works everywhere in (4) and at every $N\ge L$.

Here is the finite list of admissible tests. All auxiliary finite words, cuts, integers and positive margins in a candidate are rational or integral.

1. **Three rows with strict slack.** Supply the rational cut positions, the three lists of fixed words between the free intervals, the head and ordinary label assignments, the charge upper bounds $g_j$, the guard offset $\ell$, and $J,K,\eta,\lambda$ from the [quantitative filling lemma](../quantitative/quantitative_single_fill.md). Require $K\ge C$. Count the fixed slots to check the two same-rank gaps against $N+g_j$, the last free first date against $N+\ell$, and the first/return waits of borrowed labels. Waits of normalized length strictly below one may use margin $\lambda/(J+1)$. A borrowed wait of normalized length exactly one must pass the integer slot count at its common cut. For every expanded head interval require each prescribed normalized wait to be smaller than the lower endpoint by at least $\lambda/(J+1)$. Use the minimum of $P=\sum_{i\le n}(1/\alpha_i-1)$ on the expanded box for both inequalities in the filling lemma. It is given by the upper endpoints. All these checks refer to a fixed word; identities used to *discover* its cuts or to choose labels at the central profile impose no restriction on the neighboring inputs. For $F=10^9(K+1)^4/(\eta^2\lambda)$ require
   $$
        (J+1)Z\le 1/(2F),\qquad
        L\ge 2F(J+1)(C+2),\qquad L\ge F(J+1)^3.                       \tag{5}
   $$
   Then $(J+1)W\le N/F$. The lemma constructs three visits for every task.
2. **At most one outlier after appending very slow tasks.** Allow deletion of any listed head labels whose expanded lower endpoints exceed three. At most one head label may remain. Apply the [one-outlier theorem](../single_band/single_outlier.md) to the remainder, designating an arbitrary ordinary label if necessary. Its ordinary span is at most $2W$. For example require $400Z<1$ and $L-n\ge200(2ZL+2C+6)$. The same inequality holds with $N$ in place of $L$. Append the deleted triples after compacting; every appended first date is at most $3N$. In particular this test includes the empty profile.
3. **Twice the ordinary period.** For positive even $n$, use the explicit [two-period inequality](../quantitative/quantitative_single_finite.md#a-bounded-group-at-twice-the-ordinary-period) with $A=C$, $Q=C+2n+15$. Require $Z$ and the distances from the closed head intervals to two (maximum absolute deviations) to be less than $1/(10^{11}Q^2)$, and $L\ge10^{12}Q^4$. The cited bound already allows $C/N$ when restoring the clipped ratios. Its proof dispatches the integer endpoint alternatives under density at most one.
4. **Pure fast resonance.** For $n\ge2$ supply a partition of the $n$ head labels and the integral grid denominators in the [quantitative fast-grid tests](../quantitative/quantitative_single_resonant_fast.md). The purported center has ratios $m_j/k_j\in[1/2,1)$ and multiplicities $m_j$. Enumerate its rational origins, perturbations, disjoint protective intervals, cuts and margins as in that proof. Check separation, the fixed assignment and slot counts, the prescribed strict inequalities on the expanded box, $|P-(\sum_j k_j-n)|<1/10$ there and (5) for all the required words. With one group and $k=n+1$, use the explicit one-extra-column word and its maximum-deadline alternative. For a sole half-period group use the same head interval for every label; then the estimates hold for every relabeling needed to give the pinned dates to a qualifying fast task. Validate both grid words, including the bounded movable midpoint, and the periodic fallback. A word with a distinguished ordinary last rank is used only when the measured instance supplies its required deadline. The integer alternatives proved in the grid test exhaust the instances in the box, so no extra equality or open-set assumption about their offsets is required.

In test 1 the two same-rank gap constants and the last free first constant can, for example, be computed by putting one free slot in every run, taking $N$ to be that number of slots plus the head and borrowed counts, and subtracting $N$ from those date differences. Increasing the length of any run by one on every row increases all these quantities before subtraction by one. The same rule applies to a designated wait that crosses exactly one complete cycle of free ranks. First and remaining strict waits use the normalized cut coordinates. Ordinary fixed labels selected by the generic test all use $\ell$; the high-label and pinned exceptions of test 4 have their own integer verification. There are no unbounded deadline variables in validation. The case distinctions in the two special tests are fixed algorithms. Rationals used to choose their grids can be supplied with a candidate and checked by rational arithmetic.

## Why the search stops

Use the space $\mathcal P_C$ of all infinite lists (3), including the lists padded by ones. It is compact in the coordinatewise topology. Indeed $[c,R]^{\mathbb N}$ is compact by diagonal subsequence extraction, and all the restrictions in (3) are closed. The norm bound is the intersection of the bounds on finite partial sums, and the slow-count bound prohibits $C+1$ specified coordinates from all exceeding one. Every admissible finite prefix extends by a tail of ones.

Every point of $\mathcal P_C$ belongs to a candidate (4) with a valid physical threshold.

* For **finite support** take the nonunit coordinates as head. The [finite-profile proof and endpoint counts](../quantitative/quantitative_single_finite.md#strict-rows-for-the-other-finite-profiles) supply a strict word from test 1, or one of tests 2–4. In particular an integer reciprocal sum does not automatically give a strict first-visit margin. The double-period and half-period tests use actual integer offsets to handle equality. For a strict word keep common cuts together, then choose rational cuts sufficiently close to preserve the order, date inequalities and budget margin. Fixed equal-phase integer waits are unaffected. At the point $b_{n+1}=0$, so a positive rational $Z$ can be arbitrarily small. Choose the box and margins with slack, then increase $L$ to absorb every restoration and rounding error.
* For **infinite support** the number of slow ratios is finite. The [summable fast-tail proof](../quantitative/quantitative_single_tail.md) constructs words on all sufficiently long heads with two positive constants $\eta,\lambda$ independent of the head length, $J=O_C((n+1)/c)$ and charge and guard bounds independent of $n$. Enlarge $K$ once to include $C$. For this one profile $F$ is therefore fixed. Since $b_i$ is decreasing and summable, $n b_{n+1}\to0$ (bound it by twice a tail sum starting at $\lfloor n/2\rfloor$). Choose a head so $(J+1)b_{n+1}<1/(4F)$, then a rational $Z>b_{n+1}$ satisfying (5). There are only finitely many cuts on this head; their rational approximations and the head box preserve the strict inequalities after reducing the original margins by a fixed factor. Equivalently fix the reduced margins before choosing the head and $F$. Finally enlarge $L$ for the remaining inequalities of test 1. This argument needs no uniform convergence rate for $n b_{n+1}$ across different lists.

The cylinders (4) with validated certificates thus form an open cover, so a finite subcover exists. To **find** a uniform threshold use the following integer search. At stage $t=100,101,\ldots$ enumerate all candidates of the four types above with at most $t$ integer entries and each entry of magnitude at most $t$, including all list lengths, labels, the type index, and both integers of each reduced rational. Keep the valid candidates with $n\le t$ and $L\le t$. These are finite lists of finite words and rational data, so each stage is a bounded enumeration. Test if their cylinders cover every admissible prefix of $t+1$ coordinates:
$$
 \begin{split}
 &c\le u_i\le R,\quad |u_1-1|\ge\cdots\ge|u_{t+1}-1|,\quad
 \sum_{i=1}^{t+1}|u_i-1|\le C,\quad \#\{i:u_i>1\}\le C\\
 &\hspace{18mm}\Longrightarrow\quad
 \bigvee_{\text{retained candidates}}
 \left(\ \bigwedge_{i=1}^n u_i\in I_i\quad\land\quad |u_{n+1}-1|<Z\right).
 \end{split}                                                         \tag{6}
$$
Set $U(B)$ equal to the first successful $t$. Each stage is decidable: after splitting at $u_i=1$, selecting failed inequalities in the disjunction's complement, and counting the positive signs, the uncovered set is a finite union of rational linear feasibility problems with strict or weak inequalities. Exact elimination decides emptiness, including boundary faces. General [real quantifier elimination](https://arxiv.org/abs/1201.3731) also suffices. The finite subcover fits some stage, including its description lengths and all its physical thresholds. At that stage (6) holds because every prefix extends by ones. This proves termination without enumerating putative counterexamples of unbounded size. In particular any actual entry counterexample with $N\ge U(B)$ contradicts its covering certificate.

The [exact coverage checker](../../scripts/large_minimum/check_single_band_cover.py) implements (6) for a supplied family of cylinders. It partitions each coordinate at rational endpoints and retains the singletons. On each product cell it decides whether the decreasing deviations fit the norm and slow-count bounds, and returns a rational uncovered prefix if one exists. Run its boundary checks with `python3 -B 3-Visits/scripts/large_minimum/check_single_band_cover.py`. Certificate generation and the global stopping-depth calculation are specified above.

## From the task count to the input minimum

If an input counterexample has minimum at least the right side of (1), the entry theorem returns an infeasible output of density at most one with minimum $a'\ge0.99a_{\rm in}\ge U(B)$. Round robin schedules every instance with minimum at least its task count, so this infeasible output must have $N>a'$. It satisfies (2) and therefore has a certified schedule, a contradiction. This proves (1).

For an exhaustive decision of the full density-one conjecture, compute (1) and test the finitely many positive minima below it. For a fixed minimum $a$, the [logarithmic prefix estimate](../counterexamples/log_prefix.md) gives a counterexample representative, if needed, with $n+12<72.805a$ and $d_{\max}\le3n-3$. Thus one may enumerate sorted integer deadlines in that box, check reciprocal density exactly, and test the finite words with three occurrences per label. For the full conjecture it suffices to search for a globally least counterexample. The [smaller boxes and completed minima](../small_minima/fixed_minimum_decision.md#the-smaller-search-for-the-whole-conjecture) then give $12\le a<A$ from the standalone native checks ($15\le a<A$ including the recursive replays through minimum 14), [$n<\min(4.89a,4a+90)$](../counterexamples/prefix_retirement.md) and $d_j\le n+2j-3$ for $2\le j\le n$, where $A$ denotes the right side of (1). The remaining finite search has not been run.
