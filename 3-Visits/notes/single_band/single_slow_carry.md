# One slower deadline with an infinite summable profile from below

**Theorem.** Let $N$ be the number of tasks and suppose $\sum_i1/d_i\le1$. The ordinary deadlines are uniformly $N+o(N)$. Outside this band there is one slow task with $d_s/N\to\beta>1$ and an $o(N)$ list of faster tasks. In increasing order, the faster deadlines have fixed-rank limiting ratios
$$
 0<\alpha_0\le\alpha_1\le\cdots<1,\qquad
 \alpha_i\longrightarrow1,\qquad \sum_{i\ge0}(1-\alpha_i)<\infty .
$$
There are infinitely many nonzero limiting deficits. All sufficiently late instances admit three visits. There is no upper bound on their total deficit. We prove the statement for every finite $\beta>1$. If $\beta=\infty$, remove the slow task, apply the [faster-profile theorem](single_band_carries.md) at count $N-1$, and append its three visits after compaction. The new count changes no fixed-rank limit; any faster deadlines above $N-1$ join the ordinary band. The full word has length $3N$.

## Preparing the fast chain

Use the [phases of the fast construction](single_band_carries.md#the-phases-and-their-cost). Keep the fastest task $A$ separate, retain the next $m$ fast tasks for the chain, and let $m$ grow slowly. For $b_i=1-\alpha_i$, $\gamma_i=1/\alpha_i-1$, the seed $x_0$ and phases are
$$
 t_i=\lfloor(1+x_{i-1})/\alpha_i\rfloor,\qquad c_i=t_i-1,\qquad
 x_i=1+x_{i-1}-t_i\alpha_i,\qquad C_m=\sum_{i=1}^m c_i .
$$
The $m$ fast tasks reserve $m+C_m$ columns. The integer $C_m$ is eventually constant. Past its last increase, $x_i=x_{i-1}+b_i$ increases to a limit $L\in(0,1)$. Define the surplus of the faster tasks before charging for the slow one by $G_m=\sum_{i=0}^m\gamma_i-C_m$. For some fixed $a>0$ and all large $m$ the seed can be chosen to satisfy
$$
 \begin{array}{ll}
 G_m\ge x_m+a &(\alpha_0>1/2),\\
 G_m\ge 1+x_m+a &(\alpha_0\le1/2).
 \end{array} \tag{1}
$$
The second bound keeps the terminal phase in the [telescoping identity](single_band_carries.md#the-phases-and-their-cost). Indeed $\gamma_0\ge1$ in that case, $x_m/\alpha_m\ge x_m$, and a fixed term $x_i(1/\alpha_i-1/\alpha_{i+1})>0$ after the last carry pays for $x_0/\alpha_1$ and leaves a strict margin. This also covers $\alpha_0=1/2$.

Choose the seed with $L\ne\beta-1$. This excludes at most countably many values from the open interval of admissible seeds: for any fixed, finitely supported array $(c_i)$,
$$
 L=x_0+\sum_{i\ge1} b_i-\sum_{i\ge1}c_i\alpha_i .
$$
Thus the two cases below exhaust every $\beta$, including a value equal to $1+L$ for a different initial seed.

Let $j$ be the number of columns charged to the slow task, either zero or one. The three reference rows each have $H-1$ positions, where
$$
 H=N+C_m+j-1 .
$$
Indeed $N-m-2$ genuine ordinary tasks share these rows with $m+C_m+j$ columns. Write $z=d-H$ for their offsets. The tangent $1/d\ge1/H-z/H^2$ gives
$$
 \frac1H\sum_{\rm ordinary}z
 \ \ge\ \sum_{i=0}^{m}\frac{H}{e_i}+\frac{H}{d_s}-(m+1+C_m+j)
 \ =\ G_m+\frac1\beta-j+o(1).
 \tag{2}
$$
The [locally finite reduction](single_band_sparse_reduction.md#the-locally-finite-alternative) applies on a hypothetical failing subsequence: one additional finite ratio preserves comparability and the bounded count outside each fixed neighborhood of one. The same diagonal cutoff as in the fast construction gives $m^2=o(N)$, $m\max_{i\le m}|e_i/N-\alpha_i|=o(1)$ and ordinary width $W=o(H/m)$. Also $H=N+O(1)$, so capping the positive ordinary offsets at a suitable constant at least two loses only $O(W)$ from (2). A bounded number of possible very small ratios before the comparable-range reduction can be treated by its [initial and terminal placements](single_band_sparse_reduction.md#reducing-the-range-of-exceptional-deadlines) under the original diverging-minimum hypothesis.

## A slow task that uses one column

Suppose $1<\beta<1+L$. Take $j=1$. Give the slow task a fresh column with phase $y$ just above $y_*=1+L-\beta$. Thus $0<y_*<y<L$. In units of $H$ its visits have phases
$$
             y,\qquad 1+x_m,\qquad 2+x_{m-1}.
$$
The last two dates belong to cells the fast schedule removes at its end. The slow first wait is strictly less than one, its first return gap tends to $1+L-y<\beta$, and its final gap tends to $1<\beta$. Delete the middle cell at $y$ and the third-row cells at $x_m,y$, instead of the old middle cell at $x_m$ and third-row cells at $x_{m-1},x_m$. The first-row cell at $y$ is used. These are precisely the substitutions of terminal and penultimate column in the fast calendar, from $(x_m,x_{m-1})$ to $(y,x_m)$.

For $\alpha_0>1/2$ the fastest task has one of its visits at the beginning of the second row. The [ordinary date formulas](single_band_carries.md#ordinary-dates-and-available-displacement) therefore give a first-return surcharge of one day before $y$ and zero afterwards, and a second gap at most $H$ at fixed rank. The cost is $yH+o(H)$. At $y=y_*$ the limiting lower bound in (2) exceeds this cost in row units by at least
$$
 a+L+\frac1\beta-1-y_*
 =a+\beta+\frac1\beta-2
 =a+\frac{(\beta-1)^2}{\beta}>0.
$$
Choose $y$ close enough to $y_*$ to retain a fixed positive margin. For $\alpha_0\le1/2$, $A$ retires in the first three days. With the same terminal substitutions a fixed-rank first return is at most $H+1$ and the second at most $H$. Charging every ordinary position one day suffices. By (1) the limiting surplus in (2) exceeds one, since $L>\beta-1\ge1-1/\beta$. This supplies the requisite final ordinary labels of deadline at least $H+2$ as well.

## A slow task that uses no column

Suppose $\beta>1+L$. Take $j=0$ and choose a phase $y$ with
$$
 \max(L,\,1-1/\beta)<y<\min(1,\,\beta-1).
 \tag{3}
$$
Such a phase exists because $L<\min(1,\beta-1)$ and $(\beta-1)-(1-1/\beta)=(\beta-1)^2/\beta>0$. Keep all the fast calendar's terminal deletions. Insert the first slow visit in row two and the second in row three at the **same** phase $y$, then put its third visit just after the last ordinary row. Their limiting dates are $1+y,2+y,3$. Condition (3) makes the first wait strictly less than $\beta$. The return gaps tend to $1$ and $1-y$, also strictly less than $\beta$.

At a fixed ordinary rank let $E_p$ be the indicator that the rank follows phase $p$. The two insertions change a middle-row day by $E_y$ and a third-row day by $1+E_y$; the final visit follows every ordinary date. They add $E_y$ to the first return gap and exactly one day to the second. For $\alpha_0>1/2$ the resulting two gaps are
$$
 H+1-E_{x_m}+E_y,\qquad H+1-E_{x_{m-1}} .
$$
Eventually $x_{m-1}<x_m<y$. A common surcharge of one on the prefix before $x_m$ and the suffix after $y$ covers both gaps; the intervening ranks pay zero. The cost is $(x_m+1-y)H+o(H)$ before small phase perturbations. The available amount in (2) is at least $(x_m+a+1/\beta+o(1))H$. It covers the suffix because $1-y<1/\beta$.

For $\alpha_0\le1/2$ the first gap becomes $H-1+2E_{x_0}-E_{x_m}+E_y$ and the second becomes $H+1-E_{x_0}-E_{x_{m-1}}$. Both are at most $H+1$, using $E_y\le E_{x_m}$. The uniform charge of one day is again covered by (1) and (2). In both cases the first-row dates are unchanged.

## Ordinary assignments and integer dates

All new choices above have strict fixed margins, and $|y-L|$ is bounded below along the chosen subsequence. Choose $y$ away from the finitely many head coordinates near it. Apply the [strictification, separation and rounding of the fast dates](single_band_carries.md#separation-and-integer-margins), including $y$ as one point whenever it occurs in multiple rows. Tighten the finite prefix and choose the rank-spreading constant sufficiently small relative to the branch, deadline and budget margins. Distinct reference ranks are separated by $\Omega(H/m)$ and the ordered tail pair stays ordered. The first and return inequalities for the fast tasks retain their margins of order $H/m$ or better. For the slow task the margins are of order $H$; approximation of $d_s/H$ by $\beta$ suffices. The perturbation of the charged fraction can be made arbitrarily small before rounding.

The split case ($\alpha_0>1/2$) has a linear number of ordinary labels with capped offset at least one by (2) and the positive surplus. Its last ordinary first date is at most $H+1$. The early case has linearly many of offset at least two and its last ordinary first date is at most $H+2$. Fix $W+4$ qualifying labels at the end so that all other ordinary first dates meet $H-W$. The capped cost of these labels is $O(W)$. In the split case both the union paying one day and its complement have positive limiting size, by $0<y<L<1$ in the first construction and $0<L<y<1$ in the second. Give the charged union and its complement their exact counts by the [ordinary allocation](single_band_carries.md#ordinary-dates-and-available-displacement). Each group either stays stationary or has positive linear net capacity after its charge. In the early case use the uniform charge on all remaining positions. Allocate each moving group among its intervals proportionally, with error $O(W)$ per interval. Each interval has net $\Omega(H/m)$, enough for the three permutations at per-step rank allowance equal to its capped offset less its charge. No moving ordinary task crosses a cut. Deleting idle days completes the schedule.

## Both placements at density one

Fix an integer $k\ge0$ and let $t\to\infty$. Choose $P$ a multiple of $15\prod_{i=1}^t(2^{i+2}+1)$ satisfying $P\equiv-1\pmod 8$ and $P/2^t\to\infty$. The modulus of the multiple is odd, so these choices exist. Use $2k+1$ deadlines $2P/3$, one deadline $P\,2^{i+2}/(2^{i+2}+1)$ for $1\le i\le t$ and repeat the last. Add one slow task with deadline $\beta P$, for $\beta=4/3$ or $8/5$. Take $N=P-k$ tasks in total. Among the remaining ordinary labels give $(P+1)(1/\beta-1/4)$ deadline $P+1$, and the rest deadline $P$. The chosen count is a nonnegative integer, less than the ordinary population for sufficiently large $P$.

In units of $1/P$, the fast tasks add $k+1/2+1/4$ to the weight of the same count at period $P$: the dyadic tail excess including the repeat is exactly $1/4$. The slow task adds $1/\beta-1$, and $N=P-k$. The labels at $P+1$ save precisely the remaining excess $1/\beta-1/4$. Thus the total density is exactly one. The limiting total fast deficit exceeds $(2k+1)/3$.

The seed is $1/3+\eta$ for small $\eta>0$. Each successive pair of the other $2k$ equal fast deadlines returns to this seed. The dyadic tail makes no further carry, and
$$
  1/3<L=1/3+\eta+\sum_{i\ge1}\frac1{2^{i+2}+1}<3/5
$$
for sufficiently small $\eta$, since the sum is less than $1/4$. Thus $4/3$ uses one column and $8/5$ uses none, with the same fast profile. [Calendar verifier](../../scripts/calendars/check_single_band_carries.py)
