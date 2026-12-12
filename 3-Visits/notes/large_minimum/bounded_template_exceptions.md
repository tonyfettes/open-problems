# A bounded number of exceptions to a harmonic template under global minimality

A globally least counterexample is a three-visit instance of reciprocal density at most one with the fewest tasks among all infeasible instances of that density. Its smaller feasible instances may have shorter minimum deadlines. This permits a quantitative reduction that uses a fixed number of separated witnesses even when many other sparse labels remain.

## Finite statement

Choose a separation $0<\epsilon\le1$ and deadline-ratio bounds $0<c\le1\le B$. All window parameters used below are explicit. Put
$$
\begin{gathered}
 K=\lceil B\rceil,\qquad
 \tau=\min(10^{-8},\epsilon/16384),\qquad
 \eta=\min(1/200,\epsilon/32),\qquad \kappa=\tau/(3B),\\
 T=\min(c/2,\eta/2,\epsilon/2,\kappa c^2/24),\qquad
 D=\left\lceil\max(400/c,2/T)\right\rceil,\qquad
 s_0=\lceil24D/\kappa\rceil,\\
 u=\min\left(1/100,\eta/2, c/(18K),
       T/[4(B+18)],\ \kappa/[2000(1+K/c^2)]\right).
\end{gathered}
$$
Smaller positive choices of $u$ also work. Take an integer scale $g$ and a real width $w\ge0$ satisfying
$$
 g\ge \max(1/u,4[B(D+1)+1]/T),\qquad w\le ug .
$$
Designate $m$ genuine main-band labels with deadlines in $[g-w,g+w]$. Let $v$ be the number of all other labels. Assume $v\le ug$, $m\ge4v$, and $cg\le d_i\le Bg$ for **every** label, including the main band and any transferred anchors.

**Theorem.** For a globally least counterexample under these hypotheses, at least one set
$$
 \{1,3/2,3\},\qquad \{2/3,1,2\},\qquad \{1/3,1/2,1\}
$$
has at most $s_0-1$ labels at distance at least $\epsilon$ from it, where distance is measured on $d_i/g$. Moreover, if at least $s_0$ non-main labels lie within $w$ days of $\lambda g$ for one $\lambda\in\{2/3,2\}$, then the specific set $\{2/3,1,2\}$ has this bound.

For example, $c=1/5$, $B=4$, and $\epsilon=1/100$ give $\kappa=1/(1{,}200{,}000{,}000)$, $T=1/(720{,}000{,}000{,}000)$, $D=1{,}440{,}000{,}000{,}000$, and $s_0=41{,}472{,}000{,}000{,}000{,}000{,}000{,}000$. One may take $u=10^{-15}$ and $g\ge10^{40}$. The theorem permits arbitrarily many labels close to any of the three centers as $g$ grows.

## Selecting the witnesses and the anchors

For the first assertion, suppose each of the three candidates has at least $s_0$ separated labels. Genuine main labels are within $u<\epsilon$ of one, so all the witnesses are among the $v$ sparse labels. Select $s_0$ witnesses for each candidate, take their union, and call its size $n$. Thus $s_0\le n\le\min(v,3s_0)$ and at least $n/3$ of the selected labels are separated from each candidate. Transfer $n$ genuine main labels to accompany this union. The reservation set has size $Q=2n$.

For the second assertion suppose there are $s_0$ separated witnesses for $\{2/3,1,2\}$. Take $n=s_0$ witnesses, $n$ genuine main labels and $n$ secondary anchors within $w$ of $\lambda g$. These three groups are disjoint because $u<\epsilon$. Now $Q=3n$. In both constructions at least $m-n\ge3n$ genuine main labels remain for early retirements.

Write $p=\sum_{i\in X}1/d_i$ for the density of the selected reservation set $X$. Apply the [explicit price saving and grid conversion](../small_minima/fixed_minimum_decision.md#an-explicit-saving-for-separated-sparse-exceptions) with $q=n$, $B_0=B$, and $\delta=1/3$. Indeed
$$
 \frac{B(w+D+1)+6Q+1}{g}
 \le (B+18)u+\frac{B(D+1)+1}{g}\le T/2,
 \qquad n\ge24D/\kappa.
$$
The anchor error is at most $\eta$ on the grid and the witnesses remain at distance at least $\epsilon/2$ after grid conversion. For $\lambda=2/3$ the same price proof applies with its anchor at one as the reference. If every selected group had a member of deficit at most $\tau$, all their harmonic labels would lie in one template $\{1,2\}$ or $\{1,3/2,3\}$. The normalized label ratio of the second anchor would differ from $2/3$ by at most $4\eta+2400\tau<1/6$. The possible ratios have separation at least $1/6$, so its ratio must be $2/3$. It comes from the pair $1,3/2$ of the latter template. Relative to the main anchor the complete template is $\{2/3,1,2\}$, contradicting its separated witness as in the price proof. The case $\lambda=2$ uses the pair $3/2,3$ or the binary template. The price saving is thus valid in both cases.

With $P=\lceil g+w\rceil$ the integral reservations leave the first $3Q$ dates vacant. Write $I$ for the number reserved in the first $P$ days and $J$ for the greatest number in any $P$ consecutive days. The [real-day embedding](../binary_bands/off_resonance_outliers.md#choosing-and-rounding-the-reservations) gives
$$
 0\le I\le J\le3Q\le9n,\qquad
 (I+2J)/3\le gp-\kappa n/2.                         \tag{1}
$$

## Reducing to a smaller instance

Retire $r=\lfloor(J-I)/3\rfloor\le Q\le3n$ additional genuine main labels on the first $3r$ days. These dates are free and $3r\le9n\le9ug<(1-u)g$, below every retiring deadline. Delete $X$ and those $r$ labels. Tighten each remaining genuine main deadline by $J$ and each remaining non-main deadline by $KJ$. They stay positive since $J/g\le9u$ and $KJ/g\le c/2$.

A schedule for these smaller deadlines lifts to the unoccupied days in increasing order. In the first $P$ days at most $3r+I\le J$ are unavailable. Each subsequent block of at most $P$ days after the retirements loses at most $J$ dates. For a first deadline $d\le P$ this gives at most $J$ missing dates. For $P<d\le KP$, divide the initial segment after day $P$ into at most $K-1$ further such blocks. For a return, the preceding visit lies after the retirements, so every block of length at most $P$ in the return window loses at most $J$ dates. The main deadlines satisfy $d\le P$, and every non-main deadline satisfies $d\le Bg\le KP$.

It remains to verify density. Measure changes in units of $1/g$. The genuine main tightening costs at most $J/(1-u-J/g)$, since their original total density is at most one and $d-J\ge g(1-u)-J$. For the other retained labels the cost is at most
$$
   g\sum_{\rm nonmain}\frac{KJ}{d(d-KJ)}
       \le \frac{2KvJ}{c^2g}\le 2KuJ/c^2.
$$
The retirements free at least $g r/P\ge r(1-u-1/g)$ in these units. Since $u+J/g\le10u\le1/2$, the excess cost above $J-r$ is at most
$$
 J\left(2(u+J/g)+u+1/g+2Ku/c^2\right)
 \le 9(22+2K/c^2)nu\le\kappa n/4 .
$$
By (1), $J-r\le(I+2J)/3+1\le gp-\kappa n/2+1$. Removing $X$ frees $gp$. Together these estimates bound the net density increase by $(1-\kappa n/4)/g\le0$. The tightened instance has strictly fewer labels and density at most one, so global minimality supplies its schedule. Lifting it and restoring the reservations and retirements is a contradiction.

If minimality is imposed only among counterexamples satisfying $\min d_i\ge A$, the same argument applies when every retained tightened deadline is still at least $A$. For example it suffices that all retained original deadlines are at least $A+9Kv$. Without this further condition the comparison instance can leave the class used to define minimality.
