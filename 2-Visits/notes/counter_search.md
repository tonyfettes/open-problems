# The density-one theorem at multiplicity at most two

**Theorem.** Let $d_1\le\cdots\le d_n$ be positive integers, with each value occurring at most twice. If $\rho=\sum_i 1/d_i\le1$, ordered canonical matching gives a complete 2-Visits schedule for any number of distinct deadlines and any number of tasks.

Deciding 2-Visits for general inputs of multiplicity two is already strongly NP-complete. Under this restriction, inputs of density at most 1 admit schedules that can be generated in linear time after sorting. We use the paper's ordered matching construction, whose published guarantee for arbitrary multiplicity is $\sqrt2-1/2$. [ICALP 2026, Section 3 and Lemmas 42 and 43](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## Extracting two prefixes from a failed matching

Compute $p_i=\min(d_i,p_{i+1}-1)$ backward from $p_{n+1}=2n+1$ and list the remaining $n$ dates in ascending order as $t_1,\dots,t_n$. The density bound gives $d_i\ge i$, hence $p_i\ge i$. Place the two visits on $p_i,t_i$. When $t_i\le p_i$, both occur within deadline $d_i$. The only possible failure is $t_i>p_i+d_i$ for some index.

Fix such an index $i$ and set $r=d_i$, $h=p_i-i$, and $u=p_i+r$. Let $k$ count the reserved days no later than $u$. Since $u<t_i$, there are at most $i-1$ slots by $u$. Hence

$$
0\le h\le i-1,\qquad k\ge u-i+1=r+h+1>i,\qquad p_k-k\le i-1 .
$$

where $h$ is exactly the number of slots by $p_i$. For any $j$ the backward recurrence expands to

$$
p_j-j=\min\bigl(n,\ \min_{s\ge j}(d_s-s)\bigr).
$$

Thus some $m\ge i$ satisfies $d_m=m+h$ and some $\ell\ge k$ satisfies $d_\ell=\ell+p_k-k\le\ell+i-1$. Both minima are strictly below $n$. The two witnesses $m,\ell$ may occur in either order.

## Constraints on both prefixes from the multiplicity bound

For $z$ positive integers bounded above by $M$, each occurring at most twice, the arithmetic mean is at most $M-(z-2)/4$. In descending order, the $j$-th entry lies a distance of at least $\lfloor(j-1)/2\rfloor$ below $M$. These distances sum to at least $z(z-2)/4$.

Applying this estimate and the harmonic mean inequality to the first $m$ terms gives

$$
1\ge\rho\ge\frac{m}{m+h-(m-2)/4},
\qquad m\le4h+2.
$$

Thus $r\le d_m=m+h\le5h+2$, giving $\ell\ge k\ge r+h+1\ge(6r+3)/5$.

Apply the same mean inequality separately to the first $i$ terms and to terms $i+1$ through $\ell$. The upper bounds for these groups are $r$ and $\ell+i-1$, respectively, so

$$
\rho\ge\frac{4i}{4r-i+2}+\frac{4(\ell-i)}{3\ell+5i-2}
\ge\frac{4i}{4r-i+2}+\frac{4(6r+3-5i)}{18r+25i-1}.
$$

The last step uses the fact that the second term increases with $\ell$. Subtract 1 from the right-hand side and multiply by both positive denominators to obtain

$$
24r^2+(64-114i)r+145i^2-107i+26 .
$$

As a quadratic in $r$, this has positive leading coefficient and discriminant $-924i^2-4320i+1600<0$. Hence $\rho>1$, contrary to the hypothesis. All ordered pairs are valid, proving the theorem.

## Bounding a counterexample search with a fixed number of copies beyond two

For a general instance, denote the multiplicity of deadline $d$ by $m_d$ and set

$$
e=\sum_d(m_d-2)_+,\qquad c=2(e+1).
$$

**Finite reduction.** Every unschedulable instance of density at most 1 has an unschedulable prefix with fewer than $1289c$ tasks. Neither density nor excess multiplicity can increase on taking a prefix. Thus for any given excess multiplicity budget the density-one conjecture can be decided by finite search.

Again take any row $i$ at which ordered matching fails, using $r,h,m,k,\ell$ as above. Any $z$ deadlines bounded above by $M$ have mean at most $M-(z-c)/4$. First remove at most $e$ terms so that each deadline occurs at most twice. For $z\ge e$, at least $z-e$ terms remain, and their distances below $M$ sum to at least $(z-e)(z-e-2)/4\ge z(z-c)/4$ whenever the latter is positive. If $z(z-c)\le0$, the simple upper bound $M$ on the mean suffices.

First, applying $\rho\le1$ to the mean of the first $m$ terms gives $m\le 4h+c$. Thus $r\le5h+c$ and $\ell\ge(6r+5-c)/5$. Similarly, the bound $d_\ell\le\ell+i-1$ for the first $\ell$ terms gives $\ell\le4(i-1)+c$.

Next, if $r\ge32c$, again split the first $\ell$ terms into two groups of sizes $i,\ell-i$ to obtain

$$
1\ge \rho \ge \frac{4i}{4r-i+c}+\frac{4(\ell-i)}{3\ell+5i+c-4}
\ge \frac{4i}{4r-i+c}+\frac{4(6r+5-c-5i)}{18r+25i+2c-5}.
$$

The last term follows by monotonicity and the lower bound on $\ell$. After subtracting 1, the numerator on the right is

$$
Q=24r^2-114ri+145i^2+(100-18c)r-(31c+45)i+25c-6c^2 .
$$

Completing the square in the first three terms gives a lower bound of $(231/145)r^2$. Using $i\le r$ then gives $Q\ge (231/145)r^2-49cr-6c^2$. For $r\ge32c$ the right-hand side is positive, a contradiction. Hence every bad row satisfies $i\le r<32c$. Its cut point satisfies $\ell<129c$ and $d_\ell\le\ell+i-1<161c$.

Now take the last bad row $i$ and its associated cut point $\ell$. By construction $p_\ell=d_\ell$, so in any feasible canonical matching the first $\ell$ tasks must occupy precisely the first $\ell$ reserved days. Their matched slots are all at most $U=2d_\ell$. Set $B=4U+c<1289c$.

When $n>B$, retain only the first $B$ tasks. The recomputed reserved days agree with the original ones throughout $[1,U]$. Indeed, if $p_j\le U$, its minimum must be attained by some $s\ge j$ with $d_s=s+p_j-j$. Applying the density bound again to the mean of the first $s$ terms gives $s\le4(p_j-j)+c\le B$, so this witness survives. The terminal terms $B+j,n+j$ of both formulas exceed $U$. If $p_j>U$, removing terms from the minimum likewise cannot produce a new reserved day in $[1,U]$. Rows with $j>B$ cannot affect this interval either, by $p_j\ge j$.

Suppose the truncated instance has a schedule. Its first $\ell$ tasks must still use the first $\ell$ rows, matched to $\ell$ slots in $[1,U]$. Those slots also exist in the original instance. In increasing order of the slots used, replace them by the original first $\ell$ slots. Each can only move earlier, so every row remains valid. In the original instance, pair the $\ell+1$-th task through the last task in order. All these pairs are valid since they lie beyond the last bad row. This schedules the original instance, proving that truncation preserves unschedulability. If $n\le B$, the original instance itself satisfies the task bound.

Finally, take a counterexample of minimum task count within the given excess multiplicity budget. The reduction bounds its task count by $n<2578(e+1)$. Its largest deadline must be less than $2n-1$, since otherwise that task could be removed and placed on the last two days after scheduling the rest. Both the task count and all deadlines are now explicitly bounded.

## Reserving evenly spaced dates for one high-multiplicity class

Suppose deadline $D$ has $m$ tasks, and the other tasks have pairwise distinct integer deadlines $d_i$. Set $\lambda=1-m/D$. If $\rho\le1$, $\lambda\ge1/2$, and each other deadline satisfies $\lambda d_i\ge160$, then the whole instance is schedulable. This permits arbitrarily large $m$.

Schedule the other tasks first. Set $v_i=\lambda d_i$ and compress their deadlines to $s_i=\lfloor v_i\rfloor$. We have $\sum_i1/v_i\le1$, and distinct $v_i$ differ by at least $1/2$. Among $z$ tasks with compressed deadlines at most $M$, the largest $v_i$ is less than $M+1$, and successive values decrease by at least $1/2$, so the mean of these real numbers is at most $M+1-(z-1)/4=M-(z-5)/4$. In the preceding derivation of $r<32c$ from a bad ordered row, every use of the upper bound $M$ compares integer deadlines. The mean estimate is used only for a lower bound on density. Bound $s_i$ by the integer upper bound, estimate the mean of $v_i$, and take $c=5$. The same argument implies that a bad row must satisfy $r=s_i<160$. Furthermore, $\sum_i1/v_i\le1$ guarantees $v_i\ge i$, so integrality gives $s_i\ge i$ and all canonical reserved days remain positive. Since the smallest compressed deadline is at least 160, ordered matching schedules all these tasks.

Place the visit on compressed day $j$ back on actual day $\lceil j/\lambda\rceil$. Two visits at most $s_i$ compressed days apart are at most $\lceil s_i/\lambda\rceil\le d_i$ actual days apart, and the first visit satisfies the same bound. This evenly spaced sequence contains exactly $D-m$ terms per aligned block of length $D$, with positions shifted by $D$ from block to block. Use the first two periods of its complement to serve the $m$ tasks of deadline $D$ in the same order. Every first visit occurs within the first $D$ days and the two visits are exactly $D$ days apart. Merge both parts and remove idle days.
