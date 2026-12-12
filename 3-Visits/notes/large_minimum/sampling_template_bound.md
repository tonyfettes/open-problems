# An absolute count outside a harmonic template by sampling tasks

Let a globally least counterexample have minimum deadline $a$. Thus every density-at-most-one instance with fewer tasks is schedulable. The [global span bound](../density_bounds/three_date_span.md) gives $a<n$ and $a\le d_i<21a$ for every label. Fix $0<\epsilon\le1/4$, and set
$$
 \nu=\epsilon/100,\qquad \tau=\min(10^{-8},\epsilon/10^5),
 \qquad \gamma=\tau/10^4,\qquad S=\lceil42/\gamma^2\rceil .
$$

**Template count.** If $a\ge(22/\nu+10)S$, there exist $G\in[a,21a]$ and one of the three sets
$$
 F=\{1/3,1/2,1\},\quad \{2/3,1,2\},\quad\text{or}\quad\{1,3/2,3\}
$$
such that at most $S-1$ tasks have $\operatorname{dist}(d_i/G,F)\ge\epsilon$. One can prescribe any $G\in[a/2,21a]$ having $S$ tasks within $\nu G$ of it. For prescribed $G$ the weaker entry condition $a\ge8S+1$ suffices. For example $\epsilon=10^{-3}$ gives $S=42\cdot10^{24}$ and $a\ge10^{32}$ suffices. The result uses no preliminary concentration estimate. Below its entry scale, the global span gives $n<7(22/\nu+10)S$. Thus this last expression bounds the exceptional count at every minimum, with the sharper $S-1$ above the stated scale.

For the existence of an anchor, cover $[a,21a]$ by at most $\lceil20/\nu\rceil+1$ intervals of length $\nu a$, using their left endpoints. Since $n>a$, some interval contains $S$ tasks. Fix such a $G$, or use the prescribed one.

## Selecting and scheduling a sample

If the count bound fails, select $S$ labels at distance at least $\epsilon$ from each of the three candidates and $S$ anchor labels. Let $X$ be their union. Witnesses for different candidates may coincide. We have $S\le |X|\le4S<n$. Let $p=\sum_{i\in X}1/d_i$, $r=p-1/a$, and $x=ra$. Then
$$
  1/\gamma^2\le |X|/21-1\le x\le4S,\qquad 0<r<1.
$$
Indeed $a\ge8S+1$ gives $p<1/2$. Mark day $t$ if $\lfloor rt\rfloor>\lfloor r(t-1)\rfloor$. Any interval of $d$ days has at least $\lfloor rd\rfloor$ marked and at least $\lfloor(1-r)d\rfloor$ unmarked dates. The same estimates include the first interval from day one.

On the unmarked dates give each task outside $X$ deadline $\lfloor(1-r)d_i\rfloor$. This is at least $(1-p)d_i$, since $d_i/a\ge1$. Their new density is at most $(1-p)/(1-p)=1$. Global minimality therefore supplies their schedule. The remaining argument schedules $X$ on the marked dates.

For $i\in X$ set
$$
 k_i=\left\lfloor (d_i/a-1)/\gamma\right\rfloor,\qquad
 E_i=\left\lfloor x(1+\gamma k_i)\right\rfloor .
$$
These conservative integer deadlines have at most $1+20/\gamma$ distinct values and
$$
 0\le rd_i-E_i\le x\gamma+1,\qquad
 E_i\ge (1-2\gamma)rd_i\ge(1-2\gamma)x>200.
$$
Let $\sigma=\sum_{i\in X}1/E_i$ and $H=\sum_{E\ {\rm distinct}}1/E$. Then $\sigma\le(1+1/x)/(1-2\gamma)\le1+5\gamma$, and $H\le22/(\gamma x)\le22\gamma$.

Suppose the sampled instance with deadlines $E_i$ is infeasible. The [quota price inequality](../anchors/quota_rounding.md#price-error-with-few-deadline-classes) gives nonnegative deficits $b_E$ for this common price distribution with
$$
 \sum_{i\in X} b_{E_i}/E_i < \sigma-1+4H/3 <35\gamma .
$$
The first inequality also holds for $\sigma>1$: it follows directly from $\sum_E(m_E+4/3)c_E>1$ and $c_E\le1/E$ in the dual. Each of the four selected groups has weight at least $S/(21x)\ge1/84$. Since $35\gamma<\tau/84$, every group contains a label of deficit at most $\tau$.

Let $*$ be such an anchor. By [harmonic stability for a common price distribution](harmonic_concentration.md#one-set-of-ratios-for-all-good-classes), the four selected deadlines have labels $t_i$ in one copy of $\{1,2\}$ or $\{1,3/2,3\}$, with $|E_i/E_*-t_i/t_*|\le1200\tau$. Also $|E_i/(rG)-d_i/G|\le4\gamma$ and $|E_* /(rG)-1|\le\nu+4\gamma$, allowing $G$ as small as $a/2$. Consequently
$$
 |d_i/G-t_i/t_*|\le 4\gamma+(1+\nu+4\gamma)1200\tau+3(\nu+4\gamma)<\epsilon .
$$
The normalized labels all belong to one of the three candidates (including the binary case). This contradicts its selected witness. Thus the sample is schedulable. Since $E_i\le\lfloor rd_i\rfloor$, its schedule lifts to marked dates. The union of the two schedules contradicts infeasibility and proves the count bound.

Global minimality is used only to schedule the complement. With minimality restricted to deadlines at least $A$, this proof also requires all complementary deadlines to remain at least $A$, and one must use the appropriate span if it exceeds $21a$.

## A single-band bound in three near-resonant branches

Here is one choice of common constants showing how the count theorem and the near-resonant calendars compose. Take $\epsilon=10^{-42}$, so $\nu=10^{-44}$, $\gamma=10^{-51}$ and $S=42\cdot10^{102}$. At the single-populated-band stage suppose $G\in[a/2,21a]$, $a\ge8S+1$, at least $S$ tasks have $|d/G-1|\le\nu$, and the number $v$ outside $|d/G-1|<\epsilon$ satisfies $v+2\le\epsilon G$. These are explicit entry hypotheses on this stage. For a template supplied by the theorem, assign the labels within $\epsilon$ of a center to that center. These intervals are disjoint. Let $q$ count the labels at the other two centers and $s$ the labels outside the template, so $v=q+s$ and $s<S$. Every deadline is at least $G/21$.

* **Slow centers $3/2,3$, every split.** Apply the [slow-pair calendar at a supplied center](../quantitative/quantitative_sparse_slow_pair.md#passing-from-a-supplied-center-to-the-count-scale) with $c_0=1/21$, hence $\eta=10^{-34}/42^2$. Its width and sparsity conditions hold since $\epsilon<\eta/100$ and $v+2\le\epsilon G$. The larger of the two slow groups contains at least $q/2$ labels. Thus $q\ge\max(100,2S/\eta)$ would schedule the instance. A failure in this branch has $v<S+\max(100,2S/\eta)<10^{142}$.
* **Fast centers $1/3,1/2$ with at least a tenth of $q$ near $1/3$.** Write $q_2,q_3$ for the respective half- and third-period counts, and $m$ for the main count. If $m+3v\le(1-\epsilon)G$, finish the other labels in $3v<G/21$ days and follow with ordinary rounds. Otherwise $m>(1-4\epsilon)G$, and ordinary density gives $m\le(1+\epsilon)G$. Hence the count scale $g=m+2q_2+3q_3$ satisfies $|g/G-1|\le4\epsilon$. The raw bands imply $|d-g|\le7\epsilon G$, $|2e-g|\le7\epsilon G$ on the half group, and $g/5\le e\le(g+7\epsilon G)/3$ on the third group. These widths and $q/g$ satisfy the [fast-pair calendar](../quantitative/quantitative_sparse_fast_pair.md) with $\delta=1/10$, $\eta=10^{-8}$. If $q\ge\max(10^{22},10^8S)$, then $s/q\le\eta$ too, and the calendar schedules the instance. Here a failure has $v<S+\max(10^{22},10^8S)<10^{112}$.
* **Mixed centers $2/3,2$, each with at least a tenth of $q$.** The [mixed-pair calendar](../quantitative/quantitative_sparse_mixed_pair.md) uses the displayed $q+s+2$ and $s<S$ bounds and gives $q<10^{125}$. Thus $v<10^{126}$.

These decimal bounds also apply to every wider fixed window at the same center. Under the same single-populated-band entry hypotheses, the [ratio-independent exception bound](ratio_independent_exception_bound.md) covers the remaining proportions. The two unresolved patterns after the direct calendars have centers $G/2,G$ or $G,2G$ plus a bounded list. Finite coverage tests for those binary calendars give a common computable $B$ for the original window. Its numerical value has not been evaluated.

## Feeding the count into the ordinary-offset bound

Let $B$ be any of the single-band bounds proved above, and keep the actual exceptional count $v\le B$. For a failing instance in these branches the simple prefix schedule forces $(1-4\epsilon)G<m\le(1+\epsilon)G$. Indeed the $3v$ prefix fits below every exceptional deadline, and ordinary density gives the upper bound. Thus $w=\max_{\rm ordinary}|d_i-m|\le5\epsilon G$, $m\ge200(1+w+3v)$ and each exceptional deadline exceeds $3v$. All ordinary tasks also satisfy $|d_i/N-1|<6\epsilon$ for $N=m+v$, since $(1-4\epsilon)G<N\le(1+2\epsilon)G$. In particular the same $B$ works for the fixed window $|d_i/N-1|\le10^{-3}$.

For $v\ge1$ the [finite-exception cap](finite_exception_cap.md#a-bound-on-the-total-faster-task-deficit) now gives $\sum_i(1-d_i/N)_+<63v\le63B$. Write $b_i$ for these deficits in decreasing order, padded by zeros. For every $L\ge1$ integral and every $z>0$, some $\ell\le 2^{\lceil126B/z\rceil}L$ satisfies $\ell b_{\ell+1}<z$. A pure ordinary band ($v=0$) is already covered by the [one-band calendar](../single_band/single_cluster_frame.md#width-proportional-to-the-number-of-tasks). The decimal bound $10^{142}$ suffices across the three branches itemized above, and the ratio-independent bound applies to all splits. This connects the explicit count to a finite choice of the next cutoff.

## Iterating the sample reduction while preserving a large minimum

The single-populated-band reduction also has a version that starts from an arbitrary infeasible instance. It bounds the count in a smaller infeasible instance reached by explicit reductions. Use the same $\epsilon,\nu,S$ as in the template count. Suppose the initial minimum is $a\ge16S+2$, the deadlines are in $[a,20a]$, and $a/2\le G_0\le20a$. Designate $m$ genuine anchors within $\nu G_0/4$ of $G_0$. Let $v_0$ count all other labels and assume
$$
 m\ge v_0+S,\qquad v_0+2\le \nu G_0/10^4.
$$
For example the deadline range holds at a one-band stage with all deadlines in $[G_0/5,4G_0]$ and even one genuine anchor. The input bounds here are on raw deadlines and counts.

**Reduction.** In at most $\lfloor v_0/S\rfloor$ steps we obtain an infeasible instance with minimum at least $0.99a$, a center $G\ge0.99G_0$, and fewer than $S$ tasks outside one of the three $\epsilon$-templates. Its main band $|d/G-1|<\epsilon$ contains all but at most $v_0$ labels. At $\epsilon=10^{-42}$ the ratio-independent single-band bound applies to this reduced instance for every split. This form does not require minimality under a constraint on the minimum deadline.

At step $j$ let $a_j$ be the current minimum. If all three candidates have $S$ separated witnesses, take a sample as above, using $S$ surviving genuine anchors, and mark at rate $r_j=p_X-1/a_j$. The proof of the sample schedule uses only the current span, anchor and scale conditions. Give each complementary label the new integer deadline $\lfloor(1-r_j)d\rfloor$. The smaller instance has density at most one and is infeasible, since any feasible schedule would lift alongside the sample. Set $G_{j+1}=(1-r_j)G_j$. All witnesses come from the original $v_0$ labels, as verified below. Each step therefore removes at least $S$ of those labels, and at most one genuine anchor per removed witness. At least $m-v_0\ge S$ genuine anchors remain.

Here are the bounds throughout the iteration. After $j$ steps put $P_j=\prod_{i<j}(1-r_i)$. A retained label of original deadline $d$ has current deadline between $P_jd-j$ and $P_jd$, and $G_j=P_jG_0$. Inductively assume each previous step started with minimum at least $a/2$ and valid anchors. The total number of selected labels so far is at most $2v_0$, so
$$
 \sum_{i<j} r_i\le 4v_0/a,\qquad
 P_j\ge1-4v_0/a,\qquad j\le v_0/S.
$$
Since $G_0\le20a$ and $v_0+2\le\nu G_0/10^4$, these imply $P_j\ge0.99$ and $P_ja-j\ge0.99a$. The maximum-to-minimum ratio is at most $20P_ja/(P_ja-j)\le21$. At least one genuine anchor survives, and its deadline is at most $(1+\nu/4)G_j$; also $G_j\le20a\le21a_j$. Thus $a_j/2\le G_j\le21a_j$ and $a_j\ge8S+1$. Every genuine anchor deviates from $G_j$ by at most $\nu G_j/4+j<\nu G_j$. This proves the induction, including disjointness of anchors and separated witnesses. The process stops by the claimed bound. At termination $v_0+2\le\epsilon G_j$, as required in the calendar estimates. If the original lower cutoff was $A$, the entire reduction preserves it whenever $0.99a\ge A$.
