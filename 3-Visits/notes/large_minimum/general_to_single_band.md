# An effective reduction from arbitrary counterexamples to the single-band entry

Let the input be an infeasible three-visit instance with integer minimum deadline $a_{\rm in}$ and reciprocal density at most one. There is a computable integer $A_{\rm ent}$ such that, if $a_{\rm in}\ge A_{\rm ent}$, one can produce an infeasible instance of density at most one with minimum $a'\ge 0.99a_{\rm in}$ at the **original** [single-populated-band entry](sampling_template_bound.md#a-single-band-bound-in-three-near-resonant-branches). In particular the same [uniform bound $B$](ratio_independent_exception_bound.md) applies to this output. If $N$ is its task count, fewer than $B$ tasks lie outside $|d_i/N-1|\le10^{-3}$. The input itself need not have bounded span or a designated anchor.

One choice is
$$
                       A_{\rm ent}=10^{400000}(T+2)^{180}.                \tag{1}
$$
The integer $T$ is the stopping depth of the populated-binary coverage test specified below. Each depth is decidable by [real quantifier elimination](https://arxiv.org/abs/1201.3731) using only the fixed rational constants in this note. Its termination is proved, and its value has not been evaluated.

## Concentration and the two possible populations

Apply the [restricted minimization and quantitative band reduction](../quantitative/quantitative_band_entry.md) with cutoff $a_{\rm in}$. Write $a\ge a_{\rm in}$ for the minimum of the resulting representative. The search for the representative is finite given the input task count. The prefix estimates and concentration give $n<6.37a$ and $d_{\max}<19.11a$. In particular the required span for the original sampling theorem is available even when minimality was restricted to deadlines at least $a_{\rm in}$.

Use $z=10^{-800}$. The explicit concentration estimate gives original band width plus exceptional count plus one at most $za$ whenever $a\ge10^{3252}$, by (2) of the cited reduction. Dispatch the three-center case $2g,3g,6g$ by its outer counts. If this leaves the pair $2g,3g$, its nine-row schedule applies once both populations reach $10^7$ times the new width plus count plus one. Otherwise at most $3\cdot10^{10}za$ labels remain outside a single designated band. A binary pair with one population at most $10^{-50}a$ likewise leaves a single designated band. In these cases the cited reduction verifies the hypotheses of the original one-band sample iteration, which gives the asserted output with minimum at least $0.99a$.

It remains to exclude the following alternative for the representative, regardless of the number of genuinely exceptional tasks. For a scale $a/3<g\le20a$, there are two designated bands at $g,2g$ with common radius $w\le za$, counts at least $\kappa g$ each, and $q_0<2001za$ further tasks, where $\kappa=10^{-52}$. We use the large threshold only to exclude this alternative.

## Sampling with an anchor at each binary center

Set
$$
 \theta=10^{-700},\qquad \nu_\theta=\theta/100,\qquad
 \gamma_\theta=\theta/10^9,\qquad S_\theta=42/\gamma_\theta^2<10^{1420}.
$$
We reduce to fewer than $S_\theta$ labels outside the three open bands of radius $\theta g'$ about $2g'/3,g',2g'$. Both original populations survive and at most $q_0$ tasks in total can belong to the $2g'/3$ band or lie outside the three bands.

Start with $g_0'=g$. If the current center is $g_j'$ and there are at least $S_\theta$ witnesses outside the three bands, take exactly $S_\theta$ such witnesses and $S_\theta$ surviving original anchors from **each** of the $g,2g$ populations. Write $X$ for the $3S_\theta$ chosen labels, $a_j$ for the current minimum, and $p=\sum_X 1/d_i$. The marked-date sample theorem at center $g_j'$ and tolerance $\theta$ gives a schedule for $X$ on dates marked by the increments of $\lfloor rt\rfloor$, where $r=p-1/a_j$. Indeed the original short anchors are within $\nu_\theta g_j'$ of $g_j'$. The long anchors near $2g_j'$ serve as separated witnesses for both candidates $\{1/3,1/2,1\}$ and $\{1,3/2,3\}$, and the third group supplies witnesses against $\{2/3,1,2\}$. The sampling proof permits overlap between the witness groups. Its bounds require span at most $21$, $g_j'\in[a_j/2,21a_j]$ and $a_j\ge8S_\theta+1$. [Sample schedule and lifting inequalities](sampling_template_bound.md#selecting-and-scheduling-a-sample)

Replace each complementary deadline by $\lfloor(1-r)d_i\rfloor$, and put $g_{j+1}'=(1-r)g_j'$. These deadlines are at least $(1-p)d_i$ and have total reciprocal density at most one. A schedule for them would lift on the unmarked dates alongside the marked sample, so the complementary instance is infeasible. This implication does not invoke minimality of a new instance.

Here is the induction that keeps the entry valid. With $P_j$ the product of the previous $1-r$, a surviving original deadline $d$ now lies between $P_jd-j$ and $P_jd$, and $g_j'=P_jg$. As long as anchors stay in their bands, all separated witnesses are from the original $q_0$. Prior steps therefore have removed at most $3q_0$ labels, with $j\le q_0/S_\theta$. As long as each prior minimum is at least $a/2$, the sum of the prior rates is at most $6q_0/a$ and
$$
 P_j\ge1-6q_0/a,\qquad P_j a-j\ge0.99a,\qquad
 \frac{P_j19.11a}{P_j a-j}<20 .
$$
Each true anchor at either center has absolute error at most $w+j<\nu_\theta g_j'/4$, by $q_0<2001za$ and $g>a/3$. Each type has lost at most $q_0$ anchors, so at least $\kappa g-q_0\ge\kappa g/2>S_\theta$ of each survive. One short anchor gives $g_j'\ge a_j/2$, and $g_j'\le20a\le21a_j$. The initial bounds and these estimates prove the induction, including the positive rate and the lower bound on $a_j$ at each step. The procedure stops after at most $\lfloor q_0/S_\theta\rfloor$ removals of samples.

Denote the final center by $g'$. Then $.99g\le g'\le g$. Assign every label strictly inside one of the disjoint final bands to its center. Write $f$ for the $2g'/3$ count and $s$ for the count outside all three. We have $s<S_\theta$, $f+s\le q_0$, and the $g',2g'$ counts are each at least $\kappa g'/2$. Every remaining deadline is between $.99a$ and $19.11a$.

## An absolute bound on the third population

Use the [three-band calendar with two populated binary groups](../quantitative/quantitative_populated_thirds.md) at scale $g'$ with
$$
 c=1/50,\quad \beta=5\cdot10^{-54},\quad
 d=\min(1/4,\beta/5,c)=10^{-54},\quad u=(d/10^{12})^{10}=10^{-660}.
$$
Every deadline exceeds $cg'$. The actual radius $w'=\theta g'$ and the total sparse count satisfy $w'+f+s+2\le ug'$ from the preceding bounds. The width was chosen before using the sample's bound on $s$. For $D=\lceil100(s+1)/c\rceil$ and $k=\lceil10^8(D+1)/d^2\rceil$ the calendar works if $f\ge(10^8/d)^4(k+1)$. Here $D<10^{1424}$, $k<10^{1541}$, and this last threshold is below $10^{1790}$. Thus failure leaves fewer than
$$
                             R=10^{1800}
$$
labels outside the binary pair. This step bounds an integer count even if the population near $2g'/3$ grows very slowly with the input size.

## Passing from a bounded count to a bounded profile

Set the $l=f+s<R$ labels aside. Write $m,b$ for the two remaining counts, $h=m+\lfloor b/2\rfloor$, and $H=2m+b$. If $3l+m+\lceil b/2\rceil\le g'-w'$, finish the $l$ triples first and use fixed binary residues for the others. Their first dates absorb the prefix, and $3l<.99a$. Otherwise density of the binary labels and this failed residue test give
$$
                 g'-w'-3l-1<h+\tfrac12(b\bmod 2)\le g'+w'.
$$
The integer $W=\lceil3w'+9l+12\rceil$ bounds both native offsets after subtracting $3l$ days. The size in (1) already exceeds $10^{3252}$, hence $9l+13\le\theta g'$, $h>.98g'$, and $W/h<5\theta<d^4/10^{18}$. Both $m,\lfloor b/2\rfloor$ exceed $dh$ by the surviving population bounds.

Apply the [additive shortening and finite cap lemma](../quantitative/quantitative_populated_sources.md#a-bounded-arbitrary-list-gives-a-finite-cap). If either true type has at least $20k_*$ tasks at least $40k_*$ days above its native count center, for $k_*=\lceil10^8(3l+1)/d^2\rceil$, the native instance tolerates shortening all deadlines by $3l$, and the prefix of exceptional triples finishes a schedule. In failure take $L_0=100k_*+2l+4<10^{1920}$. Give each exceptional label either native type, retaining the original native types, and write $t_i\in\{1,2\}$ for the assignments and $g_*=\sum_i1/t_i$. This changes the binary short-period center by at most $l+1$. In particular $.98g'<g_*<1.02g'$, $g_*>a/4$, and $1/50\le d_i/g_*\le100$ for all tasks. The cap lemma and the reciprocal tangent give
$$
 \#\{i:d_i>t_i g_*+C\}\le C,\qquad \sum_i|d_i/g_*-t_i|\le C,
                    \qquad C=10^{1930}.                               \tag{2}
$$
Indeed $(1+2\cdot100/(1/50))(2+100)L_0<C$. Every assigned type still has at least $20d g_*$ labels.

## The stopping depth and the scale in (1)

The [bounded-depth binary research route](explicit_binary_cutoff.md) also applies to this populated-binary coverage test, with its fixed cap and population fraction. The [interface audit](explicit_cutoff_audit.md) checks the alternative conditional on the existing finite-profile and quantitative lifting theorems; the proof below remains the reference result.

Use exactly the universal [populated-binary coverage test](ratio_independent_exception_bound.md#a-uniform-bound-at-the-original-entry) with $c_*=1/50$, $R_*=100$, $d=10^{-54}$ and $C=10^{1930}$. Thus $D_0=100(C+1)$ and $K=100(D_0+C+1)$. In increasing order of depth $t\ge100$, test all admissible ordered lists of $t+1$ normalized deviations by quantifier elimination over the reals. For a chosen head of at most $t$ labels, the first alternative requires gain above the entire length of the delayed intervals, and width proportional to the reciprocal of the head length. The stationary alternative checks the empty or all-early placement or a second placement saving one placeholder. The exact inequalities, retagging choices and integer charge-change test are the ones in the linked construction. Define $T$ as the first successful depth. This is a single invocation of the populated-binary test with new parameters. For each fixed $C,d$, finite profiles have strict certificates, and infinite summable profiles have a head with width small enough to fit the separated visit dates. Compactness gives a finite cover, with no choice depending on the input counterexample. In particular (1) can be specified without first evaluating the earlier $B$.

Here is the quantitative lifting check for the new parameters. Let
$$
 U=10(T+1),\qquad P_m=\max(100,K,1/d,T),\qquad
 \rho_m=\left(\frac{d}{10^8 U T(K+T+10)}\right)^8 .
$$
Besides (2) and the span bounds, the lifting proof requires enough genuine labels of both types and enough days to absorb integer and deadline errors. Each type initially has at least $20d g_*$ labels. Removing or reassigning at most $T$ leaves both the true short count and the halved long count above $d h'$ at the new row length $h'$, where $|h'-g_*|\le D_0+2$. A sufficient scale for this comparison and all the lifting inequalities is
$$
 g_*\ \ge\ M=\left\lceil10^{16}
 (2+d^{-1}+C+D_0+K+100+50+U+P_m^{30}+\rho_m^{-1})^6\right\rceil .     \tag{3}
$$
Indeed $T<d g_*$ there. The earlier proof uses its sparse cutoff $A_*$ only to guarantee these population and scale bounds before calling the populated-binary test. Formula (3) supplies its scale bound with $d^{-1}$ in that term, while the populations here were retained directly by sampling. All the other bounds and tests are identical, including the comparison of the true gain with the gain on the clipped profile.

To verify (1), $K<10^{1936}$, $P_m\le10^{1936}(T+2)$ and $\rho_m^{-1}\le10^{16000}(T+2)^{24}$. Thus $4M<10^{400000}(T+2)^{180}$, and $g_*>a/4$ implies (3). The populated-binary calendar now schedules the sampled complement. This contradicts its infeasibility, so only the single-band branches of the concentration reduction can occur.

Consequently the output of the original one-band iteration has center $G\in[a'/2,21a']$, at least $S=42\cdot10^{102}$ genuine anchors at relative distance at most $10^{-44}$ from $G$, fewer than $S$ labels outside one of its $10^{-42}$-templates, and $v+2\le10^{-42}G$ for the count outside the main band. It retains density at most one and minimum at least $0.99a_{\rm in}$. The one-window bound gives $v<B$ and the subsequent normalized deficit sum is at most $63B$. To retain any prescribed output minimum $A$ it suffices to start at $\max(A_{\rm ent},\lceil100A/99\rceil)$. Taking $A=U(B)$, the uniform scheduling threshold of the terminating single-band coverage search, gives $a_0\le\max\{A_{\rm ent},\lceil100U(B)/99\rceil\}$. The resulting upper bound has not been evaluated numerically. [Single-band coverage and global cutoff](computable_large_minimum.md)
