# Mixed deadlines: round tails and multi-column exchanges

[Common deadlines](README.md) · [Adaptive middle row](mixed_middle_row.md) · [Paths of pairs](slow_pairs.md) · [Constructor and replay](../../scripts/common_deadline/check_mixed_exchange.py)

This note extends the adaptive middle-row construction, at commit
`5ed9e71ac95bcc6920947a105ee8e36305e13731`, in three ways. Round-suffix
peeling is stronger than appending consecutive triples. The six-date
exchange test is exact for a specified restricted template. Two-column
blocks give new analytic sufficient conditions with arbitrary short
exceptional deficits. Finally, a scaled obstruction proves that even
one-donor exchanges at arbitrary cuts and tail permutations do not
complete the mixed-deadline argument.

Throughout, $D$ is the minimum deadline, $M=D-r$ labels have deadline
$D$, $D\ge7r$, $r>0$, and $D<e_1\le\cdots\le e_k$ are the exceptions.
Unless stated otherwise, $\sum_i D/e_i\le r$ and at most $r$ exceptions
are strictly below $2D$. The full mixed case remains open.

## 1. Round-suffix peeling

**Lemma.** Set $n=M+k$. For $1\le l\le k$, suppose
$$
 e_{k-l+j}\ge3(n-l)+j\quad(1\le j\le l),\qquad e_{k-l+1}\ge l. \tag{1}
$$
If the prefix instance is schedulable, so is the original instance.

Use a compact prefix calendar (closing idle days never increases a
wait). Append three identical rounds of the $l$ removed labels in
increasing deadline order. Their first dates are exactly $3(n-l)+j$;
the remaining gaps are $l$. Density is preserved under deletion. This
proves the lemma, including when the prefix has no exceptions.

For retained exception count $t=k-l$, the first inequality is equivalent
to $3M+2t\le\min_{i>t}(e_i-i)$ with one-based indexing. A backward
suffix-minimum scan finds the smallest admissible $t$ in linear time;
repeat until no more labels can be removed. Restore the removed blocks
in reverse order. The rule with $l=1$ is the previous appendable-triple
rule. At $(D,r)=(28,4)$, the list $(44,44,45,45,96^5)$ has no appendable
triple, but all five long labels can be peeled by (1), leaving $D$
labels schedulable in three rounds. Thus the improvement is strict.

## 2. Six-date exchange on the compressed calendar

Suppose the retained count is $k>2r$. Put $m=k-2r$, $W=2m$, $H=3D+W$.
Remove the first $r$ exceptions as middle labels. Compress the others
to deadlines $e_i-D\ge D$. Identity (2) in
[the adaptive middle row](mixed_middle_row.md#1-compression-and-order)
proves the two-visit instance has density at most one. Use the same
proportional-block constructor and the same rank matching of common
first and second dates. The early-reservation lemma and tail bounds in
that note still apply. In particular the unmodified outer labels are
valid at any cut $C\in[0,D]$.

Fix a cut $C$ and the sorted middle and outer tail orders. A middle
label of rank $j\in[1,r]$ with insertion column $x$ owns
$$ (C+x,H+j,H+k+j). $$
An outer label of rank $o\in[r+1,k]$ owns its two expanded base dates
$A_o,B_o$ and tail date $H+o$. An exchange pairs one middle label and
one outer label and redistributes their six dates into two triples.
The two triples must meet the actual deadlines, not the compressed ones.
In particular the middle label may take an additional base date, or
both, and the outer label may instead take an inserted or tail date.
No other label is affected. The insertion date need not remain with
the middle label.

For each of the $\binom63=20$ partitions, sort the six symbolic dates.
The order does not depend on $x\in[1,D]$: expanded old dates lie either
before or after the inserted row, and all tail dates follow it. Each
successive wait (starting at day zero) has the form $a+bx$ with
$b\in\{-1,0,1\}$. For deadline $d$, the exact legal interval is the
intersection of $[1,D]$ and
$$
 \begin{cases}
 [1-a,d-a] & b=1,\\
 [a-d,a-1] & b=-1,\\
 [1,D] & b=0\text{ and }1\le a\le d,\\
 \varnothing & \text{otherwise}.
 \end{cases} \tag{2}
$$
Apply this to both triples. Discard empty intervals. Intervals contained
in another option with the same donor can be discarded, retaining a
partition for each surviving interval.

**Exchange lemma.** For this fixed compressed calendar, cut and tail
order, the disjoint-pair template is feasible if and only if one can
choose for each middle label either its original legal interval or an
exchange option from (2), using each outer donor at most once, so that
these intervals and the common intervals (13) of the adaptive note
have distinct integer representatives in $[1,D]$.

Necessity follows by recording the actual donor, partition and column
of each label. For sufficiency, assign the representatives, assemble the
ordinary expanded calendar, and relabel the selected six-date sets.
These sets are disjoint because each middle label and each donor is
used at most once. Every exchange satisfies (2), every common label
satisfies (13), and every untouched outer or middle label satisfies
its original constraints. The compact calendar contains every label
exactly three times. This proves the lemma.

For $r<k\le2r$, there is a related fixed-column template. Assign every
middle label a distinct column $x$ of three rows of width $D$. Each
outer label must be paired with exactly one middle label. The pair
owns $(x,D+x,2D+x,H+j,H+o,H+k+j)$, now $H=3D$. Use the same 20 partitions
and (2). An unpaired middle label uses its entire column; its two
unused padded tail dates are deleted, closing gaps. The common labels
use the remaining columns. The same exact matching test applies,
with the additional requirement that every outer label is used once.

The search enumerates middle options, using the exact interval EDF
matching from the adaptive note to prune partial choices, and prohibits
repeated donors. Exhaustion is a negative result only for the specified
pair template. A recursion-node limit is reported separately and is
never counted as an exclusion. This is not a polynomial-time claim
about the donor-selection step.

## 3. Two-column blocks with three or four labels

This section is an analytic sufficient condition, independent of the
compression algorithm and of density. Assume only $D\ge7r$, $D$ is
minimum, and $k=r+t$ with $1\le t\le r$. Choose nonnegative integers
$g,h$ such that
$$
 g+2h=t,\qquad a=g+h,\qquad 2a\le r. \tag{3}
$$
The first $r$ exceptions are middle labels. Use $a$ blocks of two
columns, the first $g$ blocks with three labels and the last $h$ with
four labels. Define the increasing list of outer column indices
$$
 (p_1,\ldots,p_t)=(1,3,\ldots,2g-1,\ 2g+1,2g+2,\ldots,2a).
$$
Empty portions are omitted.

**Theorem.** The following rank inequalities suffice:
$$
\begin{aligned}
 e_{r-a+j}&\ge D+2j &&(1\le j\le g),\\
 e_{r-a+j}&\ge\max(D+2j,2D-j) &&(g<j\le a),\\
 e_{r+i}&\ge2D+p_i &&(1\le i\le t). \tag{4}
\end{aligned}
$$
There is no lower bound on the first $r-a$ exceptional deadlines
beyond the minimum $D$.

**Construction.** Write $H=3D$. In block $j$ put $x=2j-1,y=2j$.
The shortest $a$ middle labels take the first role, the largest $a$
take the second role, in order. Their dates are

| Role | Three-label block ($j\le g$) | Four-label block ($j>g$) |
|---|---|---|
| Exception $j$ | $x,y,D+x$ | $x,y,D+x$ |
| Exception $r-a+j$ | $D+y,2D+y,H+j$ | $D+y,H+j,H+a+t+j-g$ |

The outer label of rank $r+i$ receives
$$ (2D+p_i,\ H+a+i,\ H+a+t+h+i). $$
These dates partition the first $2a$ columns and the tail: in a
three-label block the outer starts at row-three column $x$, and in a
four-label block both row-three columns are used by outer labels.
The first $a$ tail dates belong to the second roles; then come the
$t$ outer second visits, the $h$ four-label second-role third visits,
and the $t$ outer third visits. Their total is $a+2t+h=3t$.
The other $r-2a$ middle labels and the $M$ common labels use the
remaining columns for fixed triples.

The first role has all waits at most $D$. The first wait of the second
role is $D+2j$. In a three-label block its gaps are $D$ and $D-j$.
In a four-label block the first return gap is $2D-j$, and the final
gap is $a+t-g=t+h\le2r<D$. An outer label starts by its deadline
by (4); its next gap is at most $D+a+t\le2D$, and its final gap is
$t+h<D$. Thus every wait is legal. The length is $3D+3t=3(M+k)$.
$\square$

Taking $h=0$ gives the simpler three-label condition
$1\le t\le r/2$, $e_{r-t+j}\ge D+2j$, $e_{r+j}\ge2D+2j-1$.
Taking $h=\lfloor t/2\rfloor$, $g=t\bmod2$ gives another useful
corollary: if $2\lceil t/2\rceil\le r$, at most
$r-\lceil t/2\rceil$ exceptions are strictly below $2D$, and all
outer deadlines are at least $2D+2\lceil t/2\rceil$, then (4) holds.
The short exceptional deadlines in this corollary can be arbitrarily
close to $D$.

### An infinite obstruction to single-column pairs

For any integer $u\ge1$, set $D=14u$, $r=2u$ and take $u$ copies of
each of $15u,21u,35u$. The density is exactly one:
$$ \frac{12}{14}+\frac1{15}+\frac1{21}+\frac1{35}=1. $$
There is no round suffix satisfying (1): if only long labels are
removed, the first restored date is at least $3D+1>35u$; if a short
label is removed, its first restored date is at least $36u+1>21u$.
The one-middle-visit template fails since $2(15u)<3D$.

Even the independent single-column pair template fails for any pairing,
column placement or tail permutation. A paired short deadline is at
most $3D/2$ and its paired long deadline is $5D/2$. The short's first
two dates must occur by $3D$, and the long's first by $5D/2<3D$.
Thus the short occupies two adjacent row dates in their single column,
and the long occupies the third row date. If the short uses rows one
and two, the long's row-three first forces $x\le D/2$, so the short's
third wait (to the tail) exceeds $3D/2$. If the short uses rows two
and three, its first forces $x\le D/2$, so the long's first return
wait (to the tail) exceeds $5D/2$. Both are contradictions.

In contrast, (3)–(4) hold with $g=u,h=0$. At $u=1$ the three
exception triples are $(1,2,15),(16,30,43),(29,44,45)$; the common
labels occupy columns 3 through 14. This family requires going beyond
independent single-column pairs, though no common label needs to move.
A four-label scale family satisfying (4) is $D=14u,r=2u$ with $u$
copies each of $15u,37u$ and $2u$ copies of $41u$ ($h=u,g=0$).
Its density is $6/7+1/15+1/37+2/41<1$.

## 4. A scaled obstruction to disjoint one-donor exchanges for $k>2r$

Set $D=37u,r=4u,k=9u$ and take $u$ copies of each of
$$ (52u,73u,73u,73u,74u,110u,116u,120u,122u),\qquad u\ge1. $$
The common multiplicity is $33u$. The density is independent of $u$
and equals $81989509171/81991664040<1$ (about $0.9999737184$).
There are exactly $r$ short exceptions. No round suffix can be peeled.
Indeed the longest deadline forces retained count $t\le7u$ via (1).
For $t<5u$ the next deadline is at most $74u<99u+1$; for
$5u\le t<6u$ it is $110u<114u+1$; for $6u\le t<7u$ it is
$116u<117u+1$; at $t=7u$ it is $120u<120u+1$. These violate the
first-date condition $e_{t+1}\ge3(M+t)+1$.

**Proposition.** With the upstream proportional-block compressed
calendar and any cut $0\le C\le D$, no disjoint one-donor exchange
can schedule this family, even allowing arbitrary middle and outer
tail orders within dates after $H=113u$.

The compressed instance has $38u$ labels. Its outer deadlines are
$37u,73u,79u,83u,85u$, with multiplicity $u$ each. The deletion
rule of the two-visit solver removes the four larger groups, since
$85u\ge76u-1$, $83u\ge74u-1$, $79u\ge72u-1$, and $73u\ge70u-1$,
and the threshold decreases during each group's removal.
They occupy the last $8u$ compressed dates, starting at $68u+1$.
The remaining $34u$ equal-deadline labels have canonical reservations
$3u+1,\ldots,37u$ and partners in the complementary slots in order.
Common labels precede the equal-deadline outer group, so the outer
pairs are exactly
$$ (36u+i,67u+i),\quad 1\le i\le u. $$
After insertion, each of these second dates is at least $104u+1$;
all dates of other outer labels are at least $105u+1$, independently
of cut. The earliest tail date is $113u+1$.

A middle label of deadline $52u$ needs two dates by $104u$.
Its original inserted visit alone cannot suffice. With one donor the
only possible additional date by $104u$ is the first date of a
$74u$ outer label. But using that date and the inserted date for
the short label leaves its donor with no date by $74u$ (the donor's
second date is at least $104u+1$, and its other available dates
are in the tail). Contradiction. This excludes every donor and
partition even if tail orders are arbitrary. $\square$

This is not an infeasible instance. At $u=1$, use common columns
5 through 37 and the following exception triples in the displayed
deadline order:

| Deadline | Dates |
|---:|---|
| 52 | 40, 76, 126 |
| 73 | 39, 77, 115 |
| 73 | 4, 75, 118 |
| 73 | 41, 113, 119 |
| 74 | 38, 112, 116 |
| 110 | 78, 114, 123 |
| 116 | 1, 3, 117 |
| 120 | 120, 121, 125 |
| 122 | 2, 122, 124 |

The certificate was found by an independent exact triple-cover MILP
on the free dates of fixed columns 1 through 4 and the compact tail.
The replay does not require a MILP solver. For any $u$, replace every
original date by a block of $u$ dates serving the $u$ copies of its
label in the same order. A first wait is at most $u$ times the original
first wait, and each return gap is exactly $u$ times the original gap.
This supplies a valid full schedule for every scale.

The obstruction identifies the missing operation: a middle label
may need a date from an early outer label whose remaining date is
itself too late to start that outer label. A second outer label (or
some other changed base placement) must participate. A stronger
search over one-donor options alone cannot fix this.

## 5. Reproduction and actual results

From the repository root:

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_mixed_exchange.py \
  --exhaustive --trials 8000 --tight 5000 --boundary 12 \
  --max-r 12 --budget 2000 --all-cuts
~~~

The stages are sequential: first the previous individual peeling and
all-cut, sorted-tail matching; next round-suffix peeling and the old
matching on that reduced instance; next disjoint-pair exchanges; lastly
the analytic two-column blocks. Each reported success has an independent
full-word replay. Random attempts are filtered for density, a mixed
list, and $r\le12$. Exhaustive lists are exactly the four small boxes
of the adaptive note. Counts are profiles, not unique across modes.

| Mode | Profiles | Old lift | Round peeling | Pair exchange | Two-column blocks | Unresolved |
|---|---:|---:|---:|---:|---:|---:|
| Exhaustive (7,1) | 13 | 13 | 0 | 0 | 0 | 0 |
| Exhaustive (8,1) | 18 | 17 | 0 | 1 | 0 | 0 |
| Exhaustive (14,2) | 38,931 | 28,315 | 3,292 | 6,851 | 473 | 0 |
| Exhaustive (15,2) | 46,639 | 36,037 | 2,892 | 7,130 | 580 | 0 |
| Boundary | 1,974 | 1,971 | 1 | 2 | 0 | 0 |
| Wide random | 1,904 | 953 | 265 | 670 | 7 | 9 |
| Tight random | 506 | 450 | 53 | 3 | 0 | 0 |
| Total | 89,985 | 67,756 | 6,503 | 14,657 | 1,060 | 9 |

Of the pair successes, 883 have $k>2r$ after round peeling. Across
15,726 pair-search attempts there were 49,252 recursion nodes, no
budget-limit result, and 25,648 donor selections in returned witnesses.
The nine unresolved profiles are exclusions of the disjoint-pair
model at all cuts with sorted tails (six small-count and three
large-count) for which (4) also did not apply. They are not claims of
unschedulability. In particular the small boxes already lie in the
known deficiency-four theorem; the finite results here concern the
new restricted constructions, not a new general finite threshold.

Separate regressions replay the three obstructions from the adaptive
note, two two-column families at 100 scales each, exact exclusion of
the one-column template at four scales, and exact all-cut exclusion
and full replay of the scaled one-donor obstruction at four scales.
The proof of the scaled obstructions above is independent of those
checks.

The experiment used the upstream `density_schedule.py` (blob
`6698eabe8edd2be4a1d6f60dbaf08616bf3b62e8`) verbatim and its exact
`canonical_days` function from `two_visits.py`, together with the
verbatim adaptive checker (blob `c4adb8de24152d138af2d2f78f523273a40138de`).
The local directory was reconstructed from the GitHub connector and
prior artifact rather than cloned; no full repository CI or Agda
verification was run. The new tests use only the standard library and
these existing constructors.
