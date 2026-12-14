# Fixed task counts by box certificates

[Fixed-count conjecture](fixed_count_threshold.md) · [Exact pair search](../anchors/tight_pairs.md#finite-fixed-count-verification) · [Box verification](../density_bounds/prefix_scale.md#3-certificates-and-trust-boundary)

**Computer-assisted theorem.** For $2\le n\le30$, the minimum density
of an unschedulable three-visit instance with exactly $n$ tasks equals
$$
            \beta_n=1+\frac{2}{n^3-n}.
$$
The only unschedulable deadline multiset at this density is
$E_n=(n-1,n^{n-2},n+1)$. In particular $E_2=(1,3)$.
The conjecture for arbitrary $n$ is open.

## Reduction

The [obstruction](fixed_count_threshold.md#2-a-sharpness-family-for-all-task-counts)
is analytic, including the two-task case where the first label must
take dates 1 through 3. Conversely sort the input and assume
$\rho\le\beta_n$. If $d_n\ge3n-2$, append three consecutive visits
of label $n$ after scheduling the other tasks. Their density is
strictly less than $\beta_n$ and hence also strictly below
$\beta_{n-1}$ for $n\ge3$. Induct from the trivial single label.

For the remaining inputs check the **whole** sorted box $[1,3n-3]^n$
at ordinary, inclusive density $\beta_n$. The only allowed exception
is $E_n$. This differs from the
[earlier enumeration](../anchors/tight_pairs.md#finite-fixed-count-verification)
of minimal vectors. The new words can use arbitrary gaps and apply to
entire subboxes. There is no assumption about the smallest deadline
and no dependence on the smaller-minimum searches.

## What is checked

Use the [preorder stream](../density_bounds/prefix_scale.md#3-certificates-and-trust-boundary)
with the three word, reference and split rules unchanged. For each
leaf with lower and upper corners $l,h$, a word with sorted required
deadlines $g$ must meet every vector in the leaf of density at most
$\beta_n$. For each rank $j$ with $l_j<g_j$, cap the first $j$ entries
of $h$ at $g_j-1$, using one-based ranks. This gives the largest
potential failing vector at that rank. Its density must exceed
$\beta_n$. A leaf marked `-` must have density above $\beta_n$ even at
its upper corner.

One additional leaf type, `e`, is accepted only in this mode, only if
$h=E_n$ and its density is exactly $\beta_n$. Every strictly smaller
vector costs more. There must be exactly one such leaf per tree,
which the verifier checks also by counting nodes. Missing records,
trailing records, malformed words and invalid cuts or references are
rejected. The cost comparisons use integers in units given by
$(n^3-n)\operatorname{lcm}(1,\ldots,3n-3)$. The generator supplies
candidate words and splits only. In particular, hitting a search
limit yields no negative result.

## Reproduction

Run in Bash from the repository root. Both processes must succeed.
Use the [C++ generator](../../scripts/density_bounds/generate_prefix_scale.cpp)
and the [independent Python verifier](../../scripts/density_bounds/verify_prefix_scale.py).

~~~sh
set -eo pipefail
cd 3-Visits/scripts/density_bounds
c++ -std=c++17 -O3 -Wall -Wextra generate_prefix_scale.cpp -o /tmp/v3beta
for range in "2 23" "24 26" "27 27" "28 28" "29 29" "30 30"
do
    /tmp/v3beta --fixed $range | python3 -B verify_prefix_scale.py --fixed $range
done
~~~

Each range below is a separate complete replay. The verifier checks
the coverage for the specified range. The reduction also uses the
results for smaller counts. The last column counts word definitions,
excluding references. Scheduled leaves include both.

| Task counts | Nodes | Empty leaves | Exceptions | Scheduled leaves | Words |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2–23 | 3,297,580 | 0 | 22 | 1,648,779 | 96,575 |
| 24–26 | 8,146,171 | 0 | 3 | 4,073,084 | 187,790 |
| 27 | 5,730,647 | 0 | 1 | 2,865,323 | 123,181 |
| 28 | 8,537,857 | 0 | 1 | 4,268,928 | 171,028 |
| 29 | 13,964,995 | 0 | 1 | 6,982,497 | 246,354 |
| 30 | 18,127,385 | 0 | 1 | 9,063,692 | 301,038 |

These are statistics of the checked trees. Different builds may
produce different valid streams.
