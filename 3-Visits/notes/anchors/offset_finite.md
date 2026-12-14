# The offset test through 21 tasks

[Offset question](offset_packet.md) · [Generator](../../scripts/anchors/generate_offset.cpp) · [Verifier](../../scripts/anchors/verify_offset.py)

**Computer-assisted result.** Suppose days $1,\ldots,C$ are unavailable,
the deadlines are sorted positive integers, $C$ is a positive integer
and
$$
         d_i\ge C+i,\qquad
         \sum_i1/d_i+C/(2d_1)\le1 .
$$
With at most 21 tasks there is a three-visit schedule. All first visits
are measured from day zero. This bound on the number of tasks is finite.
It covers **all** positive offsets and has no deadline cutoff.
The ordinary case $C=0$ is already covered through 30 tasks by a
[separate calculation](../fixed_count/box_counts.md).

## Reduction

If $d_1\ge n$, repeat the sorted list three times starting on day $C+1$.
The initial waits satisfy the rank bounds and the return gaps equal $n$.
Otherwise $1\le C\le n-2$. In particular this disposes of $n\le2$.

If $d_n\ge C+3n-2$, the other tasks still satisfy the hypotheses.
Append the last task three times to a compact schedule of the others.
This reduces the remaining check by induction to the boxes
$$
             C+i\le d_i\le C+3n-3,\qquad d_1\le n-1.
$$

## Verification

The checker expects one binary tree per $(n,C)$ in increasing order of
$n$, then $C$. It starts with the entire sorted box above. A record
`s j m` splits the box at rank $j$ (zero based) into the part at most
$m$ and the part above $m$, propagating sortedness. A record `-`
requires that the upper corner already exceeds the budget. The reader
uses twice the least common multiple of all possible deadlines as its
unit for the density. It also checks the offset term exactly.

For `w word` the reader computes, per label, the maximum of the
**absolute** first date and the two return gaps. It sorts these
requirements, allowing a relabeling. If the requirement at rank $i$
is $g$ and the box lower bound is smaller, the reader tests the
greatest possible deadline list in the box with $d_i\le g-1$.
This caps all upper bounds through $i$ at $g-1$. If even this list
exceeds the budget, the required lower bound on $d_i$ holds on every
admissible input. This test includes the change to $C/(2d_1)$.

The generator uses estimates, a bounded search for exact pairs,
a forward scheduler and randomized swaps. Stopping any one of these
searches cannot prove infeasibility. Only words checked by the
independent integer reader and a complete partition of the boxes are
used. An incomplete stream or trailing record is rejected.

## Reproduction

Run in Bash at the repository root. Use 10 in both places for a short
test. No large tree files need to be saved.

~~~sh
set -o pipefail
c++ -O3 -std=c++17 -Wall -Wextra 3-Visits/scripts/anchors/generate_offset.cpp -o /tmp/visits-offset
/tmp/visits-offset 21 | python3 -B 3-Visits/scripts/anchors/verify_offset.py 21
~~~

The full stream checked 10,163,042 nodes, one empty leaf and
5,081,615 scheduled leaves. The final three sizes contributed
917,377, 2,379,180 and 6,136,505 nodes respectively. Leaf counts
are numbers of boxes, not numbers of instances.
