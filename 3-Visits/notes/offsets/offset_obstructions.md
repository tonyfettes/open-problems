# Why the direct offset induction fails for three visits

[Middle anchors and rounding](../anchors/README.md) · [Two-visit background](../../../2-Visits/README.md#full-density-one-results)

Let days $1,\ldots,c$ be unavailable. The first visit to each task
is still due at its absolute deadline. In the [two-visit offset
induction](https://github.com/GabeeeM/two-visits-density-threshold/blob/4b35c3a47d053bc5a6f405c2316c2c2bc5b106c3/PROOF.md)
the hypotheses are $d_i\ge c+i$ in sorted order and
$\rho+c/(2d_1)\le1$. For three visits a tempting change is
$\rho+c/(3d_1)\le1$. Indeed one could finish a prefix of $s$ tasks
and replace $c$ by $c+3s$ on the suffix. The reciprocal condition
would persist since the removed density is at least $s/d_{s+1}$.

**This extension is false.** It fails even with the necessary counting
tests
$$
c+\sum_i\min(3,\lfloor t/d_i\rfloor)\le t
\qquad (t\ge d_1).
$$
For $c=0$ the following families give no counterexample to the
original density-one conjecture.

## A single unavailable day

For every $n\ge9$ take $c=1$ and
$$
(n-1,\ n^{n-2},\ 2n).
$$
Here exponents denote multiplicities. The offset expression is
$1-(n-9)/(6n(n-1))\le1$. The counting test holds. At $n-1,n$ the
left sides are $2,n$, at $2n-2,2n$ they are $n+1,2n$, at
$3n-3,3n$ they are $2n+1,3n-1$, and at $4n,6n$ they are
$3n,3n+1$. These are all jumps.

The first $n-1$ labels must fill days $2,\ldots,n$ with first
visits. The same labels need second visits by $2n$, and the last
label must start by $2n$. Thus days $n+1,\ldots,2n$ are exactly
those second visits and that one start. All $n-1$ core labels must
have a visit before and after the start of the last label. The sum
of their gaps across it is at least twice $1+\cdots+(n-1)$.
Their deadlines sum to $n(n-1)-1$, impossible. This is the same
[local insertion obstruction](../fixed_count/fixed_count_threshold.md#2-a-sharpness-family-for-all-task-counts)
that underlies $E_n$.

## A first-return obstruction, even when the offset is a multiple of three

For $1\le c\le n-2$ take
$$
(n-1,\ n^{n-c-1},\ (n+c)^c).
$$
All $n$ first visits must fill the dates $c+1,\ldots,n+c$.
The first $n-c$ labels must use $c+1,\ldots,n$.
Their second visits require at least the sum of the dates
$n+c+1,\ldots,2n$, giving a total gap at least $n(n-c)$.
The sum of the corresponding deadlines is one less.

In particular $(n,c)=(9,6)$ gives $(8,9,9,15^6)$. Its density plus
$c/(3d_1)$ is $359/360$. Directly at the jumps
$8,9,15,16,18,24,27,30,45$ the required counts including the offset
are $7,9,15,16,18,19,21,27,33$. This instance already fails with
two visits. It could arise as a suffix after prematurely finishing
two more tasks of deadline 8 in an ordinary density-one input.

For any real $\lambda>2$ the weakened hypothesis
$\rho+c/(\lambda d_1)\le1$ together with $d_i\ge c+i$ also fails
for some instances in this second family. Take $c=n-2$. The expression
$$
1+\frac1{n(n-1)}-\frac{c^2}{n(n+c)}
 +\frac{c}{\lambda(n-1)}
$$
tends to $1/2+1/\lambda<1$. Taking $n\equiv2\bmod3$ still allows
the offset to be a multiple of three. These examples do not decide
whether the unmodified two-visit hypotheses suffice for three visits.
The [packet construction](offset_packet.md) and [partial second round](offset_extension.md) give new reductions for the unmodified hypotheses, with a [separate finite check](offset_finite.md) through 21 tasks.
A full induction using positive offsets would need a different split
argument, since finishing $s$ tasks takes $3s$ days.
