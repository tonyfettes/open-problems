# Using a short period after an unavailable initial segment

[Middle anchors](../anchors/README.md) · [Offset obstructions](offset_obstructions.md) · [Calendar tests](../../scripts/offsets/check_offset_packet.py)

Suppose days $1,\ldots,C$ are unavailable. The first visits are still due
by their original absolute deadlines. We consider two different statements.

* The **packet lemma** below is an analytic reduction to a smaller ordinary
  three-visit instance. It does not assume a density theorem.
* The **offset conjecture** asks whether
  $$
       d_i\ge C+i\quad(1\le i\le n),\qquad
       \rho+\frac{C}{2a}\le1,\quad a=d_1                         \tag{1}
  $$
  suffices for sorted deadlines. This includes ordinary density one at
  $C=0$. Replacing 2 by any larger real constant fails by the
  [first-return obstruction](offset_obstructions.md#a-first-return-obstruction-even-when-the-offset-is-a-multiple-of-three).
  We make no such replacement.

## 1. A packet of three rounds

Choose $k$ tasks with sorted deadlines at least $C+i$ at rank $i$.
Write $D=C+k$. Suppose each of these tasks has deadline at least $P$,
where $k<P\le D$. Put $H=P-k$. Write $e_i$ for the remaining deadlines,
also sorted. Assume
$$
     e_i\ge D+i,\qquad \sum_i1/e_i\le \frac{H}{D+P}.                \tag{2}
$$
Let $j$ count the $e_i<D+H$ and put $B=H-j$.

**Packet lemma.** We have $B\ge1$. An ordinary schedule for the tasks
$i>j$ with deadlines
$$
                    f_i=\left\lceil\frac{B e_i}{D+P}\right\rceil  \tag{3}
$$
gives a schedule for the original offset instance. The instance in
(3) has density at most one. The implication includes an empty tail.

**Proof.** Each of the first $j$ extra tasks costs more than $1/(D+P)$
since $H<P$. This proves $j<H$ and
$\sum_{i>j}1/e_i\le B/(D+P)$. Rounding up in (3) proves the density bound.

For the first $k$ tasks use dates
$$
                     C+i,\quad C+i+P,\quad C+i+2P.
$$
This leaves the $H$ dates directly after each of $D,D+P,D+2P$
available, as well as every later date. For $1\le i\le j$ use dates
$$
       D+i,\qquad D+P+i+\min(i,B),\qquad D+2P+i+\min(i,B).
$$
The indices $i+\min(i,B)$ increase strictly and are at most $j+B=H$.
The waits are $D+i$, $P+\min(i,B)$, $P$, each at most $e_i$.
This change of columns is important. Just repeating columns $1,\ldots,j$
would give only $B$ free days by $D+P+1$ when $j>0$, too few for (3).

Write $\tau(r)$ for the $r$-th free date. The first block of free
columns is $j+1,\ldots,j+B$. In each of the next two blocks write
the free columns as $w_1<\cdots<w_B$. Then
$$
                        w_r\le \min(j+r,2r-1).
$$
The first bound holds because only $j$ positions are occupied. Up to
$2\min(j,B)$ precisely the even columns are occupied. If $j<B$ every
column after $2j$ is free. These observations give the second bound.

**First waits.** For any integer $d\ge D+H$, the number of free dates
through $d$ is at least $Bd/(D+P)$.

* Through $D+P$ the first block already gives $B$ dates.
* At $d=D+P+t$ with $0\le t\le H$, the second block gives at least
  $\min(B,\lceil t/2\rceil)$ more. This is at least $Bt/(D+P)$.
* From $D+P+H$ through $D+2P+H$, the first two blocks suffice since
  $D+2P+H\le 2(D+P)$.
* After that point every day is free.

**Return waits.** We have $\tau(r+B)\le\tau(r)+P$ for every $r$.
From the first to the second block use $w_i\le j+i$. The third
block repeats the second. From column $w_i$ in the third block
the next $B$-th date is at column $H+i$, a difference at most
$H\le P$. Later each step takes one day. Thus the $d$ days after
any free date contain at least
$$
                  B\lfloor d/P\rfloor\ge Bd/(2P)\ge Bd/(D+P)
$$
free dates for $d\ge D+H\ge P$.

Both counts are integers, so both allow the ceiling in (3).
Use the ordinary schedule on the free dates in order, deleting
unused days after $C$. This proves the lemma. $\square$

## 2. Tight first-visit ranks

Under (1) suppose $k<n$ and $d_k=C+k=D$. This is a tight rank
because all the first $k$ tasks must start in the first $k$
available dates. Let $q$ of them have minimum deadline $a$.
If
$$
                   (C+2q)D\ge 2(k-q)a,                         \tag{4}
$$
the packet lemma applies with $P=a$. In particular this holds when
$C+4q\ge2k$, including any tight prefix with a common deadline.

Indeed the prefix density is at least $k/D+q(D-a)/(aD)$. The suffix
density is therefore bounded by
$$
  \frac{C}{2D}-\frac{(C+2q)(D-a)}{2aD}
  \ \le\ \frac{a-k}{D+a}.
$$
After subtraction the last comparison is exactly (4) multiplied by
$(D-a)/(2aD(D+a))$. The positive suffix forces $a>k$ and its rank
bounds are those of (2). In the common-deadline case $a=D$, the
available density is exactly $C/(2D)$ before subtracting the early
extra tasks.

Consequently a counterexample to (1) with the fewest tasks over
**all** offsets including zero has no such tight rank. The proof
only invokes minimality for an **ordinary** instance with fewer tasks.
For any individual instance the reduction is unconditional whenever
an ordinary theorem covers (3), for example with [at most 30 tasks](../fixed_count/box_counts.md).
A feasible ordinary tail at (3) always supplies a concrete calendar.

One may also use the lemma directly in a globally fewest-task ordinary
counterexample. Finish $s$ tasks in a compact schedule and set $C=3s$.
The remaining list need only meet the rank bounds, period bound and
(2) for some $k,P$. No offset conjecture is needed. The first $s$
tasks and the ordinary tail then both have schedules by minimality.

## 3. Finite checks

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/offsets/check_offset_packet.py --days 30 --limit 7 --trials 5000
~~~

The [checker](../../scripts/offsets/check_offset_packet.py) examined
all 35,960 choices of $D,P,k,j$ through $D=30$, even those that
may not arise under the density test. In 14,665 of these $j>B$.
For $2\le n\le7$, $1\le C\le7$, $d_n\le14$ it found 5,445 proper
tight ranks under (1). Of these 5,280 met (4), including 1,729
with $a<D$. It constructed and independently checked all 5,280
schedules and 5,000 more on seeded inputs satisfying the packet
hypotheses. The program solves the small virtual tails separately.
The analytic proof does not use these counts.
