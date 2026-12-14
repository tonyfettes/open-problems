# A partial second round and an upper bound on the offset

[Offset question](offset_packet.md) · [Finite coverage](offset_finite.md) · [Checks](../../scripts/anchors/check_offset_extension.py)

Let $d_1=a\le\cdots\le d_n$ and let $C\ge0$ be an integer. Days
$1,\ldots,C$ are unavailable. Assume
$$
          d_i\ge C+i,\qquad \rho+C/(2a)\le1.                    \tag{1}
$$

**Analytic result.** A counterexample to three visits under (1) with
the fewest tasks **over all offsets**, including zero, must satisfy
$$
                             C<39a/40.                            \tag{2}
$$
The large-offset cases reduce to smaller instances that can have a
different offset. In particular (2) alone does not give a theorem
for all instances at a prescribed offset. Ordinary density one
corresponds to $C=0$ and remains open.

## 1. One visit for everyone and a second for the short tasks

For any $1\le r\le \min(n,a/2)$, the following construction gives two
visits for the first $r$ labels and one for the rest. It is a restricted
version of the [two-visit offset problem](../../../2-Visits/README.md#full-density-one-results).
We include the direct proof to make the reduction independent of any
external scheduling theorem.

Reserve dates for the first $r$ labels by
$p_r=d_r,\ p_i=\min(d_i,p_{i+1}-1)$. Then $p_i\ge C+i$.
Give their remaining visits due dates $p_i+d_i$. Give the other labels
one visit each, due by $d_i$. Assign all these visits to unreserved
dates after $C$ in increasing order of due date. The additional visit
of a short task may come before its reservation since $p_i\le d_i$.

To justify this matching, count the reservations and the jobs due
through day $t>C$. With no short second job due the rank bounds suffice
(use $p_i\ge C+i$ before $d_r$). If one is due but $t<d_r$, then
$t\ge C+a+1$, and the total is at most $2r\le a$.

Otherwise take $t\ge d_r$, and let $\ell>0$ be the number of due
short jobs. The count is $\#\{i:d_i\le t\}+\ell$. By (1) it suffices
to show
$$
                  \sum_{i\le r}(t/d_i-1)+C(t/(2a)-1)\ge\ell .    \tag{3}
$$
The short due dates increase. There is a $b\in[\ell,r]$ such that
$p_\ell=d_b-(b-\ell)$. Write $x=d_\ell,\ y=d_b,\ v=b-\ell$.
Then $t\ge x+y-v=2x-g$ with $g=v-(y-x)$. If $g\le0$, the first
$\ell$ terms suffice. If $g>0$, the first $b$ terms minus $\ell$
are at least
$$
 -\ell g/x+v(x-v)/y
 \ \ge\ g\big(1-(\ell+v)/x\big)\ \ge\ g/2.
$$
Here $vx-gy=(v-g)(x-g)\ge0$ and $b\le a/2$. The offset term in
(3) is at least $-Cg/(2a)\ge-g/2$ and the unused terms are
nonnegative. This proves the matching claim. Delete empty dates after $C$.

## 2. Completing the third visits

If $a\ge n$, use three identical rounds. For $a<n$ it suffices to have
some integer $r\ge1$ with
$$
                     n+3r\le2a,\qquad d_{r+1}\ge n+2r.           \tag{4}
$$
This is a direct three-visit construction for any offset in (1).
In particular $r<a/2$.

Apply Section 1 and number the $n+r$ used dates starting at 1 relative
to $C$. Write $s=n+r-a$. Move any **chronological** short second
visits from the first $s$ positions to positions $s+1,\ldots,a$
occupied by long labels, exchanging each pair. This is possible since
$a-s\ge2r$ and there are only $2r$ short visits in total. Each moved
second visit remains after its first and is at a relative position at
most $a$. The long first dates only improve.

Append the $r$ short third visits in order of the second visits.
The $j$-th second visit was at a position at least $s+j$, so the gap
to $n+r+j$ is at most $a$. Now append two rounds of long tasks in
the order of their current first visits. For long rank $j$ the first
position is at least $j$, the second is $n+2r+j$, and the last gap
is $n-r$. This proves (4).

## 3. Two ways to remove a prefix

Assume a fewest-task counterexample to (1) violates (2). We have
$a<n$ and $d_n\le C+3n-3$ since a longer last task can be appended
after the others. Let
$$
 s=a-C,\qquad x=s/a,\qquad m=n/a,\qquad R_i=\sum_{j\le i}1/d_j .
$$
Here $1\le s\le a/40$, $m>1$ and $\rho\le(1+x)/2$.

For $s\le i<a$, put $z=i/a$. Necessarily
$$
 R_i<U_x(z)=\frac{1+x}{2}-\frac{1-z}{2-x+z}.                     \tag{5}
$$
Otherwise the [packet lemma](offset_packet.md#1-a-packet-of-three-rounds)
applies with $k=i$, $P=a$, $D=C+i$. The rank conditions follow from (1),
and (5) reversed supplies exactly the required suffix budget.
The ordinary residual instance has fewer tasks.

Set $K=\lceil3s/2\rceil<a$. Then $d_K>12a/11$. Indeed if the reverse
held we would have $R_K\ge11z/12\ge U_x(z)$ at $z=K/a$. The second
inequality follows after clearing denominators from
$$
        4z-6x+(z-x)(11z-6x)\ge0\quad (z\ge3x/2).
$$

Let $p$ count the deadlines at most $12a/11$, so $1\le p<K$.
For $E=d_{p+1}$ we have
$$
              E(C/a+2R_p)>12C/11+2p\ge C+3p
$$
because $p<3s/2\le C/11$. This gives the suffix density condition
in (1) at offset $C+3p$. The prefix at offset $C$ already meets
(1). If every suffix rank met its new first-visit bound, we could
concatenate these smaller schedules. Thus some $i>p$ satisfies
$$
              12a/11<d_i<C+2p+i<(1+2x+z)a,\qquad z=i/a.          \tag{6}
$$
In particular $z>1/11-2x>1/25>x$.

If $z\le2/3$, we would have
$$
                 R_i>\frac{z}{1+2x+z}\ge U_x(z)
$$
contradicting (5). For the last comparison the left side decreases
and the right side increases in $x\in[0,1/40]$. At $x=1/40$ the
difference is positive at $z=1/25,2/3$ (respectively
$2193/3514160$ and $5309/2612080$). After clearing positive
denominators the numerator is concave quadratic in $z$.

## 4. A late first-visit constraint

We are left with $2/3<z\le m$. Put $b=21/20$. Through rank $i$,
(6) gives deadlines at most $(b+z)a$, and all later deadlines are
at most $(1+3m)a$. In particular
$$
          \frac{41}{80}\ge \rho
                  \ge\frac z{b+z}+\frac{m-z}{1+3m}.             \tag{7}
$$
The last expression is concave in $z$. If $m\ge2$, its values at
$z=2/3,m$ both exceed $41/80$, since they increase in $m$ and
already exceed that bound at 2. Thus $1<m<2$.

Suppose no $r$ satisfies (4). For $1\le j\le\lfloor(2a-n)/3\rfloor+1$
we have $d_j<n+2(j-1)$, including $j=1$ since $a<n$. Put $w=(2-m)/3$.
Count the first $wa$ labels, using a fraction of the last one if
necessary. Their average deadline is at most $n+wa$. Indeed the
weighted sum of $2(j-1)$ over $h$ labels with that convention is
at most $h^2$, by integrating $2t$ from 0 to $h$.
Convexity of the reciprocal improves (7) to
$$
 \rho\ge \frac{w}{m+w}+\frac{z-w}{b+z}+\frac{m-z}{1+3m}.          \tag{8}
$$
This again is concave in $z$. The two endpoint expressions at
$2/3$ and $m$ respectively are
$$
 \frac{2-m}{2(1+m)}+\frac{20m}{103}+\frac{m-2/3}{1+3m},
 \qquad
 \frac{2-m}{2(1+m)}+\frac{4m-2}{3(b+m)} .
$$
Both increase on $[1,2]$ and both exceed $41/80$ already at 1.
For the first, the derivative at 1 is positive and the second
derivative is $3/(1+m)^3-18/(1+3m)^3>0$. For the other,
$(4b+2)/(3(b+m)^2)>3/(2(1+m)^2)$ using $b+m\le b(1+m)$.
This contradicts (8). Hence (4) supplies a schedule, proving (2).
$\square$

## 5. Regression tests

~~~sh
python3 -B 3-Visits/scripts/anchors/check_offset_extension.py --limit 7 --trials 5000
~~~

The [checker](../../scripts/anchors/check_offset_extension.py) accepted a complete tree stream through four tasks and rejected eight corruptions, including missing and trailing records. It also tested
94,015 sorted instances under (1) with two to seven tasks, $0\le C\le7$
and deadlines at most 14. It checked 261,834 partial calendars and
completed 6,201 schedules under (4), including 2,552 at equality in
the first inequality. These completions moved 944 second visits.

Of 5,000 seeded trials, 4,038 met the input restrictions of the
large-offset argument. The checker found 1,038 first packet cuts,
1,438 concatenation cuts and 1,274 packet cuts after a failed rank.
It constructed all 288 remaining schedules by Section 2. The cut
checks only verify the smaller instances' hypotheses. No solution
of those instances is used as numerical evidence for the reduction.
