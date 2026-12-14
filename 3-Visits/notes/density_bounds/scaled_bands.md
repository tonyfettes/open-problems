# Scaling consecutive bands at a cost of twelve

**Improvement.** [An extra opening visit](../fixed_count/extra_opening.md) lowers the charge to $11/a$ and raises the ratio guarantee to $6/5$.

[Three visits](../../README.md) · [Cumulative rows](../fixed_count/cumulative_rows.md) · [Constructor and tests](../../scripts/density_bounds/check_scaled_bands.py)

**Theorem.** For any nonempty list of positive integer deadlines, let
$a$ be its minimum. There is a three-visit schedule if
$$
                         \rho+\frac{12}{a}\le1. \tag{1}
$$
This is a constructive, analytic result. In particular it gives an
explicit sufficient minimum $\lceil12/(1-c)\rceil$ at every fixed
density cap $c<1$. For example $a\ge1200$ suffices at $c=99/100$.
It uses neither the [large-minimum cutoff](../large_minimum/computable_large_minimum.md)
nor any computer-assisted density bound. It leaves a gap near one.

We prove a separate result including density one. Write
$d_1=a\le\cdots\le d_n$. A single band works if
$$
                  11d_n\le13a,\qquad a\rho\ge6n/7,\qquad \rho\le1.
                  \tag{2}
$$
In particular **$d_n/d_1\le7/6$ suffices at density one**, independently
of the task count. This need not put the original deadlines near $n$.

## Normalizing one band

Take a prefix of size $m\ge1$, put $x_i=a/d_i$,
$S=\sum_{i=1}^m x_i$, and suppose
$$
                 x_m\ge 11/13,\qquad S\ge6m/7 .
$$
Then the deadlines
$$
                        b_i=\lceil S/x_i\rceil \tag{3}
$$
have density at most one since $1/b_i\le x_i/S$. If $b_1\ge m$,
use three identical rounds. Otherwise put $U=m-b_1$ and $V=b_m-m$.
Necessarily $V\ge1$, and $7U\le m$. Since $S\le m-U$,
$$
 b_m\le\lceil 13(m-U)/11\rceil\le(13(m-U)+10)/11,\quad
 5V+U\le(10m+50-54U)/11\le m .
$$
The [cumulative row theorem](../fixed_count/cumulative_rows.md)
applies. Its exception has density above one and $m\ge7$ here.
This proves (2) by taking $m=n$, since the integers in (3) are at
most $d_i$ when $\rho\le1$.

## A cut before the next band

Take the longest prefix with $x_m\ge11/13$ and $S\ge6m/7$. At least
the first task qualifies. If $m=n$, use (2). Otherwise put $D=d_{m+1}$
and $u=a/D$. We claim that the prefix can be scheduled at integer
deadlines $b_i\le r d_i$, where
$$
            r=(S+z)/a,\qquad z+13u\le12. \tag{4}
$$

If $u\le11/13$, use $z=1$ and (3), since
$\lceil S/x_i\rceil\le(S+1)/x_i$. This already explains a simpler
version of the result. Cutting at ratio $7/6$ and always using $z=1$
gives (1) with 13 in place of 12. For the stated result, a closer next
deadline calls for a smaller rounding allowance.

Suppose $u>11/13$. By maximality $S+u<6(m+1)/7$. Write
$$
 b=6/7,\quad \delta=b-u,\qquad 0<\delta<1/91,\qquad
 bm\le S<bm+\delta.
$$
In particular $m\ge14$, since $1+mu\le S+u<b(m+1)$ requires
$m\delta>1/7$. Use
$$
 z=12-13u=b+13\delta<1,\qquad b_i=\lfloor(S+z)/x_i\rfloor. \tag{5}
$$
The first deadline satisfies $b_1\ge\lfloor6(m+1)/7\rfloor
=\lceil6m/7\rceil$. For the last we have
$$
 b_m< (6m/7+1+1/91)\,13/11 < 78m/77+6/5 .
$$
Thus if $U=m-b_1>0$ then $7U\le m$ and $5(b_m-m)+U<16m/77+6\le m$.

To check density despite rounding down, put
$w_i=x_i/(S+z-x_i)$. Since $S\ge12$, $z<1$, and $u\le x_i\le1$,
the ratio between the largest and smallest $w_i$ is at most
$(S+z)/(u(S+z-1))<3$. By the stopping rule,
$$
 \sum_{i=1}^m(x_i-u)=S-mu<(m+1)\delta,\qquad z-u=14\delta .
$$
It follows that $\sum_i w_i(x_i-z)<0$, since
$3(m+1)<14m$. Hence
$$
 \sum_i\frac1{b_i}<\sum_i w_i
 =1+\frac1S\sum_i w_i(x_i-z)<1 .
$$
Use the same row theorem or identical rounds. This proves the claim
in both cases of (4).

## Paying for the suffix

Proceed by induction on the number of tasks under (1). It remains
to treat $m<n$. Write $R=S/a$ for the prefix density and
$B=1-r-1/D$. By (1) and (4),
$$
   0<\rho-R\le1-R-12/a\le1-r-13/D=B-12/D.
$$
In particular $0<r<1$. Give the suffix virtual deadlines
$f_i=\lfloor(1-r)d_i\rfloor$ for $i>m$. Each satisfies $f_i>Bd_i$.
Its new minimum $a'=f_{m+1}$ therefore satisfies
$$
 \sum_{i>m}1/f_i+12/a'\le (\rho-R+12/D)/B\le1 .
$$
Apply induction to this smaller instance.

On day $t$ use the next date of the prefix schedule when
$\lfloor rt\rfloor$ increases, and of the suffix schedule otherwise.
Every $d$ consecutive days give at least $\lfloor rd\rfloor$ dates
to the prefix and at least $\lfloor(1-r)d\rfloor$ to the suffix.
Both initial waits and return gaps are therefore legal. Delete
unused dates. This completes the proof. $\square$

The arithmetic in the split is local. The suffix only pays for
rounding at its **own** next minimum, which lets the same bound
hold again regardless of the total number of bands.

## Checking the implementation

Run with assertions enabled from the repository root.

~~~sh
python3 -B 3-Visits/scripts/density_bounds/check_scaled_bands.py --all 25 --trials 5000
~~~

The [program](../../scripts/density_bounds/check_scaled_bands.py)
constructs the calendars in the proof, including the unit-width cases
of the row theorem. It tests (3) and (5) on all sorted lists of
density at most one with $11d_n\le13a$ and $d_n\le25$. For this
test it checks the normalized prefix even when the slack in (1)
does not hold. Separately, it tests the complete recursion under (1)
and verifies the compact schedule against the input deadlines. The
finite tests are regression checks and are not used in the proof.

The first test checked 65,758 normalized prefixes. The second
constructed 5,000 seeded and 315 fixed schedules, including 316 at
equality in (1). There were 7,478 splits with $u\le11/13$ and
543 with $u>11/13$. Both branches therefore occurred in the full
recursive check.
