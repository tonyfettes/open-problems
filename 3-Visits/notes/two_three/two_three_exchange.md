# Two standard deadlines and one arbitrary deadline

Two groups of ordinary tasks have deadlines $pg,qg$ and multiplicities $m,n$. A further $k$ tasks share an exceptional deadline $e$. Assume total density at most one throughout.

## Reserving evenly spaced slots among slow-task phases

First consider integer-multiple deadlines $d,f=qd$. Let $J=\lceil fk/e\rceil$. If $J\le d-m$, all tasks even admit an infinite schedule. In each period of length $f$ reserve day $\lceil jf/J\rceil$ for the exceptions, for $j=1,\ldots,J$, and cycle through the $k$ exceptional labels. Extending the formula to every positive integer $j$ shows that every first wait and return gap is at most $\lceil kf/J\rceil\le e$. The $J$ phases occupy at most $J$ residues modulo $d$. Choose $m$ other residues, one per task of deadline $d$. Each such residue occupies $q$ phases modulo $f$. The density bound gives $J\le f-qm-n$ because the right side is integral. Enough phases remain for the $n$ tasks of deadline $f$ to receive one each. In particular, if $m/d,n/f$ are bounded below by positive constants, the exceptional density $k/e$ tends to zero and $d$ grows, then $J\le d-m$ eventually holds automatically for fixed $q$.

For general $p,q$, let $J=\lceil qgk/e\rceil$. The following three conditions guarantee an infinite schedule.

$$
J<g,\qquad n\ge(q-1)J,\qquad m/p+(n+J)/q\le g. \tag{1}
$$

Again reserve $J$ evenly spaced positions among the phases modulo $qg$ for the exceptional class. Suppose these positions occupy $t\le J$ residues modulo $g$. Among the $qt$ phases of those $t$ subcalendars, give each unreserved phase to a task of deadline $qg$. This needs $qt-J\le(q-1)J$ labels. Removing those $t$ subcalendars leaves $g-t$. Schedule the two remaining classes on the compacted calendar using virtual clocks with deadlines $p(g-t),q(g-t)$. The final condition of (1) gives density at most one. Advancing by $g-t$ virtual days advances the embedded date by one full $g$-day period, so first visits and gaps satisfy the original deadlines. Exchanging the classes gives a symmetric condition. [Two virtual clocks](../fixed_count/upper_deadline.md)

For example, when $p=2,q=3$, let $R=6g-3m-2n$. Reserving phases in the $3g$ class requires $2\lceil3gk/e\rceil\le R$, whereas reserving in the $2g$ class requires $3\lceil2gk/e\rceil\le R$. The original density condition only gives $6gk/e\le R$ and need not imply either requirement. For example both fail for $R=1$. These are sufficient conditions for the infinite phase schedules above.

The [construction and independent day-by-day verifier](../../scripts/calendars/check_two_three_exchange.py) checks both phase constructions and [insertion of long tasks after retirement](../harmonic/two_clock_absorption.md). Running it verified 916 general phase schedules, 505 integer-multiple phase schedules, and 529 schedules using insertion after retirement.
