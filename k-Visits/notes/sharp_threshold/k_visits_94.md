# Extending the exact threshold to $k\ge94$

**Theorem.** Let $b_k=2k-(k\bmod 2)$. For every $k\ge94$,
$\theta_k=5/6+1/b_k$, and the unique endpoint counterexample up to reordering is
$(3,4,4,b_k)$. We use the finite scheduling model of the [original proof](k_visits_sharp.md) and
[pinwheel theorems (P1) and (P2)](k_visits_theta.md). The [top-level Agda theorem](../../agda/KVisits.agda) gives both threshold inequalities and uniqueness at the endpoint.

## The third prefix

Take $e=1/188$. At density at most $5/6+e$, the table below gives an infinite schedule for every instance except those with sorted prefixes
$(2,3)$, $(3,4,4)$ or $(3,4,7,9)$. The first two prefixes
are covered by the [existing finite argument](k_visits_sharp.md#from-a-single-tail-task-to-an-arbitrary-tail),
including the unique endpoint counterexample. It remains to handle the third.

The four tasks $(3,4,7,9)$ have density $5/6+1/252$ and admit the cyclic schedule
**ABDABC**, with letters assigned in deadline order. Keep the first $k$ visits to each task and compact the schedule to obtain a core of length
$4k$. If the tail is nonempty, its density $r$ satisfies
$r\le 1/b_k-1/252\le 4/2961$, and $b_k<252$, hence $k<126$.
Thus $4kr\le 504\cdot4/2961<1$. Each tail deadline $d$ satisfies
$1/d\le r$, so $d-4k>0$. Subtract $4k$ from every tail deadline. The new density is at most
$$
\sum_d\frac{1/d}{1-4k/d}\le\frac r{1-4kr}
   \le \frac4{945}<\frac56.
$$
Schedule the tightened tail using (P1), then truncate and compact it. Appending it to the core delays the first visits by
$4k$ days and preserves the return gaps. If the tail is empty, the core alone suffices.

The [Agda proof](../../agda/KVisits/Exceptional94.agda) uses the same construction and reuses the deadline-tightening lemma. Since $r\le4/2961<1/600$, every tail deadline is at least 600. With a nonempty tail the core occupies at most 504 days, so $d/(d-4k)\le16$ and the tightened density is at most $16/600<5/6$.

Thus for $k\ge94$ (equivalently, $b_k\ge188$) this prefix contributes no new counterexample.
Every density below the endpoint is feasible, and the original four-task obstruction is infeasible at the endpoint. This proves the theorem.

## Changes to the periodic case analysis

We use [Sections 3 and 4 of the original classification](k_visits_theta.md), the free-slot count $w(d)$ and the parent templates.
Subtract the density of tasks placed in a template from the budget. A task scheduled on the free slots instead contributes
$1/w(d)$ to the effective density. For a positive remaining budget $R$, all remaining deadlines are at least
$\lceil1/R\rceil$. In each residue class modulo the period, the multiplier attains its maximum at the first allowed deadline.
The [Agda classification table](../../agda/KVisits/IsolationTable.agda) branches on the next sorted deadline and checks the periodic template, multipliers and density budget at each leaf. The following table summarizes the bounds using the case numbers of the original proof. The
[verification script](../../scripts/sharp_threshold/verify_k_visits_94.py) recomputes the deadline lower bounds, multipliers and rational inequalities.

| Case | Argument | Upper bound on effective density |
|---|---|---:|
| 1 | Minimum deadline at least 4. Apply (P2) directly. | $473/564$ |
| 2b | As in the original proof, branch on the presence of deadline 5. | $6967/8460$ |
| 3a | As in the original proof. | $97/141$ |
| 3c | The tail budget is $1/20+e<1/18$. Without a 19 use the period-10 template. If a 19 occurs it is unique. Use the template below. | $377/470$ |
| 3d | Use free slots $(3,5,8)\bmod8$. Zero or two 10s are covered by the original argument. With one 10, count the 13s. Other allowed deadlines have multiplier at most 3. With exactly two 13s use the template below. Three 10s, or one 10 and three 13s, exceed the budget. | $587/705$ |
| 3e | After removing $(3,4,7)$ there is no 8. If there is a 9, apply the finite argument above. Otherwise place a 10, if present, on $(5,11)\bmod16$ as before. Without a 10, charge at most one 15 separately on $(5,11,16)\bmod16$ ($w(15)=2$). All other multipliers are at most 7. | $1157/1410$ |
| 3f | Without a 7 the multiplier is $5/3$. With one 7, charge it and at most three 10s separately ($w(7)=4,w(10)=6$). Other multipliers are at most $13/8$. With exactly three 10s the remaining deadlines are at least 17 and the multiplier drops to $19/12$. The minimum effective deadline is at least 4, so apply (P2). | $22343/26320$ |
| 3g | Without an 8 use the original template. After one 8 the remaining budget is less than $1/10$. Without an 11 check multipliers starting at deadline 12. If an 11 occurs it is unique. Use the template below. | $8501/10528$ |
| 3h | Cases containing 6, 9 or 12 use the original argument. Otherwise charge at most three 11s separately ($w(11)=4$). Other multipliers are at most $8/3$. With three 11s the remaining deadlines are at least 31 and the multiplier drops to $5/2$. | $3439/4136$ |
| 3i | See below. | $13157/15792$ |

In 3i, $(3,5,5,7)$ and $(3,5,6,7)$ still exceed the density budget, so $d_3=7$.
With no fourth task, the parent template applies directly. Otherwise branch on $d_4$.

- $d_4=7$. Use the template below. The tail bound is $7611/26320$.
- $d_4=8$. Keep the original free slots $(8,16,25)\bmod28$. The tail bound is $13311/26320$.
- $d_4=9,10$. Use the parent template with $w(d_4)=2$. The remaining deadlines are at least 17 and the multiplier is at most 5, giving a total of
  $1069/1316$.
- $d_4=11,12$. Place it on $(5,16,25)\bmod28$, leaving $(8,13,20,28)$.
  The remaining density is less than $1/12$, so the next deadline is at least 13. At most one task can have deadline 13, 14 or 15. Place it on $(8,20,28)$ (maximum gap 12).
  The tail bound is $3403/6580$. Otherwise all remaining deadlines are at least 16. Without a 22 the multiplier is at most
  $21/2$, giving a bound of $781/940$. If a 22 occurs it is unique, with $w(22)=2$. Other multipliers are at most
  $35/4$, giving a total of $2465/3102$.
- $d_4\ge13$. Branch on the number of 16s. Charge zero or one on the parent template. The effective density is at most
  $1069/1316$ or $13157/15792$, respectively. With exactly two, use the template below for a bound of
  $493/752$. Three exceed the budget.

The new periodic templates are listed below. Letters follow deadline order and asterisks denote free slots.

| Deadlines | Cyclic word | Maximum cyclic gaps |
|---|---|---|
| $(3,4,5,19)$ | `*BACABDACBABCA` | $(3,4,5,14)$ |
| $(3,4,10,13,13)$ | `*ABCAEBADABEACBADAB` | $(3,4,10,11,13)$ |
| $(3,7,7,8,11)$ | `*CADABEACEADBA` | $(3,7,7,8,11)$ |
| $(3,5,7,7)$ | `*ABDABCADBAC` | $(3,5,7,7)$ |
| $(3,5,7,16,16)$ | `*ABCABEACBAD` | $(3,5,7,12,12)$ |

## Why the original periodic isolation radius cannot be increased further

At $e=1/252$ the third prefix has no tail, so it too admits an infinite schedule. The table above covers all other cases.
Conversely, for any larger margin one can append a sufficiently large deadline to $(3,4,7,9)$.
Project visits to that extra task onto idle days. The four-task age vector starts at $(0,0,0,0)$. Each day,
reset the visited task's age to zero and increment all other ages. Every age must remain strictly below its deadline.
The verification script enumerates reachable states and verifies that the target of each idle-day edge cannot reach its source. Hence no
reachable cycle contains an idle day. In a finite state graph no infinite path can use infinitely many idle days, so the five-task instance has no
infinite schedule. The largest isolation radius for the original two-prefix statement is therefore exactly $1/252$.

Agda gives a local proof of the same upper bound. Consider any 11 consecutive days, treating visits outside the four tasks as idle days. Enumeration of the fragments satisfying the deadline windows shows that day 6 must visit one of the four tasks. Thus a fifth task can never appear from day 6 onward. At radius $1/252$ the four tasks alone admit a cyclic schedule, and the classification table covers all other instances. Agda expresses infinite feasibility by requiring each task to occur in every window of its deadline length. [Window certificate](../../agda/KVisits/IdleWindow.agda) · [Exact isolation radius](../../agda/KVisits/IsolationRadius.agda)
