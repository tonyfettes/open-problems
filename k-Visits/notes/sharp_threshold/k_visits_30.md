# The exact threshold for k ≥ 30

For every $k\ge30$, put $b_k=2k-(k\bmod 2)$. The density threshold is
$$
\theta_k=\frac56+\frac1{b_k}.
$$
Every instance of smaller density is feasible. At equality the unique infeasible multiset is $(3,4,4,b_k)$. The [previous proof](k_visits_34.md) covers $k\ge34$. It suffices to consider $30\le k\le33$, for which the target density is at most $C=17/20$.

## Scheduling outside the two exceptional prefixes

We prove that every instance of density at most $C$ outside the sorted prefixes $(2,3)$ and $(3,4,4)$ admits **33 visits**. Keeping the first $k$ visits to each task and closing gaps gives every smaller quota.

* **Minimum at least four.** Apply the perpetual $17/20$ theorem, including equality, and keep the first 33 visits. The general perpetual bound used below is $5/6$. [Fujiwara et al., Theorem 4](https://arxiv.org/html/2611.10624#S1) · [Kawamura's theorem](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)
* **Minimum two.** With no three or five, reserve the odd days for the two. Every other deadline $d$ becomes $\lfloor d/2\rfloor$ on the even days; the maximum of $d/\lfloor d/2\rfloor$ over eligible deadlines is $7/3$. The transformed density is at most $(C-1/2)7/3=49/60<5/6$. If a five occurs, the budget excludes any further deadline at most six. In the absence of a seven, assign the two to odd days and the five to days $2\bmod4$. All other deadlines are at least eight, so $d/\lfloor d/4\rfloor\le11/2$ and the transformed density is at most $(C-1/2-1/5)11/2=33/40<5/6$. With a seven, repeat **ABAC** for the core $(2,5,7)$, then truncate and compact. The core takes 99 days and the remaining density is at most $1/140$. Give the remaining tasks 33 consecutive visits each in increasing deadline order. The $j$th starts on day $100+33(j-1)\le140j$, within its deadline.
* **Two threes.** Reserve two days out of every three for them. Every remaining deadline is at least six, with $d/\lfloor d/3\rfloor\le4$. The transformed density is at most $4(C-2/3)=11/15<5/6$.
* **Exactly one three and at most one four.** Use the classification below. A deadline of one or three copies of three would already exceed the cap.

### A finite certificate for arbitrary tails

Suppose a sorted core has $n$ tasks and the remaining density is at most $r=C-\rho(\text{core})>0$. The $j$th tail deadline $d_j$ satisfies $d_j\ge\lceil j/r\rceil$, since the first $j$ terms contribute at least $j/d_j$.

Choose $h\ge0$ auxiliary tasks with deadlines $e_j=\lceil j/r\rceil$ for $1\le j\le h$. The certificate gives a word with exactly $K=33$ visits to each core and auxiliary task. Check its initial waits and return gaps, then check
$$
(n+h)K+1\le\lceil(h+1)/r\rceil,\qquad K\le1/r.
$$
The first $h$ actual tail tasks can take the auxiliary tasks' places. For a shorter tail discard the unused letters and compact. For a longer tail append successive blocks of $K$ visits. The first appended task meets its initial deadline by the first inequality. Each later block starts $K$ days later, while the lower bound on its deadline increases by at least $K$. All gaps within a block are one. If $r=0$, it suffices to check the finite word for the core alone.

For example, $(3,4,7,9)$ leaves $r=4/315$. Two auxiliary tasks of deadlines $79,158$ suffice. The six-task word has length 198. The third tail deadline is at least $\lceil 3/r\rceil=237$ and its block can start on day 199. The same word handles an empty tail and a tail of any length.

### Exhausting the prefixes

The sorted tree starts at $(3)$ and permits a next deadline of at least four. After that, each next deadline is at least five and at least its predecessor. At a node the first tail deadline is also at least $\lceil 1/r\rceil$. In addition to the finite words above, two types of records certify all sufficiently large next deadlines.

* A periodic core word with free slots satisfies every cyclic core gap. Let $f(d)$ be the minimum number of free slots in any $d$ consecutive days. If $f(d)\ge1$ and $f(d)(5/6)\ge dr$ for all deadlines in a tail, the transformed tail has density at most $5/6$. Its perpetual schedule fits in the free slots.
* A filter reserves a balanced stream of rate $m/a$ for $m$ core tasks of current deadline $a$. For example, mark the days where $\lfloor tm/a\rfloor$ increases and rotate the tasks through the marked days. Each $a$-day window has $m$ marks and each $d$-day window has at least $\lfloor (a-m)d/a\rfloor$ unmarked days. Apply the filters in order, writing $f(d)$ for the composition of their floor maps. Subtract the density of the remaining transformed core from the applicable perpetual bound to get its available budget $S$. If $f(d)$ meets the required minimum (one or four) and $f(d)S\ge dr$ for every tail deadline, the combined transformed density is within the bound. Undoing the filters gives the schedule. The empty tail is covered in both constructions.

Both maps have integers $p,g>0$ with $f(d+p)=f(d)+g$. For a word these are its period and free-slot count. For a filter multiplying by $(a-m)/a$ and taking the floor, first multiply the preceding period and increment by the least positive factor that makes the new increment integral. On each residue class the capacity margin $f(d)S-dr$ increases by $gS-pr>0$. The verifier computes the last failure of either test on each residue class and takes the largest across all of them. **Every** allowed next deadline up to that largest failure gets a child, even if the individual deadline already passes. Any larger next deadline certifies the whole sorted tail.

The [certificate](../../scripts/sharp_threshold/k_visits_30_certificate.json) has 290 reachable nodes, comprising 114 filter records, 101 periodic words and 75 finite words. Two finite leaves attain $C$ with the core alone. The [verifier](../../scripts/sharp_threshold/verify_k_visits_30.py) recomputes all branching bounds, checks all words, and requires the set of reached prefixes to equal the set of records. From the repository root run

```sh
python3 -B k-Visits/scripts/sharp_threshold/verify_k_visits_30.py
```

The replay uses Python's standard library and the checked-in certificate. Some periodic words and filters were found by reusing schedules from the [earlier classification](k_visits_34.md#reproduction).

## Endpoint and the next quota

For $(2,3)$ and $(3,4,4)$ the tail budget is $1/b_k$ at the quota-dependent target. The [finite-prefix theorem](k_visits_sharp.md#from-a-single-tail-task-to-an-arbitrary-tail) applies for every $k\ge20$ and schedules all such instances except $(3,4,4,b_k)$. The [four-task criterion](k_visits_sharp.md#an-exact-feasibility-criterion-for-four-tasks) proves this exception infeasible. Together with the classification and the previous range, this gives the claimed threshold and uniqueness.

At $k=30$ the exception is $(3,4,4,60)$, which admits 29 visits since $60>b_{29}=57$. Every other instance of density at most $17/20$ admits 30 visits. Truncation therefore guarantees feasibility at the closed bound $17/20$ for every $k\le29$. At $k=29$ the candidate endpoint is $97/114$, leaving an interval of width $1/1140$ beyond the classification. The [extension to 16 visits](k_visits_below_30.md) covers that interval at 29 visits.
