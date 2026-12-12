# A range of exceptional counts valid for unbounded deficiency

Suppose $D-r$ tasks have deadline $D$ and $k$ further tasks have individual deadlines $e_1\le\cdots\le e_k$. Assume $r\ge1$, $D\ge1000r^2$, and $\sum_i D/e_i\le r$.

**Theorem.** If $13r/5\le k\le3r$ and $e_k\le3D+6r$, all $D-r$ common tasks can stay in fixed columns in a three-visit schedule.

Consequently every counterexample at these scales reduces to a counterexample with $k<13r/5$ by deleting appendable exceptional tasks. Indeed, a nonempty reduced instance satisfies $e_k\le3(D-r+k)-3$. The [core bound](deficiency_reduction.md) gives $k\le3r$ and hence $e_k<3D+6r$. Restore deleted tasks in reverse order by appending three consecutive visits to each.

## Which tasks need early visits

Call dates through $3D$ early. Write $j=3r-k$, $B=8r$, $b=B/D$ and
$$
 P=\sum_i P_i,\qquad P_i=(3D/e_i-1)_+ .
$$
The signed sum without positive parts is at most $j$. For $e_i>3D$ we have $1-3D/e_i\le2r/D$, so $P\le j+6r^2/D\le2r/5+0.006$.

When $r=1$ we have $k=3$, $j=0$ and $P\le0.006$, so all three deadlines exceed $2.9D$. Leave the column $\lfloor D/2\rfloor+1$ free and put a different task in each of its three dates. Follow with two rounds of the three tasks after $3D$. Every first date or return gap is at most $5D/2+6$.

For $r\ge2$ put
$$
 m=\lfloor3r/5\rfloor,\quad q=k-m+1,\quad M=e_q,\quad
 x=(3D-M)_+/D,\quad \tau=xD,\quad z=x/(3-x).
$$
At least $m$ tasks have deadline at least $M$. Each of the first $q$ contributes at least $z$ to $P$. Since $q\ge2r+1$, we have
$$
 z\le P/q\le0.2-0.194/(2r+1)<0.2-0.06/r.
$$
Now $3/(2.5+b)-1\ge0.2-0.48b>z$ as $b\le0.008/r$. This gives $M>5D/2+B$ and $x<1/2-b$, also when $M\ge3D$. In particular every task of deadline below $5D/2+B$ lies in the first $q$. For any subset $S'$ of this prefix,
$$
        P\ge qz+\sum_{i\in S'}(P_i-z).                 \tag{1}
$$

Partition the exceptional tasks using the following consecutive intervals. Use lower-case letters for their counts.

| Group | Deadline $e$ | Early visits |
| --- | --- | ---: |
| $F$ | $e<D$ | 3 |
| $U$ | $D\le e<D+\tau+B$ | 3 |
| $V$ | $D+\tau+B\le e<3D/2+B$ | 2 |
| $H$ | $3D/2+B\le e<2D+\tau+B$ | 1 |
| $G$ | $2D+\tau+B\le e<5D/2+B$ | 1 |
| $L$ | $e\ge5D/2+B$ | 1 |

Let $Q$ be the total number of early visits. We show $Q\le3r$ by comparison with $\sum_i 3D/e_i$. A task in $F$ has no excess. For $V$ the excess is at most $2b$, and for any single-visit task it is at most $2r/D$. A task in $U$ has excess at most $3x/(1+x)+3b$. We pay the term $3ux/(1+x)$ with savings from single-visit tasks whose deadlines are at most $M$.

For $x>0$ put $R=3(3-x)/(1+x)$ and $t=0.2-0.3b$, so $Rz=3x/(1+x)$, $R\le9$, and $P/q<t$. In $U$,
$$
 P_i+Rz\ge 3/(1+x+b)-1+3x/(1+x)\ge 2-3b\ge t(1+R).
$$
Thus $P_i-z\ge(t-z)(1+R)$ on $U$. For $F,V$ we have $P_i>t$ since $e_i<3D/2+B$. Apply (1) to $F\cup U\cup V$ and use $P<tq$ to get
$$
        f+v+(1+R)u<q.
$$
At least $Ru$ single-visit tasks in the prefix save at least $z$ each, as required. If $x=0$ the term vanishes. The remaining excess is at most $k(3B+2r)/D<1$. Consequently $Q<3r+1$.

## How many columns each group needs

Form $\lfloor g/2\rfloor$ pairs in $G$. The two members of each pair can occupy rows one and two of a late column. We require
$$
 C=3f+u+v+h+\lceil g/2\rceil\le r .
$$
Assign costs $c_i$ of three to $F$, one to $U,V,H$, and one half to $G$. Put $A=0.4-0.96b-2z>0$, using $z<0.2-0.06/r$. Each of these tasks satisfies $P_i-z\ge c_i A$:

* For $F$, $P_i>2$, $z<0.2$ and $3A\le1.2$.
* For $U,V,H$, use $e_i<(2+x+b)D$. By the arithmetic-harmonic mean inequality,
  $$
       P_i+z\ge \frac{3}{2+x+b}+\frac{3}{3-x}-2
                 \ge\frac{12}{5+b}-2\ge0.4-0.48b .
  $$
* For $G$, $2P_i\ge 6/(2.5+b)-2\ge0.4-0.96b$.

If $C>r$, half-integrality gives $\sum c_i\ge r+1/2$. Apply (1) to all tasks with positive costs. We obtain
$$
 P\ge qz+(r+1/2)A\ge0.4r+0.2-0.96b(r+1/2)>0.4r+0.006 ,
$$
where $q\ge2r+1$ cancels the term in $z$. This contradicts the density bound.

Write $a=v+\lfloor g/2\rfloor$ for the number of late columns. Their row-three dates require especially long deadlines. The total number of unused early slots is $S=3r-Q=j-2(f+u)-v\ge0$. We need only $\max(0,a-S)$ tasks for these row-three dates, since the other dates there may be left empty. This number is at most $m$. Indeed,
$$
 a-S=2(f+u+v)+\lfloor g/2\rfloor-j\le 2.5P+1.2bk-j
       \le 1.5j+0.044\le 3r/5+0.044.
$$
Here $P_i>0.8$ on $F,U,V$, and $P_i\ge0.2-0.48b$ on $G$. The last inequality implies $a-S\le\lfloor3r/5\rfloor$ since $a-S$ is an integer and $3r/5$ is a multiple of one fifth. The $m$ longest tasks belong to $L$ and have deadline at least $M$.

## Placing the visits

Use three rows of length $D$. Reserve the first $3f$ columns, the $a$ consecutive columns ending at $D-\tau$, and $r-3f-a$ consecutive columns starting at $\lfloor D/2\rfloor+1$. They are disjoint since $D\ge1000r^2$ and $\tau<D/2-B$. Each other column carries one common task in all three rows.

* On the left each $F$ task takes three consecutive dates in row one. Every exceptional deadline is at least $D/r\ge3f$.
* In the late group assign one column to each $V$ task, with visits in rows one and two. In each other late column, give the row-one and row-two dates to different members of a $G$ pair. Use $\max(0,a-S)$ row-three dates for that many of the longest tasks and leave the other row-three dates empty. Their first visits are by $3D-\tau\le M$.
* In the middle assign each $U$ task an entire column. Give each $H$ task and the unpaired $G$ task, if present, one of the remaining row-two dates. These columns suffice by $C\le r$. Assign all remaining $L$ tasks any unused middle dates or left dates in rows two and three. The number of slots left empty in the late group is $\min(a,S)\le S$, so the available dates suffice.

After day $3D$ visit every unfinished task once, then visit each still unfinished task once more. All tail dates are by $3D+2k$. For a late column $p\ge D-\tau-r$, the gap from row two to any tail date is at most $D+\tau+B$; from row one it is at most $2D+\tau+B$. A paired $G$ task also starts by $2D$. The late donors reach the tail within $\tau+r+2k$. A middle row-two date has first and tail gap at most $3D/2+B$. For any free middle date, or either later row in the left group, the corresponding bound is $5D/2+B$. The gaps of whole-column $U$ tasks are $D$. All within-tail gaps are at most $2k\le D/r$. This verifies every deadline.

The [constructor and replay](../../scripts/common_deadline/check_many_slow_exceptions.py) represent the pinned common columns as ranges. The checker verifies every exceptional date, including at the exact count $k=13r/5$ with both even and odd pairing groups.

At unit density the endpoint is attained, for every multiple $r$ of five and every even $D\ge1000r^2$, by $2r$ deadlines $5D/2$ and $3r/5$ deadlines $3D$. In this construction there are $r$ pairs and $r$ late columns. Exactly $3r/5$ of their row-three dates receive a task and the other $2r/5$ are idle.

One fewer exception can exhaust the columns in this construction. Fix $r=5s$, $s\ge1$, and even $D\ge1000r^2$. Take $10s+1$ exceptions of deadline $5D/2$ and $3s-2$ of deadline $3D$. Here $k=13s-1$ and $\sum_i3D/e_i=15s-4/5<3r$. For any choice of $\tau\ge0$ consistent with the ordered intervals above, each of the $2r+1$ tasks of deadline $5D/2$ costs at least half a column: its deadline falls below $5D/2+B$. Thus $C\ge r+1$. Extending the theorem across this family requires changing the slot allocation.
