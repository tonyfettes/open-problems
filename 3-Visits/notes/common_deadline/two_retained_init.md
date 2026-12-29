# Two retained outer pairs admit a multi-defect initialization

[Single displacement](single_displacement_init.md) · [Strict interleaving](interleaved.md) · [Mixed row](mixed_middle_row.md) · [Constructor and checks](../../scripts/common_deadline/check_two_retained_init.py)

**Theorem.** Let $D\ge7r$, $r\ge2$. There are $D-r$ tasks of deadline $D$ and $2r+m$ exceptions of larger deadlines, in increasing order, where $0<m<5r/2$. Assume density at most one. Write the first $r$ exceptional deadlines as $D+s_i$ and the remaining $n=r+m$ deadlines as $E_j$. Suppose $E_1\ge2D$ and exactly two outer pairs survive the compressed terminal-pair test. Equivalently,
$$
 E_2\le3D-2r+2,\qquad E_j\ge3D-2r+2j-1\quad(3\le j\le n). \tag{1}
$$
Then there is a full schedule. There is also an explicit partial schedule of deficiency $b_0\in[1,r]$ and a path of $b_0$ single-anchor relocations along which the deficiency decreases by exactly one per step. Neither initial peeling nor strict interleaving is needed. The construction takes linear time on sorted input, excluding the optional verification of all intermediate states and counting arithmetic operations at unit cost.

The terminal test at rank $j$ deletes the pair when $E_j-D\ge2(D-r+j)-1$, giving (1). The proof uses the resulting **deadline inequalities**. It changes the compressed calendar. In particular, some middle tasks may finish before any tail date and the tail begins after $3D$ rather than $H=3D+2m$. The construction gives the final word directly, so a search over anchor states is unnecessary. Section 6 gives the corresponding initialization and a certificate for every step.

The degenerate $r=1$ case also admits one move. The three smallest exceptions have deadlines at most $3D$ by (1), hence density forces exactly three exceptions all of deadline $3D$. Use common columns $1,\ldots,D-1$ and exceptional triples $(iD,3D+i,3D+3+i)$ for $1\le i\le3$. Temporarily move the first exceptional anchor to $3D-1$, omitting the corresponding common third. Through $3D$ the common windows, the three exceptional first windows and that anchor force one excess. Restoring the anchor completes the schedule.

The change is essential for a universal result. For $r\ge12$, take $D=7r$, $m=2$ and exceptional deadlines
$$
 (D+1)^2,\quad (2D+1)^r,\quad (3D+4)^r
$$
with multiplicities in superscripts. Their cost in units of $D/e$ is less than $2+r/2+r/3\le r$. This is the strictly interleaved case. No round suffix peels off, since retaining fewer than $r+2$ exceptions would start the suffix no earlier than $3(D-r)+1>2D+1$, and retaining at least $r+2$ would start it no earlier than $3(D+2)+1>3D+4$. The first two tasks cannot keep even the earliest old tail date, since $3(D+1)<H+1$. Allowing more steals while requiring each middle task to retain a tail visit cannot fix this.

## 1. How many outer firsts must be early?

Define
$$
 t=\max_j\{j-(E_j-3D)_+\},\qquad
 q=\max\{j-t:E_j\le3D+3r+j-t\}.
$$
Write $x_+=\max(x,0)$. Take a maximizing rank $t+v$ for the first maximum. Then $0\le v\le q$ and $E_{t+v}\le3D+v$. Thus at least $t$ outer first visits must occur by $3D$. Equation (1) gives $2\le t\le r$. The two useful lower bounds are
$$
 E_j\ge3D+j-t\quad(j>t),\qquad E_j>3D+3r+j-t\quad(j>t+q). \tag{2}
$$
This separates the long tail even when some deadlines are arbitrarily large.

Use $c=2$ if $E_2=2D$, $c=1$ otherwise if $E_1\le2D+r$, and $c=0$ otherwise. Put $\beta_c=0,2/5,1$ respectively for $c=0,1,2$. With $f(x)=3x/(D+x)$, density gives
$$
 2r>W:=\sum_{i=1}^r f(s_i)
 \ \ge\ \sum_{j=1}^n\frac{3D}{E_j}
 \ \ge\ t+\alpha q+\beta_c,\qquad
 \alpha=\frac{3D}{3D+3r+q}>\frac34. \tag{3}
$$
Indeed $D+s_r\le E_2<3D$. The first $t+v$ outer terms cost at least $t+v(3D-t)/(3D+v)$ and the next $q-v$ at least $\alpha$ each. The coefficient of $v$ is at least $\alpha$, since $v\le q$, $t\le r$ and $3r(3D-t)\ge tq$. Relative to the baseline $3D/(3D+v)\le1$, the first one or two terms add at least $\beta_c$. Finally $q\le n<7r/2$ implies the stated bound on $\alpha$. In particular $q<4(2r-t)/3$.

## 2. Choosing the middle tasks

A middle task treated as common will finish within three rows. Among the others, a low task needs two row visits and a high task needs only one. We must find enough high tasks to accommodate the outer firsts.

Let $L$ count $s_i\ge D$. Choose the **least** $d_0$ in $[0,r]$ such that, with $A=r-d_0$,
$$
 s_{d_0+i}\ge\max(i,q,q+t-A-L)\qquad(1\le i\le A). \tag{4}
$$
The empty suffix qualifies. Suffix minima of $s_i-i$ give a linear scan. Put
$$
 h=(t-A)_+,\quad z=(h-L)_+,\quad Q=q+z,\quad
 K=\lceil(D+Q)/2\rceil.
$$
Thus (4) requires $s_{d_0+i}\ge\max(i,Q)$. We have $Q\le q+t<3r$, $K<D$ and $A\ge L$ because the entire suffix with $s_i\ge D$ qualifies.

**Claim.** $h\le A$ and the largest $h$ slacks are at least $K$.

Here is the quantitative use of minimality. If $d_0>0$, failure at $d_0-1$ gives some $0\le u\le A$ with
$$
 s_{d_0+u}\le\max(u,Q-1).
$$
The first $d_0+u$ weights sum to at most
$$
 \frac{3d_0}{7r}(Q-1)_+ + u. \tag{5}
$$
If $u\ge Q-1$, their sum is at most $3u/7$ using $d_0+u\le r$. Otherwise bound the first $d_0$ individually by $3(Q-1)/(7r)$ and the other $u$ by one, since $Q<3r<D/2$. For $d_0=0$ take $u=0$ and the empty prefix. The rest contains $A-u$ tasks.

If $h\le L$ the claim follows. Otherwise failure of either part leaves at most $h-1$ of the remaining tasks with slack at least $K$, using $A<h$ in the size failure. A slack below $K$ has weight at most $1+2Q/(3D)$. Among the large slacks at most $L$ have weight above $3/2$, and all weights are below two. Adding (5) yields
$$
 W\le A+\frac{3d_0}{7r}Q+\frac{2A}{21r}Q+L+\frac{z-1}{2}
 \le A+\frac37(q+z)+L+\frac{z-1}{2}<t+\frac34q,
$$
since $t=A+L+z$. This contradicts (3).

### Small sizes

We record the boundary details because the two earliest outer firsts consume different slots when their deadlines tie. From (5), if every weight is at most $U\ge1$, then
$$
 W\le UA+\frac37(Q-1)_+. \tag{6}
$$
If $d_0>0$ and $Q\le1$, then $u\ge1$ and the stronger bound $W\le U(A-1)+3/7$ holds. We may use $U=2,8/5,3/2$ for $c=0,1,2$ respectively.

* We have $A\ge2$. Otherwise $h\le A$ implies $A=h=1,t=2$. Equation (6) gives $W\le2+3q/7$, strictly below two for $q=0$ because each weight is strictly below two and the nonempty prefix then requires $u\ge1$.
* For $c=1$, $A=2$ requires $t=2,q=0,r=2$. Indeed if $h>0$, (6) gives at most $16/5+3(q+h-1)/7<2+h+3q/4+2/5$. For $h=0$, $q\ge2$ is excluded by (6). For $q\le1$ the stronger bound excludes $d_0>0$. At $r=2,q=1$ we have $\alpha\ge42/49>4/5$, also impossible.
* For $c=2$, $A=2$ is impossible by (6) and (3), with strictness at $t=2,q=0$ because there are more than two outer terms. If $A=3$, $h>0$ is impossible since $9/2+3(q+h-1)/7<3+h+3q/4+1$. If $t=3$ then $q=0$ by (6), and $d_0=0$ by the stronger bound. In that case $r=3$, $W\ge4$ implies $f(s_3)\ge4/3$, hence $2s_3\ge D+1$.

### Final size adjustment

Start at $a=A$. While $a>\max(t,2+c)$ and $s_{r-a+1}<a-t$, decrease $a$ by one. This only shortens a suffix with $h=z=0$. It keeps (4)'s rank and $Q$ bounds on that suffix. Set $d=r-a$. All discarded slacks are at most $3r$, by the failure witness above for the original prefix and the test in this loop for subsequent removals.

Call $c=1,a=2$ the two-task boundary and $c=2,a=3$ the three-task boundary. Write $\epsilon=1$ in the three-task boundary only, zero elsewhere. There, if $t=3$, override $h=z=1$ and $K=\lceil(D+1)/2\rceil$ using the last inequality of the preceding paragraph. In all cases put
$$
 \ell=a-h,\quad g=a-c,\quad b'=a+h-\epsilon,\quad w=b'-t,\quad p=\max(q,w).
$$
Thus $t\le b'\le r$, $0\le w\le p\le n-t$ and $p>q$ implies $h=0$. When $p>q$ the active slacks are at least $p$, except possibly when $p\le2$. Indeed if the loop stops at its size floor with $a>t$, then $a-t\le2$. The first $d$ exceptions now use common triples, the next $\ell$ are low, and the last $h$ are high.

## 3. Three rows of width D

Each row uses offsets $1,\ldots,D$. An offset $x$ in row two means day $D+x$. Start with $D-a$ common-style tasks, including the first $d$ exceptions. Of these, $g$ are early. Give early task $i$ the first two dates $i,g+i$. Give it third date $2g+i$ if $i\le c$, otherwise $D+\ell+i-c$. In the three-task boundary $g=1$ and only the first rule is used. The waits are legal by $\ell\le a$. The remaining common-style tasks have first dates
$$
 f_j=2a-c+j-\epsilon,\qquad 1\le j\le D-2a+c.
$$
These fill row one except for day $D$ in the three-task boundary.

**Low tasks.** Give rank $i\le\ell$ first date $D+i$ and second date $2D+i+\delta_i$. Use $\delta_i=1$ for $c=0,1$ and zero for $c=2$. Apply two adjustments.

* If $c=0,\ell=r,i=r$, use $\delta_i=2$.
* If $c=2,p>q,p\le2$, use $\delta_i=1$ throughout.

**High tasks.** Give rank $j\le h$ first date $D+K-z+j$.

**Outer firsts through row three.** Place ranks $1,\ldots,b'$ as follows.

| Case | First dates of ranks one and two |
|---|---|
| $c=0$ | $2D+1,\ 2D+\min(r+1,\ell+2)$ |
| $c=1$ | $2D-2r+1,\ 2D+1$ |
| $c=2$ | $2D-2r+1,\ 2D-2r+2$ |
| Two-task boundary, overriding $c=1$ | $D+3,\ 2D+1$ |
| Three-task boundary, overriding $c=2$ | $D,\ 2D$ |

In the three-task boundary also give outer rank one day $3D$ as second. Give ranks $3\le j\le b'$ first date $3D-2r+j$. All these firsts meet (1) and the definitions of $c$. For $c=0$ the second outer first fits between the low seconds or just after them by the adjustment at $\ell=r$.

**Fill the remaining slots by rank.** Let $x,y$ list the unused offsets of rows two and three respectively. Assign the remaining common triples
$$
 (f_j,D+x_j,2D+y_j).
$$
Both lists have length $D-2a+c$. We detail the check that $y_j\le x_j\le f_j$.

Outside the two boundaries, the used row-two offsets start with $[1,\ell+a-2c]$ from low firsts and early thirds. Next come the $h$ high firsts, then the $c$ outer firsts near the right. When $h>0$ we have $2h\le t$ and $q+2h\le q+t<3r$. Hence $K-z+1>2r$ and $K-z+h\le D-2r$ by $D\ge7r$. The first group of used row-three offsets comprises $\ell$ low seconds and $2-c$ outer firsts. Their count is at most $\ell+a-2c$ since $a\ge2+c$. The later used offsets of row three begin no earlier than $D-2r+3$, after all used offsets of row two. Thus at every offset the number already used in row two is at least the number used in row three. This proves the first inequality. The second follows from the total $2a-c$ used offsets of row two.

In the two-task boundary both rows use offsets $1,2,3$ before rank filling. In the three-task boundary row two uses $1,\ldots,\ell$ and $D$, with one extra offset $K$ if $t=3$. Row three uses $1,\ldots,\ell$ and $D$, with one extra offset $D-2r+3$ if $t=3$. Here $K\le D-2r+3$ when used. The same count works, and excluding $D$ leaves only three used offsets below $D$ in row two, as required by $f_j=3+j$.

Give the first $d$ common-style triples (early first, then in increasing rank) to the discarded exceptions. This order will matter in the deficiency proof.

## 4. Tail order

Starting at $3D+1$, append the following lists. Every range is inclusive and in increasing order. Empty ranges contribute nothing.

1. Outer ranks $t+1,\ldots,t+p$. The first $w$ of these get seconds, the rest firsts.
2. High ranks $1,\ldots,z$ get seconds, all low ranks get thirds, then high ranks $z+1,\ldots,h$ get seconds.
3. Only in the two-task boundary, outer rank one gets its second here.
4. Outer ranks $t+p+1,\ldots,n$ get firsts.
5. Outer ranks $1,\ldots,t$ still needing seconds get them, then ranks $b'+1,\ldots,n$ get seconds.
6. All high ranks get thirds, then all outer ranks get thirds.

Each label now occurs exactly three times, so this tail has length $3n$. The checks below use $q+t<3r$, $w+t=b'\le r$, $a\le r$ and $n<7r/2$.

* A low task starts within its bound by (4), and its next gap is $D+\delta_i$, legal even for the exceptional $\delta_r=2$ since $s_r\ge r\ge2$. Its last gap is $D+p+z-\delta_i$. For $p=q$ this fits by (4), with the special $t=3$ override using $p=0,z=1$. For $p>q$ use the final size adjustment and $\delta_i\ge1$ when $p\le2$.
* For $j\le z$, the high first is at most $D+K$ and the next gap is $2D+p+z-K\le D+K$ since $p=q$ and $2K\ge D+q+z$. The other high tasks have deadlines at least $2D$, because $h-z\le L$ and they are the largest ranks. Their first offsets are at least $K+1$, and $p+a\le q+t<3r$ when $h>0$, so they reach their seconds. From the beginning of list 2 to the end of the high thirds there are at most $a+n+h\le r+n<D$ dates. This also covers the three-task boundary.
* The outer firsts in list 1 meet the first bound in (2). Those in list 4 occur at most at $3D+j-t+a+1$ for rank $j$, so meet the second bound in (2).
* All outer seconds in the tail occur by $3D+a+n$, since the high thirds and outer thirds are last. A first in row three or later can reach these dates since $a+n<D$. Ordinary row-two outer firsts are at least $2D-2r+1$, and $a+n+2r<7r\le D$. In the two-task boundary rank one returns at $3D+3$ from $D+3$. In the three-task boundary rank one returns at $3D$ from $D$. Every outer last gap is at most $3n<2D$.

This proves the schedule assertion.

## 5. Example where the old tail is out of reach

For $r=12,D=84,m=2$ in the opening family the algorithm gives $t=10$, $v=4$, $q=4$, $a=10$, $h=0$ and $c=1$. The two exceptional tasks of deadline 85 get triples $(1,10,19)$ and $(2,11,95)$. Both finish before the original tail could start. Four outer tasks start at $253,\ldots,256$, and the ten low thirds occupy $257,\ldots,266$. The next section temporarily moves the first ten outer seconds from $267,\ldots,276$ to $243,\ldots,252$. The critical prefix ends at day 256.

## 6. Initialization and exact deficiency at every release

Use the [three Hall windows](../hall_exchange/hall_deficiency_one.md) for each second-visit anchor. For a deadline $e$, anchor $b$ and horizon $T=3(D+n)$ they are
$$
 [\max(1,b-e),\min(e,b-1)],\qquad \{b\},\qquad [b+1,\min(T,b+e)].
$$
A step relocates one anchor to a date unoccupied by other anchors.

Use outer ranks $1+\epsilon,\ldots,t$ as donors, so $b_0=t-\epsilon$. Instead of their tail seconds, give them, in order, the last $b_0$ late common third dates
$$
 3D-t+1,\ldots,3D-\epsilon.
$$
These dates are available since every ordinary row-three outer first is at most $3D-r$ and the only reserved day above that range is $3D$ in the three-task boundary. The displaced tasks really have deadline $D$ since the first $d$ common-style triples were given to discarded exceptions. Each donor retains its first and third. Its new second is later than its first and earlier than the prescribed second, and the last gap is at most $3n+t<2D$.

Start with these steals and restore one donor at a time, in any order. A release puts its anchor on the unused tail date reserved for it and restores exactly the displaced common third. If $j$ donors remain to release, the partial word matches all but $j$ windows. For the reverse bound put
$$
 b_*=\max(v,w),\qquad P=3D+b_*.
$$
The following windows are wholly contained in $[1,P]$.

| Group | Count |
|---|---:|
| Common-style triples and active middle visits in the rows | $3(D-a)+2\ell+h=3D-b'-\epsilon$ |
| First visits of outer ranks through $t+b_*$ | $t+b_*$ |
| Outer seconds of ranks $t+1,\ldots,t+w$ | $w$ |
| The stationary second in the three-task boundary | $\epsilon$ |
| Unreleased donor anchors | $j$ |

For the first row of the table, true common thirds are due by $3D$. Each of the $d$ discarded exceptions has slack at most $3r$ and an anchor at most $D+2r$, since a late anchor among these has offset at most $2a-c+d\le2r$. Every middle first window ends by its deadline, at most $E_2<3D$. The low anchors themselves are in row three. For the second row of the table, ranks through $t+v$ have deadlines at most $3D+v$. If $w>v$, the remaining ranks through $t+w$ have anchors by $3D+w$ in list 1. These facts persist under every release.

The total is $P+j$, proving deficiency exactly $j$. In particular the initial deficiency and the number of steps are both $t-\epsilon$. This count concerns a deliberately constructed start. It is not a lower bound on all possible initializations.

## 7. Reproduction and scope

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_two_retained_init.py
~~~

Use `construct(D, r, ds, chain=False)` on a sorted tuple of exceptional deadlines for the direct schedule. With the default chain check, `observe(remaining, triples)` can record each state. Dates start at one. Labels are ordered with the common tasks first.

The constructor checks every visit against its actual deadline and verifies the full partition of dates. Chain checks also rebuild the Hall windows, compare prefix counts with a maximum matching and replay each partial word. The seeded cases include both tight and very long outer deadlines, both small boundaries, and $m>r$. The seeded and targeted checks replay 7,850 words, including 624 complete chains, counting the worked example only once. The finite checks are regression tests. The theorem uses only the inequalities above.

The result settles the $b=2$ slice under the stated mixed assumptions. For $b\ge3$, (1) no longer guarantees the proposed row-three first dates for ranks $3,\ldots,b$. Extending the construction requires handling these additional early demands and their effect on the sorted common visits.
