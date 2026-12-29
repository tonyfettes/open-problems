# Mixed deadlines with at most r exceptions below 2D

[Two retained pairs](two_retained_init.md) · [Earlier mixed row](mixed_middle_row.md) · [Standalone constructor and tests](../../scripts/common_deadline/check_outer_pressure.py)

**Proposed theorem.** Let $D$ be the minimum deadline. Suppose $D-r$ tasks have this deadline, $D\ge7r$, the sum of the reciprocal deadlines is at most one and **at most $r$ exceptions have deadline strictly below $2D$**. Then a three-visit schedule exists. There is no condition on the number $b$ of retained outer pairs. The proof below is a research draft.

A task of deadline $d$ needs three increasing positive dates. Its first date and both subsequent gaps must be at most $d$. No date is shared. The construction uses three rows of width $D$ and a tail. Only the first $3D$ dates are called rows. An offset $x$ denotes the three dates $x,D+x,2D+x$ in column $x$.

Here is why two kinds of sharing help. When many middle tasks can start in row two, we can put two early outer tasks in a single column, the first using rows one and three, the other using row two. When too few middle tasks are available, a middle task with a long deadline takes row two in such a column. It then has to reach a second visit in the tail. The two counting arguments in Sections 4 and 5 pay for these choices. The proof constructs the final word directly. Section 9 also describes its Hall exchanges.

## 1. Reduction and outer costs

The case $r=0$ is immediate by density. Write $k$ for the number of exceptions, in nondecreasing deadline order. If $k\le r$ use three identical rounds. While $2k\ge9r$, the last task can be removed and restored at the end in three consecutive dates. Otherwise every exceptional deadline would be at most $3(D-r+k)-3$ and their cost in units of $D/d$ would exceed $r$, since $k(D-3r)\ge3r(D-r)$. Recheck the three-round case after removal.

Use the first $r$ exceptions as middle tasks with deadlines $D+s_1,\ldots,D+s_r$. The others are outer tasks with deadlines $E_1,\ldots,E_n$, where $E_1\ge2D$. If necessary append dummy outer tasks of infinite deadline to reach $n=r+1$. They contribute zero cost. Delete their visits and close the gaps before restoring removed tasks. Thus $r<n<7r/2$. Define
$$
 t=\max\big(0,\max_j(j-(E_j-3D)_+)\big),\qquad x_+=\max(x,0).
$$
If $t=0$, use three identical rounds of the common and middle tasks, then three rounds of the outers. Otherwise fix a maximizing index $t+v$. Set
$$
 q=\max\{j-t:E_j\le3D+3r+j-t\}.
$$
Here $E_{t+v}\le3D+v$ and $0\le v\le q$. At least $t$ outer firsts are needed through day $3D$. Further,
$$
 E_j\ge3D+j-t\ (j>t),\qquad E_j>3D+3r+j-t\ (j>t+q). \tag{1}
$$

Put $F(x)=3x/(D+x)$ and $W=\sum_{i=1}^r F(s_i)$. Density yields
$$
 W\ \ge\ \sum_{j=1}^n 3D/E_j\ \ge\ t+\alpha q,\qquad
 \alpha=\frac{3D}{3D+3r+q}>\frac34. \tag{2}
$$
In fact the first $t+v$ cost at least $t+v(3D-t)/(3D+v)$ and the next $q-v$ at least $\alpha$ apiece. The coefficient of $v$ is at least $\alpha$ by $3r(3D-t)\ge tq$, using $t+q\le n<7r/2$. All middle deadlines are at most $3D+v$, so each weight is at most $2+q/(3D)$. Consequently $W\le2r+q/21$ and **$t+q<3r$**.

## 2. Choosing how many middle tasks stay active

Let $L$ count $s_i\ge D$. Initially choose the largest $a$ such that, with $d=r-a$,
$$
 s_{d+i}\ge\max(i,q,q+t-a-L)\quad(1\le i\le a). \tag{3}
$$
The empty suffix qualifies. Write $h=(t-a)_+$, $z_0=(h-L)_+$ and $Q=q+z_0$. The right side in (3) is $\max(i,Q)$. The full suffix of $L$ long tasks qualifies since $q+t<3r$. Thus $L\le a$ at this point.

If $d>0$, failure of the next longer suffix gives some $0\le i_0\le a$ with
$$
 s_{d+i_0}\le\max(i_0,Q-1). \tag{4}
$$
When $i_0\ge Q-1$, the first $d+i_0$ weights sum to at most $3i_0/7$. Otherwise they sum to at most $3dQ/(7r)+i_0$, since $Q<3r<D/2$. Use the empty prefix when $d=0$.

We must have $h\le a$. Otherwise $h>L$, the remaining $a-i_0$ tasks number at most $h-1$, and at most $L$ have weight exceeding $3/2$. Their total, including the prefix, satisfies
$$
 W\le a+3Q/7+L+(z_0-1)/2+q/21 < a+h+3q/4.
$$
This contradicts (2) since $t=a+h$. In this estimate the baseline one per remaining task absorbs the $i_0$ in the prefix estimate.

If $2a>3t$, decrease $a$ while $2a>3t+1$ and $s_{r-a+1}<a-t-\lfloor t/2\rfloor$. Reset $d=r-a$. This preserves (3) and leaves $h=0$. All first $d$ slacks are at most $3r$, by (4) and the test in this loop. The corresponding tasks are treated as common. Set
$$
 w=(a-t)_+,\quad e=\min(w,\lfloor t/2\rfloor),\quad l=w-e.
$$
If $l>0$ use Section 3. Otherwise $e=w$, $t=a+h-e$, and $he=0$.

## 3. Large surplus, l positive

Put $o=t-2e\in\{0,1\}$. Then $a=3e+o+l$, $l\ge o$, and the active slacks are at least $\max(q,l)$. The last assertion follows from the stopping test, or from $l=1$ at the odd size boundary. The following assignments complete the rows. Task indices and ranks start at one.

* Use $e$ common-style triples $(i,e+i,2e+i)$. In each column $x=D-e+i$ give outer rank $i$ the dates $x,2D+x$ and rank $e+i$ the date $D+x$.
* If $o=1$ give a common-style task $(3e+1,3e+2,D-e)$, rank $t$ day $2D-e$, and rank $t+1$ day $3D-e$.
* For $1\le i\le l-o$ use common-style triples $(3e+2o+i,a+i,D+a+i)$ and give rank $t+o+i$ day $2D+a+i$.
* Each active middle rank $i$ gets $D+i,2D+i$ for $1\le i\le a$.

Here all unnamed ranks are outer. The outer firsts of ranks above $t$ meet (1). The common-style gaps are at most $D$. The occupied offsets in each row are exactly the first $a+l-o$ and the last $e+o$ offsets. Fill remaining columns with common-style triples. Continue with Section 8, taking $p=h=m=0$, $u=a$ and no high tasks.

## 4. Ordinary case, l zero

The following symbols apply through Section 7. Let $u$ count active slacks strictly below $\max(2a,q+a)$. These tasks need the earliest slots. Define the additional number of paired columns by
$$
 p=\max\big(0,\max_{1\le j\le t}(j-2e-(E_j-2D-u)_+)\big).
$$
This ensures
$$
 E_{2e+p+i}\ge 2D+u+i\qquad(1\le i\le t-2e-p). \tag{5}
$$
Put $m=h+p$. We will use the $m$ largest slacks for **high** middle tasks, indexed in decreasing order by $S_j=s_{r+1-j}$. The other $a-m$ active tasks are **low**, indexed in increasing order. Define
$$
 C=\lceil(D+q)/2\rceil,\qquad G=\#\{i>d:s_i\ge C+2a\}.
$$
For $p>0$ put $f=\min(G,h)$, $z=(m-G)_+$. For $p=0$ put $f=0,z=z_0$. Write $J=f+z$ and
$$
 K=\lceil(D+q+u+J)/2\rceil .
$$

**Capacity claim.** We have $u+m\le a$ and every high slack is at least $K$.

To prove this, first note that the weights of the first $d+u$ tasks sum to at most
$$
 \frac{2u}3+\frac{3(d+u)}{7r}q+\frac{3d}{7r}z_0. \tag{6}
$$
Indeed an urgent weight is at most $2/3+3q/(7r)$ by $F(2a)\le2/3$ and $F'(x)\le3/D$. If the witness in (4) has $i_0\ge Q-1$, then $i_0\le u$: the $i_0$ active slacks in the witness are at most $i_0\le a$. Their joint prefix costs at most $3i_0/7$. Otherwise the first $d$ slacks are bounded by $Q$. If the adjustment of Section 2 decreased $a$ and still left $l=0$, the last deletion reached $a=3t/2$ from $a+1$ with the tested slack strictly below one, impossible. Thus (4) applies without adjustment in the ordinary case.

Suppose the claim fails. Among the $a-u$ remaining tasks allow at most $m-1$ exceptional weights, bounding all others by
$$
 1+\frac{2(q+u+J)}{21r}. \tag{7}
$$
This is legitimate if $a-u<m$ simply by counting. Otherwise it follows from a slack below $K$ and $F((D+y)/2)=1+2y/(3D+y)$. If $m=0$, the claim is immediate and the following contradiction argument is unnecessary.

**No pairs.** Here $h=m>0$. If $h\le L$, all these tasks already have slack at least $D$, above both the urgent cutoff and $K$ (use $q+t<3r$ and $a<t$). Otherwise at most $L$ exceptional weights can exceed $3/2$. Combining (6) and (7) gives
$$
 W\le a-u/3+3(q+z_0)/7+2u/21+L+(z_0-1)/2+q/21
 <t+3q/4 .
$$
Here and below we use $d+a=r$ to combine coefficients. This contradicts (2).

**Positive pairs.** Choose a maximizing index $j_0=2e+p+y$ in the definition of $p$. Thus $y\ge0$, $E_{j_0}\le2D+u+y$, and $u+y\le a+t\le3r$. Write $\eta=3(u+y)/(4D)$. The first $j_0$ terms in (2) gain at least $1/2-\eta$ each over the baseline $3D/(3D+v)\le1$, by $3D/(2D+x)\ge3/2-3x/(4D)$. Every middle weight is at most $3/2+\eta$ by the same inequality. In particular
$$
 W\ge t+3q/4+j_0(1/2-\eta). \tag{8}
$$

Among the $m-1$ exceptional allowances at least $(z-1)_+$ can use the smaller cap $3/2-9/50+2q/(21r)$, because a slack below $C+2a$ has weight at most
$$
 1+\frac{2(q+4a)}{3D+q+4a}\le 1+\frac8{25}+\frac{2q}{21r}.
$$
If there are too few tasks for all allowances, unused allowances may still be included as nonnegative excesses over one. Applying (6), (7), and the two caps gives the following upper bound, where $R=3d/(7r)+2a/(21r)$:
$$
 W\le a-u/3+3q/7+Rh+\frac{2a}{21r}(u+z)
       +(m-1)(1/2+\eta)-\frac9{50}(z-1)_+ . \tag{9}
$$
For clarity, the $q$ coefficient from (7) and the smaller caps is charged only once per remaining task. The $h$ term uses $z_0,f\le h$. Equivalently one may subtract the common $2q/(21r)$ from each remaining weight before counting excesses.

Subtract (8) from (9). Use $t=a+h-e$, $j_0=2e+p+y$ and $m=h+p$. The constant and half-unit terms give $-(1+h+y)/2$. The error satisfies
$$
 (m-1+j_0)\eta\le\frac{3}{14}u+\frac{3a}{28r}h+\frac{9}{28}y
$$
because $m-1+j_0\le a+t\le2a+h$, $u,h\le a\le r$. Also $R+3a/(28r)\le3/7$, $3/14+2/21<1/3$, and $2z/21-(9/50)(z-1)_+\le2/21$. Thus the difference is at most $-1/2+2/21<0$. This proves the capacity claim.

## 5. The crossing inequality

Put $g=t-2e-p-h=a-3e-p$. This is nonnegative by $u+m\le a$ when $h>0$, and by the definition of $p$ otherwise. The first $h$ high tasks will share their offsets with first visits of outer ranks $a+1,\ldots,a+h$. Only this section requires $h>0$, so $e=0$, $a<t$ and $q+a<3r$.

Fix $1\le j\le h$. Put $E=E_{a+j}$ and $Z=z_0$ if $p=0$, $Z=0$ otherwise. The slot bound we need is
$$
 E\ge 2D+\max\big(g+u+j,\ \min(K,D+q+u+j+Z-S_j)\big). \tag{10}
$$
The first term follows from (5). Suppose the second term fails, so that
$$
 E<2D+K,\qquad E+D+S_j<4D+q+u+j+Z. \tag{11}
$$
Put $\lambda=3D/E-1$. Then $\lambda>1/10$ since $K-1<(D+3r)/2$ by $u+J\le a$. We also have $\lambda\le1/2$. The first $a+j$ outer terms increase the lower bound in (2) by at least $(a+j)\lambda$.

At most $j-1$ middle deadlines exceed $D+S_j$, and every middle deadline is at most $E$. The top $j-1$ weights are bounded by $2-\lambda$, with an improvement of $1/2-\lambda$ for at least $B=(j-1-L)_+$ of them. For every other middle task the weight is at most
$$
 1+\lambda+\frac{3(q+u+j+Z)}{4D}.
$$
Indeed $3D/E+3D/(D+S_j)\ge12D/(E+D+S_j)\ge3-3(q+u+j+Z)/(4D)$. Apply (6) separately to the inactive and urgent prefix. The top $j-1$ lie outside this prefix by Section 4. Bounding the error on the other active tasks by $3/28$ times $q+u+j+Z$ in total, we obtain
$$
 W\le a+j-1+(a-2j+2)\lambda
       -(1/2-\lambda)B-u/3+3(q+z_0)/7+3(q+u+j+Z)/28 .
$$
Subtract this from $a+h+3q/4+(a+j)\lambda$. With $A=h-j+1\ge1$ and $Z\le z_0\le A+B$, the difference is at least
$$
 \frac{13}{28}A+(3j-2)\lambda-(\lambda+1/28)B-3j/28
 \ \ge\ \frac{13}{28}+(2j-1)/10-(4j-1)/28>0 .
$$
Here the discarded $q,u$ coefficients are positive. This contradicts (2) with the stated improvement. This proves (10).

## 6. Placing high firsts

Prescribe the order of the tail visits of the high tasks. After $q$ outer visits and $u$ urgent low thirds, use the following **early** high ranks. Empty ranges are ignored.

* For $p>0$, take $1,\ldots,f$ then $G+1,\ldots,m$.
* For $p=0$, take $L+1,\ldots,h$ then $1,\ldots,\min(L,h)$.

After all remaining low thirds, the **late** high ranks are $h+1,\ldots,\min(G,m)$ if $p>0$. There are none if $p=0$. Every high rank occurs once in these lists. Its second visit is at $3D+\tau_j$, where $\tau_j$ is its position counting from the start of the tail.

**Crossing high ranks $1\le j\le h$.** Put $x_0=g+u$ and assign
$$
 x_j=\max(x_{j-1}+1,D+\tau_j-S_j).
$$
Give high $j$ day $D+x_j$ and outer $a+j$ day $2D+x_j$.

We show $x_j\le K\le S_j$. If $p>0$ then $\tau_j=q+u+j$ throughout these ranks. If $G<h$ then $J=m$, and $x_j\le K-m+j$ by $2K\ge D+q+u+m$ and $g+u+m\le2a<K$. If $G\ge h$ then $S_j\ge C+2a$, hence $x_j\le C-a$ by $u+h\le a$ and $g+u+h\le2a<C-a$.

For $p=0$, a rank $j\le L$ has $\tau_j=q+u+z_0+j$ and $S_j\ge D$. Its bound from the recurrence propagates to rank $i\ge j$ as at most $q+u+z_0+i$. At $i=h$ this is at most $K$ since $q+u+z_0+2h\le q+a+2h<D$. For $j>L$ we have $\tau_j=q+u+j-L$ and $S_j\ge K$. Propagating to rank $h$ gives at most $D+q+u+z_0-K\le K$. The initial term gives at most $g+u+h\le2a<K$.

Because the $S_j$ decrease, in both cases the recurrence also gives
$$
 x_j\le\max(g+u+j,D+q+u+j+Z-S_j).
$$
An outer first past its deadline would now satisfy both inequalities in (11), which is impossible. This verifies the shared offsets and both middle waits.

**Paired high ranks $j=h+i$, $1\le i\le p$.** Use
$$
 X_i=\begin{cases}
 C-a+i & j\le G,\\
 K-m+j & j>G.
 \end{cases}
$$
Give outer rank $2e+i$ days $X_i,2D+X_i$, and high $j$ day $D+X_i$. For a late high, $S_j\ge C+2a$, $\tau_j\le q+a$ and $D+q+a-S_j\le C-a$. For an early high with $j>G$, $\tau_j=q+u+J-m+j$, so $D+\tau_j-S_j\le K-m+j$. In both cases $X_i\le S_j$.

All paired offsets exceed $2a$, since $C-a>2a$. When $G<h$ the crossing offsets end by $K-m+h$. When $G\ge h$ they end by $C-a$, the late paired offsets end by $C-z$ (using $m\le a$), and any early paired offsets start at $K-z+1$. Thus no two columns collide. All these offsets are at most $K$, and $K\le D-e$ by $q+u+J\le q+a<4r$ and $e\le r/3$.

## 7. Filling the ordinary rows

Set $\ell=a-m=3e+g-h$ for the number of low tasks. The following placements complement Section 6.

* For $1\le i\le e$ use the common-style triple $(i,e+i,2e+i)$. At $x=D-e+i$ give outer rank $i$ dates $x,2D+x$ and rank $e+i$ day $D+x$.
* For $1\le i\le g$ use the common-style triple $(3e+i,3e+g+i,D+u+i)$. Its last gap is at most $D$ because $u\le\ell\le3e+g$. Give outer rank $2e+p+i$ day $2D+u+i$ by (5).
* Give low ranks $i=1,\ldots,u$ first and second dates $D+i,2D+i$. Give the remaining low ranks in order the same two rows at the unused offsets in $[g+u+1,2g+3e]$ in increasing order. There are enough: at most $h$ crossings interrupt this interval, leaving at least $\ell-u$ places. The offset of rank $i$ is at least $i$ and at most $2a$. A nonurgent low has slack at least $\max(2a,q+a)$.

The occupied offsets of rows two and three now agree. Apart from the paired columns and last $e$ columns, the first row has used precisely the prefix of length $3e+2g$, and each other row has used that many offsets. Consequently the sorted unused offsets $y$ of row two and $x$ of row one satisfy $y_j\le x_j$. Give the remaining common-style tasks $(x_j,D+y_j,2D+y_j)$. This includes the case when $g=0$.

## 8. Completing either calendar

Assign the first $d$ common-style triples to the inactive exceptions, taking the explicitly listed triples first, then the triples filled by rank. Use actual common tasks for the others. Put $q'=\max(q,l)$. Append the following lists in order.

1. Outer ranks $t+1,\ldots,t+q'$. The first $l$ get seconds, the others firsts.
2. The $u$ urgent low thirds, the early high seconds, the remaining low thirds, then the late high seconds, as in Section 6. In Section 3 all $a$ middle tasks are urgent lows.
3. Outer ranks $t+q'+1,\ldots,n$ get firsts.
4. Outer ranks through $t$ still needing seconds, then ranks $t+l+1,\ldots,n$ get seconds.
5. All high thirds, then all outer thirds.

Use increasing task order within each group except where Section 6 prescribes the order. Each task gets three dates, so the tail has length $3n$. Outer first visits in lists 1 and 3 meet (1), the latter occurring at $3D+a+j-t$. Each low starts within its deadline, has gap $D$ to its second, and reaches its third: the final gap is $D+q'$ for urgent lows and at most $D+q+a$ for nonurgent lows. A high third is within $2n<D$ days of its preceding tail visit.

All outer seconds in the tail occur by $3D+2n$. A first in row three or later can reach this day since $2n<D$. A first at $2D-e+i$ can also reach it: more precisely list 4 ends at $3D+2n-m$ and the first $e$ such seconds have tail positions at most $a+n+e$. Thus their gaps are at most $D+a+n+2e<2D$. The odd extra first at $2D-e$ has the same bound with one extra day, since $a\le r$, $n<7r/2$, $2e\le 2r/3$. An outer with second in row three at $2D+X$ has last gap $D+2n+j-X$ at outer rank $j$. For paired ranks we use their actual tail positions $2n+2e+i$, so it suffices that $2e+i\le X$, true by $X>2a$. For the last $e$ columns, the corresponding tail positions are $2n+i$, and $i\le D-e+i$. All other outer last gaps are at most $3n<2D$.

This finishes the constructive argument. The algorithm needs only scans and marking columns. For (3), test all suffixes with the running minimum of $s_i-i$. The verifier additionally uses rational arithmetic, and the optional chain checks recompute matchings.

## 9. A monotone chain on the core

Work on the possibly padded core with $t>0$. Let $o=0$ in the ordinary case. Let the donors be the outer ranks through $t$ whose second visits are in the tail. There are
$$
 N=t-e-p
$$
such tasks, possibly zero. Initialize by putting their anchors on the last $N$ common third visits, omitting those visits and reserving the donors' original tail seconds as vacancies. Only the anchors change. At each step release any one donor back to its vacancy and restore the omitted common third.

Here are details of the date bounds. The stolen dates are the $N$ dates ending at $3D-e-o$. In the ordinary case all other used offsets before the last $e$ columns are at most $\max(2a,K)$, which is at most $D-t$ by $q+t<3r$, $a\le r$, $t\le2r$ and $D\ge7r$. In the large surplus case the only earlier used offsets are at most $a+l\le2r$. The last $N$ rank-filled triples belong to actual common tasks by the labeling order and $D\ge7r$. Donor firsts precede the stolen dates. A donor's first return only moves earlier, and the last gap is at most $3n+t+1\le2D$.

If $j$ anchors remain to release, there is a partial matching missing exactly $j$ visits. To see that rematching cannot do better, take $P=3D+\max(v,l)$. Count the following whole [anchor windows](../hall_exchange/hall_deficiency_one.md) in the prefix through $P$.

| Group | Number |
|---|---:|
| Common-style triples | $3(D-a)$ |
| Active middle firsts and low seconds | $2a-m$ |
| Outer firsts through rank $t+\max(v,l)$ | $t+\max(v,l)$ |
| Fixed outer seconds in row three and list 1 | $e+p+l$ |
| Still displaced anchors | $j$ |

The inactive exceptions have slack at most $3r$ and anchor at most $D+2r$. Indeed the first $d$ common-style triples use early anchors or rank-filled row-two offsets at most $d+2a\le2r$. Hence their third windows end by $3D$. True common anchors are at most $2D$. All middle first windows end by $E_1\le3D+v$. Outer ranks through $t+v$ have deadlines at most $3D+v$. Any additional ones through $t+l$ have anchors in list 1. The sum is $P+j$ since $m=h+p$ and $a=t-h+e+l$. This proves deficiency exactly $j$, independently of the release order.

The chain concerns this chosen core initialization. The construction of a full schedule survives dummy deletion and restoration of a peeled suffix. There is no claim that those operations preserve the chain distances.

## 10. Reproduction and an example

Run from the repository root with assertions enabled.

~~~sh
python3 -B 3-Visits/scripts/common_deadline/check_outer_pressure.py
~~~

The script is standalone. The public function `schedule(D, r, ds)` accepts the sorted exceptional deadlines as a tuple. It returns three dates per task, with the common tasks first. Use `chain=True` for the extra core checks. The script verifies the final calendar against the original deadlines. The optional check reverses the releases and recomputes deficiency by matching interval jobs in order of right endpoint to their earliest unused eligible slot.

A case with more than two retained pairs is $D=84$, $r=12$ with exceptional deadlines
$$
 (144)^{12},\quad 168,\quad (252)^{12}.
$$
Here $t=13$, $q=0$, $a=12$, $h=p=1$, and $u=0$. The compressed terminal test keeps all thirteen outer ranks. The first outer and a high task share column 43. They get triples $(43,211,279)$ and $(127,254,277)$. A different high task and the last outer share offset 25 in rows two and three, getting $(109,253,278)$ and $(193,276,291)$. There are twelve donor releases. This exercises the branch where both kinds of high tasks need early tail dates.

The tests replay 22,134 small grid cases, 460 explicit boundary cases and 9,971 seeded profiles. There are 7,990 with at least three retained pairs before reductions. The checker also recomputes all intermediate deficiencies on 1,162 cores, including zero-length paths. Branch counts overlap. They are regression evidence only. The key mathematical checks for review are the excess-weight estimate (9), the crossing inequality in Section 5, and the special placement when $l>0$.
