# $g,2g\pm1$ and one arbitrary deadline with small multiplicities at the extremes

**Theorem.** Suppose $m$ tasks have deadline $g$ and $n$ have deadline $D=2g+c$ ($c=-1$ or $1$), with one additional task of deadline $e$. At density at most one, three visits are schedulable whenever $m\le2$ or $g-m\le2$.

If either of $m,n$ is zero, use the two-class clock construction. If either equals one, use the [theorem for one common deadline and two exceptions](../common_deadline/two_exceptional_tasks.md). Assume $m,n\ge2$. Set $r=g-m$ and $R=2r-n$. The density bound gives

$$
Rg+cr>0,\qquad e\ge e_0=\left\lceil\frac{g(2g+c)}{Rg+cr}\right\rceil .
$$

Since $r<g$, necessarily $R\ge0$, and when $c=-1$ we must have $R\ge1$. First suppose $g\ge6$.

## Only two tasks of deadline $g$

Here $m=2,\ r=g-2$. The two short tasks $A,B$ and the exceptional task $X$ can use $D-n=4+R+c$ residues modulo $D$. The table gives their actual visit days. The last column counts the distinct residues occupied by these nine days. The remaining residues suffice to give each long task an arithmetic progression of period $D$.

| $c$ | $R$ | Days for $A$ | Days for $B$ | Days for $X$ | Residues used |
| ---: | ---: | --- | --- | --- | ---: |
| $+1$ | $0$ | $1,2,3$ | $4,g+2,2g+2$ | $2g+3,2g+4,2g+5$ | 5 |
| $+1$ | $1$ | $1,2,3$ | $4,g+3,2g+3$ | $g,2g+2,2g+4$ | 6 |
| $+1$ | $\ge2$ | $2,g+2,2g+2$ | $4,g+3,2g+3$ | $1,3,5$ | 7 |
| $-1$ | $2$ | $1,2,3$ | $g,2g,2g+1$ | $g+1,2g+2,3g-1$ | 5 |
| $-1$ | $\ge3$ | $1,g+1,2g+1$ | $g,2g,2g+2$ | $2,3,4$ | 6 |

The nine days in each row are distinct, and the three gaps for each of $A,B$ are at most $g$. The five rows require only $e\ge2g+3,\ g+2,\ 2,\ g+1,\ 2$, respectively. The density lower bound on the exceptional deadline exceeds $2g+5$ in row one, $g+1$ in row two, and $g$ in row four. For the two rows requiring only $e\ge2$, positivity of the other tasks' density suffices.

In the remaining case $c=-1,R=1$ we have $n=2g-5$ and $e\ge g(2g-1)/2\ge3(m+n)+1$. Schedule the ordinary tasks using the two-class clocks, then put $X$ on the last three days.

## Short tasks leave only one or two columns free

Now $r=g-m\le2$ and $n\ge2$. From $R\ge0$ we get $n\le2r$.

- If $n=2r$ we must have $c=1$ and $e\ge g(2g+1)/r$. For $g\ge6,r\le2$ this yields $e\ge3(m+n)+1$, so $X$ can follow all ordinary tasks. This covers $r=1$.
- If $r=2,n=2$ then $e\ge g$. Indeed the density lower bound is $g(2g+c)/(2g+2c)$, which strictly exceeds $g-1$ for $c=1$ and $g$ for $c=-1$. All $N=g+1$ tasks have deadline at least $N-1$, so the [minimum-deadline theorem](../density_bounds/three_visits.md) applies.
- If $r=2,n=3$, partition the three long tasks and $X$ into pairs $U,V$. In each $g$-day block reserve columns 3 and 4, giving the others to the $m$ short tasks in fixed order. Use three such blocks. Put $U,V,U'$ in their respective free slots, then append $V,U',V$. If $c=1$, let $U$ consist of two ordinary long tasks and take $U'=U$. If $c=-1$, take $U=(X,L)$ with ordinary long task $L$ and set $U'=(L,X)$.

In the last construction, $c=1$ gives $e\ge2g-2$ and $c=-1$ gives $e\ge2g+1$ by substituting into the density lower bound $g(2g+c)/(g+2c)$. The tasks in $V$ first appear on days $g+3,g+4$, both no later than $2g-2$, and their subsequent gaps are $2g-2,4$. The tasks in $U$ first appear in block one. In the same order the first return gap is $2g$. With reversed order $L$ moves one slot earlier and $X$ one slot later. Their last gaps both equal $g$.

## Small scales

For $1\le g\le5$ and both signs of the offset, enumerate ordinary multiplicities and take the tightest integer $e_0$ whenever the denominator is positive. Complete visit words for all 150 instances were generated and checked day by day for three visits and every deadline. The program implements the table constructions and verifies 10,400 larger endpoint instances in the same way. [Construction and checker](../../scripts/calendars/check_near_binary_sparse.py)
