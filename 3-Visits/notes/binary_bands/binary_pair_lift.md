# A three-row schedule with common long deadline $2g$

**Theorem.** Suppose $m$ short tasks have arbitrary positive integer deadlines $d_i\ge g-1$. Add $2r$ tasks of deadline exactly $2g$, where $r=g-m\ge0$. Let $g-1$ have short-task multiplicity $h$. If density is at most one and either $h=0$ or $r\ge h+2$, a 3-Visits schedule exists. Positive offsets $d_i-g$ may have any number of distinct values of arbitrary size. [Construction and day-by-day verification](../../scripts/calendars/check_binary_pair_lift.py)

## Reducing the long-deadline conditions to positions in the outer rows

Split the long tasks equally into lists $X,Y$ of length $r$. Draw three rows of $g$ cells and place each short task once per row. Fill the remaining cells in rows one and three with $X$ in identical order, and those in row two with $Y$ in order. Append the three lists $Y,X,Y$.

If the position of rank $j$ for $X$ in row one has column $u_j$ and that of rank $j$ for $X$ in row three has column $v_j$, it suffices that $v_j\le u_j$. Its first return gap is $2g+v_j-u_j$ and its second is $g+r+j-v_j\le 2g$. If the position of rank $j$ for $Y$ in row two has column $z_j$, its first visit is $g+z_j\le2g$ and its return gaps are $2g+j-z_j\le2g$ and $2r\le2g$.

Thus the outer rows can use the same set of short-task columns, with left- and right-moving short tasks exchanging columns. Row two need only avoid collisions. If $h=0$, repeat each row unchanged. Assume $h>0$ and write $s_i=d_i-g$. Short-task density is at most $m/g$, while
$$
\frac1{g+s}=\frac1g-\frac{s}{g^2}+\frac{s^2}{g^2(g+s)} .
$$
so $\sum_i s_i\ge\sum_i s_i^2/d_i>0$. Thus the positive offsets sum to at least $h+1$. Reduce some of them to obtain effective positive offsets $p_1,\ldots,p_k$ totaling exactly $h+1$. Treat the other nonnegative offsets as zero.

## Using positive offsets to pay for leftward moves

Use zero-based local columns. For an even effective offset $p>0$ use a block of length $2p+1$. The positive task occupies columns $0,p,2p$ in the three rows. Also include $p$ negative tasks starting in $2,4,\ldots,2p$ and moving left by one in each successive row. In the middle row the negative tasks occupy odd columns and the positive task an even column. The occupied columns in both outer rows are $0,2,\ldots,2p$.

Combine all odd positive offsets $p_1,\ldots,p_k$ into one block if any exist. Put
$$
H=\sum_{i=1}^k p_i-1,\qquad
x_1=0,\quad x_j=2\sum_{i<j}p_i-1\ (2\le j\le k),\quad x_{k+1}=2H.
$$
Use a block of length $2H+1$. Positive task $j$ moves from $x_j$ in row one to $x_{j+1}$ in row three, using middle column $x_1+p_1-1$ for the first task or $x_j+p_j$ for the others. For $k=1$ this gives $0,p_1-1,2p_1-2$. For $k\ge2$ the first and last tasks each move a total of $2p_j-1$ in two steps, and each internal task moves $p_j$ per step. The middle columns are distinct and even. Add $H$ negative tasks starting in $2,4,\ldots,2H$, moving left one place per row. Their middle columns are odd. At the endpoints the internal nodes $x_2,\ldots,x_k$ are odd, and both outer rows occupy the same odd columns together with $0,2,\ldots,2H$. This also covers $k=p_1=1$, giving just one stationary task.

Place the blocks side by side. If any effective offset is odd, they pay for precisely $h$ negative tasks. Each even block uses $p$ more cells than participating short tasks, and the combined odd block uses $H+1-k\le H$ more. Together they use at most $h$ extra cells. Place the other short tasks after the blocks and fix their positions. By $r\ge h+2$ the last column can still be left to $X$, so no task of deadline $g-1$ starts only on day $g$.

If every effective offset is even, the blocks can pay for $h+1$ negative tasks. Treat the rightmost negative task of the final block as a dummy and delete it after construction. This frees one additional column for $X$ in each outer row. In row three this new column lies two positions left of its counterpart in row one, and the other available columns agree. Filling $X$ in increasing column order still gives $v_j\le u_j$. Including the dummy, the total excess of cells over actual short tasks is exactly $(h+1)+1=h+2$, which fits. If the last column belongs to a block, it was the dummy's starting position. If ordinary short tasks or empty cells follow the blocks, first-visit bounds still hold. All tasks now receive three visits.

## Several sizes of negative offset

Keep the same balanced multiplicities and common long deadline. For each $d_i<g$ round $g-d_i$ up to the nearest odd integer $q_i$. For each $d_i>g$ round $d_i-g$ down to the nearest odd integer $p_i$. Put $D=\sum q_i$ and $q_{\max}=\max q_i$ and suppose some offset is negative. The following two conditions suffice for three visits:
$$
\sum p_i\ge D+1,\qquad r\ge 2D+q_{\max}+3 .
$$
In particular, if all nonzero offsets are odd, unit density guarantees the first condition because the identity above gives $\sum_i(d_i-g)\ge1$. Both sides may then have arbitrarily many distinct deadlines. The second condition here uses total negative offset, while the preceding section uses the number of negative tasks. [Construction in the same program](../../scripts/calendars/check_binary_pair_lift.py)

Retain some positive offsets, reducing the last retained odd value to a positive odd value if needed, to achieve total $D+1$ or $D+2$. When the shortfall is $b>0$, take the smaller of the current upper bound and the least odd integer at least $b$. Write $H$ for the resulting total minus one. If $H=D+1$, add a dummy negative task of size $q=1$. Put all positive tasks in the preceding odd block. Their internal endpoints are odd and middle columns even. Now insert negative tasks with varying spans in succession instead of placing one every two columns. If the sum of negative offsets already placed, in absolute value, is $v$, use columns
$$
2v+2q_i,\quad 2v+q_i,\quad 2v.
$$
The adjacent gaps are each smaller than $g$ by $q_i$ days, satisfying the actual deadline. The negative tasks have strictly increasing odd middle columns and even endpoints. The difference between their occupied column sets in rows one and three still amounts to replacing $2H$ by $0$. With the positive tasks included, the outer sets therefore coincide. If there is a dummy, delete it and assign $X$ in increasing column order.

The block has length $2H+1\le2D+3$. After assigning one column each to the other tasks with nonnegative offset, we can still leave $q_{\max}$ columns at the end by the assumption on $r$. Every negative task then starts by day $g-q_{\max}$. Each positive task also meets its first and return deadlines. The long-task checks are as in the first section.
