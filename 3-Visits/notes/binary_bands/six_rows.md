# Six rows at a cut with three kinds of demand

[Three visits](../../README.md) · [First and second deadlines](tight_horizon.md) · [Three-row construction](third_cut.md) · [Calendar checker](../../scripts/binary_bands/check_six_rows.py)

**Theorem.** Let $D=6g$ be an integer multiple of six. Suppose the
deadlines at most $D$ fall into the following three groups, with
$f,m,l$ positive integers and $f+m+l=g$.

| Deadline range | Number of tasks | Visits required by $D$ |
|---|---:|---:|
| $(0,2g]$ | $2f$ | $6f$ |
| $(2g,3g]$ | $3m$ | $6m$ |
| $(3g,6g]$ | $6l-1$ | $6l-1$ |

At density at most one there is a schedule, even with arbitrarily
many deadlines above $D$. No lower bound on $g$ beyond $g\ge3$ is
needed.

In terms of the number $N(t)$ of deadlines at most $t$, this is the
mixed case of
$$
            N(D)+N(\lfloor D/2\rfloor)+N(\lfloor D/3\rfloor)=D-1
$$
with the displayed divisibilities. Equality to $D$ forces all
periods to be among
$D/3,D/2,D$ and is covered by [three classes](../few_classes/three_classes.md).
With no fast or no middle tasks use [the two earlier tests](third_cut.md).

For example let $s\ge2$, $g=6s^2$, $f=m=s$, $l=g-2s$. In each
group shorten one deadline by each of $1,\ldots,s$ from the upper
end of its range. Leave all others at that end and take no tail.
The excess $E$ defined below is at most
$3s^2/(2g-s)+2s^2/(3g-s)+s^2/(6g-s)<1$.
Neither earlier count succeeds at any horizon. Through $t<6g-s$
at most $5s$ tasks are due and the first is due at $2g-s>15s+1$.
Thereafter $n=6g-1-7s$. For $t<12g-2s$ the first-and-second
count is at most $n+5s$ and thereafter at most $2n$. For
$t<9g-3s$ the first-and-third count is at most $n+4s$, then at
most $n+10s$ until $18g-3s$ and at most $3n$ afterwards.

The idea is to work in rows of $g$ days. One column can hold a
pair of fast tasks, a triple of middle tasks or six long tasks
when the relevant periods are exact. In the first six rows a
moving fast pair uses three successive columns, two rows per
column. A middle triple uses three columns as well, with different
return rows. The first fast pair and first middle triple share an
opening with the five most urgent long tasks.
The one spare visit goes to the first middle task.

## 1. Prices of the displacements

Use deficits $q_i=2g-d_i$, $p_i=3g-d_i$, $h_i=6g-d_i$ within the
three groups, separately numbered from 1 in nonincreasing order
of deficit. Let $Q=\sum q_i$, $P=\sum p_i$ and
$$
 \alpha=\sum_i\frac{3q_i}{2g-q_i}+\sum_i\frac{2p_i}{3g-p_i},
 \qquad E=\alpha+\sum_i\frac{h_i}{6g-h_i}.
$$
Thus $E=D\rho_{\rm core}-(D-1)\le1$ for the tasks through $D$.
In particular $q_i\le g/2$ and
$$
 g\alpha\ge 3Q/2+2P/3,\qquad
 h_j\le\frac{6g(1-\alpha)}{j+1-\alpha}.                       \tag{1}
$$
The first inequality is strict if $\alpha>0$.
For the second use the first $j$ long tasks. More generally,
if a fraction $\beta$ of the unit budget is spent outside those
$j$ tasks, the same argument gives
$$
             \frac{6g}{j+1}-h_j\ge\frac{6gj\beta}{(j+1)^2}.      \tag{2}
$$

Let $A,B,C$ count positive entries in the respective lists
$p_4,p_7,\ldots$, $q_3,q_5,\ldots$, $h_6,h_{12},\ldots$.
Then $A\le m-1$, $B\le f-1$, $C\le l-1$.
Set $K_i=\sum_{j=1}^i h_{6j}$ for $0\le i\le C$. With
$h=h_{6i+5}$ we have
$$
                 g-K_i-h\ge (g-h/6)\alpha.                     \tag{3}
$$
Indeed the first $6i+5$ long deficits sum to at least $6K_i+5h$
and each denominator there is at most $6g-h$. Also $K_C<g$ since
$6K_C\le\sum h_j<6g$.

If $K_i+h=g$ then $h>0$, and all the above estimates for this
prefix are tight. In particular $E=1$, $\alpha=0$, the first
$6i+5$ deficits are all equal to $h$, all later ones are zero and
$(i+1)h=g$. Cycle through those $6i+5$ tasks on the multiples of
$h$ for three rounds. Their wait is $6g-h$. Each of the $g-i-1$
other columns of width $g$ takes a pair, triple or sextet with
exact periods, as described below. This handles equality in (3)
with zero left side. From now on $K_i+h<g$ for every $i$.

## 2. Columns

We first give the usual choice of columns and prove all the
bounds on their width. Section 5 treats two exceptional cases.
Put $J=A+B$ and take $J+3$ increasing columns $w_1,\ldots,w_{J+3}$,
starting at $w_1=1$. Construct their consecutive spacings
$s_j=w_{j+1}-w_j$ as follows, starting with all spacings 1.

1. Set $s_1=\max(1,p_3)$. For $1\le i\le A$ put
   $s_{i+2}=\max(1,p_{3i+3})$.
2. For $1\le i\le B$ raise both $s_{A+i+1}$ and $s_{A+i+2}$
   to at least $q_{2i+1}$ if necessary.
3. If $A>0$, set $s_2=\max(1,p_5,p_4-s_3)$.
4. If the total is below $p_2$, increase $s_2$ until it is $p_2$.

Use the names
$$
 b=w_2,\quad c=w_3,\quad k=w_{A+1},\quad z=w_{A+2},\quad
 v=w_{J+2},\quad U=w_{J+3},\quad W=U-1.
$$
Ordinarily use $u_0=U$ and further columns $u_i=u_0+K_i$ for
$1\le i\le C$. We need
$$
       U\le g,\qquad v+h_5\le g,\qquad
                    U+K_i+h_{6i+5}\le g\quad(1\le i\le C).       \tag{4}
$$

**Width estimate.** We have
$$
              W\le\max(2,P/2+2Q/3+1).                           \tag{5}
$$
For $B>0$ the contribution from the fast spacings is at most
$2q_3+q_5+q_7+\cdots\le 2Q/3$, by grouping the first three
terms and then pairs. If $A=0$, take the maximum of $p_2$ and
the sum of $\max(1,p_3)$ and either this fast contribution or
1. This proves (5). If $A>0$ the middle spacings are bounded by
$$
             p_3+p_4+p_6+p_9+\cdots+p_{3A+3}
$$
plus one if the last summand vanishes and $B=0$. The displayed
sum is at most $P/2$ by charging two entries per term, using
the first four for $p_3,p_4$ and then pairs ending at each listed
index. Step 4 only takes a maximum with $p_2\le P/2$.

If $A>0,B=0$, we even have $W\le P/2+1/2$ except when
$p_1=\cdots=p_4=1$ and all other $p_i=0$. Indeed the extra
unit could exceed this bound only if the last summand vanishes
and every charged pair attains equality with no uncharged
positive entry. For $A\ge2$ the entry $p_{3A+1}>0$ would be
uncharged. For $A=1$ this forces exactly four equal positive
entries. If they exceed 1, step 3 saves one unit.

Consequently $W<g$ by (1), (5) for $g\ge4$. At $g=3$ we have
$A=B=0$ and $p_2\le1$ by $4p_2/(3g-p_2)\le1$. Thus $W=2$.

If the second inequality of (4) fails, then $g-h_5\le W-1$,
since $v\le W$. By (1) and (3) we have
$g-h_5\ge 5P/9+5Q/4$. Thus (5) leaves only $W=2,Q=0,P\le1$.

If a last inequality of (4) fails then $i\ge1$ and $h_{6i+5}\le g/2$
by (3) and $K_i\ge i h_{6i+5}$. Hence
$$
                W\ge g-K_i-h_{6i+5}\ge 11P/18+11Q/8.             \tag{6}
$$
For $B>0$ this contradicts (5) since $Q\ge3$. For $B=0,A=0$
and $W>2$ we have $W\le P/2$ from $\max(p_2,p_3+1)$.
For $B=0,A>0$ the better half-unit estimate rules out $P\ge5$
and also $Q\ge1$ by (5) since $P\ge4$.
Thus if (4) fails we are in one of these two cases.

* **Small deficits.** $A=B=0$, $W=2$ and either $Q=0,P\le3$
  or $Q=1,P\le1$. In particular $q_2=0$, $p_2\le1$.
* **Four units.** $A=1,B=0,Q=0$, exactly four $p_i$ equal 1
  and the rest vanish. Here $W=3$.

**Other first dates and gaps.** The following estimates apply
with the usual columns.
$$
\begin{gathered}
 z-1\le\max(1,P/2),\qquad z-b\le P/2,\qquad
 b+p_3\le g,\qquad U-c+p_2\le g,\\
 U-b+q_2\le g,\qquad
 w_{i+2}+p_{3i+2}\le g\quad(1\le i\le A),\qquad
 U+q_3\le g\quad(B>0).                                         \tag{7}
\end{gathered}
$$
For $z$ omit the final middle spacing and all fast spacings in
the charging argument. If $A=0$ then $z=b$. For $b+p_3$ use
$p_3\le3g/7$ from $6p_3/(3g-p_3)\le1$, and integrality.
For $U-c+p_2$, increasing $s_2$ does not affect $U-c$. Charge
$p_2$ to $p_1,p_2$ and the middle terms starting at $s_3$ to
pairs from index 5 onwards. The result is at most
$P/2+2Q/3+1<3g/4+1$, sufficient by integrality. For $U-b+q_2$
the case $q_2=0$ is immediate. Otherwise $Q\ge2$, and
$P/2+2Q/3+q_2\le 2P/3+3Q/2\le g$, so (5) suffices.
For $B>0$, $Q\ge3$ gives $P/2+2Q/3+1+q_3<g$.

For the remaining first-date bound, if step 4 increased $s_2$,
then $w_{i+2}-1+p_{3i+2}\le p_2+p_5\le P/2$. Otherwise
$$
        w_{i+2}-1+p_{3i+2}
        \le p_3+p_4+\sum_{j=2}^{i}p_{3j}+p_{3i+2}
        \le 3P/5 .
$$
For the last inequality the selected indices occupy at most
three fifths of every prefix, so sum over horizontal levels
of the nonincreasing list. This proves (7).

## 3. The schedule for the usual columns

Assume (4) and $E>0$. Write $r:x$ for day $(r-1)g+x$.
Use the $J+3$ columns $w$ and the $C$ columns $u_1,\ldots,u_C$.
Every unused column $x$ takes one remaining exact group as follows.

* Give a pair the sequences starting at $1:x,2:x$ with two-row gaps.
* Give a triple starts in rows 1 to 3 with three-row gaps.
* Give a sextet starts in rows 1 to 6 with six-row gaps.

There are $f-B-1,m-A-1,l-C-1$ such groups respectively, precisely
filling the complement. Denote the fast, middle and long tasks by
$F_i,M_i,H_i$ in the order of Section 1.

$$
\begin{array}{c|ccc}
 F_1 &1:1&1:b&1:c\\
 F_2 &2:1&2:b&3:U\\
 M_1 &3:1&5:1&6:U\\
 M_2 &2:c&4:U&7:1\\
 M_3 &3:b&6:1&8:k\\ \hline
 M_{3i+3}&1:w_{i+3}&4:w_{i+2}&7:w_{i+1}\\
 M_{3i+1}&2:w_{i+3}&5:w_{i+1}&8:w_i\\
 M_{3i+2}&3:w_{i+2}&6:w_{i+1}&9:w_i\\ \hline
 F_{2i+r}&r:w_{A+i+3}&(r+2):w_{A+i+2}&(r+4):w_{A+i+1}
\end{array}                                                     \tag{8}
$$

Take $1\le i\le A$ in the middle block and $1\le i\le B$,
$r=1,2$ for the fast pairs. For the first five lines use (7),
$W\ge p_2$ and $b-1\ge p_3$. In the middle block the needed
decreases in column number are bounded by the spacings:
$$
 \begin{aligned}
 p_{3i+3}&\le\min(s_{i+2},s_{i+1}),\\
 p_{3i+1}&\le\min(s_{i+2}+s_{i+1},s_i),\\
 p_{3i+2}&\le\min(s_{i+1},s_i).
 \end{aligned}
$$
These follow directly from steps 1 to 3, including $i=1$.
Two consecutive spacings likewise cover each fast pair.
All first visits fit by (7).

The long tasks $H_1,\ldots,H_5$ start at
$$
                4:1,\quad4:b,\quad5:v,\quad5:U,\quad6:v.        \tag{9}
$$
The first two fit since $h_1<3g$, $h_2\le2g$. For rows 5 and 6
we need $U+h_4\le2g$ and $v+h_5\le g$, respectively.
The latter is in (4). If $\alpha\ge1/5$ then $h_4\le g$.
Otherwise (5) gives $U\le\max(3,2+3g/20)$ and $h_4\le6g/5$,
which suffice for $g\ge4$. At $g=3$ use $h_4\le3$.
The remaining moving long tasks have the following visits for
$1\le i\le C$, $1\le r\le6$:
$$
 H_{6i+r-1}\quad r:u_i,\qquad (r+6):u_{i-1},\qquad
 \begin{cases}
    (r+12):u_{i-2} & i\ge2,\\
    T_r & i=1 .
 \end{cases}                                                     \tag{10}
$$
Here $h_{6i}\le6g/7<g$ so only row 6 needs the first-date
bound in (4). The moving steps are $h_{6i}$ and then
$h_{6i-6}$ when applicable.

The following table completes the schedule. An entry in a row
$H_j$ gives its two returns. Use $T$ only when $C>0$. The last
line lists free cells whose copies six rows later are also free.

$$
\begin{array}{c|ccc}
 & E\ge1/2 & 1/3<E<1/2 & 0<E\le1/3\\ \hline
 H_1&7:z,\ 10:z&7:z,\ 11:z&8:z,\ 11:z\\
 H_2&8:z,\ 11:z&8:z,\ 12:z&9:k,\ 12:z\\
 H_3&9:k,\ 12:z&9:k,\ 13:z&9:z,\ 14:z\\
 H_4&9:z,\ 13:1&10:1,\ 14:z&10:1,\ 15:z\\
 H_5&11:1,\ 14:z&11:1,\ 16:z&11:1,\ 16:z\\ \hline
 T_1&10:1&10:z&10:z\\
 T_2&13:z&13:1&13:1\\
 T_r,\ 3\le r\le6&(r+11):1&(r+11):1&(r+11):1\\ \hline
 \text{free}&12:1&9:z,\ 12:1&7:z,\ 12:1
\end{array}                                                     \tag{11}
$$

**No collisions.** In rows 1 to 6, (8) uses exactly the $w$
columns except the listed cells in (9). The $u_i$ for $i\ge1$
are separate. In rows 7 and 8 the middle tasks use $w_1,\ldots,w_{A+1}$
and in row 9 just $w_1,\ldots,w_A$. No middle tasks remain after
row 9. The returns using the $u$ list in (10) stay at or above
$U>z>k$. Thus (11) has only to avoid itself in the available
columns, which can be read row by row.

**Gaps in (11).** The $T$ gaps are at most $5g$, sufficient by
$h_6<g$. For $H_1,H_2$ in the first two columns of the table we
need
$$
               z-1\le 3g-h_1,\qquad z-b\le 2g-h_2.
$$
These follow from (2) with $\beta=\alpha$ and (7), using
$h_1<3g$ for the unit lower bound. In the last column we need
$z-1\le 2g-h_1$ and $k-b\le g-h_2$. Use $h_1\le3g/2$,
$P/2\le g/4$ and $g-h_2\ge g\alpha$, the last from
$h_2\le6g(1/3-\alpha)/(7/3-\alpha)$. Their final gaps are
at most $4g$, and for $H_1$ in the first column just $3g$.
The only $4g$ final gap of $H_1$ is in the middle column where
$h_1<2g$.

For $H_3,H_4,H_5$ in the first column all gaps are at most $4g$
except the first return of $H_5$ which takes at most $5g$.
Here $k\le v$, $z\le U$, $h_3\le3g/2$, $h_5\le g$.
For the other columns $h_3<g$, so gaps of $5g$ suffice. For
the final gaps of $H_4,H_5$ use also $z-1\le g-h_4$, since
$h_4\le6g(1/2-\alpha)/(9/2-\alpha)$ gives $g-h_4\ge g\alpha$
and $g-h_4\ge1$.

## 4. Later tasks

If $E=0$, reserve column $g$ for five long tasks starting in
rows 2 to 6, returning every six rows. Assign exact groups of
the remaining tasks to the other columns as above, using column
1 for a fast pair. Give the first later task if present the
three unused dates $g,D+g,2D+g$, and the next one
$D+1,2D+1,3D+1$. Its deadline is at least $2D$.

Otherwise, for later deadlines $D<e_1\le e_2\le\cdots$,
$$
                    e_j\ge jD/(1-E),\qquad DE>1.                \tag{12}
$$
Use the free cells in (11), in order, together with their
copies and the final dates $3D+j$ for these first one or two
tasks. All pairs start by $2D$. When $E\ge1/2$ this suffices,
and when $1/3<E<1/2$ the first pair starts by $3D/2$.
When $0<E\le1/3$ the first pair starts at $D+z$ and
$z\le1+DE$ by (7). This fits since $e_1>D+DE$.
The final gaps are at most $D$ since the second pair starts
after day $D+1$.

Delete unused dates and append all remaining tasks in triples.
The core count is $n=D-1-4f-3m\le D-8$. Thus for $j\ge3$
the first visit $3(n+j-1)+1$ is at most $jD$.
When only one pair was supplied, $e_2\ge4D$ by (12).

## 5. When the moving long columns have to start earlier

Assume (4) failed. We still use (10) and the exact groups in
the complement. We will start the $u$ list at a smaller column
and put some $w$ columns into its gaps.

First record a few estimates used in both cases.

* If $h_5\ge g-1$, then $3g-h_1\ge g-1$ by (2), as the next
  four deficits each cost at least $(g-1)/(6g)$. Also $h_3\le g$,
  since $3(g+1)/(5g-1)+2(g-1)/(5g+1)>1$. Here $h_2<2g$
  since there are more than two positive deficits.
* If $h_6\ge2$, then $3g-h_1\ge3$, $2g-h_2\ge2$ by (2),
  charging respectively five or four further terms of at least
  $2/(6g-2)$ each and rounding up.
* If $h_6=1$ and the last bound of (4) fails, then all $K_i=i$
  through $C$. In the small-deficit case $C\le g-3$ since
  $f,m\ge1$. A violation requires $i+h_{6i+5}\ge g-2$,
  hence $i=C=g-3$ and $h_{6C+5}=1$. In the four-unit case
  $C\le g-4$ since $m\ge2$ and a violation instead gives
  $i=C=g-4$ and $h_{6C+5}=1$. For either case we can use (2)
  with
  $$
                   \beta=\alpha+(6C+5-j)/(6g)                   \tag{13}
  $$
  as a lower bound on the budget outside the first $j\le5$.

In these exceptions $E\ge1/2$ apart from one specified case.
Indeed $h_5\ge g-1$ gives $E\ge5(g-1)/(5g+1)>1/2$.
For a failure at $i\ge1$ write $h=h_{6i+5}\le g/2$ as in (6).
The long prefix gives
$$
                 E\ge \alpha+1-\frac{6(g-K_i-h)}{6g-h}.
$$
For four units $\alpha=8/(3g-1)$ and $g-K_i-h\le3$, so
$E\ge 1+8/(3g-1)-36/(11g)>1/2$.
For small deficits $g-K_i-h\le2$, sufficient if $g\ge5$.
At $g=3$ we have $C=0$. At $g=4$ we must have $i=C=1$.
If $h=0$ the same inequality gives $E\ge1/2$.
If $h>0$, all eleven long deficits are positive. They cost at
least $11/23$ and any further increase costs at least $1/23$.
Thus the only extra case has all eleven equal to one,
$Q=P=0$, $g=4$.

### Small deficits

Use $u_0=1$, $u_i=1+K_i$. Take $b<U$ to be the two smallest
columns greater than 1 outside this list. They exist since
$C\le g-3$. The three $w$ columns are now $1,b,U$.
Use
$$
\begin{array}{c|ccc}
 F_1&1:1&1:b&1:U\\
 F_2&2:1&2:b&2:U\\
 M_1&3:1&5:1&6:U\\
 M_2&3:b&4:U&7:b\\
 M_3&3:U&6:b&8:b\\ \hline
 H_1&4:1&7:U&10:U\\
 H_2&4:b&8:U&11:U\\
 H_3&5:b&9:b&13:b\\
 H_4&5:U&9:U&13:U\\
 H_5&6:1&10:b&14:U
\end{array}                                                      \tag{14}
$$
In (10) take $T_1=11:b,T_2=12:b$ and $T_r=(r+11):b$ for
$r=3,\ldots,6$. A free pair starts at $12:U$.

For the middle tasks use $p_2\le1$, $b\le g-1$ and $U-b\ge1$.
If $p_3=1$ then all three $p_i$ in (14) are one. The failure
must be at $i\ge1$ by Section 2. With $h=h_{6i+5}$,
$$
           2\ge g-K_i-h\ge (g-h/6)6/(3g-1)
$$
implies $h\ge2$, so $g\ge6$, $b=2$ and $U\le4$, giving
$U+p_3\le g$.

For the long tasks we need
$$
 U-1\le3g-h_1,\qquad U-b\le2g-h_2,\qquad
 b\le2g-h_3,\qquad U\le2g-h_4.                                 \tag{15}
$$
When $h_5\ge g-1$ and $h_6$ is absent, zero or one, use the
first estimate of this section and $U-b=1$. When $h_6\ge2$
we have $g\ge4,b=2,U\le4$ so the second estimate and
$h_3\le3g/2,h_4\le6g/5$ suffice, using integrality.
In the remaining case $h_6=1$, $b=C+2,U=C+3=g$.
Apply (2) with (13). The improvements on $3g,2g,3g/2,6g/5$
respectively are at least
$$
 (6C+4)/4,\quad 2(6C+3)/9,\quad
 3(6C+2)/16,\quad 4(6C+1)/25 .
$$
Since $C\ge1$, these give (15), rounding up the first.
The $T_r$ gaps fit because $b-1\le g-h_6$ whenever $C>0$,
using $b=2$ for $h_6\ge2$. The rest of (14) uses $h_5\le g$,
the same first-date bounds, and gaps of at most $4g$ for the
last three long tasks except the two returns of $H_5$, each
of which takes at most $5g$. The $u$ columns in (10) fit by Section 1.

For the exceptional $g=4,E=11/23$ we have $b=3,U=4$. Move
the second visit of $H_5$ to $11:b$, and use
$$
       (T_1,\ldots,T_6)=(12:b,12:U,14:b,15:b,16:U,17:b).
$$
All these return gaps are at most 23. Now $10:b,16:b$ form a
free pair starting on day 39, in time since $e_1\ge46$.
Complete the first later task on day $3D+1$ as before and
append any others after compaction. Here $e_2\ge92$ suffices.

### Four units

Use $(w_1,w_2,w_3)=(1,2,3)$, $u_0=3$ and $u_i=3+K_i$.
By (3) at $i\ge1$ the integer $g-K_i-h_{6i+5}$ is at least
$(11g/12)8/(3g-1)>2$. Thus the $u$ list fits. Set $U=w_4$
to the first column greater than 3 outside this list. It exists
since $C\le g-4$. Use (8) with $M_4,M_6$ exchanged, (9), and
the first column of (11) with $z$ replaced by $U$ throughout.
The moving triple has its only positive deficit on the path
$1:U,4:3,7:2$. This leaves column 3 free from row 7 for the
returns in (10). In (8) use $k=b=2,c=v=3$. The first pairs
and triple fit directly, as do $M_5,M_6$.

The bound $v+h_5\le g$ holds by Section 2 since only the last
inequality of (4) could fail. For $h_6\ge2$ use $U=4$ and the
second estimate above to obtain $U-1\le3g-h_1$ and
$U-2\le2g-h_2$. Here $g\ge5$ since $C>0$, so $v+h_3\le2g$
if $g\ge6$. For $g=5$ use (2) with $\beta=\alpha$.
Also $U+h_4\le2g$ since $U=4$. If $h_6=1$, then $U=g=C+4$.
Formula (13) improves each of the four bounds used in (15)
by a further $6gj\alpha/(j+1)^2$ over the terms displayed
there. In particular the improvements on $3g,2g$ exceed
$C+3,C+2$ respectively, and those on $3g/2,6g/5$ give
$3+h_3\le2g,U+h_4\le2g$. This checks the exceptional long
tasks. The only enlarged gap needing attention in (10) is from
$8:3$ to $13:U$. It fits since $U-3\le g-h_7$, using $U=4$
if $h_6\ge2$.

In both tables each row uses distinct cells by inspection,
and the free pair for $E\ge1/2$ suffices by Section 4.
This finishes the proof. $\square$

## 6. Checks and a failed placement

~~~sh
python3 -B 3-Visits/scripts/binary_bands/check_six_rows.py --width 6 --trials 5000
~~~

The [checker](../../scripts/binary_bands/check_six_rows.py) enumerates
nonincreasing lists of deficits with an exact integer excess budget.
It checks the actual visits before compaction, compares the multiset
of deadlines and replays the compact word including later tasks with
the [shared verifier](../../scripts/calendars/verify_theorems.py).
Through $g=6$ there were 516,911 cores, including 655 with $E=1$.
Every other core received a tail of length 1, 2, 3 or 7, using the
smallest possible common deadline above $D$. The resulting tests
included 30,477 at density one. The two exceptional layouts occurred
16,174 and 15 times respectively. A further 5,000 seeded trials
up to $g=150$ included 41 in which $A,B,C$ were all positive.
These are finite regression tests. The theorem does not rely on them.

Keeping $u_0=U$ unconditionally would fail. At $g=4$ take two
deadlines 8, three deadlines 12 and eleven deadlines 23.
The ordinary values $U=3,K_1=1,h_{11}=1$ put the last first
visit on day 24 instead of by day 23. Moving the long chain
to the front repairs this, but the pair starting at $12:U$
in (14) would then be two days too late for an additional
deadline 46. The changed $T$ list in Section 5 addresses this
second failure as well.
