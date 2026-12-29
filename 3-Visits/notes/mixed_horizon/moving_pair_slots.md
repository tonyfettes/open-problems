# How far the pair dates must move

[Mixed reduction](second_visit_exchange.md) · [Splitting off pairs](splitting_pairs.md) · [Common deadlines](../common_deadline/README.md) · [Checks](../../scripts/mixed_horizon/check_moving_pair_slots.py)

The [shorter-return theorem](../../../2-Visits/notes/constructions/shorter_returns.md)
lets us fix equally spaced columns for the triples when they have
one deadline. With two consecutive triple deadlines, it is tempting
to use the same columns but allow one extra opening for the pairs.
For the family below the minimum total absolute movement of the
pair dates, over all such layouts, is
$$
  \begin{cases}
    \ell-2 &\text{if the maximum allowed movement is 1 or 2},\\
    \min(\ell-2,3)&\text{without that restriction}.
  \end{cases}
$$
The first minimum goes to infinity even for instances satisfying
the common-deadline bound $D\ge7(D-m_D)$. Only the free dates
are compared, with arbitrary reassignment of labels.

This is an analytic obstruction to restricted calendars. The original
instances **all have three-visit schedules**. A change of one day in
each of $\ell-2$ first visits suffices in the mixed instance, with
compensating changes in the triples. A single three-day move
can replace the entire list of unit changes. No conclusion about how many
changes the final restoration makes is intended.

## 1. The four deadlines

Take odd $r\ge7$ and $2\le\ell\le r-4$. Write
$$
 \begin{gathered}
 W=r^2,\quad m=W-r,\quad h=(\ell+1)r,\quad b=(3r+3)/2,\\
               A=(b-1)r-1,\qquad B=br-1 .
 \end{gathered}
$$
Use the following list, with multiplicities in exponents.
$$
                (W^{m-h},\ (W+1)^h,\ A^\ell,\ B^{b-\ell}).
$$
Here $m-h\ge2r$, and $W\ge7(W-m+h)$ whenever
$r\ge7(\ell+2)$. The letter $r$ counts the empty columns if
**both** of the first two classes use columns of width $W$.

The pair classes have total density
$$
 G=\ell/A+(b-\ell)/B
       =1/r+1/(rB)+\ell r/(AB)>1/r.
$$
As $B>A>3W/2$, the excess above $1/r$ is at most
$(2/3+4\ell/9)/r^3<h/(W(W+1))$. The density of the first
two classes is $1-1/r-h/(W(W+1))$, so the entire density is
strictly below one.

Under the [sorted restoration bounds](second_visit_exchange.md)
the mixed horizon is
$$
                         T=3m+2b=3W+3 .
$$
Indeed $2(W+1)+1=2W+3<T$ and $3B\le2T-2$.
The third visits of the last two classes have bounds at least
their ranks since $2A+1=3W+r-1\ge T+\ell$ and
$2B+1=3W+3r-1\ge T+b$. Thus the first two classes retain
three visits each and the other two retain two.

## 2. Calendars to compare with

Leave the $r$ columns
$$
               \sigma,\sigma+r,\ldots,\sigma+(r-1)r
                      \qquad(1\le\sigma\le r)
$$
free in each of the first three rows of width $W$. Give every
other column to a triple. One optional change is allowed. When
$\sigma\ge2$ put a task of deadline $W+1$ in column 1 and use
$W+1,2W+1,3W+1$ instead of $1,W+1,2W+1$. This gives the pairs
day 1 at the cost of day $3W+1$. Denote this choice by $s=1$
and the unchanged layout by $s=0$. This is the only column shift
of a whole row available to a task with deadline $W+1$.

Write $y_1<\cdots<y_{2b}$ for the available pair dates through
$T$ in this layout. With $J=3r+s=2b-3+s$ these are
$$
 \begin{array}{ll}
 y_1=1&\text{if }s=1,\\
 y_j=\sigma+(j-1-s)r & (1+s\le j\le J),\\
 y_j=3W+j-3r &(J<j\le 2b).
 \end{array}                                                     \tag{1}
$$
Compare them to the ordered dates $z_1<\cdots<z_{2b}$ used by
the pairs in any valid mixed calendar. Put $e_j=|z_j-y_j|$.
Matching the two lists in order minimizes total absolute distance
by uncrossing. The lower bound below needs only the two visits of
each pair, even if the triples are ignored and idle days allowed.

## 3. A rank bound with a constant price at the end

**Claim.** If every pair starts by index $b+1$, then
$\sum e_j\ge\ell-2$. Otherwise $\max e_j\ge3$.

Indeed $y_{b+2}\ge br+2=B+3$ in either layout, proving the
second assertion.

Put $C=b-2+s$ and use the weights
$$
                   u(k)=\min(k,C),\qquad
                   w(j)=\min(j-b+1,C).
$$
For a pair of indices $k<j$, $k\le b+1<j$, we claim
$$
   w(j)+{\bf1}_{\{\text{deadline }A,\ k\ne C+1\}}
                         \le u(k)+e_k+e_j.                       \tag{2}
$$
For $k\le C$ compare $y_k$ to $y_{j'}$ with $j'=\min(j,J)$.
Then $w(j)=j'-b+1$ and $y_j-y_k\ge(j'-k)r$, except for
$s=1,k=1$. The gap bound $B=br-1$ implies
$$
             e_k+e_j\ge (w(j)-k-1)r+1 .
$$
Whenever $w(j)-k\ge1$ this is at least $w(j)-k$.
For deadline $A$ add $r$ on the right, giving the required
extra unit. When $s=1,k=1$, use the estimate for $k=2$ and
add $y_2-y_1=\sigma-1\ge1$ to the right side of the estimate
on the date difference. Since $w(j)\ge3$, this gives (2)
for $k=1$ as well.

For $k>C$ we have $u(k)\ge w(j)$. If $k\ge C+2$, then
$y_k\ge\sigma+(b-1)r>A$ so a pair of deadline $A$ already
costs at least one unit on its first date. This proves (2).

If all pairs start by index $b+1$, exactly one pair ends by
then. Sum (2) on the remaining $b-1$ pairs. The left weights
$w(j)$ for $j=b+2,\ldots,2b$ are precisely $u(3),\ldots,u(b+1)$.
Their sum is at least the sum of any $b-1$ first weights among
indices $1,\ldots,b+1$. At most two short pairs avoid the indicator,
one ending early and one using index $C+1$. This proves the claim
in this case.

## 4. The matching upper bounds

**Unit changes.** Use $s=1,\sigma=3$. Keep all dates except
for an increase by one on each of $y_3,\ldots,y_\ell$.
All these dates are in the first row. The next date in each
case is the first date of a different triple. Use tasks of
deadline $W+1$ there and move each of those first dates earlier
by one. Their first return gap becomes $W+1$. Even including
the shifted column 1, there are enough such labels.

Give a task of deadline $A$ the first two dates. For each
$3\le k\le b+1$ use the pair of indices $(k,k+b-1)$.
Give deadline $A$ to $k=3,\ldots,\ell$ and $k=b$, and deadline
$B$ to the rest. Before the unit changes the regular gaps for
$3\le k\le b-1$ were $(b-1)r=A+1$. The changes save exactly
one where needed, with first dates still in row one. For $k=b$
the first date is $3+(b-2)r\le A$ and the second is $3W+2$,
giving gap $A$. For $k=b+1$ the first is $3+(b-1)r\le B$ and
the gap to $3W+3$ is $(b-2)r$.

**One change of three days.** For $\ell\ge5$ use $s=1,\sigma=2$.
Move just
$$
                     y_{b+2}=br+2\quad\text{to}\quad br-1=B .
$$
The three days it crosses are in row two and belong to three
distinct triples, since the nearest previous free date is
$r$ days earlier. They avoid column 1 since
$B-W=(r+3)r/2-1>1$. Give them deadlines $W+1$ and move each
middle visit one day later, which fits.

Two tasks of deadline $A$ take indices $(1,2)$ and $(3,4)$.
Now use $(k,k+b-2)$ for $5\le k\le b+1$. Give deadline $A$ to
$5\le k\le\ell+2$ and deadline $B$ to the rest. These starts
are timely and all these gaps, including the last one to $3W+2$,
are $(b-2)r$. The remaining task of deadline $B$ takes indices
$b+2,2b$. Its first date is $B$, and $3W+3\le2B$.
This construction is the reason the first assertion of the claim
in Section 3 needs its start condition.

Both calendars meet every mixed demand. The sorted restoration
rules give full three-visit schedules. The movement comparison ends
**before** restoration.

## 5. Why one extra opening gives no uniform increase in density

A version of the same obstruction applies to two visits on a
prescribed set of dates. Take day 1 and then
$2,2+r,2+2r,\ldots$ forever. These are precisely (1) with $s=1$
and $\sigma=2$ through $3W+2$, with the next date even later.
For $\ell=3$ the pairs cannot be scheduled there. The proof of
(2) uses only the early dates and a lower bound by $y_J$ on
later dates. Yet
$$
                   B(G-1/r)=1/r+3r/A\longrightarrow0 .
$$
Thus for every $c>0$, on some such calendar even
$G\le1/r+c/B$ is insufficient, where $B$ is the largest pair
deadline. This leaves the density-$1/r$ guarantee of
[the split](splitting_pairs.md) intact. Indeed for these dates,
by each $d$ we have at least $\lceil d/r\rceil$ slots and each
$d$-day window has at least $\lfloor d/r\rfloor$ slots. Thus
Section 1 of that note works verbatim at rate $1/r$.

## 6. Verification

From the repository root run

~~~sh
python3 -B 3-Visits/scripts/mixed_horizon/check_moving_pair_slots.py --limit 151 --restore 25
~~~

The program checks 5,402 profiles, including 585 satisfying
$W\ge7(W-m+h)$. It replays 5,402 unit-change calendars and
5,184 with a three-day change, representing unchanged columns
implicitly. Through $r=25$ it also checks the individual bounds
(2) for both deadlines and all crossing index pairs in all the
layouts (549,550 comparisons), expands the triples and replays
all restorations (191 calendars). This finite check does not
enumerate all possible calendars. The cost lower bounds are
proved in Section 3.
