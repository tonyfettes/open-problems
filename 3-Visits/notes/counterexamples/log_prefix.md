# A logarithmic bound on every prefix of a minimum counterexample

[Counterexamples](README.md) · [Earlier span proof](../density_bounds/three_date_span.md) · [Checks](../../scripts/counterexamples/check_log_prefix.py)

Let $d_1=a\le\cdots\le d_n$ be positive integers and write
$R_i=\sum_{j\le i}1/d_j$. Suppose $R_n\le1$ but three visits
are impossible. Choose such an instance with **fewest tasks**,
using one of the three domains below. In each domain $a<n$ by
round robin, and $d_n\le3n-3$ by appending the last task to a
compact schedule of its predecessors.

**Analytic bounds.** Each row assumes minimality only in its own domain.

| Domain | Necessary bound |
| --- | --- |
| All minima | $n<4.89a$ |
| Minimum at least a prescribed $A$, with actual minimum $a\ge A$ | $n<(e^3-1)a/3<6.362a$ |
| Minimum exactly a prescribed $a$ | $n+11<67.205a$ |

[Retirement of a scaled prefix](prefix_retirement.md) improves the first row further to $n<4a+90$ for large $a$.

In particular the [decision problem at one specified minimum](../small_minima/fixed_minimum_decision.md)
has a linear bound on the task count. Even the last row is independent
of the large-minimum cutoff. These statements reduce searches. They
do not prove feasibility for every instance in any of the three domains.

## 1. Comparing the entire shortened suffix

For every $1\le i<n$, a compact schedule of the first $i$ tasks
exists by minimality, since that prefix still contains a shortest
task. Put $D=d_{i+1}$. When $D>3i$, a schedule of the suffix with
deadlines $d_j-3i$ could follow the prefix. This pays for the delay
in every first visit and only tightens the return constraints.

Consider a differentiable function $F$ on $[0,n]$ with positive
nonincreasing derivative $f$ and $F(n)\ge1$. If a prefix violates
$R_i\le F(i)$, take the **last** violating $i$. For $i<k\le n$,
$$
 \sum_{j=i+1}^k 1/d_j < F(k)-F(i)=\int_i^k f(t)\,dt.
$$
In particular $1/D<f(i)$. Provided $1/f(i)>3i$, we obtain
$$
 \sum_{j>i}\frac1{d_j-3i}
 \ \le\ \int_i^n\frac{dt}{1/f(t)-3i}. \tag{1}
$$
Indeed $\psi(x)=x/(1-3ix)$ is increasing and convex on $[0,1/(3i))$.
For $x_j=1/d_j$ and $u_j=\int_{j-1}^j f$, the difference
$\psi(x_j)-\psi(u_j)$ is bounded above by
$\psi'(x_j)(x_j-u_j)$. The coefficients $\psi'(x_j)$ are nonnegative
and decreasing, so summation by parts gives a nonpositive total.
Jensen's inequality on each unit interval gives (1). The same
argument works for any nondecreasing convex test function, using
nonnegative subgradients.

This comparison keeps the cost of every shortened deadline.
Replacing all the ratios $d_j/(d_j-3i)$ by $D/(D-3i)$ would lose
the dependence on the tail.

## 2. No restriction on the minimum

Let $\lambda$ be the unique root in $(0,1)$ of
$\log(3/\lambda)=3-\lambda$ and put $b=3-\lambda$. The difference
of the two sides is strictly decreasing on this interval, positive
near zero and negative at one. Define
$$
 G_N(s)=\frac1b\log\left(1+\frac{bs}{\lambda N}\right).
$$
Then $G_N(N)=1$ and $G_N'(s)=1/(\lambda N+bs)$. We claim
$$
                       R_i\le G_n(i)\qquad(1\le i\le n). \tag{2}
$$
Otherwise use (1) with $F=G_n$. The denominator at $i$ is
$\lambda(n-i)>0$, and the integral is
$$
 \int_i^n\frac{dt}{\lambda(n-i)+b(t-i)}
      =\frac1b\log(3/\lambda)=1.
$$
The shortened suffix has density at most one, so it is schedulable
by global minimality, a contradiction. In particular
$1/a\le G_n(1)<1/(\lambda n)$, already giving $n<5.601a$.

### Charging the three dates of the shortest task

Put $r=n/a>1$ and $y_j=a/d_j$. Reserve days $a,2a,3a$.
For $j\ge2$ a window of $d_j$ days contains at most
$h_j=\min(3,\lceil d_j/a\rceil)$ reserved days. The remaining
deadlines $d_j-h_j$ are positive since $a\ge2$ and $h_j<d_j$.
A schedule at those deadlines lifts to the free dates. Minimality
therefore gives
$$
  1/a < \sum_{j=2}^n \frac{h_j/d_j^2}{1-h_j/d_j}.
$$
Since $h_j/d_j\le2/a$, we get $\sum_{j\ge2}h_jy_j^2>a-2$
(the conclusion is immediate if $a=2$). Use the convex function
from the [three-date bound](../density_bounds/three_date_span.md#the-density-cost-of-three-reserved-dates),
extended linearly beyond 1,
$$
 \Phi(y)=
 \begin{cases}
 3y^2&0\le y\le1/3,\\
 (5y-1)/2&y\ge1/3 .
 \end{cases}
$$
It majorizes $h_jy_j^2$ since the line dominates $3y^2$ on
$[1/3,1/2]$ and $2y^2$ on $[1/2,1]$. Also $\Phi(1)=2$.
Apply the convex comparison in Section 1 to (2) on **all** dates
in rank space, then rescale the variable by $a$. We obtain
$$
 1<\frac1a\sum_{j=1}^n\Phi(y_j)
 \le\int_0^r\Phi\left(\frac1{\lambda r+bt}\right)\,dt
 =\frac{5\log(3/(\lambda r))-1+\lambda r-2/r}{2b}. \tag{3}
$$
For the last equality split at $\lambda r+bt=3$, which lies
inside the range since $1<r<1/\lambda$. The expression decreases
in this range, as $\lambda r+2/r<3<5$. At $r=489/100$ it is
strictly less than 1, proving the first row.

## 3. A prescribed lower bound on the minimum

Here a shortened suffix can invoke minimality only if its minimum
stays at least $A$. Suppose $n\ge(e^3-1)a/3$. Set
$$
 L=\log(1+3n/a)\ge3,\qquad F(t)=\log(1+3t/a)/L .
$$
Then $F(n)=1$ and $1/a>F(1)$, so a last violation exists.
Here $f(t)=(3/L)/(a+3t)$, whence $D>1/f(i)\ge a+3i$.
The new minimum is greater than $a\ge A$. Moreover (1) gives
$$
 \sum_{j>i}\frac1{d_j-3i}
 \le\int_i^n\frac{3/L}{a+3(t-i)}\,dt
 =\frac{\log(1+3(n-i)/a)}{L}<1 .
$$
Minimality again gives a contradiction.

## 4. A prescribed exact minimum

Even if the new minimum is much larger than $a$, it may be
outside the domain of minimality. Instead use the analytic guarantee
$\rho+11/d_{\min}\le1$ from [the extra opening visit](../fixed_count/extra_opening.md#5-one-band-and-the-unrestricted-density-guarantee).
More generally take any such guarantee with charge $s\ge0$ in
place of 11. Then
$$
                    R_i\le G_{n+s}(i+s). \tag{4}
$$
To prove this take $F(t)=G_{n+s}(t+s)$ and a last violation.
Writing $x=n-i>0$, the minimum $D-3i$ exceeds $\lambda x+3s$.
By (1) the shortened suffix density plus the charge is at most
$$
 \frac1b\log\frac{3(x+s)}{\lambda x+3s}+
 \frac{s}{\lambda x+3s}\ \le\ 1 .
$$
Indeed the difference between 1 and the logarithmic term is
$$
 \frac1b\log\left(1+\frac{bs}{\lambda(x+s)}\right)
 \ \ge\ \frac{s}{\lambda x+3s},
$$
using $\log(1+z)\ge z/(1+z)$. Thus the suffix has a schedule,
proving (4). At $i=1$ this implies
$$
              n+s < (1+s)a/\lambda .
$$
Taking $s=11$ proves the last row. No induction on a different
minimum is involved.

## 5. Constants and checks

For example, $\lambda>0.17856$, $e^3-1<19.086$ and the right
side of (3) at $r=4.89$ is less than $0.999$. To see the last
inequality, substitute $\log(3/(\lambda r))=b-\log r$, use
$\log(4.89)>1.587$ and note that the numerator minus $1.998b$
is increasing in $\lambda$ at this $r$ since $r>3.002$.
One may use $\lambda<0.17857$ there. All these strict comparisons
follow, for $z>1$, by taking 64 terms with $w=(z-1)/(z+1)$ in
$$
 0<\log z-2\sum_{j=0}^{63}\frac{w^{2j+1}}{2j+1}
 \le\frac{2w^{129}}{129(1-w^2)}.
$$
The [checker](../../scripts/counterexamples/check_log_prefix.py)
uses rational arithmetic for the constants. It also compares the
prefix tests against a direct scan over small sorted lists. These
regression tests are independent of the analytic reduction.

~~~sh
python3 -B 3-Visits/scripts/counterexamples/check_log_prefix.py --limit 12
~~~

The run examined 16,600 density-admissible multisets with at least
two tasks and all deadlines at most 12. In 70 cases the global
comparison produced a split. In 61 separate larger examples the
global, lower-bound and exact-minimum tests found 60, 36 and 14
splits respectively. The remaining global example, one task at 20
and 99 at 200, exercises the three-date test. A split verifies the
shortened density test. The two smaller schedules are supplied by
the relevant minimality argument or the analytic sufficient bound.
