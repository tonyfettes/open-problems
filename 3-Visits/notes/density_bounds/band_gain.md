# A scheduling gain from variation inside a band

[Density bounds](README.md) · [Rows](../fixed_count/cumulative_rows.md) · [Scaling](scaled_bands.md) · [Implementation](../../scripts/density_bounds/check_band_gain.py)

**Analytic theorem.** Let $a$ be the minimum deadline, $M$ the
largest multiplicity of an integer deadline and $\rho\le1$.
If the instance is infeasible then
$$
                            M>a/34000. \tag{1}
$$
The statement applies to **every** counterexample, with no bound on
the deadline span. In particular it proves density one for all inputs
of maximum multiplicity at most $a/34000$. The constant is not
expected to be sharp. Earlier explicit estimates include a
[square-root bound](../counterexamples/multiplicity_growth.md) and
a [logarithmic loss](../large_minimum/logarithmic_concentration.md).

The main step is a stronger estimate involving all deadlines at once.
Put $K=13/12$ and divide the deadlines into intervals
$[A_j,B_j)=[aK^j,aK^{j+1})$, $j=0,1,\ldots$. In each nonempty
interval write $N_j$ for the task count, $\alpha_j$ for the density,
and $H_j=N_j/\alpha_j$ for the harmonic mean. Define
$$
  \mu_j=\sum_{i\text{ in }j}(1-H_j/d_i)_+
       =\tfrac12\sum_{i\text{ in }j}|1-H_j/d_i|.
$$
The equality follows by summing $1-H_j/d_i$. Every infeasible input
satisfies
$$
          8(1-\rho)+\sum_j\mu_j/B_j < 222/a. \tag{2}
$$
In particular, when the opposite weak inequality holds, the proof
below constructs a schedule. It can cover densities above one.

## 1. Paying for a group using fewer dates

Suppress $j$ and write $A,B,N,\alpha,H,\mu$ for a single nonempty
band with $A\le d_i\le B=KA$. Let
$$
   x_i=\alpha d_i,\qquad L=\max\{0,(\mu-15/13)/8\}.
$$
Then $\sum_i 1/x_i=1$ and $N/K\le x_i\le KN$.

**Band lemma.** The integer deadlines
$$
                        b_i=\lceil x_i-L\rceil \tag{3}
$$
are positive and admit three visits.

For $L=0$ this is [normalization](scaled_bands.md#normalizing-one-band).
We prove the rest with $L>0$, using only the insertion and capacity
arguments from [cumulative rows](../fixed_count/cumulative_rows.md).
The new deadlines can have density above the fixed-count ceiling.

### Dispersion and the number of early completions

The $N$ numbers $H/d_i$ have mean one and range at most $K-1$,
because $H\le B$. Their variance is at most $(K-1)^2/4$, by measuring
squared deviations first from the midpoint of the range. Hence
$\mu\le N(K-1)/4=N/48$ by Cauchy. Consequently
$$
 N\ge384L+720/13,\quad N\ge56,\qquad
 x_1-L>23N/25,\quad b_N\le KN+1 .
$$
Here and below the input is sorted. With $U=(N-b_1)_+$ and
$V=(b_N-N)_+$ this gives $U<0.08N$ and $V<0.102N$.

Set $t_0=\lceil3L\rceil$. At least $3t_0$ deadlines $b_i$ are at
least $N+2t_0$. Otherwise at most $3t_0-1$ terms of $\mu$ could
cost up to $1-1/K=1/13$ each, and for the others we would have
$x_i\le N+2t_0-1+L$. Thus
$$
 \mu\le(3t_0-1)/13+2t_0-1+L
       <(100L+15)/13\le8L+15/13,
$$
a contradiction.

Choose $t$ largest with
$$
 b_{N+1-j}\ge N+2t+1-j\qquad (1\le j\le3t).
$$
Then $3L\le t\le V/2$, $3(t+1)\le N$, and $3t\le b_1$.
Finish the first $t$ tasks consecutively, use rows of width $m=N-t$
and leave the last $3t$ tasks fixed at the end of each row.
If $Q=m-b_{t+1}\le0$, use identical rows. Assume $Q\ge1$.

### Enough capacity despite the loss in (3)

Use $g(p)=mp/(m+p)$ and let $Z=\sum_{i>t}g(b_i-m)$.
The density after rounding is at most
$\sum_i 1/(x_i-L)\le1+L/(x_1-L)$. As in the row proof,
$$
 Z\ge\frac{tm^2}{m-Q}-\frac{m^2L}{x_1-L}
 \ \ge\ tN\left(1-0.051-\frac{25}{69}\right)
 >\frac7{12}tN. \tag{4}
$$

Maximality of $t$ gives $0\le h\le3t+2$ with
$b_{N-h}\le N+2t+1-h$. Put
$$
      P=3t+1-h,\qquad R=V+t,\qquad C=3t+2Q-1.
$$
In fact $h\le3t$. Otherwise at most $3t+2$ terms of $Z$ are
positive, each bounded by $g(R)\le NR/(N+R)$. When $t=1$,
$R\le0.102N+1<0.12N$ and $5g(R)<15N/28$. For $t\ge2$ we have
$R\le0.153N$, giving $g(R)<2N/15$ and $3t+2\le4t$. Both cases
contradict (4).

It follows that $P\ge1$. As in
[the capacity estimate](../fixed_count/cumulative_rows.md#3-a-lower-bound-on-available-capacity),
the expression
$$
          F=t^2+(C-t-h)P-Q+hR
$$
is convex in $h$. At zero, $F/t\le7U-2$, using $Q\le U-t$
and $t+(U-1)/t\le U$. At $3t$, $F/t<5V+U$ since
$t\le V/2$. Thus $F<0.59tN$. On the other hand,
$$
 \frac{L(m-Q)(m+P)}{x_1-L}
 \le\frac{t(N-1)(N+2t+1)}{3(23N/25)}
 <0.4tN ,
$$
since $2t\le0.102N$. Therefore
$$
 t(m+P)-(CP-Q+h(R-P))=tN-F>\frac{L(m-Q)(m+P)}{x_1-L}.
$$
Substitute the first bound in (4), using
$$
 \frac{(m-Q)(m+P)}{m^2}h\big(g(R)-g(P)\big)
       =h(R-P)\frac{m-Q}{m+R}\le h(R-P)
$$
($R\ge P$ when $h>0$). We get
$$
      Z>\frac{m^2(CP-Q)}{(m-Q)(m+P)}+h\big(g(R)-g(P)\big).
$$
This is exactly the strict capacity hypothesis (6) of the row proof,
with $R$ in place of its $B$. At most $h$ offsets exceed $P$, and
they are among the $3t$ fixed ones. Thus
[every insertion fits](../fixed_count/cumulative_rows.md#4-every-insertion-fits),
which proves the band lemma. $\square$

## 2. Assigning dates simultaneously

Give each band a positive rate
$$
                  r_j=\alpha_j+2/A_j-L_j/B_j .
$$
Positivity follows from $L_j\le N_j/384$ and
$\alpha_j\ge N_j/B_j$. If $\sum r_j\le1$, give each band a
disjoint set of dates with prefix counts between $\lfloor tr_j\rfloor$
and $\lceil tr_j\rceil$. It is enough to enforce these bounds until
the band has all $3N_j$ dates.

Here is the finite Hall argument. For the $h$-th date of a band use
the unit segment $(h-1,h]$ of its mass axis, $1\le h\le3N_j$.
Day $t$ contributes the length of its intersection with
$((t-1)r_j,tr_j]$. This gives a fractional matching with unit supply
and day loads at most one, hence an integral matching on the same
support. Only days up to $\max_j\lceil3N_j/r_j\rceil$ are needed.
The first $\lfloor tr_j\rfloor$ segments, truncated at $3N_j$, must
be assigned by $t$, and no segment after $\lceil tr_j\rceil$ can be.
This is the [prefix rounding argument](../anchors/quota_rounding.md#simultaneous-prefix-rounding-by-bipartite-matching)
applied to whole bands.

In each $d_i$-day window the band either finishes or has strictly
more than $r_j d_i-2\ge\alpha_j d_i-L_j$ dates. Therefore the
calendar of (3) can run in order on the assigned dates. The first
window and the window after each visit verify all waits. Deleting
unused dates is safe. Finally, for the stated geometric grid,
$$
 \sum r_j\le \rho+26/a+\frac{15}{104}\frac{12}{a}
                    -\frac18\sum\mu_j/B_j,
$$
since $\sum 1/A_j\le13/a$ and $\sum1/B_j\le12/a$.
Infeasibility implies (2), using $208+180/13<222$.

## 3. Most of the density lies in a bounded ratio

We use the [analytic $1-12/a$ guarantee](scaled_bands.md) to handle
an unbounded ratio. Suppose $a\ge34000$ and $\rho\le1$ but the
input is infeasible, so $\rho>1-12/a$. Take a shortest prefix with
density $\alpha\ge221/a$, let $j$ be its length and $T$ its last
deadline. Take the set of tasks of deadlines at least $D=13T/4$,
with density $\gamma$.

**Claim.** $\gamma<26/a$. Otherwise, set $r=\alpha+\gamma-13/a$.
It lies strictly between zero and one. We can schedule both groups
on a common calendar of rate $r$. Give the prefix deadlines
$\lfloor rd_i\rfloor>(r-1/a)d_i$. Their density plus twelve over
their new minimum is at most
$(\alpha+12/a)/(r-1/a)\le1$. After their $3j$ dates, use the second
group with deadlines $\lfloor rd_i\rfloor-3j>(r-(3j+1)/D)d_i$.
Since $j\le T\alpha$,
$$
            \alpha-(3j+13)/D\ge\alpha/13-4/a\ge13/a ,
$$
so its density plus twelve over its minimum is at most
$(\gamma+12/D)/(r-(3j+1)/D)\le1$. These bounds justify both uses
of the analytic guarantee. Concatenation costs $3j$ only on the
first waits of the second group, already paid for.

All other tasks have scaled deadlines
$\lfloor(1-r)d_i\rfloor>(1-\alpha-\gamma+12/a)d_i$.
If nonempty, this group also meets the same guarantee. Interleave the
two calendars by the increases of $\lfloor tr\rfloor$ as in
[the two-way lift](prefix_scale.md#1-finite-criterion). This
contradiction proves the claim.

The density strictly before $T$ is less than $221/a$ by choice of
the prefix. Hence $[T,D)$ carries more than $1-259/a$ in density.
It meets at most 16 grid intervals, since $K^{15}>13/4$.

## 4. A linear multiplicity

In a band of $N$ tasks, no more than $M$ can have any integer
deadline. For any real $H$, $\sum|d_i-H|\ge N(N-M)/(4M)$.
Split the ordered list into $M$
sublists by rank modulo $M$. Each has distinct integers. On a sublist
of size $k$, the sum of distances from $H$ is at least
$\lfloor k^2/4\rfloor\ge k(k-1)/4$, by pairing its first and last
entries successively. Sum and apply Cauchy to the sublist sizes.

Using the harmonic mean for $H$ gives
$$
 \frac{\mu_j}{B_j}\ge\frac{N_j^2}{8M B_j^2}-\frac{N_j}{8B_j^2}
 \ge\frac{\alpha_j^2}{8M K^2}-\frac{N_j}{8B_j^2}.
$$
Here $N_j/B_j\ge\alpha_j/K$, and
$\sum_j N_j/B_j^2\le\rho/a\le1/a$. Apply Cauchy on the at most
16 intervals in Section 3. By (2),
$$
            M>\frac{a(1-259/a)^2}{16K^2(8\cdot222+1)}>a/34000
                   \qquad(a\ge34000).
$$
For $a<34000$ a nonempty list automatically has $M\ge1>a/34000$.
This proves (1). $\square$

## 5. Regression checks

~~~sh
python3 -B 3-Visits/scripts/density_bounds/check_band_gain.py --trials 5000
~~~

The [checker](../../scripts/density_bounds/check_band_gain.py) uses
exact rational arithmetic for (3), checks the intermediate capacity
bounds, builds the three rows and verifies the resulting word. It
matches the prefix segments by earliest deadline first on their
intervals of admissible days. The supplied finite cases include
$(8640^{4500},9359^{4500})$ of density above one. They check the
implementation independently of the analytic proof.

The seeded run used 5,000 random single bands and 500 additional
multi-band lifts. Of the resulting 8,500 band schedules, 3,166
handled scaled deadlines with density above one. Three separately
specified lifts also passed.
