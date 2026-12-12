# One arbitrary extra task beside two separated periods

**Theorem.** Suppose $m$ tasks have deadline $g$, $n$ tasks have deadline
$f\ge 3g$, and one task $X$ has an arbitrary positive deadline $e$.
Every instance of density at most one has a three-visit schedule. There is
no restriction on the multiplicities. With fewer than two nonempty ordinary
classes use the two-period theorem. Below assume $m,n>0$ and put $r=g-m$.
Density implies $r>0$ and gives exactly

$$
             n+ f/e\ \le\ fr/g .
$$

## Three free dates

For any $f\ge g$, the condition $n+3\le\lceil fr/g\rceil$ suffices,
including when $f<3g$. Take the free dates
$t_j=1+\lfloor jg/r\rfloor$, $j=0,1,\ldots$. Since
$t_{j+r}=t_j+g$, their complement has $m$ residues modulo $g$.
Give one short task each such residue for three visits. Give $X$ dates
$t_0,t_1,t_2$. Density implies $e\ge\lceil g/r\rceil$, which bounds the
successive gaps of these dates. Cycle the long labels through the remaining
free dates until every label has been visited three times.

There are $\lceil Tr/g\rceil$ free dates through day $T$ because $t_j\le T$
if and only if $j<Tr/g$. Thus every interval of $f$ days has at least
$\lfloor fr/g\rfloor$ free dates. There are exactly $\lceil fr/g\rceil\ge n+3$ through $f$,
and all $X$ visits precede the first long visit. Every subsequent gap in
the long cycle fits $f$. Further dates released after the shorts finish
may also be used.

## Two free dates

In the remaining case $n+3>fr/g$ so $e>f/3\ge g$. Let $A$ and $B$
denote a fixed ordering of the $m$ short and $n$ long tasks, respectively.
The inequality $f\ge3g$ gives $f-3m\ge fr/g$.

* If $e\ge f$, schedule $A$ three times, then $BX$ three times. The last
  first visit is at $3m+n+1\le f$ because $n<fr/g\le f-3m$.
  The later gaps of $B$ and $X$ are $n+1\le f\le e$.
* If $e<f$ and $3m+n+3\le f$, schedule $AX$ three times, then $B$ three
  times. The short gaps are $m+1\le g\le e$, and all long firsts fit $f$.

Otherwise $e<f$ and $3m+n+3>f$. Since $f-3m-n\ge f/e>1$ is integral,
$$
               3m+n+2=f,\qquad e\ge\lceil f/2\rceil .
$$
Take the exceptional visits on days $1$, $1+\lfloor f/2\rfloor$, and
$f+1$, and leave the residues of the first two dates free modulo $g$.
When $r\ge2$ this always leaves room for $m$ ordinary short labels on
other residues. All short visits finish by $3g\le f$. Through day $f$
there are exactly $f-3m-2=n$ long dates. Give each long label one, in
order. The $j$th such date is at least $j+1$ because day 1 is taken by
$X$. Starting on day $f+2$, give two full rounds of long labels. The
$j$th second date is $f+1+j$, so the first gap is at most $f$. The
remaining gap is $n\le f$.

It remains to handle $r=1$ in this last case. Write $f=3g+t$. Then
$m=g-1$, $n=t+1$, and $n< f/g-1=2+t/g$ by $e<f$. Hence
$t(g-1)<g$, so $t=0$ or $1$ since $g\ge2$.

* When $t=0$, $n=1$ and there are $N=g+1$ tasks with all deadlines
  at least $g=N-1$. The [minimum-deadline theorem](../density_bounds/three_visits.md)
  supplies the word.
* When $t=1$, $n=2$ and density gives
  $e\ge g(3g+1)/(g+1)\ge 2g$. Use middle date $1+2g$ in the same
  construction. Its residue is 1 and the two exceptional gaps are
  $2g$ and $g+1$, both within $e$.

The constructor and direct replay are in
[check_separated_period_outlier.py](../../scripts/calendars/check_separated_period_outlier.py).
The default grid verifies 527,386 separated profiles and 117,635 additional
balanced-calendar profiles with $f<3g$.
