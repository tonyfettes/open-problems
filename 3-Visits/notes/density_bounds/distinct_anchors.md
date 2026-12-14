# An explicit density guarantee for distinct deadlines

A [later reservation method](distinct_returns.md) covers density one and reaches $\log(71/25)$. The sharp bound below concerns only the original counting condition.

**Theorem.** If all integer deadlines are distinct and $\rho\le\log(8/3)=0.980829\ldots$ (natural logarithm), a 3-Visits schedule exists. The exact guarantee threshold for the counting condition below is $\log(8/3)$.

Let $d_1<\cdots<d_n$ and write $H(t)=|\{i:d_i\le t\}|$. On the original calendar reserve for task $i$ its day $d_i$. List the remaining dates in increasing order as $u_1,u_2,\ldots$ and give task $i$ the two additional dates $u_{2i-1},u_{2i}$. Provided that
$$
 2H(d)+H(2d)\le 2d\qquad(d\in\{d_1,\ldots,d_n\}), \tag{1}
$$
both additional dates are at most $2d_i$. Sort the three visits. The first is by $d_i$. If both extra visits precede the reserved date, all three dates lie in $[1,d_i]$. If both follow, they lie in $[d_i,2d_i]$. If one lies on each side, each differs from the reserved date by at most $d_i$. Delete idle days to obtain a schedule of length $3n$. Only the first $2n$ unreserved dates need to be enumerated and merged with the reserved dates, requiring linear comparisons after sorting the input.

## The first instances to violate the counting condition

Fix a violation of (1) at $d$ and $i=H(d)$. The interval $(d,2d]$ must contain at least $j=\max(0,2d-3i+1)$ further deadlines. The minimum possible density comes from the largest $i$ integers in $[1,d]$ and the largest $j$ integers in $(d,2d]$. Writing the harmonic numbers as $H_t^{*}=\sum_{s=1}^t1/s$, this minimum is
$$
 R_d(i)=H_d^{*}-H_{d-i}^{*}+H_{2d}^{*}-H_{2d-j}^{*}.
$$
Only $1\le i\le d$ and $j\le d$ need be considered. When $j\ge3$, increasing $i$ changes the value by
$$
 R_d(i+1)-R_d(i)=\frac1{d-i}-\sum_{s=0}^2\frac1{3i+s}.
$$
For $i<d/2$ the right side is negative, while for $i\ge d/2$ it is positive. In the final range $j<3$, at most two further reciprocals are removed and increasing $i$ still costs a positive amount (here $i\ge d/2$). Thus the minimum occurs at $i=\lceil d/2\rceil$.

For $d=2k$ the minimizing set is $[k+1,2k]\cup[3k,4k]$. For $d=2k+1$ it is $[k+1,2k+1]\cup[3k+3,4k+2]$, omitting empty intervals. Denote the two families' densities by $E_k,O_k$. Summing reciprocals over the harmonic intervals shows both tend to $\log 2+\log(4/3)$. Every finite term strictly exceeds this limit. For example, subtracting consecutive terms and clearing denominators gives
$$
 E_k-E_{k+1}=
 \frac{144k^5+820k^4+1267k^3+815k^2+230k+24}
 {12k(k+1)(2k+1)(3k+1)(3k+2)(4k+1)(4k+3)},\quad k\ge1,
$$
$$
 O_k-O_{k+1}=
 \frac{k(144k^3+676k^2+1025k+507)}
 {12(k+1)(2k+3)(3k+4)(3k+5)(4k+3)},\quad k\ge0 .
$$
where $O_0=O_1=1$. This proves both the density bound and sharpness for (1). Violating (1) rules out an assignment subject to reserving each task's own deadline and placing its other two visits within twice its deadline.

For example, $D=\{3,4,5,9,10\}$ has density $179/180$, and at $d=5$ one has $2H(5)+H(10)=11>10$. Labeling $3,4,5,9,10$ as $A,B,C,D,E$ respectively still gives the schedule

```text
C C A B A C B A D E B E D D E
```
