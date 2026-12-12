# The exact asymptotic order of the $k$-Visits density threshold, $\theta_k = \frac{5}{6} + \Theta\!\left(\frac{1}{k}\right)$

For the finite scheduling problem **$k$-Visits**, let $\theta_k$ denote the exact density threshold. It is the supremum of the density bounds $\rho_0$ such that every positive integer deadline instance with $\rho=\sum_{i=1}^n 1/d_i\le\rho_0$ admits a $k$-Visits schedule of length $kn$. Each task appears exactly $k$ times, with initial wait and consecutive gaps at most $d_i$.

Using Corollary 3 below, the linked proof determines $\theta_k=5/6+1/(2k-(k\bmod 2))$ for every $k\ge308$. A four-task counterexample attains the endpoint, and the asymptotic constant is $1/2$. [Exact threshold and unique endpoint counterexample](k_visits_sharp.md)

The proof uses two results on infinite pinwheel scheduling.

- **(P1)** (Kawamura, STOC 2024 / PNAS 2026). Every integer-deadline instance of density $\rho\le\frac{5}{6}$ admits an infinite periodic schedule. [Kawamura, Theorem 1 and Section 1.1](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf)
- **(P2)** (Fujiwara–Gutowski–Ouchi–Wolff, November 2026). Every real-deadline instance with minimum deadline $d_1\ge 4$ and density $\rho\le\frac{17}{20}=0.85$ admits an infinite periodic schedule. This includes integer deadlines. [Fujiwara et al., preprint](https://arxiv.org/abs/2611.10624)

Using these results, we prove that the gain in the finite $k$-Visits threshold over $5/6$ is exactly of order $\Theta(1/k)$.

---

## Main theorem

**Theorem 1 (exact asymptotic order).** For every integer $k\ge 2$, let
$$
\varepsilon_k = \min\!\left(\frac{1}{2500},\ \frac{5}{18k+6}\right).
$$
Then the $k$-Visits density threshold satisfies the explicit two-sided bound
$$
\frac{5}{6} + \varepsilon_k \ \le\ \theta_k \ \le\ \frac{5}{6} + \frac{1}{\lceil(3k-1)/2\rceil}.
$$
In particular, for every $k\ge 2$ we have $\theta_k = \frac{5}{6} + \Theta\!\left(\frac{1}{k}\right)$, and the asymptotic constants satisfy
$$
\frac{5}{18} \ \le\ \liminf_{k\to\infty}\, k\!\left(\theta_k-\frac{5}{6}\right)
\ \le\ \limsup_{k\to\infty}\, k\!\left(\theta_k-\frac{5}{6}\right) \ \le\ \frac{2}{3}.
$$

The exact algebraic bound in Lemma 2 gives a stronger preliminary estimate. Set $\eta_k=\min(1/2500,5/(15k+6))$. Then $\theta_k\ge5/6+\eta_k$, so the $\liminf$ above is at least $1/3$. We prove this stronger inequality directly.

The same case analysis also gives a result for infinite pinwheel scheduling.

**Corollary 2 (isolation of the $5/6$ obstruction cores for infinite pinwheel scheduling).** Assume (P1) and (P2). Every integer-deadline instance of density $\rho\le\frac{5}{6}+\frac{1}{2500}$ whose sorted deadlines **avoid the prefixes $(2,3)$ and $(3,4,4)$** admits an infinite pinwheel schedule, and hence admits a $k$-Visits schedule for every $k$.

---

## 1. Upper bound and exact threshold for $\{2,3,M\}$

**Lemma 1.** For every integer $k\ge 2$, the three-task instance $\{2,3,M\}$ admits a $k$-Visits schedule if and only if $M\ge M^*(k)=\lceil(3k+1)/2\rceil$. Taking $M=\lceil(3k-1)/2\rceil$ gives
$$
\theta_k \le \frac{1}{2}+\frac{1}{3}+\frac{1}{\lceil(3k-1)/2\rceil}
= \frac{5}{6}+\frac{1}{\lceil(3k-1)/2\rceil}.
$$

**Proof.** Denote the tasks by $A(2),B(3),C(M)$, and write $c_j$ for the day of the $j$-th visit to $C$.

- **Blocking property.** If $A$ and $B$ both have visits remaining after day $t\ge 2$, day $t$ cannot be assigned to $C$. Otherwise $d_A=2$ would force days $t-1$ and $t+1$ both to be $A$, giving `A C A`. Then $B$ would be absent for three consecutive days, with initial wait or return gap at least $4>3$, a contradiction.
- For $k=2$ it suffices to rule out $M=3$, which also excludes smaller deadlines. With $M=3$ the first three days must each visit a different member of $A,B,C$. The first $A$ cannot be on day 3. If it were on day 1 it would have to recur by day 3. Thus it occupies day 2 and must recur on day 4. The day-1 task also needs a return by day 4, when no day is available.
- Assume $k\ge3$. If $B$ finishes before $A$ on day $T_B$, then in $[1,T_B]$ the task $A$ occupies at least $\lfloor T_B/2\rfloor$ days, so $T_B\ge 2k-1\ge M^*(k)$. By the blocking property the first $C$ on or after day 2 comes after $T_B$. Thus if $c_1\ge2$ then $c_1>T_B$, and if $c_1=1$ then $c_2-c_1\ge T_B$. Either implies $M\ge M^*(k)$. It remains to consider $A$ finishing first. Let $T_A$ be its last visit day. Again the first $C$ on or after day 2 comes after $T_A$.
- If $c_1\ge 2$, in $[1,T_A]$ task $B$ occupies at least $\lfloor T_A/3\rfloor$ days, so $T_A-\lfloor T_A/3\rfloor\ge k$. For $k=2m$ we have $T_A\ge 3m-1$. In the equality case $B$ occurs only $m-1$ times in $[1,3m-1]$, forcing day $3m$ to be $B$. In either case $c_1\ge 3m+1=M^*(2m)$. For $k=2m+1$ we have $T_A\ge 3m+1$, giving $c_1\ge 3m+2=M^*(2m+1)$.
- If $c_1=1$, in $[2,T_A]$ task $B$ occupies at least $\lfloor T_A/3\rfloor$ days, so $(T_A-1)-\lfloor T_A/3\rfloor\ge k$. For $k=2m$ we have $T_A\ge 3m+1$, giving $c_2-c_1\ge 3m+1=M^*(2m)$. For $k=2m+1$ we have $T_A\ge 3m+2$. Equality forces day $3m+3$ to be $B$, so $c_2-c_1\ge 3m+3>M^*(2m+1)$.
- Explicit schedules prove sufficiency. For $k=2m+1$ take $m$ copies of `AAB`, then `ACB`, then $m$ copies of `CB` and $m$ copies of `C`. For $k=2m$ take `CAB`, then $(m-1)$ copies of `AAB`, then `ACB`, then $(m-1)$ copies of `CB` and $(m-1)$ copies of `C`. $\square$

---

## 2. Two tools for the lower bound

### Tool A (finishing a finite core early)

**Lemma 2.** Suppose the deadlines of the first $s$ tasks satisfy $d_1\le\cdots\le d_s$ and $d_1\ge s$, and the remaining tasks have total density $\sum_{i>s} 1/d_i \le \varepsilon$. If $\varepsilon \le \frac{5}{5sk+6}$, the whole instance admits a $k$-Visits schedule.

**Proof.** During the first $sk$ days cycle through the first $s$ tasks with period $s\le d_1\le\cdots\le d_s$. By day $sk$ all $s$ tasks have received their $k$ visits and retire. If no tasks remain, we are done. Otherwise $\varepsilon>0$. For each remaining task $i>s$, the bound $1/d_i\le\varepsilon$ gives $d_i\ge 1/\varepsilon > sk$. Starting on day $sk+1$ use an infinite pinwheel schedule for the tightened deadlines $d'_i = d_i - sk$, keeping the first $k$ visits and deleting unused days. Each first visit is by $sk + d'_i = d_i$, and consecutive gaps are at most $d'_i < d_i$. The effective density is
$$
\sum_{i>s}\frac{1}{d_i-sk}
= \sum_{i>s}\frac{1}{d_i(1-sk/d_i)}
\le \frac{\varepsilon}{1-sk\varepsilon}
\le \frac{5}{6},
$$
where the last step is equivalent to $\varepsilon\le\frac{5}{5sk+6}$. Now apply (P1). $\square$

### Tool B (periodic templates and free-slot window bounds)

In a cyclic schedule of period $P$, place some core tasks so that each maximum cyclic gap is at most its deadline. This leaves $F$ **free slots** `*`, with positions in increasing order given by $S\subseteq\{1,\ldots,P\}$. Schedule the noncore tasks on the free-slot sequence. Write $w(d)$ for the minimum number of free slots in any $d$ consecutive days. Give each remaining task $i$ the integer deadline $w(d_i)$. An infinite pinwheel schedule on the free slots yields an infinite schedule in the original calendar, and hence a $k$-Visits schedule.

In the cyclic sequence of gaps between consecutive free slots, let $g_r$ be the largest sum of $r$ consecutive gaps ($1\le r\le F$, and for $r=qF+t$ we have $g_r=qP+g_t$). Then for any positive integer $d$,
$$
w(d) = \max\{r\ge 0 : g_r \le d\}.
$$
Here $g_0=0$. More generally, let $E$ be a finite set of excluded deadlines. For each residue $j$ modulo $P$ let $b_j$ be the smallest representative outside $E$ that is at least $d_{\min}$. Since $w(d+P)=w(d)+F$, for each $d=b_j+mP$ the ratio lies between $b_j/w(b_j)$ and $P/F$ and tends to $P/F$ as $m\to\infty$. Thus
$$
\sup_{d\ge d_{\min},\ d\notin E}\frac d{w(d)}
=\max\!\left(\frac PF,\ \max_{j=0}^{P-1}\frac{b_j}{w(b_j)}\right).
$$
If $w(b_j)=0$, interpret the ratio as $+\infty$. All templates below have $w(d)>0$ over the relevant ranges. When $E$ is empty, the first representatives form the single period $[d_{\min},d_{\min}+P-1]$. For example, with only the free slot $16\pmod {16}$ and $d_{\min}=133$, the maximum ratio $143/8$ occurs at $d=143$.

---

## 3. Complete case analysis for $\rho \le \frac{5}{6}+\eta_k$

Sort the deadlines as $2\le d_1\le d_2\le\cdots\le d_n$ and assume $\rho=\sum_{i=1}^n 1/d_i\le\frac{5}{6}+\eta_k$, where $\eta_k = \min(\frac{1}{2500},\frac{5}{15k+6})$. (If $d_1=1$ then $\rho\ge 1>\frac{5}{6}+\eta_k$, which is impossible.) The empty instance is feasible. For $1\le n\le d_1$, repeatedly visiting all $n$ tasks in order gives an infinite schedule. We may therefore assume $n>d_1$, so every prefix used below exists.

### Case 1. $d_1\ge 4$
Here $\rho\le\frac{5}{6}+\frac{1}{2500}<\frac{17}{20}$, and (P2) gives an infinite pinwheel schedule.

### Case 2. $d_1=2$
We cannot have $d_2=2$, since then $\rho\ge 1$.
- **2a ($d_2=3$).** The prefix $(2,3)$ has density exactly $\frac{5}{6}$. The remaining density is $\le\eta_k\le\frac{5}{15k+6}<\frac{5}{10k+6}$, so apply Lemma 2 with $s=2$.
- **2b ($d_2\ge 4$).** Place $d_1=2$ on all odd days. On the even days the remaining tasks have effective deadlines $\lfloor d_i/2\rfloor$. Since $\sum_{i\ge 2} 1/d_i \le \frac{1}{3}+\eta_k < \frac{2}{5}$ there is at most one $5$, and $4$ and $5$ cannot both occur. For every $d\ge 4, d\neq 5$ we have $\frac{1}{\lfloor d/2\rfloor}\le\frac{7}{3d}$.
  - Without a $5$ the even-day density is $\le\frac{7}{3}(\frac{1}{3}+\eta_k)=\frac{7}{9}+\frac{7}{3}\eta_k<\frac{5}{6}$.
  - With one $5$ ($d_2=5$ and all other $d_i\ge 6$), the even-day density is $\le\frac{1}{2}+\frac{7}{3}(\frac{2}{15}+\eta_k)=\frac{73}{90}+\frac{7}{3}\eta_k<\frac{5}{6}$.
  Both cases admit infinite pinwheel schedules by (P1).

### Case 3. $d_1=3$ (so $\sum_{i\ge 2} 1/d_i \le \frac{1}{2}+\eta_k$)

#### 3a. $d_2=3$
The remaining density is $\sum_{i\ge 3} 1/d_i \le \frac{1}{6}+\eta_k < \frac{1}{5}$, hence $d_i\ge 6$ for $i\ge 3$. Place $d_1,d_2$ on days $\equiv 1,2\pmod 3$, respectively. On days $\equiv 0\pmod 3$, every $d\ge 6$ satisfies $\lfloor d/3\rfloor\ge d/4$, so the effective density is $\le 4(\frac{1}{6}+\eta_k)=\frac{2}{3}+4\eta_k<\frac{5}{6}$. Apply (P1).

#### 3b. $d_2=4,\ d_3=4$
The prefix $(3,4,4)$ has density exactly $\frac{1}{3}+\frac{1}{4}+\frac{1}{4}=\frac{5}{6}$. The remaining density is $\le\eta_k\le\frac{5}{15k+6}$, so apply Lemma 2 with $s=3$.

#### 3c. $d_2=4,\ d_3=5$
The remaining density is $\sum_{i\ge 4} 1/d_i\le\frac{1}{20}+\eta_k<\frac{1}{19}$, so $d_i\ge 20$ for $i\ge 4$. Use a template of period $P=10$.
```text
Day (mod 10): 1  2  3  4  5  6  7  8  9 10
Task:         A  B  *  A  C  B  A  A  B  C
```
Here $A(3)$ occupies $\{1,4,7,8\}$ (gaps $3,3,1,3$), $B(4)$ occupies $\{2,6,9\}$ (gaps $4,3,3$), and $C(5)$ occupies $\{5,10\}$ (gaps $5,5$). The free slot `*` is $\{3\}\pmod{10}$. For every $d\ge 20$ we have $w(d)=\lfloor d/10\rfloor\ge d/14.5$, with the worst case at $d=29$, so the effective density is $\le 14.5(\frac{1}{20}+\eta_k)=0.725+14.5\eta_k<\frac{5}{6}$. Apply (P1).

#### 3d. $d_2=4,\ d_3\ge 6$ with no $7$
The remaining density is $\sum_{i\ge 3} 1/d_i\le\frac{1}{4}+\eta_k$. Use a template of period $P=8$.
```text
Day (mod 8): 1  2  3  4  5  6  7  8
Task:        A  B  *  A  *  B  A  *
```
Here $A(3)$ occupies $\{1,4,7\}$ (gaps $3,3,2$) and $B(4)$ occupies $\{2,6\}$ (gaps $4,4$). Free slots `*` are $\{3,5,8\}\pmod 8$ (gaps $2,3,3$, $g=(3,6,8)$).
For every $d\ge 6, d\notin\{7,10\}$ we have $\frac{d}{w(d)}\le\frac{13}{4}=3.25$, for every $d\ge 20$ we have $\frac{d}{w(d)}\le 3$, and $w(10)=3$. Since $3/10>\frac{1}{4}+\eta_k$ there are at most two $10$s.
- Two $10$s. The residual density satisfies $\le\frac{1}{20}+\eta_k\Rightarrow d_i\ge 20$ and the effective density is $\le\frac{2}{3}+3(\frac{1}{20}+\eta_k)=\frac{49}{60}+3\eta_k<\frac{5}{6}$.
- One $10$. The effective density is $\le\frac{1}{3}+3.25(\frac{3}{20}+\eta_k)=\frac{197}{240}+3.25\eta_k<\frac{5}{6}$.
- No $10$s. The effective density is $\le 3.25(\frac{1}{4}+\eta_k)=\frac{13}{16}+3.25\eta_k<\frac{5}{6}$.
Apply (P1).

#### 3e. $d_2=4,\ d_3\ge 6$ with at least one $7$
After removing $\{3,4,7\}$ the residual density is $\le\frac{3}{28}+\eta_k<\frac{1}{9}$, so each remaining task has $d_i\ge 10$. Use a template of period $P=16$.
```text
Day (mod 16): 1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16
Task:         A  B  C  A  *  B  A  C  A  B  *  A  C  B  A  *
```
Here $A(3)$ occupies $\{1,4,7,9,12,15\}$ (gaps $3,3,2,3,3,2$), $B(4)$ occupies $\{2,6,10,14\}$ (gaps $4,4,4,4$), and $C(7)$ occupies $\{3,8,13\}$ (gaps $5,5,6$). Free slots `*` are $\{5,11,16\}\pmod{16}$ (gaps $6,5,5$, $g=(6,11,16)$).
- Without a $10$, all remaining $d_i\ge 11$. For every $d\ge 11$ we have $\frac{d}{w(d)}\le\frac{15}{2}=7.5$, so the effective density is $\le 7.5(\frac{3}{28}+\eta_k)=\frac{45}{56}+7.5\eta_k<\frac{5}{6}$.
- If a $10$ occurs it is unique. Place it on $\{5,11\}\pmod{16}$ (gaps $6,10\le 10$), leaving $\{16\}\pmod{16}$. The residual density satisfies $\le\frac{1}{140}+\eta_k\Rightarrow d_i\ge 133$. For every $d\ge 133$ we have $\frac{d}{\lfloor d/16\rfloor}\le 18$, giving effective density $\le 18(\frac{1}{140}+\eta_k)<0.14<\frac{5}{6}$.
Apply (P1).

#### 3f. $d_2\ge 6$ with at most one $7$
Place $d_1=3$ on days $\equiv 1\pmod 3$. On the remaining fraction $2/3$ of days, each $d_i\ge 6$ has effective deadline $\lfloor 2d_i/3\rfloor\ge 4$.
For every $d\ge 6, d\neq 7$ we have $\frac{1}{\lfloor 2d/3\rfloor}\le\frac{5}{3d}$. For $d=7$ we have $\frac{1}{4}=\frac{5}{21}+\frac{1}{84}$. The effective density therefore satisfies
$$
\sum_{i\ge 2}\frac{1}{\lfloor 2d_i/3\rfloor}
\le \frac{5}{3}\!\left(\frac{1}{2}+\eta_k\right) + \frac{1}{84}
= \frac{71}{84} + \frac{5}{3}\eta_k
< \frac{17}{20} = 0.85,
$$
since $\frac{17}{20}-\frac{71}{84}=\frac{1}{210}>\frac{5}{7500}$. The minimum effective deadline is $\ge 4$, so **(P2)** gives an infinite pinwheel schedule.

#### 3g. $d_2\ge 6$ with at least two $7$s
After removing $\{3,7,7\}$ the residual density is $\le\frac{3}{14}+\eta_k$. Use a template of period $P=14$.
```text
Day (mod 14): 1  2  3  4  5  6  7  8  9 10 11 12 13 14
Task:         A  B  *  A  C  *  A  *  B  A  *  C  A  *
```
Here $A(3)$ occupies $\{1,4,7,10,13\}$ (gaps $3,3,3,3,2$), $B(7)$ occupies $\{2,9\}$ (gaps $7,7$), and $C(7)$ occupies $\{5,12\}$ (gaps $7,7$). Free slots `*` are $\{3,6,8,11,14\}\pmod{14}$ (gaps $3,2,3,3,3$, $g=(3,6,9,12,14)$).
For every $d\ge 6, d\neq 8$ we have $\frac{d}{w(d)}\le\frac{11}{3}$, and $w(8)=2$. Since $2/8>\frac{3}{14}+\eta_k$ there is at most one $8$.
- No $8$. The effective density is $\le\frac{11}{3}(\frac{3}{14}+\eta_k)=\frac{11}{14}+\frac{11}{3}\eta_k<\frac{5}{6}$.
- One $8$. The residual density is $\le\frac{5}{56}+\eta_k$ and the effective density is $\le\frac{1}{2}+\frac{11}{3}(\frac{5}{56}+\eta_k)=\frac{139}{168}+\frac{11}{3}\eta_k<\frac{5}{6}$, since $\frac{1}{168}>\frac{11}{7500}$.
Apply (P1).

#### 3h. $d_2=5$ with no $7$
- **Suppose some $d_j\in\{6,9,12\}$ occurs.** Place $d_1=3$ on days $\equiv 1\pmod 3$. Since $7$ is absent, every $d_i\ge 5$ satisfies $\frac{1}{\lfloor 2d_i/3\rfloor}\le\frac{5}{3d_i}$. Also $d_j\in\{6,9,12\}$ is divisible by $3$, so $\frac{1}{\lfloor 2d_j/3\rfloor}=\frac{3}{2d_j}=\frac{5}{3d_j}-\frac{1}{6d_j}\le\frac{5}{3d_j}-\frac{1}{72}$. The effective density therefore satisfies
  $$
  \sum_{i\ge 2}\frac{1}{\lfloor 2d_i/3\rfloor}
  \le \frac{5}{3}\!\left(\frac{1}{2}+\eta_k\right) - \frac{1}{72}
  = \frac{5}{6} + \frac{5}{3}\eta_k - \frac{1}{72} < \frac{5}{6}.
  $$
  Apply (P1).
- **If none of $6,7,9,12$ occurs**, removing $\{3,5\}$ leaves residual density $\le\frac{3}{10}+\eta_k$. Use a template of period $P=14$.
  ```text
  Day (mod 14): 1  2  3  4  5  6  7  8  9 10 11 12 13 14
  Task:         A  B  *  A  *  B  A  *  *  A  B  *  A  *
  ```
  Here $A(3)$ occupies $\{1,4,7,10,13\}$ (gaps $3,3,3,3,2$) and $B(5)$ occupies $\{2,6,11\}$ (gaps $4,5,5$). Free slots `*` are $\{3,5,8,9,12,14\}\pmod{14}$ (gaps $2,3,1,3,2,3$, $g=(3,5,8,10,13,14)$).
  For every $d\ge 5$ with $d\notin\{6,7,9,12\}$ we have $\frac{d}{w(d)}\le\frac{11}{4}=2.75$. The effective density is $\le 2.75(\frac{3}{10}+\eta_k)=0.825+2.75\eta_k<\frac{5}{6}$, since $\frac{1}{120}>\frac{2.75}{2500}$. Apply (P1).

#### 3i. $d_2=5$ with at least one $7$
Both $\{3,5,5,7\}$ (density $\frac{92}{105}$) and $\{3,5,6,7\}$ (density $\frac{177}{210}$) exceed $\frac{5}{6}+\eta_k$, so $d_3=7$. Removing $\{3,5,7\}$ leaves residual density $\sum_{i\ge 4} 1/d_i\le\frac{11}{70}+\eta_k$. Use the parent template of period $P=28$.
```text
Day (mod 28): 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28
Task:         A B C A * B A * A  C  B  A  *  B  A  *  C  A  B  *  A  B  A  C  *  A  B  *
```
The positions and cyclic gaps are as follows.
- $A(3)$ occupies $\{1,4,7,9,12,15,18,21,23,26\}$ (gaps $3,3,2,3,3,3,3,2,3,3$).
- $B(5)$ occupies $\{2,6,11,14,19,22,27\}$ (gaps $4,5,3,5,3,5,3$).
- $C(7)$ occupies $\{3,10,17,24\}$ (gaps $7,7,7,7$).
- Free slots `*` are $S=\{5,8,13,16,20,25,28\}\pmod{28}$ (gaps $3,5,3,4,5,3,5$, $g=(5,9,13,17,21,25,28)$).

Classify by $d_4$.
1. **$d_4=7$.** The residual density satisfies $\le\frac{1}{70}+\eta_k\Rightarrow d_i\ge 69$ for $i\ge 5$. In $S$ place $d_4=7$ on $\{5,8,13,20,25,28\}$ (gaps $3,5,7,5,3,5\le 7$), leaving $\{16\}\pmod{28}$. For every $d\ge 69$ we have $\frac{d}{\lfloor d/28\rfloor}\le 41.5$, giving effective density $\le 41.5(\frac{1}{70}+\eta_k)<0.61<\frac{5}{6}$.
2. **$d_4=8$.** The residual density satisfies $\le\frac{9}{280}+\eta_k\Rightarrow d_i\ge 31$ for $i\ge 5$. In $S$ place $d_4=8$ on $\{5,13,20,28\}$ (gaps $8,7,8,5\le 8$), leaving $\{8,16,25\}\pmod{28}$ (gaps $8,9,11$, $g=(11,20,28)$). For every $d\ge 31$ we have $\frac{d}{w(d)}\le\frac{38}{3}$, giving effective density $\le\frac{38}{3}(\frac{9}{280}+\eta_k)<0.42<\frac{5}{6}$.
3. **$d_4\in\{9,10\}$.** Use $S$ directly with $w(d_4)=2$. The residual density satisfies $\le\frac{2}{35}+\eta_k\Rightarrow d_i\ge 18$. For every $d\ge 18$ on $S$ we have $\frac{d}{w(d)}\le 5$, giving effective density $\le\frac{1}{2}+5(\frac{2}{35}+\eta_k)=\frac{11}{14}+5\eta_k<\frac{5}{6}$.
4. **$d_4=11$.** The residual density satisfies $\le\frac{51}{770}+\eta_k\Rightarrow d_i\ge 15$ for $i\ge 5$.
   - Without a $16$, for every $d\ge 15, d\neq 16$ on $S$ we have $\frac{d}{w(d)}\le 5$, and $w(11)=2$. The effective density is $\le\frac{1}{2}+5(\frac{51}{770}+\eta_k)=\frac{64}{77}+5\eta_k<\frac{5}{6}$, since $\frac{5}{6}-\frac{64}{77}=\frac{1}{462}>\frac{1}{500}$.
   - With a $16$ ($d_5=16$), the residual density satisfies $\le\frac{23}{6160}+\eta_k\Rightarrow d_i\ge 240$. In $S$ place $d_4=11$ on $\{5,16,25\}$ (gaps $11,9,8\le 11$) and $d_5=16$ on $\{13,28\}$ (gaps $15,13\le 16$), leaving $\{8,20\}\pmod{28}$ (gaps $12,16$). For every $d\ge 240$ we have $\frac{d}{w(d)}\le 16$, giving effective density $\le 16(\frac{23}{6160}+\eta_k)<0.07<\frac{5}{6}$.
5. **$d_4=12$.** The residual density satisfies $\le\frac{31}{420}+\eta_k\Rightarrow d_i\ge 14$ for $i\ge 5$. In $S$ place $d_4=12$ on $\{5,16,25\}$ (gaps $11,9,8\le 12$), leaving $S'=\{8,13,20,28\}\pmod{28}$ (gaps $5,7,8,8$, $g=(8,16,23,28)$).
   - Without $14,15$ (all remaining $d_i\ge 16$), on $S'$ every $d\ge 16$ satisfies $\frac{d}{w(d)}\le 11$, giving effective density $\le 11(\frac{31}{420}+\eta_k)=\frac{341}{420}+11\eta_k<\frac{5}{6}$.
   - If $14$ or $15$ occurs, it is unique since $2/15>\frac{31}{420}+\eta_k$. Place it on the slots $\{8,20,28\}$ of $S'$ (gaps $12,8,8\le 14$), leaving $\{13\}\pmod{28}$. The residual density satisfies $\le\frac{1}{140}+\eta_k\Rightarrow d_i\ge 133$. For every $d\ge 133$ we have $\frac{d}{\lfloor d/28\rfloor}\le 35$, giving effective density $\le 35(\frac{1}{140}+\eta_k)<0.27<\frac{5}{6}$.
6. **$d_4\ge 13$.** On $S$ every $d\ge 13, d\neq 16$ satisfies $\frac{d}{w(d)}\le 5$, every $d\ge 31$ satisfies $\frac{d}{w(d)}\le\frac{32}{7}$, and $w(16)=3$. Since $3/16>\frac{11}{70}+\eta_k$ there are at most two $16$s.
   - Two $16$s. The residual density satisfies $\le\frac{9}{280}+\eta_k\Rightarrow d_i\ge 31$ and the effective density is $\le\frac{2}{3}+\frac{32}{7}(\frac{9}{280}+\eta_k)=\frac{598}{735}+\frac{32}{7}\eta_k<\frac{5}{6}$.
   - One $16$. The effective density is $\le\frac{1}{3}+5(\frac{53}{560}+\eta_k)=\frac{271}{336}+5\eta_k<\frac{5}{6}$.
   - No $16$s. The effective density is $\le 5(\frac{11}{70}+\eta_k)=\frac{11}{14}+5\eta_k<\frac{5}{6}$.

Every subcase satisfies (P1) and admits an infinite pinwheel schedule.

For either specified prefix, Lemma 2 gives a finite schedule. For all other cases the density estimates still hold with $\eta=1/2500$ and each branch gives an infinite periodic schedule. This proves Theorem 1 and Corollary 2, respectively. $\blacksquare$

---

## 4. Isolation at radius $1/616$

**Corollary 3.** An integer-deadline instance of density at most $5/6+1/616$ whose sorted deadlines avoid the prefixes $(2,3)$ and $(3,4,4)$ admits an infinite periodic schedule. Thus the stronger preliminary bound in Theorem 1 also holds with $\eta_k=\min(1/616,5/(15k+6))$.

**Proof.** Use $e=1/616$ as the excess over $5/6$ in Section 3. Only branch $d_4=11$ of 3i requires a change of schedule. Combine the cases $d_4=11,12$ by placing the task on days $5,16,25$ in the 28-day parent template. Its cyclic gaps $11,9,8$ fit both deadlines. The remaining density is at most $31/420+e$, so every remaining deadline is at least 14. If all are at least 16, the four free slots of 3i-5 give effective density at most $11(31/420+e)=697/840<5/6$. At most one task can have deadline 14 or 15. Place it on days $8,20,28$. The remaining density is at most $31/420+e-1/15=1/140+e$, so the remaining deadlines are at least 115. Only slot $13\pmod{28}$ remains free. For every $d\ge115$ the exact maximum inflation factor is $139/4$. Thus the effective density is at most $(139/4)(1/140+e)=3753/12320<5/6$. This also covers a deadline of 16 among the remaining tasks.

Four other cases retain the original templates. The table gives the new minimum residual deadlines. The minimum is $\lceil1/(b+e)\rceil$, where $b$ is the residual density budget before adding the excess $e$. The final column uses the first representative of each residue class as in Tool B.

| Case | $b$ | Minimum residual deadline | Free slots | $\sup d/w(d)$ |
|---|---:|---:|---|---:|
| 3e with a 10 | $1/140$ | 115 | $\{16\}\pmod{16}$ | $127/7$ |
| 3i, $d_4=7$ | $1/70$ | 63 | $\{16\}\pmod{28}$ | $83/2$ |
| 3i, $d_4=8$ | $9/280$ | 30 | $\{8,16,25\}\pmod{28}$ | $38/3$ |
| 3i with $d_4\ge13$ and two 16s | $9/280$ | 30 | Seven free slots of the parent template | $32/7$ |

The other integrality bounds continue to hold. For example, $\lceil1/(1/20+e)\rceil=20$, $\lceil1/(3/28+e)\rceil=10$ and $\lceil1/(2/35+e)\rceil=18$. In 3i, the densities of $(3,5,5,7)$ and $(3,5,6,7)$ still exceed $5/6+e$. This covers all instances outside the two specified prefixes. Substituting $e=1/616$ into each branch gives the following maximum effective density bounds across its subcases. Cases 1 and 3f have minimum effective deadline at least 4 and can use (P2).

| Case | Effective density bound | Case | Effective density bound |
|---|---:|---|---:|
| 1 | $1543/1848$ | 3e | $1005/1232$ |
| 2b | $3227/3960$ | 3f | $1567/1848$ |
| 3a | $311/462$ | 3g | $5/6$ |
| 3c | $4611/6160$ | 3h | $929/1120$ |
| 3d | $30533/36960$ | 3i | $697/840$ |

The only branch attaining the bound of its scheduling theorem is 3g with one deadline 8. Here $139/168+(11/3)e=5/6$, and (P1) includes equality. This gives an infinite periodic schedule. For either specified prefix take $\eta_k=\min(1/616,5/(15k+6))$ and apply Lemma 2. $\square$

---

## Verification script

[verify_k_visits_theta.py](../../scripts/sharp_threshold/verify_k_visits_theta.py) uses exact rational arithmetic (`fractions.Fraction`) to check all periodic templates, their maximum cyclic gaps, the exact $\sup d/w(d)$ over $[d_{\min},\infty)$ (checking the first allowed deadline in each residue class), and the density inequalities in the classification. Lemma 2 proves the finite-core claim algebraically for every $k$. Run the following command from `k-Visits/` to reproduce the template checks.

```sh
python3 -B scripts/sharp_threshold/verify_k_visits_theta.py
```
