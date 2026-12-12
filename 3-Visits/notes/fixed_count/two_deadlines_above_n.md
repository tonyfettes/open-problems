# Three visits with at most two deadlines strictly greater than the task count

## Theorem

Let $N\ge2$ and let $d_1\le\dots\le d_N$ be positive integer deadlines with reciprocal density $\rho=\sum_{i=1}^N 1/d_i\le1$. If at most two deadlines are strictly greater than $N$ (equivalently $d_{N-2}\le N$ for $N\ge3$, and vacuous for $N=2$), then $(d_1,\dots,d_N)$ admits a 3-Visits schedule on $\{1,\dots,3N\}$.

This strictly generalizes both the [single-long-deadline theorem](https://github.com/tonyfettes/open-problems/blob/a5d54532786d54af72559de3204faa37822411ac/3-Visits/notes/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline) (at most one deadline $>N$) and the [two-long-deadlines theorem](two_long_deadlines.md) (at most two deadlines $\ge N$, i.e. no neutral tasks of deadline $N$ when two deadlines exceed $N$). Together with the [one-deep-short-deadline theorem](second_minimum.md#second-construction), it yields the strengthened counterexample restriction:

> **Corollary.** Every density-at-most-one counterexample to the 3-Visits conjecture must have at least two deadlines at most $N-2$ and **at least three deadlines strictly greater than $N$** ($d_{N-2}\ge N+1$).

---

## Notation and base reductions

Partition the $N$ tasks into:
- $r$ **short** tasks $A_1,\dots,A_r$ with deadlines $d_1\le\dots\le d_r<N$ and deficits $h_i=N-d_i$ ($h_1\ge\dots\ge h_r\ge1$);
- $z$ **neutral** tasks $Z_1,\dots,Z_z$ with deadline $N$;
- $\ell\le2$ **long** tasks with deadlines $>N$.

Put $u_i=h_i/d_i$, $U=\sum_{i=1}^r u_i$, and $H=\sum_{i=1}^r h_i$. Since $\frac{1}{N-h_i}-\frac{1}{N}=\frac{h_i}{N(N-h_i)}$, the density condition $\rho\le1$ is equivalent to
$$
U + \sum_{j=1}^{\ell}\frac{N}{d_{N-\ell+j}} \le \ell.
$$

The following cases are already resolved:
1. **$r=0$**: every deadline is at least $N$; repeat $1,2,\dots,N$ three times.
2. **$\ell\le1$**: $\ell=0$ is impossible for $r\ge1$, and $\ell=1$ gives $U<1$ and is solved by the [one-long construction](https://github.com/tonyfettes/open-problems/blob/a5d54532786d54af72559de3204faa37822411ac/3-Visits/notes/one_fast_one_slow.md#arbitrarily-many-short-tasks-and-a-single-long-deadline) keeping the $z$ neutral tasks in fixed columns.
3. **$\ell=2, z=0$**: every remaining deadline is at most $N-1$; this is the [two-long-deadlines theorem](two_long_deadlines.md) (and [unit-short theorem](unit_short_deadlines.md) when every short deadline equals $N-1$).
4. **$\ell=2, z\ge1$, and at most one deadline $\le N-2$**: covered by the [unit-short theorem](unit_short_deadlines.md) (when $h_1=1$) and the [one-deep-short-deadline theorem](second_minimum.md#second-construction) (when $h_1\ge2, h_2=1$, using the first $r+2\le N-1$ columns since $M_Y\ge N+2$).

Henceforth we assume **$\ell=2$, $z\ge1$, $r\ge2$, and $h_1\ge h_2\ge2$**, so $N=r+z+2\ge5$. Label the two long tasks $X,Y$ with deadlines $N<M_X=N+c_X\le M_Y=N+c_Y$ ($1\le c_X\le c_Y$). Density becomes
$$
U + \frac{N}{M_X} + \frac{N}{M_Y} \le 2, \qquad U\in(0,2). \tag{1}
$$
In particular, $d_1=N-h_1\ge2$ (since $d_1=1$ would give $u_1=N-1\ge4>2$) and $2b_1<N$ (since $b_1\ge N/2$ would force $h_1\ge b_1\ge N/2$ and $U\ge u_1+u_2\ge2$), where we write
$$
m := r-1 \ge 1, \qquad B_j := A_{j+1}, \qquad b_j := h_{j+1} \quad (j=1,\dots,m).
$$
Let $s := \#\{i\le r : h_i\ge2\}\ge2$, $q := s-1\ge1$, and $u := r-s\ge0$ (the number of unit-short tasks of deadline $N-1$). Let $S := \sum_{t=1}^q b_t$.

At the shortened frame length $P := N-1$, the $s$ tasks with $d_i\le P-1$ have $P$-deficits $h'_i := P-d_i = h_i-1\ge1$ ($b'_t := h'_{t+1} = b_t-1$ for $t=1,\dots,q$). Set
$$
H'_P := \sum_{t=1}^q b'_t = S - q, \qquad U_P := \sum_{i=1}^s \frac{h'_i}{d_i} = U - \sum_{i=1}^s\frac{1}{N-h_i} - \frac{u}{N-1}.
$$
Notice that $U + \frac{N}{M_X} + \frac{N}{M_Y}\le2$ immediately implies $M_Y\ge\frac{2N}{2-U}$ and $M_X>\frac{N}{2-U}$. Whenever we place active tasks into three $N$-day rows on a subset $C\subseteq\{1,\dots,N\}$ of size $r+2$, the $z$ neutral tasks occupy the remaining $z$ columns in all three rows (dates $c, N+c, 2N+c$, valid for $d=N$). Whenever we place $\{A_1,\dots,A_s,Z_1,X,Y\}$ into three $P$-day frames on $C\subseteq\{1,\dots,P\}$ of size $s+2$ plus three tail days $3P+1,3P+2,3P+3$, the $u$ unit-short tasks ($d=P$) and $z-1$ remaining neutral tasks ($d=P+1$) occupy the remaining $P-(s+2)=u+z-1$ columns in all three frames (dates $c,P+c,2P+c$, valid for $d\ge P$).

---

## Core scheduling lemmas

### Lemma 1 (2-chain greedy, predecessor-chain Row 3, and single-tail extension)

Fix a frame length $L\in\{N,P\}$, initial starts $(a_1,c_1)\in\{(1,2),(2,3)\}$ with initial used set $W_0=\{1,\dots,c_1\}$ (or $W_0=\{1,2,3\}$ when $(a_1,c_1)=(1,2)$ and $b_1\ge3$), and non-increasing integers $\beta_1\ge\dots\ge\beta_q\ge2$ ($q\ge1$). Define the **2-chain greedy** procedure inductively for $t=1,\dots,q$:
- Pop $q_t := a_t = \min\{a_t,c_t\}$;
- Set $p_t := \min\{x\ge q_t+\beta_t : x\notin W_{t-1}\}$, record $\mathrm{pred}[p_t]=q_t$, $W_t=W_{t-1}\cup\{p_t\}$, and $\{a_{t+1},c_{t+1}\}=\{c_t,p_t\}$ with $a_{t+1}<c_{t+1}$.

Write $D_t := c_t-a_t$ and let $K_j := \sum_{t=1}^j (p_t-q_t-\beta_t)$ be the cumulative collision excess up to step $j$.

1. **Gap invariant.** For every $t=1,\dots,q$ (after step $1$ if $W_0=\{1,2,3\}$ with $(1,2)$ and $\beta_1\ge3$, since $1+\beta_1\ge4>3$ and $2+\beta_2\ge4>3$), $c_t=\max(W_{t-1})$ and no element of $W_{t-1}$ lies strictly inside $(a_t,c_t)$. Consequently $p_t=q_t+\beta_t$ unless $D_t=\beta_t$, in which case $p_t=c_t+1$ (a **collision** of excess $+1$) and $D_{t+1}=1$.
2. **Sum identity.** For every $j=1,\dots,q$,
   $$
   a_{j+1}+c_{j+1} = (a_1+c_1) + \sum_{t=1}^j\beta_t + K_j, \qquad 2c_{j+1} = (a_1+c_1) + \sum_{t=1}^j\beta_t + K_j + D_{j+1}.
   $$
3. **Telescoping collision bounds.** No collision can occur at value $\beta_1$ (since $D_1=1<\beta_1$, and repeating $\beta_1$ alternates $D\in\{1,\beta_1-1\}$). Once a collision occurs at value $v=\beta_{t_i}$, $D_{t_i+1}=1<v$; while $\beta_t=v$, $D$ alternates between $1$ and $v-1$, so the next collision $t_{i+1}>t_i$ must satisfy $\beta_{t_{i+1}}\le v-1$, and at least one step $s_i\in(t_{i-1},t_i)$ must raise $D$ to $\beta_{t_i}$ using $\beta_{s_i}\ge\beta_{t_i}+1$. This yields pairwise disjoint pairs $1\le s_1<t_1<\dots<s_{K_j}<t_{K_j}\le j$ with $\beta_{s_i}\ge\beta_{t_i}+1\ge3$ and $\beta_{t_i}\le\beta_1-i$. Therefore:
   - $K_j + D_{j+1} \le \beta_1 - 1$, hence $2c_{j+1}\le (a_1+c_1-1)+\beta_1+\sum_{t=1}^j\beta_t$;
   - $j \ge 2K_j$ and $K_j\le \frac{1}{5}\sum_{t=1}^j \beta_t$ (since $\beta_{s_i}+\beta_{t_i}\ge5$ for each pair).
4. **Single-tail extension for $u$ tasks of deficit $1$.** Given $u\ge0$ unit-deficit tasks after step $q$, first fill the open gap $(a_{q+1},c_{q+1})$ via $a_{q+1}\to a_{q+1}+1\to\dots\to a' := \min(a_{q+1}+u, c_{q+1}-1)$, and then extend only $c_{q+1}$ via $c_{q+1}\to c_{q+1}+1\to\dots\to c_{\mathrm{end}} := \max(c_{q+1}, a_{q+1}+u+1)$. Every step has zero collisions ($p_t=q_t+1$), $a'\le c_{q+1}-1$, $\mathrm{pred}[a']\le c_{q+1}-2$ (whenever $a'\notin\{a_1,c_1\}$), and
   $$
   2a' \le (a_1+c_1-1) + \sum_{t=1}^q\beta_t + K_q + u. \tag{2}
   $$
   *(Proof of (2): if $u\le D_{q+1}-1$, then $2a'=2a_{q+1}+2u=(a_{q+1}+c_{q+1})-D_{q+1}+2u\le (a_1+c_1-1)+\sum\beta_t+K_q+u$; if $u\ge D_{q+1}-1$, then $2a'=2c_{q+1}-2=(a_{q+1}+c_{q+1})+D_{q+1}-2\le (a_1+c_1-1)+\sum\beta_t+K_q+u$.)*
5. **Predecessor-chain Row 3.** Suppose $q+u\ge2$ so both starts $a_1,c_1$ are popped (by the two **head** tasks). Place task $t$ in Row 1 at $p_t$ and in Row 2 at $q_t$; give the two heads an additional Row-2 visit at the two final tails $\{a',c_{\mathrm{end}}\}$; and for every non-head task $t$ ($q_t\notin\{a_1,c_1\}$), place its Row-3 visit at $w_t := \mathrm{pred}[q_t]$. Because $q_t=p_{t'}$ for an earlier task $t'<t$, we have $q_t-w_t=p_{t'}-q_{t'}\ge\beta_{t'}\ge\beta_t$, so the Row-2 to Row-3 gap is $L+w_t-q_t\le L-\beta_t$. Since $\mathrm{pred}$ is injective on $W\setminus W_0$ and maps into popped elements (never tails), the Row-3 columns $w_t$ are pairwise distinct and leave the four distinct columns $\{a', c_{\mathrm{end}}, \mathrm{pred}[a'], \mathrm{pred}[c_{\mathrm{end}}]\}$ (plus any reserved column in $W_0\setminus\{a_1,c_1\}$) free in Row 3.

---

### Lemma 2 (Pure 3-chain greedy on $[1,2,3]$)

Let $b_1\ge\dots\ge b_m\ge1$ ($m\ge3$) consist of $q_2$ terms $\ge3$ (with sum $S_{\ge3}$), $u_2$ terms equal to $2$, and $u$ terms equal to $1$ ($q=q_2+u_2$). Run **pure 3-chain greedy** from active set $A_0=\{1,2,3\}$ ($W_0=\{1,2,3\}$) for the first $\max(q,3)$ tasks (popping $q_t=\min(A_{t-1})$ and setting $p_t=\min\{x\ge q_t+b_t:x\notin W_{t-1}\}$, $\mathrm{pred}[p_t]=q_t$), and then apply **single-tail extension** to the remaining $u_{\mathrm{rem}}$ tasks of $b=1$: fill $(a,d)$ up to $d-1$, then $(d,c)$ up to $c-1$, then extend $c$ only. Let $K_{\ge3}:=\sum_{t=1}^{q_2}(p_t-q_t-b_t)$.

1. **Gap invariant.** At every greedy step with active triple $a<d<c$, $c=\max(W)$ and no element of $W$ lies strictly in $(a,d)$ or $(d,c)$. Every bump has excess $p_t-(q_t+b_t)\in\{0,1,2\}$.
2. **Span bound.** Throughout the $b_t\ge3$ phase, $c-a\le b_1-1$. *(Proof: at $t=1$, $c-a=2\le b_1-1$. Repeated $b_1$ from $[1,2,3]$ produces $[1+kb_1,2+kb_1,3+kb_1]$ with zero bumps and span $2$ or $b_1-1$. For any subsequent step $b_t\le b_1-1$, if $p_t<c$ the span shrinks; if $p_t=a+b_t>c$ then $p_t-d\le b_t-1\le b_1-2$; if $p_t=c+1$ with $a+b_t=c$ then $p_t-d=b_t+1-(d-a)\le b_t\le b_1-1$; if $p_t=c+1$ with $a+b_t=d, c=d+1$ then the new active triple $[d,d+1,d+2]$ has span $2\le b_1-1$.)*
3. **Collision bound $K_{\ge3}\le q_2$.** Step $1$ has bump $0$ (from consecutive $[1,2,3]$). Whenever a step $t$ has bump $2$ ($a+b_t=d$ and $c=d+1$), the resulting active triple $[d,d+1,d+2]$ is consecutive, forcing step $t+1$ (with $b_{t+1}\ge3$) to have bump $0$. Pairing each bump-$2$ step $t<q_2$ with step $t+1$ (and pairing $t=q_2$ with step $1$ if step $q_2$ has bump $2$) gives average bump $\le1$, hence $K_{\ge3}\le q_2$.
4. **$b=2$ extension.** During the $u_2$ steps of $b_t=2$, a bump of $+2$ ($a+2=d, c=d+1$) creates consecutive $[d,d+1,d+2]$ forever (where every subsequent $b=2$ bumps by $+1$); thus at most one $b=2$ step bumps by $+2$, and after all $q$ tasks $\ge2$ the active triple $a_q<d_q<c_q$ satisfies
   $$
   a_q + d_q + c_q \le 6 + S_{\ge3} + K_{\ge3} + 3u_2 + 1. \tag{3}
   $$
5. **Single-tail $b=1$ tails.** Writing $g_1=d_q-a_q-1$ and $g_2=c_q-d_q-1$, the final tails are $a_{\mathrm{end}}=\min(a_q+u, d_q-1)$, $d_{\mathrm{end}}\le c_q-1$, and $c_{\mathrm{end}}=\max(c_q, a_q+u+2)$. Moreover, checking both $u\le g_1$ and $u>g_1$ gives $3a_{\mathrm{end}}\le (a_q+d_q+c_q)+u-3$, while $3d_{\mathrm{end}}\le (a_q+d_q+c_q)+b_1-2$ when $u\le g_1$, and both $3d_{\mathrm{end}}\le (a_q+d_q+c_q)+2u+1$ and $3d_{\mathrm{end}}\le (a_q+d_q+c_q)+2(c_q-a_q)-5$ when $u>g_1$.
6. **Row-1 safety for all $U<2$ ($b_j\ge2$).** For every $j\le q$, $c_{j+1}\le N-b_j$:
   - For $j=1,2$: $p_1=1+b_1\le N-b_1$ (as $2b_1<N$) and $p_2\le\max(2+b_2,2+b_1)\le N-b_2$.
   - For $3\le j\le q_2$ ($b_j\ge3$): put $x=b_1/N, z=b_j/N\le x$. Since $h_1\ge b_1$ and $b_2,b_3\ge b_j$, we have $2x/(1-x)+2z/(1-z)<2$, and $S_j-b_1\le (N-b_j)(2-2x/(1-x))$. By (2) and (3), $K_{\ge3,j}\le j\le 1+(S_j-b_1)/b_j\le 1+\frac{1}{3}(S_j-b_1)$, so
     $$
     3c_{j+1} = (a_{j+1}+d_{j+1}+c_{j+1}) + (c_{j+1}-d_{j+1}) + (c_{j+1}-a_{j+1}) \le 4 + 3b_1 + \tfrac{4}{3}(S_j-b_1).
     $$
     Comparing to $3(N-b_j)$ gives slack $N\big(\frac{1}{3}(1-z)\frac{1+7x}{1-x}-3x\big)-4$. For $x<\frac{1}{3}$ (so $z\le x$) this is $\ge N\frac{1-2x}{3}-4>\frac{N}{9}-4$; for $x\ge\frac{1}{3}$ (so $1-z>\frac{1-x}{2-3x}$) it is $\ge N\frac{27x^2-11x+1}{3(2-3x)}-4\ge \frac{N}{9}-4$. Since $3c_{j+1}\le 3(N-b_j)+2$ suffices for $c_{j+1}\le N-b_j$, this holds for all $N\ge19$ (and for $6\le N\le18$, $b_1\le8$ and $K_{\ge3,j}\le 3(b_1-3)$ gives $c_{j+1}\le N-b_j$ directly).
   - For $j>q_2$ ($b_j=2$): if $c$ did not increase after $q_2$, $c_{j+1}=c_{q_2+1}\le N-3<N-2$; otherwise $c_{j+1}-a_{j+1}\le 2$ and $3c_{j+1}\le 10+S_{\ge3}+K_{\ge3}+3u_2$. Since $h_1+S_{\ge3}+2u_2<2N$ and $K_{\ge3}\le q_2\le \frac{1}{3}S_{\ge3}$, we have $S_{\ge3}+K_{\ge3}+3u_2 < 3N - \frac{3}{2}h_1 - \frac{1}{6}S_{\ge3}$, so $3c_{j+1}\le 3(N-2)+2$ (using $h_1\ge3, S_{\ge3}\ge6 \implies \frac{3}{2}h_1+\frac{1}{6}S_{\ge3}\ge 5.5$, and even at $N\le 12$ all $u_2$ tasks satisfy $c_{j+1}\le N-2$).

---

### Lemma 3 (Frame-$P$ constructions at $P=N-1$, $z\ge1$, $h_1\ge3$)

Here $s\ge2$, $h'_1=h_1-1\ge2$, $z\ge1$, and the $u$ unit-short tasks plus $z-1$ neutral tasks stay in fixed columns of three $P$-day frames, leaving $s+2$ active columns in $\{1,\dots,P\}$ plus tail days $3P+1,3P+2,3P+3$.

1. **Table `P_Z1` ($U_P<1$).** Define $q_0=3$ and $q_j=3+\sum_{i=2}^{j+1} h'_i$ for $j=1,\dots,s-1$. Since $U_P<1$ and $h'_1\ge2$, we have $\sum_{i=2}^{j+1} h'_i \le (P-h'_{j+1})(U_P-\frac{h'_1}{P-h'_1}) < P-h'_{j+1}-h'_1 \le P-h'_{j+1}-2$, so $q_j\le P-h'_{j+1}$ (actually $\le P-h'_{j+1}$ with strict $<$, and $q_1\ge4>3$). On the $s+2$ active columns $1,2,3,q_1,\dots,q_{s-1}$ place:
   - Frame 1: $A_1$ at $1,2,3$; $A_{j+1}$ at $q_j$ ($j=1,\dots,s-1$).
   - Frame 2: $Z_1$ at $1$; $X$ at $2$; $A_2$ at $3$ and $q_{s-1}$; $A_{j+1}$ at $q_{j-1}$ ($j=2,\dots,s-1$).
   - Frame 3: $X$ at $1$ and $q_{s-1}$; $Z_1$ at $2$; $A_{j+1}$ at $q_{j-2}$ ($j=2,\dots,s-1$); $Y$ at $q_{s-2}$.
   - Tail $(3P+1,3P+2,3P+3)$: $Y,Y,Z_1$.

   Verification: $A_1$ visits $1,2,3$; $A_2$ visits $q_1, P+3, P+q_{s-1}$ with gaps $P-h'_2$ and $q_{s-1}-3=\sum_{i=2}^s h'_i\le P-h'_2$ (since $h'_1+\sum_{i=2}^s h'_i\le P-1$ and $h'_1\ge h'_2$); $A_{j+1}$ ($j\ge2$) visits $q_j, P+q_{j-1}, 2P+q_{j-2}$ with gaps $P-h'_{j+1}$ and $P-h'_j$; $Z_1$ visits $P+1=N, 2P+2=2N, 3P+3=3N$; $X$ visits $P+2=N+1\le M_X$, $2P+1$, $2P+q_{s-1}$ (gaps $P-1, q_{s-1}-1<M_X$); $Y$ visits $2P+q_{s-2}, 3P+1, 3P+2$ (gaps $P+1-q_{s-2}\le P$ and $1$). Thus `P_Z1` succeeds for **every** $M_X\ge N+1$ whenever **$M_Y\ge 2P+q_{s-2}$**.

2. **Table `P_s2` ($s=2$, $M_X\ge 2N+1$, $M_Y\ge 4N$).** Since $b'_1=h'_2<P/2$, set $c_4=\max(4,2+h'_2)\le P-h'_2$ (check $2+h'_2\le P-h'_2\iff 2h_2\le N-1$, true since $2h_2/(N-h_2)<2$; if $h'_2=1$ then $c_4=4\le P-1$ since $h_1\ge3, s=2, U_P\ge1$ gives $P\ge5$). On columns $1,2,3,c_4$ place:
   - F1: $(A_1,A_1,A_1,A_2)$, F2: $(Z_1,A_2,A_2,X)$, F3: $(Z_1,X,X,Y)$, Tail: $(Z_1,Y,Y)$.
   All visits fit unconditionally ($Z_1$ at $P+1, 2P+1, 3P+1$; $A_2$ at $c_4, P+2, P+3$ with gaps $\le P-h'_2$ and $1$; $X$ at $P+c_4, 2P+2, 2P+3$; $Y$ at $2P+c_4, 3P+2, 3P+3$).

3. **Table `P_b1eq2` ($s\ge3, h_1\ge4, b_1=2, M_X\ge 2N+1, M_Y\ge 4N$).** Because $h_1\ge4$ and $b_t\ge2$ for $t=1,\dots,s-1$, density gives $2>U\ge\frac{4}{N-4}+(s-1)\frac{2}{N-2}$, forcing $s\le N-4$, so $s+2\le P-1$. On columns $1,2,\dots,s+2$ place:
   - F1: $A_1$ at $1,2,3$; $A_j$ at $j+2$ ($j=2,\dots,s$).
   - F2: $Z_1$ at $1$; $A_2$ at $2,4$; $A_3$ at $3,s+2$; $A_j$ at $j+1$ ($j=4,\dots,s$).
   - F3: $Z_1$ at $1$; $X$ at $2,3$; $A_j$ at $j$ ($j=4,\dots,s$); $Y$ at $s+1,s+2$.
   - Tail: $(Z_1,X,Y)$.
   Every $A_j$ ($j\ge2$) has $d_j=N-2=P-1$ and gaps $\le P-1$; $X$ visits $2P+2<2N+1\le M_X$, $2P+3$, $3P+2$; $Y$ visits $\le 3N<4N\le M_Y$.

4. **Frozen 2-to-1 chain `P_frozen_2_to_1_st` ($s\ge3, M_X\ge 2N+1, M_Y\ge 4N$).** Set $L_P := M_X-2P = M_X-2N+2\ge3$. Place $A_1$ at $(\text{F1}:1,2,3)$ and $Z_1$ at $(\text{F2}:1,\text{F3}:1,3P+1)$. On $b'_1,\dots,b'_q$ ($q=s-1\ge2$) run 2-chain greedy from $(2,3)$ with $W_0=\{1,2,3\}$ on the first $\max(q_2,2)$ tasks (where $q_2=\#\{t:b'_t\ge2\}$), with one modification: the **first** time a placed column $p_{t^*}>L_P$, move $p_{t^*}$ to a frozen list and continue placing all subsequent tasks onto the single remaining active chain (skipping $p_{t^*}$ if hit). If no chain froze before the remaining $b'_t=1$ tasks, extend those $b'_t=1$ tasks by single-tail extension (Lemma 1.4).
   - **Post-freeze collision bound:** At the freeze step $t^*$, the other active tail $c\le L_P<p_{t^*}$ and $W$ has no elements in $(c,p_{t^*})$ or above $p_{t^*}$. Thus the 1-chain suffix advances monotonically and collides with the single frozen point $p_{t^*}$ **at most once**, with excess $+1$. Hence $p_{\mathrm{fr}}+a_{\mathrm{end}}=5+H'_P+K'$ with $K'\le K_{\mathrm{pre}}+1\le \frac{1}{2}q_2+1$.
   - **Guaranteed $X/Y$ feasibility:** Because $2<3\le L_P$ and $t^*$ is the first step with $p>L_P$, we have $\mathrm{pred}[p_{t^*}]=q_{t^*}\le L_P$ whenever a freeze occurs (and $\max(\text{tails})\le L_P$ if unfrozen before $b'=1$, where single-tail keeps $a'\le c-1<L_P$). Thus $\min(\text{free\_F3})\le L_P$ always. Assign $X$ to the two smallest free F3 columns plus $3P+2$ (first visit $\le 2P+L_P=M_X$, gaps $\le P<M_X$) and $Y$ to the other two free F3 columns plus $3P+3$ (all $\le 3N<4N\le M_Y$).
   - Thus `P_frozen_2_to_1_st` succeeds whenever every placed $p_t\le P-b'_t$ and the two heads $A_2,A_3$ ($q=2,3$) match the two final tails in F2.

5. **Separated chains `P_separated` ($s\ge3, b_1\ge3, u_2\ge1, M_X>3N, M_Y>6N$).** Let $q_2=\#\{t:b'_t\ge2\}\ge1$, $S'_{\ge2}=\sum_{t=1}^{q_2} b'_t$, and $u_2=q-q_2\ge1$. Place $A_1$ at $(\text{F1}:1,2,3)$ and $Z_1$ at $(\text{F2}:1,\text{F3}:1,3P+1)$.
   - Chain 1 starts at $2$ and places $b'_1,\dots,b'_{q_2}$ sequentially at $p_j=2+\sum_{t=1}^j b'_t$, ending at $t_1=2+S'_{\ge2}$ (zero collisions).
   - Chain 2 starts at $3$ and places the $u_2$ tasks of $b'_t=1$ sequentially, skipping $\{p_1,\dots,p_{q_2}\}$, ending at $t_2\le 3+q_2+u_2$.
   - **Unconditional validity when $S'_{\ge2}\le P-b'_1-2$:** For every $j\le q_2$, $p_j\le 2+S'_{\ge2}\le P-b'_1\le P-b'_j$, and Head 1 ($q=2, b'_1$) matched to $t_1$ has gap $t_1-2=S'_{\ge2}<P-b'_1$. For Chain 2: if $u\ge1$, $1+q_2+u_2+u=r\le N-3=P-2$ gives $t_2\le 3+q_2+u_2\le P-u\le P-1$; if $u=0$, then $2>U\ge\frac{6}{N-3}+\frac{2(r-2)}{N-2}>\frac{2r+2}{N-2}$ forces $r\le N-4=P-3$, so $t_2\le 3+(r-1)\le P-1$. Head 2 ($q=3, b'=1$) matched to $t_2$ has gap $t_2-3\le P-4<P-1$. Row 3 uses predecessor chains, leaving 4 free F3 columns + 2 tail days for $X,Y$ (valid unconditionally since $M_X>3N, M_Y>6N$).

---

## Proof by regimes of $U$

### Regime 1: $0<U<1$

Define $p_0=1$ and $p_j=1+\sum_{t=1}^j h_t$ for $j=1,\dots,r$, so $p_r=1+H$. Because $U<1$, for every $j=1,\dots,r$ we have $(p_j-1)/(N-h_j)\le U<1$, hence $p_j\le N-h_j$. Also $h_1<N/2$.

- **Subcase 1a ($c_Y\ge H+1$).** Place $X$ in a fixed column alongside the $z$ neutral tasks (valid since $M_X>N$), and run the 1-long block on $p_0,\dots,p_r$ for $A_1,\dots,A_r$ and $Y$:
  - R1: $A_1$ at $p_0,p_1$; $A_j$ at $p_j$ ($j\ge2$).
  - R2: $A_j$ at $p_{j-1}$ ($j\ge1$); $Y$ at $p_r$.
  - R3: $A_j$ at $p_{j-2}$ ($j\ge2$); $Y$ at $p_{r-1},p_r$.
  Every $A_j$ meets its deadline, and $Y$ starts at $N+p_r=N+H+1\le N+c_Y=M_Y$ with gaps $N-h_r, h_r<M_Y$.

- **Subcase 1b ($c_Y\le H$).** From (1), $\frac{c_X+c_Y}{N}>\frac{c_X}{N+c_X}+\frac{c_Y}{N+c_Y}\ge U>\frac{H}{N}$, so $c_X+c_Y\ge H+1=p_r$, i.e., $p_r-c_X\le c_Y$. Thus the integer interval $I:=[\max(1,p_r-c_X), c_Y]$ is non-empty.
  - **1b(i): there exists $q\in I\setminus\{p_0,\dots,p_{r-1}\}$.** Since $q\le c_Y<p_r$, $q$ is disjoint from $\{p_0,\dots,p_r\}$. Add column $q$ to the 1a block and set: R1 at $q\mapsto X$; R2 at $q\mapsto Y$ and $p_r\mapsto X$; R3 at $q\mapsto Y$, $p_{r-1}\mapsto X$, $p_r\mapsto Y$. Then $X$ visits $q, N+p_r, 2N+p_{r-1}$ (gaps $N+p_r-q\le N+c_X=M_X$ and $N-h_r<M_X$) and $Y$ visits $N+q\le M_Y, 2N+q, 2N+p_r$ (gaps $N, p_r-q<M_Y$).
  - **1b(ii): $I\subseteq\{p_0,\dots,p_{r-1}\}$.** Then $c_Y=p_k$ for some $k\in\{0,\dots,r-1\}$, and $p_r-p_k\le c_X$. Note $k\ge1$ (if $c_Y=1$ then $c_X=1$, giving $U\le\frac{2}{N+1}<\frac{2}{N-2}\le u_1$, impossible for $h_1\ge2$). We claim that $p_j\le N-h_j-1$ for every $j\in\{k+1,\dots,r\}$. Indeed, suppose $p_j=N-h_j$, so $\sum_{t=1}^j h_t=N-h_j-1$.
    - If $j=r$: $H=N-h_r-1$ and $U>\frac{H}{N-h_r}$ when $h_r=1$ (since $h_1\ge2$) or $U\ge\frac{H}{N-h_r}$ when $h_r\ge2$. In both cases $\frac{2N}{N+H}>2-U$ because $(h_r+1)(N-h_r+1)-2N=(h_r-1)(N-h_r-1)\ge0$ (strict for $h_r\ge2$, and strict in $U$ for $h_r=1$), forcing $c_Y\ge H+1$, contradiction.
    - If $j<r$: let $R=\sum_{t=j+1}^r h_t\ge1$. Then $1>U\ge 1-\frac{1}{N-h_j}+\frac{R}{N-h_r}$, and $\frac{N-h_r}{N-h_j}<\frac{N-1}{N/2}<2$ forces $R=1$ (so $h_r=1, H=N-h_j$). Then $2-U\le 1+\frac{h_j-1}{(N-h_j)(N-1)}<1+\frac{h_j}{2N-h_j}=\frac{2N}{N+H}$ since $(N-h_j)(N-1)>2N>2N-h_j$, again forcing $c_Y\ge H+1$, contradiction.

    Therefore shifting $p_j\mapsto p'_j:=p_j+1$ for all $j>k$ keeps $p'_j\le N-h_j$ and opens column $q_{\mathrm{new}}:=p_k+1$. Place:
    - R1: $A_1$ at $p_0,p'_1$; $A_j$ at $p'_j$ ($j\ge2$); $X$ at $q_{\mathrm{new}}$.
    - R2: $Y$ at $p_k$; $A_{k+1}$ at $q_{\mathrm{new}}$; $A_j$ at $p'_{j-1}$ ($j\ne k+1$); $X$ at $p'_r$.
    - R3: $Y$ at $p_k, p'_r$; $A_{k+2}$ at $q_{\mathrm{new}}$ (if $k\le r-2$); $A_j$ at $p'_{j-2}$ ($j\ge2, j\ne k+2$); $X$ at $f_X:=q_{\mathrm{new}}$ (if $k=r-1$) or $p'_{r-1}$ (if $k\le r-2$).
    Every short gap is $\le N-h_j$ ($A_{k+1}$ has gaps $N-h_{k+1}$ and $N-h_k-1$; $A_{k+2}$ has gaps $N-h_{k+2}$ and $N-h_{k+1}$), $X$ has first gap $N+p'_r-q_{\mathrm{new}}=N+p_r-p_k\le M_X$ and second gap $<N$, and $Y$ visits $N+p_k=M_Y, 2N+p_k, 2N+p'_r$.

---

### Regime 2: $1\le U<3/2$

#### Subcase 2A ($U=1$) and Subcase 2B ($r=2, 1<U<3/2$)

- **Table `k1a` (covers all $U=1$, and all $r=2$ with $2h_2+2\le N$).** Define $p_1=2$ and $p_j=2+\sum_{t=2}^j h_t$ for $j=2,\dots,r$. Since $h_2\ge2$, $p_2\ge4>3$, so $C=\{1,2,3,p_2,\dots,p_r\}$ has size $r+2$. Place:
  - R1: $A_1$ at $1,2,3$; $A_j$ at $p_j$ ($j\ge2$).
  - R2: $X$ at $1$; $A_2$ at $2$ and $p_r$; $Y$ at $3$; $A_j$ at $p_{j-1}$ ($j\ge3$).
  - R3: $X$ at $1$ and $p_r$; $Y$ at $3$ and $p_{r-1}$ (where $p_1=2$); $A_j$ at $p_{j-2}$ ($j\ge3$).

  Note $M_Y\ge 2N$ (strictly $\ge 2N+1$ when $U>1$), so $X$ ($N+1, 2N+1, 2N+p_r$) and $Y$ ($N+3, 2N+3, 2N+p_{r-1}$, with $N+3\le 2N$ for $N\ge3$) are always valid. For $U=1$, $\sum_{t=2}^j h_t\le (N-h_j)(1-u_1)\le N-h_j-h_1\le N-h_j-2$, so $p_j\le N-h_j$ and $p_r-2=H-h_1\le N-1-h_2<N-h_2$. For $r=2$ and $1<U<3/2$, $2h_2/(N-h_2)<3/2$ gives $h_2<\frac{3}{7}N$, so $2h_2+2\le N$ holds for every $N\ge6$ (giving $p_2=2+h_2\le N-h_2$).
- **Unique exception ($r=2, N=5, d=(3,3,5,M_X,M_Y)$).** Here $U=4/3$ forces $M_X\ge8$ and $M_Y\ge15$. On columns $1,2,3,4$ (with $Z_1$ in column $5$) place R1: $(A_1,A_1,A_2,A_1)$, R2: $(A_2,X,A_2,Y)$, R3: $(X,X,Y,Y)$; $A_1$ visits $1,2,4$, $A_2$ visits $3,6,8$, $X$ visits $7,11,12$, and $Y$ visits $9,13,14$.

#### Subcase 2C ($1<U<3/2, r\ge3, z\ge1$, so $N\ge6$)

We use **single-tail `2chain_k2`**: on frame $N$, run Lemma 1 from $(a_1,c_1)=(2,3)$ with $W_0=\{1,2,3\}$ on the first $\max(q,2)$ tasks of $B_1,\dots,B_m$ (so $B_1$ pops $2$ and $B_2$ pops $3$), followed by single-tail extension on the remaining $b=1$ tasks to tails $(a',c_{\mathrm{end}})$. Place $A_1$ at $(\text{R1}:1,2,3)$, $X$ at $(\text{R2}:1)$, non-heads via predecessor-chain Row 3, leaving five free Row-3 columns $\{1, s_{\min}, s_{\mathrm{other}}, a', c_{\mathrm{end}}\}$ where $s_{\min}=\min(\mathrm{pred}[a'],\mathrm{pred}[c_{\mathrm{end}}])$.

We first establish three universal bounds for `2chain_k2` under $1<U<3/2, r\ge3, z\ge1$:
1. **Row-1 safety ($c_{j+1}\le N-b_j$ for all $j\le q$).** By Lemma 1.3, $2c_{j+1}\le 4+b_1+\sum_{t=1}^j b_t\le 4+(N-b_j)U < 4+\frac{3}{2}(N-b_j)$. Since $N\ge6$ and $b_j\le b_1<\frac{3}{7}N$ (from $2b_1/(N-b_1)<3/2$), we have $N-b_j\ge4$, so $4+\frac{3}{2}(N-b_j)\le 2(N-b_j)+2$, giving $c_{j+1}\le N-b_j$ (strict for $N-b_j\ge5$, and direct check at $N=6, b_1=2$: $c_2=4=N-2$).
2. **$B_1$ Row-2 safety ($a'-2\le N-b_1$).** Let $y=b_1/N\in(0,3/7)$. Since $h_1\ge b_1$, $S-b_1\le N(\frac{3}{2}-\frac{2y}{1-y})$, so
   $$
   2c_{q+1} \le 4 + b_1 + S < 4 + N\left(\frac{3}{2} + 2y - \frac{2y}{1-y}\right).
   $$
   Comparing to $4+2N(1-y)$ leaves $N\frac{8y^2-5y+1}{2(1-y)}>0$ (discriminant $\Delta=25-32=-7<0$). Hence $c_{q+1}\le 1+N-b_1$, so $a'\le c_{q+1}-1\le N-b_1<2+N-b_1$.
3. **Row-3 $X,Y$ safety ($s_{\min}\le \max(c_X+1, M_Y-2N)$).** Since $U>1$, $M_Y\ge 2N+1$. Thus we may either assign $X=(\text{R2}:1,\text{R3}:1,\text{R3}:c_{\mathrm{end}})$, $Y=(\text{R3}:s_{\min},s_{\mathrm{other}},a')$ (valid if $s_{\min}\le M_Y-2N$), or $X=(\text{R2}:1,\text{R3}:s_{\min},\text{R3}:a')$, $Y=(\text{R3}:1,s_{\mathrm{other}},c_{\mathrm{end}})$ (valid if $s_{\min}\le c_X+1$).
   - If $U\ge 7/6$: then $2-U\le 5/6$. Were $c_X+1\le N-1$ and $M_Y-2N\le N-1$, we would have $\frac{N}{M_X}+\frac{N}{M_Y}\ge \frac{N}{2N-2}+\frac{N}{3N-1}>\frac{5}{6}$, contradiction. Thus $\max(c_X+1, M_Y-2N)\ge N>s_{\min}$.
   - If $1<U<7/6$: since $s_{\min}\le\mathrm{pred}[a']\le c_{q+1}-2$ and $2c_{q+1}\le 4+h_1+S<4+\frac{7}{6}(N-2)$ (for $q\ge2$; and for $q=1, u\ge1$, $c_2\le\max(5,2+b_1)$ with $b_1<\frac{7}{19}N$), we have $s_{\min}\le M:=\lfloor\frac{7}{12}(N-2)\rfloor$ (for $N\ge8$; for $N=6,7$, $s_{\min}\le3<\max(c_X+1, M_Y-2N)\ge5$). Were $c_X\le M-2$ and $M_Y\le 2N+M-1$, then $M_X<\frac{19}{12}N$ and $M_Y<\frac{31}{12}N$, giving $\frac{N}{M_X}+\frac{N}{M_Y}>\frac{12}{19}+\frac{12}{31}=\frac{600}{589}>1>2-U$, contradiction.

Thus `2chain_k2` can fail **only** at $c_{\mathrm{end}}>c_{q+1}$ (so $u\ge1$ and $c_{\mathrm{end}}=a_{q+1}+u+1$) via either $c_{\mathrm{end}}\ge N$ (`p_fail_1`) or $c_{\mathrm{end}}>3+N-b_2$ (`B_2` Row-2 overflow). We now dispatch the four exhaustive subcases of 2C:

- **2C(i): $u=0$ or $h_1=2$.** If $u=0$, $c_{\mathrm{end}}=c_{q+1}$ and `2chain_k2` succeeds immediately. If $h_1=2$, then every $b_t\in\{1,2\}$ (so $b_2\le2$, $3+N-b_2\ge N+1$) and $K_q=0$, $S=2q$, so $a_{q+1}\le 2+q$; since $r=1+q+u\le N-3$, $c_{\mathrm{end}}=a_{q+1}+u+1\le 3+q+u=r+2\le N-1$, so `2chain_k2` succeeds.

- **2C(ii): $u\ge1, h_1\ge3, U_P<1$.** Run `2chain_k2`; if it fails, run `P_Z1` (Lemma 3.1). We verify $M_Y\ge 2P+q_{s-2}$. If $q=1$ ($s=2$), then $q_0=3$ and $2P+3=2N+1\le M_Y$ automatically. If $q\ge2$: failure of `2chain_k2` gives either $a_{q+1}+u+1\ge N$ (so $\frac{S+K_q}{2}+u\ge N-3$, and $h_1\ge3$ yields $h_1+S+u\ge N+\frac{S-K_q}{2}$) or $a_{q+1}+u+1\ge 4+N-b_2$ (so $\frac{S+K_q}{2}+u\ge N-b_2+1$, and $h_1\ge b_2$ yields $h_1+S+u>N+\frac{S-K_q}{2}$). In both cases,
  $$
  U > \frac{h_1+S+u}{N} \ge 1 + \frac{S-K_q}{2N}.
  $$
  Since $2-U<1$, we get $M_Y\ge\frac{2N}{2-U}=2N+\frac{2N(U-1)}{2-U}>2N+S-K_q$. Meanwhile $2P+q_{s-2}=2N-2+(4+S-b_q-q)=2N+S-(b_q+q-2)$. Because $b_q\ge2$ and $q-K_q\ge q/2\ge1$, $b_q+q-2>K_q$, whence $M_Y>2P+q_{s-2}$ and `P_Z1` succeeds.

- **2C(iii): $u\ge1, h_1\ge3, U_P\ge1, U'_{\ge2}:=\sum_{t=1}^q\frac{b_t}{N-b_t}\le 1-\frac{2}{N}$.** Use **separated chains** on frame $N$: Chain 1 starts at $2$ and places $b_1,\dots,b_q$ sequentially at $p_j=2+\sum_{t=1}^j b_t$ ($t_1=2+S$); Chain 2 starts at $3$ and places the $u$ unit-short tasks skipping Chain 1, ending at $t_2\le 3+u+q$.
  - Since $b_j\le b_1<\frac{3}{7}N$, we have $N-b_j>\frac{4}{7}N>\frac{N}{2}$, so $\frac{1}{N-b_j}<\frac{2}{N}$ and $\frac{1}{N-b_j}\sum_{t=1}^j b_t\le U'_{\ge2}\le 1-\frac{2}{N}<1-\frac{1}{N-b_j}$; thus $\sum_{t=1}^j b_t\le N-b_j-2$ and $p_j\le N-b_j$.
  - From $U_P\ge1$ and $U<3/2$, $\frac{u}{N-1}< \frac{1}{2}-\sum_{i=1}^s\frac{1}{N-h_i}<\frac{1}{2}-\frac{s}{N-1}$, so $u+s<\frac{N-1}{2}$ and $t_2\le 3+u+q=2+u+s\le\lfloor\frac{N+2}{2}\rfloor$.
  - Match Head 1 ($B_1, q=2$) to $t_2$: $t_2-2\le \frac{N}{2}<\frac{4}{7}N<N-b_1$. Match Head 2 ($q=3, b=1$) to $t_1$: $t_1-3<N-1$.
  - For $X,Y$ in Row 3: $s_{\min}\le \mathrm{pred}[t_2]\le t_2-1\le\lfloor\frac{N}{2}\rfloor\le\max(c_X+1, M_Y-2N)$ (as in bound 3 above, since $\frac{1}{3/2}+\frac{1}{5/2}=\frac{16}{15}>1$).

- **2C(iv): $u\ge1, h_1\ge3, U_P\ge1, U'_{\ge2}>1-\frac{2}{N}$.** Note $q\ge2$ (if $q=1$, $2U'_{\ge2}\le U<3/2\implies U'_{\ge2}<3/4\le 1-2/N$ for $N\ge8$, and $b_1\le2\implies U'_{\ge2}\le 1/2<2/3$ for $N=6,7$). Run single-tail `2chain_k2`; if $c_{\mathrm{end}}>3+N-b_2$, perform the **$X/B_2$ Row-2 swap**: move $B_2$'s second Row-2 visit from $c_{\mathrm{end}}$ to column $1$ (giving $B_2$ visits $p_2, N+1, N+3$, gaps $N-2-b_2$ and $2$, unconditionally valid), and assign $X,Y$ as follows:
  - if $M_X\le 2N$: $X=(\text{R2}:c_{\mathrm{end}}, \text{R3}:1, \text{R3}:c_{\mathrm{end}})$ and $Y=(\text{R3}:s_{\min}, s_{\mathrm{other}}, a')$ (valid iff $c_{\mathrm{end}}\le c_X$ and $s_{\min}\le M_Y-2N$);
  - if $M_X\ge 2N+1$: $X=(\text{R3}:1, s_{\mathrm{other}}, a')$ and $Y=(\text{R2}:c_{\mathrm{end}}, \text{R3}:s_{\min}, \text{R3}:c_{\mathrm{end}})$ (always valid since $M_Y\ge M_X\ge 2N+1$ and $s_{\min}<c_{\mathrm{end}}$).

  Let $A:=U'_{\ge2}>1-\frac{2}{N}$, $M:=N(A-1)>-2$, and $\varepsilon:=\frac{3}{2}-U\in(0,\frac{1}{2})$. From $U_P\ge1$, $u_1+A\ge 1+\frac{1}{N-h_1}+\frac{q}{N-2}>1+\frac{2K_q+1}{N}$, so $Nu_1+M\ge 2K_q+1$. From (1), $S\le (N-2)A=N+M-2A$ and $u=(N-1)(\frac{1}{2}-\varepsilon-u_1-\frac{M}{N})<N(\frac{1}{2}-\varepsilon-u_1)-M$. Plugging into $c_{\mathrm{end}}\le 3+\frac{S+K_q}{2}+u$ yields
  $$
  c_{\mathrm{end}} < 3 + N - \tfrac{1}{2}M - A + \tfrac{1}{2}K_q - Nu_1 - N\varepsilon. \tag{4}
  $$
  1. **`p_fail_1` ($c_{\mathrm{end}}\ge N$) is impossible:** by (4), $6-2A+K_q-M-2Nu_1>0$. Since $M+2Nu_1=(M+Nu_1)+Nu_1\ge 2K_q+1+Nu_1$, we get $5-2A-Nu_1>0$. Yet $2A>2-\frac{4}{N}$ and $Nu_1\ge\frac{3N}{N-3}=3+\frac{9}{N-3}$, giving $5-2A-Nu_1<\frac{4}{N}-\frac{9}{N-3}<0$ for all $N\ge4$.
  2. **Simultaneous $B_2$ overflow ($c_{\mathrm{end}}\ge 4+N-b_2$) and swap failure ($M_X\le 2N$ with $c_{\mathrm{end}}\ge c_X+1$) is impossible:**
     - From $c_{\mathrm{end}}\ge 4+N-b_2$ and (4): $N\varepsilon + \frac{1}{2}M + Nu_1 - \frac{1}{2}K_q + A + 1 < b_2$. $(\clubsuit_1)$
     - Note $(\clubsuit_1)$ already gives $N\varepsilon < (b_2-Nu_1) + \frac{1}{2}K_q - \frac{1}{2}M - A - 1 < \frac{1}{2}(\frac{1}{5}\cdot\frac{3}{2}N)+1-1 = 0.15N$ (as $Nu_1>h_1\ge b_2$), so $\varepsilon<0.15<\frac{1}{3}$. Hence whenever $M_X\le 2N$, $\frac{N}{M_Y}\le \frac{1}{2}+\varepsilon-\frac{1}{2}=\varepsilon<\frac{1}{3}$, forcing $M_Y>3N$ and thus $s_{\min}<N<M_Y-2N$ automatically.
     - From $c_X = M_X-N > N\frac{1/2-\varepsilon}{1/2+\varepsilon} = N\frac{1-2\varepsilon}{1+2\varepsilon} > N(1-4\varepsilon)$ and $c_{\mathrm{end}}\ge c_X+1$ with (4): $-3N\varepsilon + \frac{1}{2}M + Nu_1 - \frac{1}{2}K_q + A - 2 < 0$. $(\clubsuit_2)$
     - Forming $3(\clubsuit_1)+(\clubsuit_2)$ eliminates $N\varepsilon$:
       $$
       2M + 4Nu_1 - 2K_q + 4A + 1 < 3b_2.
       $$
       Using $3Nu_1>3b_2$ and $M+Nu_1\ge 2K_q+1$ yields $M+4A+2<0$, contradicting $M+4A+2 > -2+4(1-\frac{2}{N})+2 = 4-\frac{8}{N}>0$ for all $N\ge3$.

---

### Regime 3: $3/2\le U<2$

By (1), $2-U\le\frac{1}{2}$, so **$M_X\ge 2N+1$** and **$M_Y\ge 4N$**.

- **Subcase 3A ($h_1\ge3, U_P<1$).** Table `P_Z1` (Lemma 3.1) succeeds unconditionally because $M_Y\ge 4N>3P>2P+q_{s-2}$.
- **Subcase 3B ($h_1=2$).** Every $b_t\in\{1,2\}$ ($m=r-1\ge2$) and $c_{\mathrm{extra}}:=r+2\le N-1$. On columns $1,\dots,r+2$ of frame $N$, place $A_1$ at $(\text{R1}:1,2,r+2)$; for $t=1,\dots,m$ place $B_t$ at $(\text{R1}:t+2, \text{R2}:t)$ (gap $N-2\le d_{t+1}$, first visit $t+2\le r+1\le N-2$); give $B_1$ a second R2 visit at $r$ and $B_2$ at $r+1$ (gaps $r-1\le N-4$); place $B_t$ ($t\ge3$) at $(\text{R3}:t-2)$; place $X$ at $(\text{R2}:r+2)$ plus two of the five free R3 columns, and $Y$ at the remaining three free R3 columns.
- **Subcase 3C ($h_1\ge3, U_P\ge1, s=2$).** Table `P_s2` (Lemma 3.2) succeeds unconditionally.
- **Subcase 3D(i) ($h_1\ge3, U_P\ge1, s\ge3, b_1=2$).** If $h_1=3$, then $c_{\mathrm{extra}}=r+2\le N-1=N-h_1+2$, so the exact same Subcase 3B table works ($A_1$ visits $1,2,r+2$ with gap $r\le N-3=d_1$). If $h_1\ge4$, Table `P_b1eq2` (Lemma 3.3) succeeds unconditionally.

#### Subcase 3D(ii): $h_1\ge3, U_P\ge1, s\ge3, b_1\ge3$

**Step 1: Try `2chain_k3_swap`.** On frame $N$, run Lemma 1 from $(a_1,c_1)=(1,2)$ with $W_0=\{1,2,3\}$ on $b_1,\dots,b_q$ ($q\ge2, b_1\ge3$) and single-tail extension on the $u$ tasks of $b=1$, giving tails $(a',c_{\mathrm{end}})$. Place:
- R1: $A_1$ at $1,2,3$; $B_t$ at $p_t$ ($t=1,\dots,m$).
- R2: $B_1$ at $1,a'$; $B_2$ at $2,3$ (gap $1$, unconditionally valid); $B_t$ at $q_t$ ($t\ge3$); $X$ at $c_{\mathrm{end}}$.
- R3: $B_t$ at $\mathrm{pred}[q_t]$ ($t\ge3$); $X$ at $3, c_{\mathrm{end}}$; $Y$ at $\mathrm{pred}[a'], \mathrm{pred}[c_{\mathrm{end}}], a'$.

Because $M_X\ge 2N+1$ and $M_Y\ge 4N$, $X$ ($N+c_{\mathrm{end}}, 2N+3, 2N+c_{\mathrm{end}}$) and $Y$ are unconditionally valid. For every $j\le q$, Lemma 1.3 gives $2c_{j+1}\le 2+b_1+\sum_{t=1}^j b_t\le 2+(N-b_j)U < 2+2(N-b_j)$, hence $c_{j+1}\le N-b_j$ (Row-1 safety for all $b_t\ge2$). Therefore `2chain_k3_swap` can fail **only** via:
- **Failure Mode A (`p_fail_1`):** $u\ge1$ and $c_{\mathrm{end}}=a_{q+1}+u+1\ge N$, i.e., $a_{q+1}+u\ge P$; or
- **Failure Mode B (`b1_r2_fail`):** $c_{\mathrm{end}}\le N-1$ and $a'>1+N-b_1$.

> **Claim (No `b1_r2_fail` for $U\le 5/3$).** Whenever $U\le 5/3$, `2chain_k3_swap` satisfies $a'\le N-b_1<1+N-b_1$.
> *Proof.* Let $x=b_1/N\in(0,1/2)$. Since $h_1\ge b_1$, $(S-b_1)+u<(N-1)(\frac{5}{3}-\frac{2x}{1-x})$, so $S+u<N(\frac{5}{3}+x-\frac{2x}{1-x})$.
> - If $x\le\frac{1}{4}$ or $x\ge\frac{1}{3}$, then $(3x-1)(4x-1)\ge0$, so $2c_{q+1}\le 2+b_1+S<2+N(\frac{5}{3}+2x-\frac{2x}{1-x})\le 2+2N(1-x)$, giving $c_{q+1}\le N-b_1$ and $a'\le c_{q+1}-1<N-b_1$.
> - If $\frac{1}{4}<x<\frac{1}{3}$, then by (2) and $K_q\le\frac{1}{5}S$, $2a'\le 2+S+K_q+u\le 2+\frac{6}{5}(S+u)<2+N(2+\frac{6}{5}x-\frac{12}{5}\frac{x}{1-x})<2+2N(1-x)$ (since $x>\frac{1}{4}\iff 4(1-x)<3$), giving $a'\le N-b_1$. $\square$

**Step 2: Failure Mode A ($a_{q+1}+u\ge P$) $\implies$ `P_frozen_2_to_1_st` succeeds for all $U\in[3/2,2)$.**
Set $\delta:=2-U\in(0,\frac{1}{2}]$ and $Q:=\frac{h_1(h_1-1)}{N-h_1}+\sum_{t=1}^q\frac{b_t(b_t-1)}{N-b_t}>0$. Multiplying $U=2-\delta$ by $P=N-1$ yields $h_1+Q+S+u=(2-\delta)P$. From $a_{q+1}+u\ge P$ and $2a_{q+1}+1\le 3+S+K_q$, we have $\frac{1}{2}S+u\ge P-\frac{1}{2}-\frac{1}{2}K_q$. Subtracting gives
$$
S \le 2(1-\delta)P + 1 + K_q - 2h_1 - 2Q. \tag{5}
$$
We verify `P_frozen_2_to_1_st` (Lemma 3.4) in both its frozen and unfrozen outcomes:

- **Frozen outcome** ($p_{\mathrm{fr}}>L_P=M_X-2P>2+P(\frac{1}{\delta}-2)$, so $p_{\mathrm{fr}}>3+P(\frac{1}{\delta}-2)$):
  Here $K_{\mathrm{pre}}\le\frac{1}{2}q$ and $K_q\le\frac{1}{2}q$, so $K_q+K_{\mathrm{pre}}-q\le0$. With $K'\le K_{\mathrm{pre}}+1$ and (5),
  $$
  a_{\mathrm{end}} = 5 + (S-q) + K' - p_{\mathrm{fr}} < 6 + 2(1-\delta)P + 1 - 2h_1 - 2Q - 3 - P\!\left(\tfrac{1}{\delta}-2\right) = P\!\left(4-2\delta-\tfrac{1}{\delta}\right) + 4 - 2h_1 - 2Q.
  $$
  Because $f(\delta)=4-2\delta-\frac{1}{\delta}$ is strictly increasing on $(0,\frac{1}{2}]$ ($f'(\delta)=-2+\frac{1}{\delta^2}>0$), $f(\delta)\le f(\frac{1}{2})=1$. Thus $a_{\mathrm{end}}<P+4-2h_1-2Q$. For every post-freeze step $j>t^*$, $p_j+b'_j\le a_{\mathrm{end}}+h_1-1<P+3-h_1-2Q<P$ (as $h_1\ge3$ and $Q>0$), so no `p_fail` occurs; and $a_{\mathrm{end}}<P-h_1+1\le P-b'_2<3+P-b'_2$. Meanwhile $p_{\mathrm{fr}}$ is placed during the unfrozen prefix, whose bound below also gives $p_{\mathrm{fr}}\le P-b'_1<2+P-b'_1$.

- **Unfrozen outcome** (pure 2-chain greedy on $b'_1,\dots,b'_{q_2}$ + single-tail on $u_2$ tasks of $b'=1$):
  1. *Pure 2-chain prefix ($j\le q_2$):* Let $j^*\le q_2$ be the last step at which $c$ increases, so $c_{q_2+1}=c_{j^*+1}$ and $D'_{j^*+1}\le b'_{j^*}-1$. Put $S^*:=\sum_{t=1}^{j^*} b_t$. Then $2c_{j^*+1}=5+(S^*-j^*)+K'_{j^*}+D'_{j^*+1}\le 4+S^*+b'_{j^*}-\frac{1}{2}j^*$.
     - If $S^*\le P$: for $j^*=1$, $c_2=2+b'_1\le P-b'_1$ (as $2b_1<N$). For $j^*\ge2$, $b'_{j^*}\le b'_2$; we cannot have $b_2>\frac{1}{3}N$ (else $2Q>6\frac{(N/3)^2}{2N/3}=N>P$, making $S\le 2P+1+K_q-2h_1-2Q<\frac{2}{3}P$, contradicting $S^*\ge b_1+b_2>\frac{2}{3}N$), so $3b'_2\le P$, whence $2c_{j^*+1}\le 3+P+b'_2\le 3+2P-2b'_2$ and $c_{q_2+1}\le P-b'_2+1<3+P-b'_2$.
     - If $S^*>P$ (so $j^*\ge2, b'_{j^*}\le b'_2$): every $t\le j^*$ satisfies $b_t\ge b_{j^*}$, so $2Q\ge \frac{2b'_{j^*}}{N}(h_1+S^*)>2b'_{j^*}$. Moreover, every collision in `2chain_k3_swap` after step $j^*$ uses a pair of sum $\ge5$, so $S^*+K_q-\frac{1}{2}j^*\le S+K_{j^*}-\frac{1}{2}j^*\le S$. Substituting (5) gives $2c_{j^*+1}<5+2P-2h_1-b'_{j^*}<6+2P-2b'_2$, hence $c_{q_2+1}\le 2+P-b'_2$ (and $a'_{q_2+1}\le c_{q_2+1}-1\le 1+P-b'_1$ when $b_1=b_2$, or directly via $2a'\le 4+S+K_q-2h_1<4+2P-2h_1\le 4+2P-2b'_1$).
     - Row-1 safety ($c_{j+1}\le P-b'_j$) follows identically from $2c_{j+1}\le 4+b'_1+\sum_{t=1}^j b'_t$ and $U_P<2-\frac{s}{P}$.
  2. *Single-tail $b'=1$ suffix ($u_2\ge1$):* In `2chain_k3_swap`, all $u_2$ tasks of $b=2$ cause at most one collision, so $K_q\le K_{q_2}+1\le\frac{1}{2}q_2+1$ and $K_q+K'_2-q_2\le1$. Using $S'_{\ge2}+2u_2=S-q_2$ and (5),
     $$
     c_{P,\mathrm{end}} = a_{q_2+1}+u_2+1 \le 3 + \tfrac{1}{2}(S-q_2+K'_2) \le 3 + (1-\delta)P + 1 - h_1 - Q < 4 + P - h_1 - Q.
     $$
     Since $h_1\ge b_2>b'_2$, we immediately have $c_{P,\mathrm{end}}<4+P-b_2=3+P-b'_2$ (no $B_2$ Row-2 overflow). For $c_{P,\mathrm{end}}\le P-1$: if $h_1\ge5$, $4+P-h_1-Q<P-1$; if $h_1=3$, then $b'_t\in\{1,2\}$ gives $K'_2=0, a_{q_2+1}\le 2+q_2$, so $c_{P,\mathrm{end}}\le 3+q_2+u_2\le P-u\le P-1$ (as $z\ge1\implies 1+q_2+u_2+u\le P-2$); if $h_1=4$, then $K'_2\le1, K_q\le2$, so for $q_2\ge3$ we get $K_q+K'_2-q_2\le0$ and $c_{P,\mathrm{end}}<(1-\delta)P-\frac{1}{2}\le P-1$, while for $q_2\le2$ we have $a_{q_2+1}\le 3+q_2$ and $u\ge2$ (since $a_{q+1}\le c_{q+1}-1\le P-2$ and $a_{q+1}+u\ge P$), giving $c_{P,\mathrm{end}}\le 4+q_2+u_2\le P+1-u\le P-1$.

**Step 3: Failure Mode B ($c_{\mathrm{end}}\le N-1$ and $a'>1+N-b_1$).**
By the Claim above, this forces **$U>5/3$**, hence **$M_X\ge 3N+1$** ($L_P>P$, so `P_frozen_2_to_1_st` never freezes and reduces to unfrozen `P_2chain_st`) and **$M_Y\ge 6N+1$**, so $X$ and $Y$ have no Row-3 constraints in either frame $N$ or frame $P$. Also $m\ge3$ (if $m=2$, $a'=\min(p_1,p_2)\le 1+b_1\le N-b_1$, impossible). Let $q_2=\#\{t:b_t\ge3\}\ge1$, $S'_{\ge2}=\sum_{t=1}^{q_2}b'_t$, and $u_2=q-q_2$.

- **Step 3a ($u_2\ge1$ and $S'_{\ge2}\le P-b'_1-2$).** `P_separated` (Lemma 3.5) succeeds unconditionally.
- **Step 3b ($u_2=0$ and $S'_{\ge2}\le P-b'_1-2$).** Unfrozen `P_2chain_st` satisfies $2c_{q_2+1}\le 4+b'_1+S'_{\ge2}\le P+2$. Since $b'_1\le\frac{P-1}{2}$ and $b'_2<\frac{2}{5}P$, both heads match ($a_{q_2+1}<c_{q_2+1}\le\frac{P+2}{2}<2+P-b'_1$ and $c_{q_2+1}\le 3+P-b'_2$) and every step satisfies $c_{j+1}\le P-b'_j$.
- **Step 3c ($S'_{\ge2}\ge P-b'_1-1$, so $S_{\ge3}=S'_{\ge2}+q_2\ge N-b_1-1+q_2$).** We prove that unfrozen **`P_2chain_st`** and **`pure_3chain_st`** (Lemma 2) cannot both fail. By Lemma 2.6, `pure_3chain_st` never fails Row-1 safety for $b_t\ge2$. Suppose for contradiction that both fail.

  First check `P_2chain_st` failing **without** $u_2$ pushing $c_{P,\mathrm{end}}$ (Case P-A: $c_{P,\mathrm{end}}=c_{q_2+1}\ge 3+P-b'_1$):
  - By Lemma 1.3, $6+2P-2b'_1\le 2c_{q_2+1}\le 4+b'_1+S'_{\ge2}$, so $S'_{\ge2}\ge 2P-3b'_1+2$.
  - Meanwhile, for `pure_3chain_st`, we check its three heads and `p_fail_1`:
    - *Tail $c_{\mathrm{end}}$ (`p_fail_1` or $B_3$ Row-2):* Using $h_1+S_{\ge3}+2u_2+u+Q<2P$ and $K_{\ge3}\le q_2$ (Lemma 2.3), notice $-\frac{2}{3}S_{\ge3}+\frac{1}{3}K_{\ge3}=-\frac{2}{3}S'_{\ge2}-\frac{2}{3}q_2+\frac{1}{3}K_{\ge3}\le -\frac{2}{3}S'_{\ge2}$. Hence by (3),
      $$
      a_q+u \le \tfrac{4}{3}+\tfrac{1}{3}S_{\ge3}+\tfrac{1}{3}K_{\ge3}+u_2+u < \tfrac{4}{3} + (2P-h_1-Q) - \tfrac{2}{3}(2P-3b'_1+2) = \tfrac{2}{3}P + 2b'_1 - h_1 - Q.
      $$
      Comparing to $P-b_3$ (with $x=b_1/P\ge b_3/P$ and $Q\ge 4\frac{x^2}{1-x}P$ when $b_3$ is tight, or $2\frac{x^2}{1-x}P$ with $b_3=0$ for `p_fail_1`) leaves $\ge P\frac{18x^2-7x+1}{3(1-x)}>0$ ($\Delta=49-72=-23<0$), so $c_{\mathrm{end}}\le\min(N-1, 3+N-b_3)$.
    - *Heads $B_1$ ($a_{\mathrm{end}}\le 1+N-b_1$) and $B_2$ ($d_{\mathrm{end}}\le 2+N-b_2$):* By Lemma 2.5, if $u_2$ pushed $c_q$, then $c_q\le\frac{10}{3}+\frac{1}{3}S_{\ge3}+\frac{1}{3}K_{\ge3}+u_2$, which is even smaller than the $a_q+u$ bound above (same $\Delta=-23<0$ gives $c_q-1\le 2+N-b_1$). If $u_2$ did not push $c_q$ ($c_q=c_{q_2+1}$), write $x=b_1/N\ge y=b_2/N$:
      - For $B_1$: $3a_{\mathrm{end}}\le 4+S_{\ge3}+K_{\ge3}+u\le 5+b_1+\frac{4}{3}(S_{\ge3}-b_1+u)<5+N(x+\frac{4}{3}(2-\frac{2x}{1-x}))$. Comparing to $3(1+N-b_1)$ leaves $N\frac{12x^2-5x+1}{3(1-x)}-2>0$ ($\Delta=25-48=-23<0$).
      - For $B_2$: if $u\le g_1$, $3d_{\mathrm{end}}\le 7+2b_1+b_2+\frac{4}{3}(S_{\ge3}-b_1-b_2)<7+N(2x+y+\frac{4}{3}(2-\frac{2x}{1-x}-\frac{y}{1-y}))$. Since $\frac{8x}{3(1-x)}-2x$ is strictly increasing on $[0,1)$, minimizing at $x=y$ compares to $3(2+N-b_2)$ with slack $N\frac{18y^2-7y+1}{3(1-y)}-1>0$ ($\Delta=-23<0$). If $u>g_1$, taking $\frac{2}{3}$ of $3d_{\mathrm{end}}\le 9+b_1+b_2+\frac{4}{3}(S_{\ge3}-b_1-b_2)+2u$ plus $\frac{1}{3}$ of $3d_{\mathrm{end}}\le 3+3b_1+b_2+\frac{4}{3}(S_{\ge3}-b_1-b_2)$ gives $3d_{\mathrm{end}}\le 7+\frac{5}{3}b_1+b_2+\frac{4}{3}((S_{\ge3}-b_1-b_2)+u)$, whose slack at $x=y$ is $N\frac{17y^2-6y+1}{3(1-y)}-1>0$ ($\Delta=36-68=-32<0$).

  Now check `P_2chain_st` failing **with** $u_2$ pushing $c_{P,\mathrm{end}}$ (Case P-B: $c_{P,\mathrm{end}}=a_{q_2+1}+u_2+1\ge \min(P, 4+P-b'_2)\ge P-b_2+3$):
  - Using $a_{q_2+1}\le 2+\frac{1}{2}(S'_{\ge2}+K'_2)$, we obtain
    $$
    \tfrac{1}{2}S_{\ge3} - \tfrac{1}{2}(q_2-K'_2) + u_2 \ge P - b_2. \tag{F2}
    $$
  - Since `pure_3chain_st` fails (either on $c_{\mathrm{end}}$ with $b_3$ / `p_fail_1`, or on $B_1/B_2$ with $u_2$ pushing $c_q$, since the $u_2$-unpushed case was already ruled out above without using Case P-A), let $\beta\in\{b_3,b_1\}$ and $\eta\in\{u,0\}$ accordingly (with $\beta=b_3,\eta=u$ for $c_{\mathrm{end}}$, or $\beta=b_1,\eta=0$ for $c_q$):
    $$
    \tfrac{1}{3}S_{\ge3} + \tfrac{1}{3}K_{\ge3} + u_2 + \eta \ge P - \beta. \tag{F3}
    $$
  - Adding $(\mathrm{F2})+(\mathrm{F3})$ and subtracting from $h_1+S_{\ge3}+2u_2+\eta+Q<2P$ cancels **$2u_2+\eta$ identically**:
    $$
    h_1 + \tfrac{1}{6}S_{\ge3} + Q + \tfrac{1}{2}(q_2-K'_2) < b_2 + \beta + \tfrac{1}{3}K_{\ge3}.
    $$
  - Substituting $S_{\ge3}=S'_{\ge2}+q_2\ge P-b_1+q_2$, $K'_2\le\frac{1}{2}q_2$ (Lemma 1.3), and $K_{\ge3}\le q_2$ (Lemma 2.3), the collision and count terms combine with strictly positive sign:
    $$
    \tfrac{2}{3}q_2 - \tfrac{1}{2}K'_2 - \tfrac{1}{3}K_{\ge3} \ge \left(\tfrac{2}{3}-\tfrac{1}{4}-\tfrac{1}{3}\right)q_2 = \tfrac{1}{12}q_2 > 0.
    $$
  - Thus $h_1+\frac{1}{6}(P-b_1)+Q < b_2+\beta$:
    - When $\beta=b_3$ ($h_1\ge b_1\ge b_2\ge b_3$, so $Q\ge 4\frac{b_3^2}{N-b_3}$ and $b_1\ge b_2\ge b_3$): writing $x=b_2/P$ (minimizing at $h_1=b_1=b_2=b_3=xP$), LHS $-$ RHS $\ge P\frac{31x^2-8x+1}{6(1-x)}>0$ ($\Delta=64-124=-60<0$), contradiction.
    - When $\beta=b_1$ ($h_1\ge b_1\ge b_2$, so $h_1-b_1\ge0$ and $Q\ge 2\frac{b_1^2}{N-b_1}+\frac{b_2^2}{N-b_2}$): writing $x=b_1/P\ge y=b_2/P$, LHS $-$ RHS $\ge P(\frac{1}{6}-\frac{1}{6}x-y+\frac{2x^2}{1-x}+\frac{y^2}{1-y})>0$ (for $y\le 1-\frac{1}{\sqrt{2}}$, minimized at $y=x$ giving $\frac{25x^2-8x+1}{6(1-x)}>0$ with $\Delta=-36<0$; for $y>1-\frac{1}{\sqrt{2}}$, $\frac{2x^2}{1-x}-\frac{1}{6}x+\frac{1}{6}>0.359>0.172\ge y-\frac{y^2}{1-y}$), contradiction.

This completes the proof of the theorem for every $N\ge2$. $\blacksquare$

---

## Worked exact-density-one calendars

All three instances below have exact reciprocal density $\rho=1$, at least one neutral task ($z\ge1$), and at least two deadlines $\le N-2$ ($h_2\ge2$), placing them strictly outside both [two_long_deadlines.md](two_long_deadlines.md) and [the second-minimum construction](second_minimum.md#second-construction).

1. **Regime 2 (`2chain_k2`, frame $N=8$).** Deadlines $(5,6,6,8,8,8,12,120)$ labeled $A$–$H$ ($z=3, U=19/15$):
   ```
   AAABCDEF
   GBCBCDEF
   GHHHGDEF
   ```
   Neutral tasks $D,E,F$ stay in columns $6,7,8$; $G$ ($d=12$) visits days $9,17,21$; $H$ ($d=120$) visits days $18,19,20$.

2. **Regime 3 (`2chain_k3_swap`, frame $N=9$).** Deadlines $(6,6,6,8,8,8,9,144,144)$ labeled $A$–$I$ ($z=1, U=15/8$):
   ```
   AAABCDEFG
   BCCBDEFHG
   IDHIEFIHG
   ```
   Task $C$ ($B_2, d=6$) uses the Row-2 swap at columns $2,3$ (days $5,11,12$), while $H$ ($d=144$) takes column $8$ in Row 2 and columns $3,8$ in Row 3 (days $17,21,26$).

3. **Regime 3 (`P_Z1`, frame $P=8$ plus 3-day tail).** Deadlines $(6,6,8,8,8,8,9,27,54)$ labeled $A$–$I$ ($z=1, U=3/2, U_P=2/3<1$):
   ```
   AAACBDEF
   GHBCBDEF
   HGICHDEF
   IIG
   ```
   All four unit-short tasks $C,D,E,F$ ($d=8=P$) stay in fixed columns of the $8$-day frames, while the neutral task $G$ ($d=9$) visits days $9,18,27$.

---

## Direct replays

The standalone verifier [check_two_deadlines_above_n.py](../../scripts/fixed_count/check_two_deadlines_above_n.py) implements the exact case split of the proof above using `fractions.Fraction` for exact density checks and an independent $3N$-day day-by-day visit verifier (zero search and zero fallback heuristics). Running `python3 -B 3-Visits/scripts/fixed_count/check_two_deadlines_above_n.py` passes **23,993 eligible instances** (**5,927 at exact density one**, **0 failures**), exercising every branch of the proof:

| Suite | Eligible | Exact density one |
|---|---:|---:|
| Exhaustive $N=2..13$ (all $\ell\le2$, all $z\ge0$, all tight $(M_X,M_Y)$ pairs) | 14,650 | 3,896 |
| Exhaustive $N=14$ core ($z\ge1, h_2\ge2$) | 2,972 | 1,021 |
| Exhaustive small-excess grid ($N=5..10, c_X\le12$) | 1,813 | 62 |
| Seeded & adversarial large-$N$ suite ($N=20..10000$, full $3N$-day calendars) | 4,558 | 948 |
| **Total** | **23,993** | **5,927** |

[Executable verifier](../../scripts/fixed_count/check_two_deadlines_above_n.py) · [Two deadlines at least $N$](two_long_deadlines.md) · [At most one deadline below $N-1$](second_minimum.md#second-construction) · [Unit-short deadlines](unit_short_deadlines.md) · [Unit-long deadlines](unit_long_deadlines.md)
