# 3-Visits 及更高 $k$-Visits 的初步研究

本文记录对有限排程 $k$-Visits（特别是 $k=3, 4$）密度阈值与组合结构的探索结果。记每个任务恰好访问 $k$ 次，首次访问和相邻两次访问的间隔均不超过其整数期限 $d_i$，密度为 $\rho=\sum_{i=1}^n 1/d_i$。

关于已有结果，ICALP 2026 论文第 7 节给出了 3-Visits 中规范日期和首访排序失效的例子，第 5 节讨论一般 $k$ 的密度阈值。[Kanellopoulos 等，Hardness, Tractability and Density Thresholds of Finite Pinwheel Scheduling Variants](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.122/LIPIcs.ICALP.2026.122.html)

## 主要发现一览

| 结论 | 范围与结果 | 状态 |
|---|---|---|
| $\{2,3,M\}$ 的精确阈值 | $k$-Visits 可排当且仅当 $M\ge M^*(k)=\lceil(3k+1)/2\rceil$ | 完整证明 + Z3 复核至 $k=10$ |
| 密度 $1$ 首次破产的位置 | $k=4$ 在 $\{2,3,6\}$（$\rho=1$）和 $\{4,5,5,5,7\}$（$\rho=139/140$）即不可排；$k\ge 5$ 有显式三任务 $\rho<1$ 反例 | 完整证明 + 穷举复核 |
| 3-Visits 最短期限至少为 $n-1$ | 任意种期限、$d_{\min}\ge n-1$ 且 $\rho\le 1$ 时总可排（显式 $O(n)$ 构造）；4-Visits 对每个 $n\ge 3$ 均反例 | 完整证明 + 48,403 例逐日验证 |
| [3-Visits 期限跨度至多 4](width_four.md) | 任意 $n$、任意重数，只要 $\rho\le1$ 即可排 | 显式构造与有限边界检查 |
| [五项任意例外与一个公共期限](five_exceptional_tasks.md) | 除至多五项外，其余任务期限相同，密度至多 1 保证可排。例外的期限和公共任务数均无上界 | 128 个访问词，负环与独立消元检查 |
| [至少 $D-3$ 项共有期限 $D$](deficiency_three_finite.md) | $D\ge4$，其余任务可以有任意数量和期限，密度至多 1 保证可排 | 前缀切分、有限证书和四组无界参数的覆盖检查 |
| 两簇期限各偏移一天 | 对 [$g$ 与 $2g$](harmonic_off_count.md)，或 [$g$ 与 $3g$](ternary_harmonic_perturbations.md)，每簇可向两侧各偏移一天，任意重数、密度至多 1 均可排 | 显式构造及临界情形检查 |
| [单组接近任务数的期限](single_cluster_frame.md) | 若 $|d_i-n|\le W$，则 $n\ge2\,000\,000W$ 是充分条件，各种期限的重数任意 | 三行构造 |
| [两组接近一倍和两倍的期限](binary_bands.md) | 在 $g\pm w,2g\pm w$ 内，两组重数均占 $g$ 的固定正比例时可处理 $w=o(\sqrt g)$。对每个固定 $w$、任意重数均有[终止判定算法](binary_band_decision.md) | 显式构造及有限归约 |
| [两组接近二倍和三倍的期限](two_three_frame.md) | 在 $2g\pm w,3g\pm w$ 内，$g\ge2000(w+1)^2$、两组分别至少 $250(w+1),50(w+1)$ 项。对每个固定宽度、任意重数有[终止判定算法](two_three_decision.md) | 两张六行小排程 |
| [精确二比三期限加一种任意期限](two_three_rare_reduction.md) | $a$ 项 $2g$、$b$ 项 $3g$、$k$ 项 $e$，$k\le6$ 或 $4k\le\min(a,b)$ 时单位密度即充分，任意 $e,g$ | [四个小排程](sparse_exact_two_three.md)及有限归约 |
| [期限 $2g,3g-1$ 加一项任意期限](offset_one_rare.md) | 任意正整数 $g,e$、任意普通重数，密度至多 1 均可排 | 五列表与 22 张可放大的小日历 |
| [二比三附近的两组](two_three_nine_rows.md)与[一比三附近的两组](ternary_rare.md) | 第三种期限 $e$ 任意；两普通组各有足够多任务时，可显式吸收 $k$ 项 $e$。固定 $k$ 与偏移上界时，所有重数均可作[有限判定](affine_two_three_decision.md) | 九行构造与日期预留 |
| [期限都是同一单位的前九个整数倍](integral_periods.md) | $d_i\in\{g,2g,\ldots,9g\}$，任意 $g$、任意重数、密度至多 1 可排 | 消去整列，逐日核验全部余数实例 |
| [三组期限同时偏移](fully_perturbed_tiers.md) | 每组内的期限都可偏离 $2g,3g,6g$ 至多 $w$ 天，两端各有至少 $200w$ 项即可。仅最长组偏移一天时[重数任意](three_harmonic_tiers.md) | 显式排程 |
| [各期限类都有正密度下界](rare_deadline_class.md) | 给定 $\sigma>0$，每个实际期限类密度至少为 $\sigma$、最小期限充分大时总可排。对有理 $\sigma$，全部规模可有限判定 | 日期价格与各比例的显式构造 |
| 3-Visits 大规模穷举（$\rho\le 1$） | 任意种期限 $n\le 9$（3,728,100 例）、三期限 $n\le 16,a\le 20$（162,850 例）、四期限 $n\le 13,a\le 14$（1,373,065 例） | **0 反例** |
| 3-Visits 规范预留日引理失效 | 最小反例在 $n=3$、$d=(2,4,4)$（$\rho=1$），以及 $n=4$、$d=(3,4,5,5)$（$\rho=59/60$） | 3 行证明 + 穷举复核 |
| 3-Visits 组内轮转（Round-Robin）失效 | $(15,18,20)$、重数 $(5,3,10)$（$\rho=1$）在 3-Visits 下可排，但不存在组内保序轮转排程 | Z3 精确验证 |
| 3-Visits 期限互异的情形 | 计数条件 $H(u)+H(\lfloor u/2\rfloor)+H(\lfloor u/3\rfloor)\le u$ 在 $n=3$ 的 $\{2,3,4\}$ 即不充分；$\{2,3,4,M\}$ 给出互异密度阈值上界 $\le 13/12$ | 完整证明 + $n\le 8$ 穷举复核 |

---

## 1. $\{2,3,M\}$ 在 $k$-Visits 下的精确阈值与 $k\ge 4$ 密度 1 的破产

**定理 1。** 对任意整数 $k\ge 2$，三任务实例 $\{2,3,M\}$ 在 $k$-Visits 下可排，当且仅当

$$
M \ge M^*(k) = \left\lceil\frac{3k+1}{2}\right\rceil .
$$

由此直接推出：对任意 $k\ge 2$，$k$-Visits 的精确密度阈值 $\theta_k$ 满足

$$
\frac{5}{6}\ \le\ \theta_k\ \le\ \frac{5}{6}+\frac{1}{\lceil(3k-1)/2\rceil}\ \xrightarrow{k\to\infty}\ \frac{5}{6}.
$$

特别地：
- **$k=3$**：$M^*(3)=5$，$\{2,3,5\}$（$\rho=31/30>1$）仍可排，该族尚未跌破密度 $1$。
- **$k=4$**：$M^*(4)=7$，故 **$\{2,3,6\}$（$\rho=1$）在 4-Visits 下不可排**。
- **$k=5$**：$M^*(5)=8$，故 **$\{2,3,7\}$（$\rho=41/42\approx0.9762<1$）在 5-Visits 下不可排**。

**证明。** 记三个任务依次为 $A(d=2)$、$B(d=3)$、$C(d=M)$。

**阻断引理。** 在任意合法排程中，只要 $A$ 与 $B$ 在第 $t$ 天之后都还有未完成的访问，第 $t\ge 2$ 天就不能安排 $C$。
事实上，若第 $t$ 天为 $C$，由于 $A$ 在 $t$ 之后仍未结束且 $d_A=2$，第 $t+1$ 天必为 $A$；若 $t=2$，由 $a_1\le 2$ 得第 $1$ 天必为 $A$，于是前三天为 `A C A`，与 $b_1\le 3$ 矛盾；若 $t\ge 3$，则 $A$ 已在 $t-1$ 或更早开始，同样迫使第 $t-1$ 天为 $A$，从而 $(t-1,t,t+1)$ 为 `A C A`。此时 $B$ 在第 $t$ 天前最后一次访问至迟在 $t-2$，之后最早在 $t+2$，间隔至少为 $4>3$，矛盾。

**必要性。** 首先 $B$ 不可能在第 $M^*(k)$ 天之前先于 $A$ 结束：若 $B$ 在第 $T_B$ 天结束时 $A$ 仍未结束，则在 $[1,T_B]$ 中 $A$ 至少占 $\lfloor T_B/2\rfloor$ 天，故 $B$ 至多占 $\lceil T_B/2\rceil$ 天，要求 $T_B\ge 2k-1$；当 $k\ge 3$ 时 $2k-1\ge M^*(k)$（$k=2$ 时 $T_B=3$ 迫使 $A$ 只在日 $2$、日 $4$，导致 $C$ 首访至少为日 $5$ 或撞上 $b_1=1$）。同理当 $c_1=1$ 时 $B$ 也不可能在第 $M^*(k)+1$ 天前先于 $A$ 结束。因此第一个在 $t\ge 2$ 出现的 $C$ 必在 $A$ 完成全部 $k$ 次访问（记末访为第 $T_A$ 天）之后。

- **情形 1（$c_1\ge 2$）**：$[1,T_A]$ 全由 $A,B$ 占据。因 $d_B=3$，$B$ 在 $[1,T_A]$ 中至少出现 $\lfloor T_A/3\rfloor$ 次，故 $A$ 至多出现 $T_A-\lfloor T_A/3\rfloor$ 次。
  - 若 $k=2m$，需 $T_A\ge 3m-1$。若 $T_A=3m-1$，则 $B$ 在 $[1,3m-1]$ 仅出现 $m-1$ 次，其第 $m-1$ 次至迟在 $3m-3$，故第 $3m$ 天必须留给 $B$，从而 $c_1\ge 3m+1=M^*(2m)$。若 $T_A\ge 3m$，直接有 $c_1\ge T_A+1\ge 3m+1$。
  - 若 $k=2m+1$，需 $T_A\ge 3m+1$，从而 $c_1\ge T_A+1\ge 3m+2=M^*(2m+1)$。
- **情形 2（$c_1=1$）**：$[2,T_A]$ 全由 $A,B$ 占据，其中 $B$ 至少出现 $\lfloor T_A/3\rfloor$ 次，故 $A$ 至多出现 $(T_A-1)-\lfloor T_A/3\rfloor$ 次。
  - 若 $k=2m$，需 $T_A\ge 3m+1$，故 $c_2\ge 3m+2$，间隔 $c_2-c_1\ge 3m+1=M^*(2m)$。
  - 若 $k=2m+1$，需 $T_A\ge 3m+2$；当 $T_A=3m+2$ 时 $B$ 在 $[2,3m+2]$ 仅出现 $m$ 次，迫使第 $3m+3$ 天为 $B$，故无论如何 $c_2\ge 3m+4$，间隔至少 $3m+3>M^*(2m+1)$。

**充分性（显式排程）。**
- $k=2m+1$，$M=3m+2$：依次排 $m$ 段 `A A B`，接 `A C B`，再排 $m$ 段 `C B`，最后接 $m$ 个 `C`。
- $k=2m$，$M=3m+1$：依次排 `C A B`，接 $m-1$ 段 `A A B`，接 `A C B`，再排 $m-1$ 段 `C B`，最后接 $m-1$ 个 `C`。

逐项核对首访与相邻间隔即可验证均满足期限。证毕。

### 4-Visits 更低密度的反例

穷举显示 4-Visits 在 $n=5$ 即出现**严格小于 1** 的不可排实例，目前在 $q=3,n\le 12$ 内找到的最低密度为 $535/546\approx0.979853$：

| $n$ | 期限多重集 | 密度 $\rho$ | 4-Visits | 3-Visits |
|---:|---|---:|---|---|
| 3 | $(2,3,6)$ | $1$ | 不可排 | 可排 |
| 4 | $(3,4,4,6)$ | $1$ | 不可排 | 可排 |
| 5 | $(4,5,5,5,7)$ | $139/140\approx0.9929$ | 不可排 | 可排 |
| 5 | $(4,4,5,6,8)$ | $119/120\approx0.9917$ | 不可排 | 可排 |
| 6 | $(4,5,5,9,9,9)$ | $59/60\approx0.9833$ | 不可排 | 可排 |
| 9 | $(6,7^3,13^5)$ | $535/546\approx0.9799$ | 不可排 | 可排 |

并且对每个 $n\in\{3,4,5,6,7,8\}$，最短期限恰为 $n-1$ 的单短任务族 $(n-1, n^{n-2}, \lceil n(n-1)/(n-2)\rceil)$ 在 4-Visits 下全部不可排（$n\ge 5$ 时 $\rho<1$）。

---

## 2. 3-Visits 在 $d_{\min}\ge n-1$ 时的密度 1 定理（与 4-Visits 的精确分水岭）

与 4-Visits 在 $d_{\min}=n-1$ 处处失败形成鲜明对比，2-Visits 的最短期限构造（[proofs.md](../../2-Visits/notes/proofs.md#4-最短期限至少为-n-1-的构造)）可以完整推广到 3-Visits：

**定理 2。** 在 3-Visits 中，若任意 $n$ 个任务的期限满足 $d_{\min}\ge n-1$ 且 $\rho=\sum_{i=1}^n 1/d_i\le 1$，则存在显式的 $O(n)$ 时间构造性排程（期限种数 $q$ 任意）。

**证明。** 若 $d_{\min}\ge n$，将 $n$ 个任务按同一顺序重复三轮即可。若至多有两种期限（$q\le 2$），两期限虚拟时钟已给出无限排程，自然涵盖 3-Visits。

以下设 $q\ge 3$，有 $r\ge 1$ 个任务期限为 $n-1$（记为 $A_1,\ldots,A_r$），其余 $m=n-r$ 个任务的期限为 $n+s_1\le\cdots\le n+s_m$（$s_1\ge 0$，$s_m>s_1$）。由 $\rho\le 1$ 知 $m\ge 2$。记 $K=\sum_{j=1}^m s_j$。因各 $s_j$ 不全相等，柯西不等式取**严格**不等号：

$$
1\ \ge\ \frac{r}{n-1}+\sum_{j=1}^m\frac{1}{n+s_j}
\ >\ \frac{r}{n-1}+\frac{m^2}{mn+K}.
$$

整理得 $(m-1)K>mr$。又因 $s_1<K/m$，故

$$
K-s_1\ >\ \frac{m-1}{m}K\ >\ r\quad\Longrightarrow\quad K-s_1\ \ge\ r+1 .
$$

核心技巧是**让 $A_1$ 在第一轮连做两次、并在第二轮开头完成第三次退场**。一旦 $A_1$ 在第二轮退场，第三轮只剩 $n-1$ 个活跃任务，重复第二轮次序即可自动让所有剩余任务获得不超过 $n-1$ 的间隔。按 $s_m$ 分两种情形：

- **情形 A（$s_m\ge 2$，即 $d_n\ge n+2$）**：取 $t=\min(r,s_m-1)\ge 1$。记 $B_1=(A_2,\ldots,A_t)$（长 $t-1$），剩余 $r'=r-t$ 个短任务需配给 $L_2,\ldots,L_{m-1}$。其总余量为
  $$
  \sum_{j=2}^{m-1}s_j = K-s_1-s_m \ge (r+1)-s_m .
  $$
  无论 $t=r$（此时 $r'=0$）还是 $t=s_m-1$（此时 $r'=r-s_m+1$），均有 $\sum_{j=2}^{m-1}s_j\ge r'$。将这 $r'$ 个短任务分成块 $S_2,\ldots,S_{m-1}$，满足 $|S_j|\le s_j$。按以下三轮（每轮恰 $n$ 天）排程：
  ```text
  第一轮  A₁, A₁,  B₁,        L₂, S₂, ..., L_{m-1}, S_{m-1},  L₁
  第二轮  A₁,      B₁,  L_m,  S₂, L₂, ..., S_{m-1}, L_{m-1},  L₁
  第三轮           B₁,  L_m,  S₂, L₂, ..., S_{m-1}, L_{m-1},  L₁,  L_m
  ```
  检验全部约束：
  - $A_1$ 在第 $1,2,n+1$ 天执行，间隔为 $1,n-1$，第二轮开头即完成三次。
  - $B_1$ 的成员位于第一轮第 $3,\ldots,t+1$ 天、第二轮第 $n+2,\ldots,n+t$ 天、第三轮第 $2n+1,\ldots,2n+t-1$ 天，首访 $\le n-1$，两次间隔均为 $n-1$。
  - $L_m$ 位于第 $n+t+1$、$2n+t$、$3n$ 天：首访 $n+t+1\le n+s_m=d_n$，两次间隔分别为 $n-1$ 和 $n-t\le n-1<d_n$。
  - 每个 $L_j$（$2\le j\le m-1$）与块 $S_j$ 互换后，第一到第二轮 $L_j$ 间隔 $n+|S_j|\le n+s_j$，$S_j$ 中任务间隔 $n-1$（且因 $L_1$ 垫在日 $n$，所有短任务首访 $\le n-1$）；第二到第三轮因 $A_1$ 已退场，整体左移一格，间隔均为 $n-1$。
  - $L_1$ 位于第 $n,2n,3n-1$ 天，间隔为 $n,n-1\le n+s_1$。

- **情形 B（$s_m=1$）**：此时 $s_j\in\{0,1\}$ 且 $s_1=0$，共有 $K\ge r+1\ge 2$ 个任务具有 $s_j=1$。由 $\frac{1}{n-1}+\frac{1}{n}+\frac{1}{n+1}\le 1$ 知 $n\ge 4$，故 $2\le n-1$。取两个 $s_j=1$ 的任务记为 $L_{m-1},L_m$，再从其余 $K-2\ge r-1$ 个 $s_j=1$ 的任务中选 $r-1$ 个记为 $P_2,\ldots,P_r$；剩余长任务（扣除 $L_1$）记作 $Q$。排三轮如下：
  ```text
  第一轮  A₁,  L_{m-1},  A₁,       P₂, A₂, ..., P_r, A_r,  Q,  L₁
  第二轮  L_m, A₁,       L_{m-1},  A₂, P₂, ..., A_r, P_r,  Q,  L₁
  第三轮  L_m,           L_{m-1},  A₂, P₂, ..., A_r, P_r,  Q,  L₁,  L_m
  ```
  检验：$A_1$ 在日 $1,3,n+2$（间隔 $2,n-1\le n-1$）；$L_m$ 在日 $n+1,2n+1,3n$（首访 $n+1$，间隔 $n,n-1$）；$L_{m-1}$ 在日 $2,n+3,2n+2$（间隔 $n+1,n-1$）；每个 $P_i,A_i$ 互换，第一到第二轮间隔分别为 $n+1,n-1$，第二到第三轮因 $A_1$ 退场全部左移一格，间隔均为 $n-1$。证毕。

该构造已由 [verify_theorems.py](../scripts/verify_theorems.py) 在 48,403 个测试实例（包含 $n\le 8$ 全部边界例及 $n\le 15$ 各类极值余量分布）上逐日验证通过。

---

## 3. 3-Visits 密度 1 的大规模计算检验

使用结合精确多访问 Hall 剪枝的 C++ 回溯求解器（[search_3visits_n8.cpp](../scripts/search_3visits_n8.cpp)、[search_3visits_n9.cpp](../scripts/search_3visits_n9.cpp)、[probe_3visits_frontiers.cpp](../scripts/probe_3visits_frontiers.cpp)）与 Z3 验证脚本（[check_z3_3visits.py](../scripts/check_z3_3visits.py)），对 $\rho\le 1$ 的边界实例（对固定前 $n-1$ 项仅取使密度至多为 1 且 $\le 3(n-1)$ 的最小末项）做了如下检验：

| 检验范围 | 边界实例数 | 不可排数 | 超时数 |
|---|---:|---:|---:|
| 任意种期限，$n=3..7$（穷举） | 54,462 | 0 | 0 |
| 任意种期限，$n=8$（穷举） | 392,866 | 0 | 0 |
| 任意种期限，$n=9$（穷举） | 3,280,772 | 0 | 0 |
| 三种期限，$n\le 16, a\le 20$（穷举） | 162,850 | 0 | 0（2 例 DFS 超时均由 Z3 证 SAT） |
| 四种期限，$n\le 13, a\le 14$（穷举） | 1,373,065 | 0 | 0 |
| 针对性难题（含 2-Visits 18 任务硬例 $(15,18,20;5,3,10)$ 及 $n\le 21$ 紧例） | 23 | 0 | 0（均由 Z3 或轮转 Z3 证 SAT） |

在全部超过 **526 万**个 $\rho\le 1$ 边界实例中，尚未发现任何 3-Visits 反例（而同等规模的 4-Visits 在 $n\le 6$ 已有 16 个反例、$q=3,n\le 12$ 已有 197 个反例）。此外，简单贪心 EDF 与虚拟时钟合并即可一次性通过约 **99.88%** 的 $n=9$ 边界实例。

---

## 4. 3-Visits 与 2-Visits 的三处结构性断裂

尽管尚未找到 3-Visits 在 $\rho\le 1$ 处的反例，但 2-Visits 赖以成功的三套核心结构工具在 3-Visits 上全部出现最小反例：

1. **规范预留日引理在 $n=3$、$\rho=1$ 即失效**：
   考虑 $d=(2,4,4)$（$\rho=1$，3-Visits 下可用 `B1 A B2 A B1 A B2 B1 B2` 轻松排好）。按 2-Visits 倒推公式 $p_i=\min(d_i,p_{i+1}-1)$ 得规范预留日 $(p_1,p_2,p_3)=(2,3,4)$。若要求每个任务至少在自己的规范预留日访问一次，则日 2 为 $A$、日 3 为 $B_1$、日 4 为 $B_2$。但日 3、4 构成连续两天的墙，$A$（$d=2$）既不可能在日 2 前完成全部 3 次访问（前 2 天只有 2 个时隙），也不能跨过日 3、4 到日 5（间隔 $3>2$）。在 $n=4$ 也有严格小于 1 的反例 $d=(3,4,5,5)$（$\rho=59/60$）。这与 2-Visits 形成鲜明对照：2-Visits 中 $A$ 只需 2 次访问，安排在日 $1,2$ 即可在墙前退场。

2. **组内保序轮转（Round-Robin）在 $\rho=1$ 不再充分**：
   对三期限 $(15,18,20)$、重数 $(5,3,10)$（$\rho=1$，2-Visits 的经典硬例，但在 2-Visits 下存在组内保序的两轮排程），精确的前缀计数 Z3 模型证实它在 3-Visits 下**不存在任何组内保序轮转排程**；但完整 3-Visits 模型返回可排——即 3-Visits 必须打破同期限组内的轮转顺序、让部分任务提前退场才能达到密度 1。

3. **期限互异时的计数条件不再充分，且阈值大幅下降**：
   对互异期限集合 $D$，记 $H(u)=|\{d\in D:d\le u\}|$。必要条件 $H(u)+H(\lfloor u/2\rfloor)+H(\lfloor u/3\rfloor)\le u$ 在 $n=3$ 的 $\{2,3,4\}$（$\rho=13/12\approx1.0833$）上对所有 $u=1,\ldots,9$ 均成立，但由定理 1（$M^*(3)=5$）知 $\{2,3,4\}$ 不可排。而且该阻断引理对任意多空闲天同样成立，故对任意大的 $M$，互异集合 $\{2,3,4,M\}$ 在 3-Visits 下均不可排，其密度趋于 $13/12\approx1.0833$——远低于 2-Visits 互异期限的精确阈值 $\log 4\approx1.3863$。在 $n\le 8$ 的全部互异集合穷举中（$\rho\le 1.15$），$\{2,3,4\}$ 是唯一不可排的最小集合。

---

## 复现命令

在 `3-Visits/` 目录运行以下命令。

```sh
python3 -B scripts/verify_theorems.py
python3 -B scripts/check_3visits_structure.py
python3 -B scripts/test_hard_3visits.py
g++ -O3 -std=c++17 scripts/explore_3visits.cpp -o /tmp/explore_3visits && /tmp/explore_3visits
g++ -O3 -std=c++17 scripts/search_3visits_n8.cpp -o /tmp/search_3visits_n8 && /tmp/search_3visits_n8
g++ -O3 -std=c++17 scripts/search_3visits_n9.cpp -o /tmp/search_3visits_n9 && /tmp/search_3visits_n9
```

## 密度 1 猜想的进一步结果

- [最短期限至多为 4](small_minima.md) 时，周期排程的切分论证和可重放的有限证书覆盖任意数量的任务。
- [第二小期限至少为 $n-1$](second_minimum.md) 时有显式构造，即使最短期限远小于 $n$。
- [最小反例的期限跨度](minimal_counterexample.md)给出 $n<14d_1$、$d_n<42d_1$，并排除了 $d_1=5$ 的全局最小反例。结合无限排程定理，任意密度上限 $c<1$ 都能归约为有限判定，所有密度至多 $0.85005$ 的 3-Visits 实例均可排。
- [同一期限的日期分配](class_dates.md)给出同类任务占用哪些日期的充要条件，从而把一般问题化为日期和期限类两个下标的整数规划。
- [一个长期限和多个短期限](one_fast_one_slow.md)时，单位密度足以构造三轮排程。若只有两项期限偏离任务数，即 $(n-h,n^{n-2},M)$ 且 $1\le h\le n/2$，精确可排条件是 $M\ge n+h+1$。
- [最大期限至多为 $n+1$](upper_deadline.md)时有逐日构造，结合[跨度 4 的交换构造](width_four.md)，已经覆盖实际期限跨度至多 4 的所有密度不超过 1 的实例。对任意固定跨度，[按三行扫描的有限自动机](fixed_width.md)把单位密度猜想化为有限判定。[按期限偏移构造三轮](fixed_width_packets.md)给出显式的充分条件。
- [时间块分数排程的对偶](phase_prices.md)刻画了密度 1 时何时还能留出容量。在此基础上，[归一化期限的极限定理](large_period_limits.md)把有界跨度比、大规模反例的正质量期限限制在两种比例组合内，并给出每个固定重数上限下的有限判定。
- [期限为 $g,2g-1,2g,2g+1$ 的构造](harmonic_perturbations.md)处理其中一个比例组合附近的一天偏差。另一种[按同余类分配日期的构造](dilations.md)证明，同时按整数倍放大任一固定实例的期限与重数后，所有充分大的倍数都可排。
- 对 $g$、$2g$ 两侧各自的一天偏移，已有覆盖任意重数的[统一排程入口及非平衡情形](harmonic_off_count.md)和[平衡情形](binary_harmonic_exact.md)。对 $g$、$3g$ 附近的两簇期限，[一天偏移定理](ternary_harmonic_perturbations.md)覆盖任意重数。[推迟部分短任务的第三访](growing_ternary_bands.md)给出了偏移随 $g$ 增长时的充分条件。
- 对完整的 $2:3:6$ 比例，[同余类排程](three_harmonic_tiers.md)允许 $6g$ 一侧的期限在 $6g\pm1$ 内任意变动。若至少有 $2w$ 项期限为 $2g$，偏移可放宽到 $w<g$ 天。[三组同时偏移的构造](fully_perturbed_tiers.md)和[末段预留日的引理](terminal_packet.md)给出了如何用密度选出可推迟的访问。[不同期限相隔较远的推论](separated_deadlines.md)将此构造与价格集中估计结合。
- [日期价格的有限稳定性](multiplicity_growth.md)给出反例必须有某个期限重复至少 $c\sqrt{d_{\min}}$ 次。[定量谐波集中](harmonic_concentration.md)把截断的平均偏差限制在 $O(1/\sqrt{d_{\min}})$，允许最长与最短期限之比任意大。[逐日配额舍入](quota_rounding.md)在期限种数固定时可将相对误差降到 $O(1/d_{\min})$。
- [互异期限的预留日构造](distinct_anchors.md)显式保证密度至多 $\log(8/3)$ 的全部实例可排，并给出其计数条件的精确阈值。
- 若[除至多两个任务外期限均相同](two_exceptional_tasks.md)，密度至多 1 即可排；对[任意固定个数的例外任务](fixed_exception_count.md)有终止判定算法。
- 一倍和两倍的两组中还有直接构造，分别处理[平衡计数下短期限固定](binary_long_band.md)、[长期限只有两个相邻取值](binary_consecutive.md)和[固定长期限时的正负偏移](binary_pair_lift.md)。对有限个偏离标准期限的任务，[在每个时间块插入同一列](sparse_harmonic_pumping.md)给出显式的小反例上界。
- 每个期限类占固定正密度时，[日期价格将充分大的候选反例缩到 $2:3$ 两组](separated_deadlines.md)。[该比例的紧日期价格](two_three_prices.md)给出六行内允许的访问模式。[在六个切点插入普通任务](two_three_frame.md)覆盖两组同时有界偏移的情形，因而[排除了全部这样的候选反例](rare_deadline_class.md)。
- 对两个公共期限，可以[等距预留相位](two_three_exchange.md)给一种新期限，也可以[在较快的虚拟时钟结束后插入长任务](two_clock_absorption.md)。当普通期限是 $2g,3g$ 时，[缩小到 $g\le R<9k$ 的日历](two_three_rare_reduction.md)把每个指定第三组重数 $k$ 化为有限判定。
- 对三种期限，若其中两类各有固定正密度，充分大的反例中[两者须偏离某个简单比例一个非零且有界的天数](two_populated_periods.md)。因此这两类取任何固定的精确整数比例时，第三种期限任意，充分大都可排。
- 若所有期限都是同一个单位 $g$ 的给定整数倍 $p_i$，各类重数只需检查[模 $p_i$ 的余数](integral_periods.md)。因此一般猜想的任务数最少的反例必须满足期限最大公约数小于期限种数。
- 两个接近 $2:3$ 的区间中即使每项的期限都不同，也可在[九行中插入多个不同期限的例外](two_three_exceptional_set.md)。若区间宽度为 $w$，例外共 $k$ 项且单独可排，当 $g\ge100000(w+k+1)^2$、两组各至少 $1000(w+k+1)$ 项时即可合并。
- 对任意两种普通期限 $d\le f$ 加**一项**期限 $e$，当 $f\ge3d$、当 $f$ 是 $d$ 的[整数倍](single_outlier.md)，或者当 $f$ 与至少二倍的整数倍[正好相差一天](near_harmonic_outlier.md)时均可排。[三倍及更远期限的构造](separated_period_outlier.md)另给出了仅由剩余相位数决定的充分条件。
- 对三个任意期限，若给定两普通类的正有理密度下界 $\sigma$ 和第三类的重数 $k$，则全部规模的单位密度猜想[可以判定](binary_rare_decision.md)。可排性的三行约束有有效半线性表示，密度只再引入一条二次不等式。
- 两种普通期限加一项任意期限时，均匀留空只剩两个临界重数。对每个重数都有[密度恰为一的无穷族](balanced_short_obstruction.md)，其中每个均匀相位均失败，改用不等距的空列即可排好。
- 在这两个临界重数上分别还有[任意选列都失败的无穷族](fixed_residue_limits.md)。允许一项短任务改动访问日期后就能排好。任意可排实例也有[统一的上界](fixed_column_normal_form.md)：对每个期限 $D$、重数 $m$ 的类，至多 $2(D-m)$ 项需要换列，各类的界可以同时达到。
- 在公共期限外还有 $k$ 项任意期限时，已证明 [$k=3$](three_exceptional_tasks.md)、[$k=4$](four_exceptional_tasks.md)、[$k=5$](five_exceptional_tasks.md) 对所有规模都可排。对于单个给定输入，[固定列与差分约束](fixed_column_normal_form.md)还给出以 $k$ 为参数的精确判定算法，允许公共任务数用二进制表示。
- 公共期限为 $D$ 且有 $D-1$、$D-2$ 或 $D-3$ 项时，分别已有[一列](deficiency_reduction.md)、[两列](deficiency_two.md)、[三列](deficiency_three_finite.md)的密度一定理，要求指定的公共任务非空，其余任务个数任意。对每个固定的 $D-m$ 或每个规定必须出现的期限 $D$，猜想在该子类中可判定。[有限归约](deficiency_reduction.md)
- 对两种普通期限 $d\le f$ 加一项任意期限，[两列构造](two_free_residues.md)与[三列构造](three_free_residues.md)覆盖 $d-m=2,3$ 的全部长期限重数。因此在该子类中，可能的反例至少需要四条空列。
