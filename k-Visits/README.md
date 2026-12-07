# 有限排程 k-Visits

每个任务需访问 $k$ 次，每天访问一个任务。任务 $i$ 的首访日和之后每次回访的间隔都至多为正整数 $d_i$。令 $\theta_k$ 为保证所有实例可排的密度上确界，密度为 $\sum_i1/d_i$。

对所有 $k\ge94$，令 $b_k=2k-(k\bmod 2)$，则

$$
\theta_k=\frac56+\frac1{b_k}.
$$

密度严格小于这个值时总可排。在端点，唯一不可排的期限多重集为 $(3,4,4,b_k)$。因此 $k(\theta_k-5/6)$ 趋于 $1/2$。[扩展到 $k\ge94$ 的证明](notes/k_visits_94.md)用有限排程处理第三个特殊前缀，并保留原有的[四任务障碍证明](notes/k_visits_sharp.md)。

另有公开手稿证明同一精确公式对 $k\ge76$ 成立，覆盖 $76\le k\le93$。三次访问也有更强的密度保证 $17/20$。[外部证明、适用范围与可复现证书](notes/finite_threshold_sources.md)

## Agda 定理

入口模块中的 `sharp-threshold` 证明，对任意有理数 $q$，给定 $k\ge94$，密度至多 $q$ 的所有正整数期限列表都可排，当且仅当 $q<5/6+1/b_k$。`below-threshold` 返回实际的有限任务序列；`unique-obstruction` 证明端点反例在任务重排下唯一。[顶层定理](agda/KVisits.agda)

对每个 $k\ge2$，四任务族 $(3,4,4,M)$ 可排当且仅当 $M>b_k$。这个判据有独立的构造和不可排性证明。对 $2\le k<94$，密度至多 $5/6+1/188$ 的全部实例可排。对 $k\ge\max(94,n)$ 及正整数 $n$，归一化阈值 $k(\theta_k-5/6)$ 与 $1/2$ 的误差严格小于 $1/n$。[四任务判据](agda/KVisits/Four.agda) · [全范围界](agda/KVisits/AllK.agda) · [极限及误差界](agda/KVisits/Limit.agda)

排程见证 `Exact` 包含任务编号序列、长度恰为 $k n$ 的证明，以及每项访问次数、首访和间隔约束的证明。相同期限可属于不同任务。形式化先在日期流上证明窗口条件，再取各任务的前 $k$ 次访问并压紧日历；`compact` 和 `expand` 证明两种表示可以互相转换。[有限排程与转换](agda/KVisits/Compact.agda) · [日期窗口](agda/KVisits/Model.agda)

正向结论使用两个已发表或公开预印本中的无限 Pinwheel 定理。Agda 将它们列为 `Pinwheel` 记录的两个显式参数：正整数期限且密度至多 $5/6$，以及最短期限至少 4 且密度至多 $17/20$。这两个外部定理的证明未在本库重建。四任务不可排性的证明独立于这两个参数。[参数的完整类型](agda/KVisits/Density.agda) · [Kawamura 的定理](https://www.kurims.kyoto-u.ac.jp/~kawamura/pinwheel/paper_e.pdf) · [Fujiwara 等的定理](https://arxiv.org/abs/2611.10624)

## 复现

在本目录运行。Agda 版本为 2.6.4.1，标准库版本为 2.0，注册名为 `standard-library`。Python 检查程序仅使用标准库。

```sh
agda --safe --without-K -l standard-library -i agda agda/KVisits.agda
python3 -B scripts/verify_k_visits_theta.py
python3 -B scripts/verify_k_visits_sharp.py
python3 -B scripts/verify_k_visits_94.py
```

第一份 Python 程序重算周期模板及其对无界期限的覆盖条件。第二份穷尽四任务族 $2\le k\le19$ 的两个边界，并逐日重放构造。第三份重算新模板、密度界和第三个前缀的有限状态图。[模板核验](scripts/verify_k_visits_theta.py) · [四任务核验](scripts/verify_k_visits_sharp.py) · [扩展核验](scripts/verify_k_visits_94.py)
