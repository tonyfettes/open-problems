# 有限排程 3-Visits

每个任务 $i$ 需要在三个不同的日期访问，每天至多访问一个任务。首次访问至迟在第 $d_i$ 天，之后两次回访的间隔也各自至多为 $d_i$。问题是，对任意正整数期限，密度 $\rho=\sum_i 1/d_i\le1$ 是否总能保证存在排程。一般情形仍然开放。

对于不限任务数和期限种类的实例，Guo 的预印本定理 6.3 证明了密度至多 $17/20$ 时总可排。[预印本与计算证书](https://doi.org/10.5281/zenodo.24621183) · [相关外部结果](../k-Visits/notes/finite_threshold_sources.md)

## 一个公共期限与任意例外

以下结论都假设 $\rho\le1$。令 $N$ 为任务总数，$m_D$ 为期限恰为 $D$ 的任务数。

| 条件 | 密度至多 1 时的结论 |
|---|---|
| $N-m_D\le5$ | 任意公共任务数、任意例外期限均可排。归约后只需 12 组证书，包含一个必须移动公共任务的例子。[五例外证明与实例](notes/five_exceptional_tasks.md) |
| $D\ge4$ 且 $m_D\ge D-3$ | 其余任务的数量和期限均可任意。指定其中 $D-3$ 个公共任务，其余一并纳入证明。[归约与证书](notes/deficiency_three_finite.md) |

因此，潜在反例对每个出现的期限 $D$ 都必须有 $N-m_D\ge6$ 和 $m_D\le D-4$。期限 $D\le3$ 的实例由[小期限结果](notes/small_minima.md)覆盖。

## 一般情形的进展

- 若存在反例，任务数最少的反例满足 $N<14a$，最长期限小于 $42a$，其中 $a$ 是最短期限。[最小反例的界](notes/minimal_counterexample.md)
- 假设最短期限 $a$ 很大的实例不可排，其密度必须接近 1。以密度加权后，期限集中在比例为 $1:2$ 或 $2:3:6$ 的几组数值附近。[集中定理](notes/harmonic_concentration.md)
- 删去一个任务再插回三个访问日，给出了排除最小反例的一个充分条件。如何保证总能选到合适的任务及插入日期，仍待解决。[插回判据](notes/retiring_column_reduction.md)

早期的有限枚举、更多可排子类及四次访问时的反例收在[研究综述](notes/three_visits.md)中。

## 复现

在 `3-Visits/` 下运行以下命令。五例外和三个空列的检查使用 Python 标准库及 PATH 中的 `z3` 命令行程序。

```sh
python3 -B scripts/check_five_exceptional.py
python3 -B scripts/audit_five_exceptional.py
python3 -B scripts/check_deficiency_three_finite.py
python3 -B scripts/check_deficiency_three_large_k.py
```

前两条命令分别用负环和消元核验五例外证书。第一条还会重建实际日期并逐日检查排程。后两条分别覆盖三个空列归约中的有限分支，以及剩余的四组无界参数。
