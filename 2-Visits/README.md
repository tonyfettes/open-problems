# 有限排程 2-Visits

每个任务 $i$ 恰好做两次，首次访问和两次访问的间隔均不超过其整数期限 $d_i$。当密度 $\rho=\sum_i 1/d_i\le1$ 时，任意这样的实例都有排程。求和遍历单个任务，期限可以重复任意次。

## 当前结果

**密度 1 定理。** 将预留日分成极大连续段，以每段的密度控制任意日期之前所需的访问总数。至多一段需要把该份额向上取整，合并后满足全部日期约束。由此可以在多项式时间内直接构造排程。统一阈值 1 最优。[完整证明与八任务例子](density_one.md) · [通用求解器](scripts/density_schedule.py)

一般定理和阈值最优性已有 Agda 形式化。顶层的 `density-one` 从任意期限列表和密度证明构造排程。列表中每个任务对应一对合法日期，所有日期恰为第 1 天至第 $2n$ 天的一个排列。`sharp-threshold` 对任意有理数 $r>1$ 给出密度在 $(1,r]$ 内的不可排实例。[Agda 入口](agda/TwoVisits.agda) · [密度与排程的定义](agda/TwoVisits/Model.agda) · [最优性证明](agda/TwoVisits/Sharpness.agda)

有序规范匹配还有一个精确的适用范围。若每个期限最多出现三次，按序配对便可在密度至多为 1 时排好。重数达到四次时有具体实例需要重新分派预留日。[重数定理与反例](notes/multiplicity_three.md)

## 复现

Agda 证明使用 Agda 2.6.4.1 和标准库 2.0。将标准库注册为 `standard-library` 后，在 `2-Visits/` 目录运行以下命令即可检查两个定理及其证明依赖。

~~~sh
agda --safe --without-K -l standard-library -i agda agda/TwoVisits.agda
~~~

通用求解器需要 Python 3.10 或以上版本，只使用标准库。以下先生成八任务例子的逐日任务编号（从 0 起算），再检查分段不等式和完整求解器。第三条命令使用 SymPy 展开有序匹配重数定理中的六个多项式证书。

~~~sh
python3 -B scripts/density_schedule.py 6 6 9 9 9 9 9 9
python3 -B scripts/check_proportional_blocks.py --solver
uv run --no-project --with sympy python -B scripts/check_multiplicity_three.py
~~~

三期限的交替环证明、最大流与日期交换、早期枚举结果及其复现命令见[研究笔记](notes/README.md)。
