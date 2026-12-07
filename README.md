# Open problems

[2-Visits](2-Visits/README.md) 研究每个任务恰好执行两次的有限排程问题，包含密度 1 定理、Agda 证明和可运行的排程构造。

[3-Visits](3-Visits/README.md) 研究每个任务恰好执行三次时，密度至多 1 是否总能保证可排。一般情形仍然开放。已证明仅有至多五个任务偏离同一公共期限时可排，并收录了其他可排子类、最小反例的必要条件和可复现的证书。

[k-Visits](k-Visits/README.md) 给出每个任务恰好访问 $k$ 次时的密度保证。对 $k\ge94$，精确阈值是 $5/6+1/(2k-(k\bmod 2))$，并刻画了端点上唯一的不可排实例。[Agda 形式化](k-Visits/agda/KVisits.agda)覆盖这一范围。另有[外部证明](k-Visits/notes/finite_threshold_sources.md)给出了 $k\ge76$ 的同一阈值公式。
