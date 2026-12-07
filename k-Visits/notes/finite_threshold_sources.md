# 有限 k-Visits 密度阈值的外部证明

截至 2026-12-07，找到的公开手稿给出了 **$k\ge76$** 的全局精确公式。这覆盖了本库 Agda 定理之外的 $76\le k\le93$。对于 $3\le k\le75$，此次检索找到了下界和端点性质，尚未找到其中任何一个 $k$ 的全局精确值。[外部手稿，第 1 页主定理](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/finite-quota-thresholds.pdf) · [本库 Agda 定理](../agda/KVisits.agda)

这里各任务有正整数期限 $d_i$，允许期限重复。每个任务恰好访问 $k$ 次，首次访问须在前 $d_i$ 天内，相邻两次访问的间隔至多为 $d_i$ 天。两份外部手稿都用不可排实例密度 $\sum_i1/d_i$ 的下确界 $\delta_k$，它等于本库的保证阈值 $\theta_k$。下表记 $b_k=2k-(k\bmod2)$。

| 访问次数 | 可从已找到的证明得到的结论 |
|---|---|
| $k=3$ | $17/20\le\theta_3\le1$。Guo 证明密度至多 $17/20$ 时总可排，含等号。密度至多 1 是否总可排仍待解决。[Guo，定理 6.3](https://doi.org/10.5281/zenodo.24621183) · [本库三访问进展](../../3-Visits/README.md) |
| $4\le k\le75$ | $21/25\le\theta_k\le5/6+1/b_k$。下界见 FanShuwi 附件中的 `proof-76.md`，上界来自不可排的四任务实例。对 $30\le k\le75$，Guo 还证明存在恰好达到 $\theta_k$ 的不可排实例，因而阈值为有理数。[FanShuwi 证明附件](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/proofs-and-certificates.zip) · [四任务判据](../agda/KVisits/Four.agda) · [Guo，推论 6.2](https://doi.org/10.5281/zenodo.24621183) |
| $k\ge76$ | $\theta_k=5/6+1/b_k$，$(3,4,4,b_k)$ 是一个端点反例。本库在 $k\ge94$ 另有 Agda 证明，包含端点反例在任务重排下的唯一性。[外部手稿](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/finite-quota-thresholds.pdf) · [本库证明](k_visits_94.md) |

## 两份手稿及其计算证书

**FanShuwi，*Exact thresholds for finite pinwheel scheduling***。手稿署期 2026-11-26，GitHub 版本发布于 12 月 3 日。作者用两个无限排程结果和有限分类处理普通实例，再为三个特殊期限组合构造有限排程。$76$ 来自证明使用的 $21/25=5/6+1/150$，因为 $b_{75}=149$ 而 $b_{76}=152$。主定理证明了严格低于阈值的普遍可排性，并给出达到阈值的反例。手稿将 $76$ 作为充分起点。[固定版本的完整手稿](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/finite-quota-thresholds.pdf) · [Mishra、Rho 与 Kleinberg 的 $21/25$ 定理](https://arxiv.org/abs/2508.18422)

在附件的 `large-quotas/two-visits/stability/` 下，用 Python 3 运行 `min3-verify.py` 可重放 118 个分类节点，其中 104 个按期限分支、13 个有显式循环排程、1 个是特殊前缀 $(3,4,7,9)$。另一条证明路线由 `verify_76.py` 核验，第一层枚举 35,867 个期限组合。这两个检查均已重跑通过。解析归约、有限排程拼接和四任务反例的证明见手稿正文。[固定版本的证明及证书包](https://github.com/FanShuwi/finite-pinwheel-scheduling/blob/1f9ba6a0352b227e66c3655b76b386a8d651dead/proofs-and-certificates.zip)

**Lishuo Guo，*The Asymptotic Density Threshold of Finite Pinwheel Scheduling***。Zenodo v1.0 发布于 2026-11-28。除 $\theta_k=5/6+1/(2k)+O(k^{-2})$ 的渐近式外，第 6 节专门处理小 $k$。三访问证书 `audit.py` 覆盖 568 个前缀，377 个落入已有密度保证，其余 191 个给出具体排程。`check30.py` 验证 $(3,4,4,60)$ 对 30 次访问不可排，正文结合有限归约推出 $k\ge30$ 时阈值可达到。两个检查均已重跑通过。两份手稿都披露了 AI 辅助，以上核验对应公开版本的计算部分。[Zenodo 记录](https://doi.org/10.5281/zenodo.24621183) · [Guo 的源码与证书包](https://zenodo.org/records/24621183/files/pinwheel-arxiv.tar.gz?download=1) · [FanShuwi 的说明](https://github.com/FanShuwi/finite-pinwheel-scheduling/tree/1f9ba6a0352b227e66c3655b76b386a8d651dead)

## 检索范围

学术文献从 SODA 的问题定义、ICALP 论文第 5 节的阈值结果及其后续引用查起。ICALP 的推论 51 给出了 $k\to\infty$ 时的极限 $5/6$。检索关键词包括 `finite pinwheel scheduling`、`finite quota`、`3-Visits`、`three visits` 和 `density threshold`，并查了 arXiv、OpenAlex 引用、GitHub 仓库及代码、GitLab、Zenodo 和 DataCite。[SODA 原文](https://arxiv.org/abs/2507.11681v5) · [ICALP 原文](https://doi.org/10.4230/LIPIcs.ICALP.2026.122) · [GitHub 检索](https://github.com/search?q=%22finite+pinwheel%22&type=repositories) · [Zenodo 检索](https://zenodo.org/search?q=%22finite%20pinwheel%22)

相邻的 $k=2$ 已有专门讨论密度 1 的外部证明，包括 Fetik 的预印本和公开的 Lean 4 形式化。[Fetik 预印本](https://doi.org/10.5281/zenodo.23089289) · [Lean 4 证明源码](https://github.com/GabeeeM/two-visits-density-threshold/tree/4b35c3a47d053bc5a6f405c2316c2c2bc5b106c3)

也查了 Hexagon、MathOverflow、Math Stack Exchange 和社区证明索引。Hexagon 上 Wu 与 Peng 的论文讨论无限排程中至多四种周期值，其参考文献 [4] 给出了 Guo 的 Zenodo 原文。另一项常见命中 *Finite Pinwheel Covering* 约束的是两次访问之间的最短间隔，与这里的最长间隔约束方向相反。[Hexagon 论文及参考文献](https://hexagonmath.org/2612.00093v2) · [MathOverflow 检索](https://api.stackexchange.com/2.3/search/advanced?site=mathoverflow&q=pinwheel%20scheduling) · [Finite Pinwheel Covering 原文](https://arxiv.org/abs/2607.28574)
