# 合并后的 Lean 证明导览

阅读 12 月 31 日 UTC 的 arXiv 稿，先看 [23 个命题及逐段索引](ARXIV.md) 和 [修订说明与反例](ARXIV_ERRATA.md)。比较两个定理 2 的构造，先看下表和 [电路模型对应证明](Paper/SeededBridge.lean)。执行 `import Paper` 可以同时使用两套证明。

本页的分支图和重放计数记录首次合并。后续的[发布审查](RELEASE.md)覆盖 51 个新增模块、34 个主声明的独立类型检查和完整证明块定位。入口为 [`Paper.ReleaseEncoding.complete`](Paper/ReleaseSampling.lean#L103)。

## 各分支贡献

前四行按 Git 祖先关系排列，后一行已包含前一行。最后一行由另一条提交链合入。表中列出本次合并采用的版本。

| GitHub 分支 | 提交 | 主要贡献 |
| --- | --- | --- |
| `codex/lean-formalization-v2-20261230` | [f013884](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/f0138848b8a60d20584194a777c43a4c976a2d41) | [仓库 V2 稿](Paper/README.md) 的 22 个命题环境，含任意循环顺序及二进制输入模型 |
| `codex/lean-v2-arxiv` | [725184d](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/725184d627c6fbf062578a0e62ac407cabdb5748) | [arXiv S3](ARXIV_S3.md) 的 11 个引理环境，包括对两个支撑的并集划分稀疏与密集情形 |
| `codex/lean-arxiv-core-review` | [805c1eb](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/805c1ebd912580e5d2c4e66981a025ce0a3c649f) | [图 1a 下的两条主定理](Paper/CoreReview.lean#L42)，以及 S1、S4、S9 的专门结论 |
| `codex/lean-arxiv-complete-20261231` | [2e69d38](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/2e69d38f959154226f5c9c80c172d1914fee30a0) | 本次合并的基础。覆盖 12 月 30 日稿正文和 S1–S11 的 [884 个区间](audit/ArxivFull.tsv)，增加统一精度构造 |
| `lean-theorem2-arxiv` | [ee08158](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/ee08158daed050e5009f8c280eb958248c98f0fe) | [12 月 29 日稿的三列整数采样器](THEOREM2.md)，独立证明平均 TV 误差和每条随机带的多项式时间界 |

`main` 上的 `FinalLayer` 和 `Unconditional` 已包含在两条提交链中。上表各项按稿件与数学内容划分，命题数不能相加。[离线目录](ProofIndex.html) 和 [交接文档](HANDOFF.md) 对应合并后的证明提交 `5b48f82a`。历史三列程序另有 [命题索引](audit/arxiv.json)。

## 定理 2 的条件

取 $n=L^2$。各入口都要读相应的输入和成本模型。误差界对 Haar 随机电路取平均，时间界逐条随机带成立。

| 入口 | 深度和门序 | 使用的噪声条件 |
| --- | --- | --- |
| [ArxivResults.complete](Paper/ArxivResults.lean#L35) | 固定 $d\ge550$，任意允许的循环顺序 | 直接算法使用 $n\gamma\ge Z\log(2/\epsilon)$。若精度上界固定为 $\epsilon_0<1$，可 [换算](Paper/CoreReview.lean#L26) 成 $\log(1/\epsilon)$，系数依赖 $\epsilon_0$ |
| [UniformAccuracy.theorem_two](Paper/UniformAccuracy.lean#L66) | 固定 $d\ge550$，任意允许的循环顺序 | $n\gamma\ge R\log(1/\epsilon)$，$R$ 只依赖深度。在精度接近 1 时使用额外的混合采样构造 |
| [Seeded.ColumnTheorem.polynomial_time](Paper/Seeded/ColumnTheorem.lean#L57) | 存在 $d_0\ge16$，对每个固定 $d\ge d_0$，图 1a 的固定顺序，$L\ge2$ | $n\gamma\ge 3(t/\log 2)\log(2/\epsilon)$，$0<\epsilon\le1$。由深度选取 $t$。该证明没有给出 $d_0=550$ |

## 两套电路为何能对照

旧程序直接按 H0、H1、V1、V0 编号。V2 库在 [ArxivFigure.order](Paper/ArxivFigure.lean#L22) 中交换第三、第四个匹配。对于任意边长和深度，包括末尾不满四层的情形，`Paper.SeededBridge` 证明了以下结果。

1. [匹配和有序门表](Paper/SeededBridge.lean#L22) 相等，重复边保留各自出现的位置。
2. [输入分布](Paper/SeededBridge.lean#L66) 在相同位置的矩阵重编号下保持。这里用到 mathlib 的归一化 Haar 测度唯一性。
3. 对同一组门，[量子态、理想输出和退极化后目标分布](Paper/SeededBridge.lean#L45) 一致。

上述对应只涉及物理输入和采样目标。两个程序使用各自的随机带、数值精度和时间界。由此不能推断它们逐样本相同，也不能把一边的深度阈值移给另一边。

## 合并核验记录

[合并提交 `bb039c5`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/bb039c573c80d3c58df4fa10c3595a3900e90b50) 的项目源码摘要为 `c7e64272a4ae251197ab4546ae10e5ed22c2dad9a345b1e1abc041946120ad29`，计算方法见 [verify.fingerprint](verify.py)。本次核验复用已隔离构建并重放的 1,490 个未变模块，编译其余 205 个模块，随后执行 [全库内核重放](audit/Unified-replay.txt)。

- 1,695 个模块的 41,385 个声明通过重放。31,953 个定理常量包含编译生成的等式。传递公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。
- 新版 566 个、旧版 492 个选定入口的 Lean 类型与各自合并前一致，旧版比较时同步变换模块路径。两边共用 29 个入口，另加 8 个电路对应定理，合计 1,037 个入口。
- 143 条新版依赖检查和 29 条旧版检查共用 4 条，另加 `readout_eq` 和 `inputs_eq` 两条，共 170 条。独立类型检查有 138 项。

日常 GitHub 检查最多从空目录编译 64 个项目模块，包含其依赖。新分支、依赖锁或检查计划变化时，[选择脚本](ci_plan.py) 优先检查深度数据，并按完整依赖中近期改动模块的占比安排编译。源文件清单检查及下方的全库验证仍覆盖全部模块。

## 复核合并

旧分支的 94 个模块迁入 [Paper/Seeded](Paper/Seeded/)，其余 3 个 `Paper` 模块与底层库复用原文件。迁移时在 [grow_mono](Paper/Seeded/SwapScheduleConcrete.lean#L266) 改了一处证明策略，防止两份不同的自动生成等式同名。`check_arxiv.py --check-log` 逆向还原命名空间和这处策略改动后，比对原分支 205 个库文件和日志的固定摘要。源码对照和内核重放各自独立。

在 `lean/` 下执行以下命令。历史日志校验需要本地 Git 含有 `ee08158`，浅克隆可按 [说明](THEOREM2.md) 提供原始日志。全量验证需要 [锁定的 Lean 工具链与依赖](README.md#复现与审计)。

```sh
python3 -B ci_plan.py --lint-only
python3 -B arxiv_full.py --map-only
python3 -B check_arxiv.py --check-log
lake exe cache get
lake env python3 -B verify_paper.py -j 3
```

[联合验证器](verify_paper.py) 从空目录重编译项目模块，核对 [类型](audit/Contracts.lean)、[证明依赖与内核重放](audit/Replay.lean)，并执行 [三列程序](audit/ColumnSmoke.lean) 和 [循环顺序程序](audit/SweepSmoke.lean) 的小规模测试。提供 `--arxiv-source /path/to/export.zip` 可比对 12 月 31 日 UTC 的导出稿。逐段索引另外区分实验记录、外部结论、修订后的推导和背景文字。
