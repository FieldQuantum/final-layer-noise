# 末层噪声采样的 Lean 验证

[五个分支的差异和复核方法](UNIFIED.md) · [三列整数采样器](THEOREM2.md) · [图 1a 两套电路的对应证明](Paper/SeededBridge.lean)

`import Paper` 同时导入下文的 arXiv 证明和旧分支的 `Paper.Seeded`。两套采样器分别证明误差和时间界。下方 HTML 保留合并前的 arXiv 索引。最新审查请使用 [JSONL 导出和查询](ARXIV.md#索引复核与持续集成)。

[协作交接文档](HANDOFF.md) · [下载离线证明目录](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/raw/2e69d38f959154226f5c9c80c172d1914fee30a0/lean/ProofIndex.html)　保存为 `ProofIndex.html`，用浏览器打开即可检索原文行号和 Lean 定理。

[arXiv 版全部 23 个命题](ARXIV.md) · [新版修订说明](ARXIV_ERRATA.md) · [新版逐段索引](audit/ArxivFull.tsv) · [AI 审查工具](arxiv_full_review.py)

**[本次发布审查指南](RELEASE.md)** 从 [`Paper.ReleaseEncoding.complete`](Paper/ReleaseSampling.lean#L103) 开始，核对有限位程序以及两个精度区间。[`Paper.ArxivResults.complete`](Paper/ArxivResults.lean#L35) 汇总两条采样定理、三条推论、深度 550 和位复杂度。[`Paper.UniformAccuracy.theorem_two`](Paper/UniformAccuracy.lean#L66) 另用前缀判断和公平混合，在整个精度区间给出正文 $\log(1/\varepsilon)$ 形式的统一常数。这个额外构造独立于下面的直接换算。阅读 [arXiv 证明指南](ARXIV.md) 可按章节定位原稿，查看局部检查、默认 CI 和全量审计的范围。

[Overleaf arXiv 版 S3](ARXIV_S3.md) · [V2 结论与范围](AUDIT_V2.md) · [五处修订说明](ERRATA.md) · [22 个命题与推导入口](Paper/README.md) · [逐段对应表](audit/Claims.tsv)

**arXiv 稿的 Theorem 1 和 Theorem 2** 见 [`CoreReview.main_results`](Paper/CoreReview.lean#L42)。在论文的输入访问模型下，对图 1a 的门序和固定深度 $d\ge550$，同一采样程序满足平均 TV 误差界和每条随机带的多项式时间界。补充材料的 $\log(2/\epsilon)$ 适用于整个 $0<\epsilon<1$。正文 Theorem 2 的 $\log(1/\epsilon)$ 可在 $0<\epsilon\le\epsilon_0<1$ 上统一使用，[转换系数](Paper/CoreReview.lean#L26) 依赖 $\epsilon_0$。

同一模块还核对了 [S1 的强界和粗界](Paper/CoreReview.lean#L117)、[S4 的单比特损失比较](Paper/CoreReview.lean#L197) 和 [S9 的区间估计](Paper/CoreReview.lean#L150)。[本地核验记录](audit/CoreReview-check.txt) 列出了 8 条定理的公理依赖。运行 `lake build Paper.CoreReview` 可以单独编译该模块。

**arXiv 稿的 S3** 从 [联合缺陷界](Paper/ArxivDefect.lean#L55)、[双点界](Paper/ArxivDefect.lean#L86) 和 [独立索引](audit/ArxivS3.tsv) 进入。新证明按两个支撑的并集定义稀疏与密集。可用 `--arxiv-source` 对照 Overleaf 导出文件，详见 [适用范围和机器索引](ARXIV_S3.md)。

**仓库中 V2 原稿** 从 [Paper.Article.complete](Paper/ArticleComplete.lean) 开始。它给出同一组常数下的正文主定理、三个推论和 S1 的增强结论。也可以直接核对 [固定精度的期望损失](Paper/ArticleLoss.lean)、[任意循环顺序和相位的充分深度](Paper/LiteralScale.lean)、[二进制输入和位复杂度](Paper/OperationalBinary.lean)。

[五处修订说明](ERRATA.md) 分别列出正文两处和补充材料三处需要调整的陈述、反例或证明。此分支保留原稿，逐段对应表中的 `derived` 标明采用修订的段落。

[Unconditional 证明指南](Unconditional/README.md) 记录另一条独立推导。导入 `Unconditional` 可使用[四条主定理](Unconditional/MainTheorems.lean)。这条推导的充分深度为 `(10 ^ 32) ^ 4`，有限精度结论以给定的误差预算为前提。上文的深度 550 和整数采样程序由 `Paper` 给出。

## 复现与审计

阅读证明和检查存档结论无需重跑。若改动了证明，安装 elan、Git 和 Python 3.9 或更新版本，在仓库根目录执行以下命令。项目固定为 Lean 4.19.0，依赖版本见 [lake-manifest.json](lake-manifest.json)。首次取得依赖缓存需要网络。

```sh
cd lean
lake exe cache get
lake env python3 -B verify_paper.py -j 3
```

[联合入口](verify_paper.py) 会在临时空目录里编译 `FinalLayer`、`BandNoiseAudit`、`Paper` 和 `Unconditional`。无需先 `lake build`，也无需再执行一遍旧库核验或重跑实验。可以按内存调整 `-j`，每个 Lean 模块内部用一个线程。并行时日志中模块完成的次序可变。

| 环节 | 核验内容 |
| --- | --- |
| 清单与依赖 | [verify.py](verify.py) 对照根文件、Lean 文件、锁定的依赖修订和历史库固定摘要，拒绝遗漏模块、占位、危险声明和额外选项 |
| 编译 | 项目代码仅从本轮生成的对象导入。依赖使用锁定版本的已有编译缓存。警告按错误处理。完成前再次比对输入 |
| 原稿对应 | [manuscript.py](manuscript.py) 核对原稿和图件等输入的摘要，保证行号覆盖连续、原稿命题环境位置一致，引用都解析为项目定理且有源文件范围 |
| arXiv S3 | [arxiv_s3.py](arxiv_s3.py) 单独核对新版的 11 个引理及辅助引理、正文相应公式和图 1a 的引用。未提供导出文件时明确标出仅核对索引 |
| arXiv 正文与 S1–S11 | [arxiv_full.py](arxiv_full.py) 核对全部 3,851 行、23 个命题环境和 12 个显式证明块。若提供导出稿，会额外校验源文件及图 1 |
| 陈述 | 核对历史库 410 条公开定理、分带文件内的 14 份公理报告、独立推导的 400 条公开定理和 1,106 个选定入口（部分重叠）。再编译 [198 个独立检查](audit/Contracts.lean) 和 [34 个主要声明的类型检查](audit/ArxivStatements.lean)，检查 [边界样例](audit/SweepSmoke.lean)、[三列程序](audit/ColumnSmoke.lean)、[有限位程序](audit/ReleaseSmoke.lean) 和 [四站点深层样例](audit/DepthCheck.lean) |
| 公理与依赖 | [Replay.lean](audit/Replay.lean) 检查所有项目安全声明，包括私有引理和生成的等式。传递公理只允许 `propext`、`Classical.choice`、`Quot.sound`。现行证明不得依赖列出的旧接口和反例代码。251 个入口还需包含指定的证明步骤 |
| 内核重放 | 从不含项目模块的外部环境开始，按模块批次重放声明，逐个检查最终环境。跨模块同名的生成等式只有在类型、证明和元数据相同的情况下才合并 |

编译器产生的非安全辅助代码不进入逻辑重放。核验器拒绝任何安全声明对这些名字的依赖。可信基础包括 Lean 内核、标准逻辑公理、外部依赖缓存和核验工具链。这里没有从源码重建所有外部依赖，也没有验证 Lean 编译器的机器码。自然语言与定理类型的对应仍需要阅读原稿和证明。

## 查看证明和维护索引

新版审查见 [arXiv 全文索引说明](ARXIV.md)。以下离线 HTML 和行号对应 V2 稿件。

若要在开发环境中浏览，`lake build Paper` 会在本地保留对象。随后可以按需生成完全离线的 HTML，或查询定理。以下是可选的阅读工具。

```sh
lake build Paper
lake env python3 -B manuscript.py --html paper-index.html
lake env lean --stdin <<'LEAN'
import Paper
#check Paper.Article.complete
#check Paper.OperationalBinary.physical
#print axioms Paper.LiteralScale.uniform_scale
LEAN
```

- 离线页面支持 `main 233`、`SM 2805` 等行号、章节、证据类型及定理名。选中定理可查看 Lean 类型、源码及有源位置的直接引用。完整逻辑依赖由联合核验器单独检查。
- 增加新的证明文件时，在 [Paper.lean](Paper.lean) 导入，核对 [逐段对应表](audit/Claims.tsv) 与原稿，修改相应摘要和锚点。改变核心结论时同步更新 [独立类型检查](audit/Contracts.lean) 及 [依赖约束](audit/Replay.lean) 和 [预期输出](verify_paper.py)。不要仅为消除失败而放宽依赖约束。
- 回归测试覆盖[核验器](test_verify.py)、[计数表](test_depth.py)、[V2 输入映射](test_manuscript.py)、[arXiv S3 映射](test_arxiv_s3.py)和[存档记录](test_empirical.py)。S9 与 S10 仅将记录作为输入，细节见 [数据说明](empirical/README.md)。
- [verification.txt](verification.txt) 和 [paper_verification.txt](paper_verification.txt) 均为主分支保留的历史记录。[第一轮记录](AUDIT_20261229.md) 保留了早期发现的缺口。

## 历史库的条件定理

> 以下是早期稿件和 `FinalLayer` 专用的历史索引。编号、深度与常数沿用当时的版本。当前论文从 [Paper 证明指南](Paper/README.md) 进入。

旧入口为 [FinalLayer.sampling_of_regions](FinalLayer/Chain.lean)。`PairRecords.region` 要求的 `LayerBoxes` 不可居住。该类型还有 `edge` 和 `mix` 分支，因此不能据此断言每个 `PairRecords` 都为空。具体模型使用 [FixedInterfaces.lean](Paper/FixedInterfaces.lean) 中的修复版本。以下保留旧推导的数学索引，公式编号来自早期稿件。

定理量化了满足几何条件和概率记录条件的模型。对给定的几何参数和块大小上界，存在统一的 $c,K>0$，使得

$$
\mathbb E_U\,\mathrm{TV}_{\rm out}
\le \mathbb E_{U,S}\,\mathrm{TV}_{\rm kept}
\le 24e^2 n^3\left(e^{-cw}+e^{-cn\gamma}\right).
$$

$w$ 为窗口宽度，$\gamma$ 为擦除率。若 $n\ge2$、$0<\varepsilon\le1$ 且 $w,n\gamma\ge K\log(n/\varepsilon)$，得到 $\varepsilon/2$ 的误差预算。此处是对线路和掩码平均的界。式中的概率解释要求把输入的非负权重和前缀表实例化为相应的物理分布。有限精度误差需要另行计入。

该定理仍有条件。上一版 `sampling_of_records` 在 `WholeData.history` 中要求给出双点界 S4。新入口通过 `RegionalHistory` 和 `PairRecords` 接收局部测量与矩形记录，由 `local_pair` 推出

$$
\mathbb E\!\left[\mathrm{mass}\,|\mathrm{spinCov}|\right]
\le 16e\left(N^2 e^{-R}+e^{-s}\right),
$$

其中 $s$ 是互异块行中的未读块数。这个常数对应 `LayerBoxes.scale` 中选择的充分条件。把实际的 Born 加权条件协方差写成左边的量，是构造每一步记录的责任。

## 从历史主定理回溯证明

| 位置 | 主要入口 | 已核验的推导 |
| --- | --- | --- |
| S1–S3、S40 | `prefix_change`、`whole_of_pairs` | 逐条件更新的 TV 界，揭示比特时的平均绝对增量及其求和 |
| S4–S7 | `local_pair`、`four_values`、`weighted_cov`、`cut_from_grid` | 布尔 Walsh 反演、四格行列式、零概率分支、分离支撑的交换消去 |
| S8–S23 | `rectangle_decay`、`projected_decay`、`endpoint_from_rectangles` | 在路径、支撑及尺度记录下，比较 Pauli 系数，控制正向碰撞量和反向受限交换轨迹，得到局部一阶矩界 |
| S24 | `assign_two_copies`、`joint_of_rectangles` | 模五选取分离子集，估计占据模式数，分别控制两个副本。两个副本可使用同一组随机门 |
| 平面分离、S35–S37 | `separation`、`boolean_cost`、`family_mass`、`pair_of_joint` | 开放方格的边界连通性，布尔函数展开，连通分量与多未读块事件的求和 |
| S41–S47 | `uniform_loss_rate`、`gate_deletion`、`single_data` | 单点删除，独立坐标重采样，反足方向，旋转门乘积测度，带符号测量表的求和 |
| 随机删除与最终误差 | `prediction_bound`、`retained_and_filled`、`sampling_of_regions` | 递推、成功行数二项平均、误差求和、共同随机回填下的 TV 收缩及对数阈值 |

两个证明细节与稿件的写法有差别。`Potential.lean` 和 `Boundary.lean` 用方格离散势函数证明边界连通。`Animals.lean` 在独立公平二元标记下要求一个连通集恰好是根分量。大小为 $a$ 的集合只需固定至多 $9a$ 个标记，由互斥性给出 $512^a$ 的计数上界。这个常数比原稿宽。`Activities.lean` 和 `Families.lean` 配套调整了求和参数。

## 局部线路证明与独立推论

历史入口的 `PairRecords.region` 要求 `LayerBoxes`。它经过 `LayerEndpoint`、`LayerInput`、`BoxSchedule` 追溯到归一化输入向量、门的局部收缩、交换权重及路径记录。原接口中的零区域分支有矛盾，具体构造需要采用修复版。

| 文件 | 结果及输入 |
| --- | --- |
| `Pauli.lean`、`TensorSwap.lean`、`Haar.lean`、`GateUpdate.lean` | 对显式复 Pauli 矩阵证明共轭轨道与双副本完备性。在归一化左不变测度和可积测试下，`haar_pauli_update` 给出 15 项均值，`haar_swap_update` 给出单线交换到恒等与全交换各 $2/5$，`haar_qubit` 给出单比特公式。|
| `Transfer.lean`、`Generated.lean`、`Trajectories.lean`、`Schedules.lean` | 由空系统开始添加比特并做交换更新。`generated_purity` 从核的对偶性导出纯度不等式。`generated_step` 选取最大的后续分支构造四层估计，`scheduleForward` 将满足覆盖与规模记录的调度转为 `Forward`。|
| `GatePass.lean`、`PauliPaths.lean`、`PauliComparison.lean` | `kernel_haar` 验证单边转移核。`sweep_transport` 将单门 Haar 平均沿按海森堡顺序排列的门表迭代。`trace_support` 在有限层中追踪非恒等支撑，允许路径合并。`projected_from_layers` 结合初始逐项控制、松弛展开、联合态交换期望及矩形质量记录构造 `ProjectedMoment`。|
| `Parseval.lean`、`CellFilters.lean`、`Restriction.lean` | `flip_parseval` 用坐标翻转消去交叉项。未占据单元格的投影收缩 $L^1$，占据投影至多付出因子 2，固定两个端点至多付出因子 4。`projection_of_conditioning` 在条件化前后的范数恒等式及系数平方和记录下构造 `LocalProjection`。|
| `EdgeCoefficients.lean`、`BasisChange.lean`、`SwapSeed.lean`、`SwapFlow.lean` | `intertwine` 逐项证明一条边的两种更新相容。`relaxed_expansion` 和 `flow_basis` 从初始系数开始，迭代至整个有限门表。|
| `Partition.lean`、`PartEdge.lean`、`Factoring.lean`、`MarkedRegion.lean` | 给每根线分配区域标签。若每个门的两根线标签相同，`independent_flow` 将交换权重分解为各区域的乘积，允许不同区域的门任意交错。`separated_expansion` 和 `permitted_of_hits` 给出受限 Pauli 比较所需的松弛展开和终端支撑限制。|
| `ManySwap.lean`、`Entangled.lean`、`Purification.lean` | 逐矩阵元验证任意有限子集上的交换展开。`joint_input_swap` 对任意归一化的联合纯化向量证明带有闲置线对角因子时的交换期望上界。允许不同矩形之间有纠缠。|
| `LayerInput.lean`、`LayerBoxes.lean` | `integrated_swap` 允许条件态依赖外部随机变量。`layer_moment` 推出受限矩的系数比较。`local_from_layers`、`endpoint_record` 和 `layer_boxes` 把这些结果接入 S24 到 S4 的证明。|
| `Moments.lean`、`Channels.lean`、`Window.lean` | S52 的协方差平方和控制，共同本征基下的读出分解、幅度阻尼和非保幺参数界，以及指数条带成本在对数宽度下的多项式上界。|

## 两种表示的核验

对交换支撑 $S$，记 $Q_S(p)=2^{-|S|}\mathbf 1_{\mathrm{supp}(p)\subseteq S}$，$K_e(p,q)$ 是单个 Haar 门的 Pauli 转移核。若边 $e$ 两端的交换标签不同，Lean 验证了逐项恒等式

$$
\sum_p Q_S(p)K_e(p,q)=\frac25\left(Q_{S\setminus e}(q)+Q_{S\cup e}(q)\right).
$$

两端标签相同则结果是 $Q_S(q)$。这一步在任意输入态上取期望之前成立。对每个允许占据的站点，初始系数为恒等分量 1、每个非恒等分量 $1/3$。令 $w_i$ 为第 $i$ 个区域的交换权重，$H_i$ 为交换支撑。对任意交错的区域内门表，`separated_expansion` 由此推出

$$
b_t(q)=\sum_{(H_i)}\left(\prod_i w_i(H_i)\right)Q_{\cup_i H_i}(q).
$$

分解的是松弛后的交换权重。`joint_input_swap` 允许在所有矩形上取一个联合输入向量。纯化寄存器可包含闲置线及外部自由度。

## 实际依赖与适用范围

历史库在根文件之外有 75 个模块、410 条公开定理，较最初的 147 条增加 263 条。早期记录用 Lean 的 `CollectAxioms.collect` 从历史入口回溯，访问到其中 373 条，计入主定理自身。其余 37 条包括单比特和交换基下的 Haar 公式、通道推论与复杂度不等式。例如主证明在 Pauli 表示中使用 `kernel_haar`，交换表示中使用给定的核与调度。`haar_swap_update` 单独证明了该核的局部物理来源。`separated_expansion` 对整个有限门表验证两种表示的一致性，这一步依赖 `LayerInput.run` 中每个门两端同属一个区域的几何条件。

## 历史矩形证明的数值条件

设单个矩形的闲置线数为 $j$，前向碰撞对数上界为 $F$，反向完整四层组数为 $g$，占据与空单元格的计数参数为 $k$，期望每个矩形提供的衰减量为 $\ell$。`BoxSchedule.depth` 要求

$$
j\log 2+F+2\ell \le \frac{\log(5/4)}{144}\,gk.
$$

若每个缺陷块最多涉及 $L_0$ 个细分单元格，`LayerBoxes.scale` 还要求 $\ell\ge 50(3L_0+49)$。这两条是形式化证明中采用的充分条件。前者须由实际的正反向传播和几何估计给出，后者吸收模式计数、额外投影及后续连通族求和的开销。仅从 $g$ 随深度线性增长，尚不能推出它们同时成立。
