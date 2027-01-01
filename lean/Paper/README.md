# 从正文和补充材料定位 Lean 证明

[合并说明](../UNIFIED.md) · [三列整数采样器](../THEOREM2.md) · [两种门编号的对应证明](SeededBridge.lean)

[arXiv 稿正文与 S1–S11](../ARXIV.md) · [统一采样结论](ArxivResults.lean#L35) · [定理 2 统一常数](UniformAccuracy.lean#L66) · [新版修订说明](../ARXIV_ERRATA.md)

[Overleaf arXiv 稿 S3](../ARXIV_S3.md) · [V2 结论](../AUDIT_V2.md) · [原稿修订](../ERRATA.md) · [逐段原始对应表](../audit/Claims.tsv) · [核验方法](../README.md)

核对新版缺陷块证明请读 [`ArxivDefect.fourth_root_joint`](ArxivDefect.lean#L55)。以下 22 个命题环境属于 V2 仓库稿。

阅读 V2 时先读 [`Article.complete`](ArticleComplete.lean#L42)。这一定理同时给出固定精度实例、带二进制输入的主采样器、一般测量、给定损失数的边缘采样和可观测量估计。阅读具体陈述时可跟到定义，尤其是 [OracleGuarantee](OracleInputRunnable.lean#L21)、[BinaryGuarantee](ArticleBinaryAccuracy.lean) 和 [ConstantExperiment](ArticleLoss.lean)。

## 原稿的 22 个命题环境

表内定理均在 `Paper` 命名空间下。表内每行对应一个原稿命题。按行查看完整推导可用 [Claims.tsv](../audit/Claims.tsv) 或离线索引。

| 原稿行号 | 内容 | 证明入口 |
| --- | --- | --- |
| [正文 233–235](../../paper/main.tex#L233) | 浅层随机电路采样 | [`Article.complete`](ArticleComplete.lean#L42) · [`Article.main`](ArticleSampling.lean#L35) · [`Article.binary_accuracy`](ArticleBinaryAccuracy.lean#L72) |
| [正文 353–355](../../paper/main.tex#L353) | 固定数目损失的理想边缘 | [`CyclePrecision.fixed_threshold`](CyclePrecisionFixedThreshold.lean#L20) · [`CyclePrecision.fixed_article`](CyclePrecisionFixedThreshold.lean#L32) · [`OperationalRates.actual_success`](OperationalRates.lean#L129) |
| [正文 367–370](../../paper/main.tex#L367) | 一般读出信道 | [`ReviewBlockorder.channel`](ReviewBlockorderReadout.lean#L81) · [`Article.readout`](ArticleServices.lean#L26) · [`RouteNonunital.readout`](RouteNonunital.lean#L103) |
| [正文 378–380](../../paper/main.tex#L378) | 全局观测量估计 | [`Article.product_basis`](ArticleServices.lean#L146) · [`Article.global_observable`](ArticleObservables.lean#L149) |
| [S1 124–138](../../paper/SM.tex#L124) | 保留结果的采样 | [`ArticleWindow.literal_mean`](ArticleWindowIntegrals.lean#L67) · [`ReviewOracle.sampling`](ReviewOracleSampling.lean#L66) · [`OperationalBinary.physical`](OperationalBinary.lean#L65) |
| [S3 544–546](../../paper/SM.tex#L544) | 连通分量交换 | [`CycleCircuit.WalshCost.exchange`](CycleCircuitWalshSigns.lean#L136) · [`ReviewBandchain.measurement_exchange`](ReviewBandchainCircuit.lean#L67) |
| [S3 580–587](../../paper/SM.tex#L580) | 局部抑制与分离矩形 | [`ReviewS8squareCyclic.fourth_root_local`](ReviewS8squareCyclic.lean#L43) · [`ReviewS8squareCyclic.fourth_root_family`](ReviewS8squareCyclic.lean#L24) |
| [S3 641–648](../../paper/SM.tex#L641) | 终端电路和外部记录 | [`ReviewSlideCyclic.terminal_disintegration`](ReviewSlideCyclicCut.lean#L152) · [`ReviewSlideCyclic.Record.born_weights`](ReviewSlideCyclicSplit.lean#L106) |
| [S3 800–802](../../paper/SM.tex#L800) | 输入端支撑限制 | [`ReviewSlideCyclic.Setup.restricted_comparison`](ReviewSlideCyclicInput.lean#L76) · [`ReviewSlideCyclic.Setup.mixed_input`](ReviewSlideCyclicInput.lean#L112) |
| [S3 875–881](../../paper/SM.tex#L875) | 增长区域的碰撞估计 | [`ReviewSlide.Box.scheduledMidpoint_estimate`](ReviewS8squareCyclicMidpoint.lean#L130) · [`ReviewSlideCyclic.Setup.midpoint`](ReviewSlideCyclicPath.lean#L58) |
| [S3 1024–1029](../../paper/SM.tex#L1024) | 受约束历史的权重 | [`ReviewSlide.Box.history_mass`](ReviewS8squareCyclicAverage.lean#L39) · [`ReviewSlide.Box.cost`](ReviewSlideEvents.lean#L102) |
| [S3 1174–1180](../../paper/SM.tex#L1174) | 联合缺陷估计 | [`RouteRectangles.fourth_root_joint`](RouteRectanglesHole.lean#L63) |
| [S3 1191–1196](../../paper/SM.tex#L1191) | 相互分离的暴露侧边 | [`RouteRectangles.sides_all_sizes`](RouteRectanglesLattice.lean#L86) |
| [S3 1239–1245](../../paper/SM.tex#L1239) | Walsh 乘子的乘积代价 | [`RouteRectangles.physical_product`](RouteRectanglesTransfer.lean#L85) |
| [S3 1323–1328](../../paper/SM.tex#L1323) | 平面分离 | [`RouteDual.planar`](RouteDual.lean#L115) |
| [S3 1350–1352](../../paper/SM.tex#L1350) | 路径一侧的边界 | [`RouteDual.path_boundary_curve`](RouteDualCurve.lean#L78) |
| [S4 1684–1693](../../paper/SM.tex#L1684) | 单比特比较 | [`CycleCircuit.uniform_special_prior_loss`](CycleCircuitPrior.lean#L115) · [`BlockDeletion.prior_loss`](BlockDeletion.lean#L64) |
| [S5 1982–1989](../../paper/SM.tex#L1982) | 一般末层噪声 | [`ReviewBlockorder.cptp_iff`](ReviewBlockorderCPTP.lean#L61) · [`ReviewBlockorder.channel`](ReviewBlockorderReadout.lean#L81) · [`RouteNonunital.effective_eq`](RouteNonunital.lean#L47) |
| [S6 2019–2025](../../paper/SM.tex#L2019) | 固定缺失数的采样 | [`CyclePrecision.fixed_threshold`](CyclePrecisionFixedThreshold.lean#L20) · [`ReviewOracle.original_fixed`](ReviewOracleFixed.lean#L108) |
| [S7 2098–2107](../../paper/SM.tex#L2098) | 乘积基采样和估计 | [`Article.observable_proposition`](ReviewDeletionProposition.lean#L21) · [`OperationalRates.product_binary`](OperationalRates.lean#L80) |
| [S8 2264–2279](../../paper/SM.tex#L2264) | 全连接电路的均匀采样 | [`AllToAll.uniform_sampling_log`](AllToAll.lean#L142) · [`AllToAll.uniform_sampling_exists`](AllToAll.lean#L149) |
| [S11 2805–2807](../../paper/SM.tex#L2805) | 行采样器的显式充分深度 | [`LiteralScale.uniform_scale`](LiteralScale.lean#L71) · [`DepthProof.retained`](DepthProofThreshold.lean#L80) · [`ArticleWindow.explicit`](ArticleWindow.lean#L181) |

## 从论文的结论反查证明

| 需要核对的环节 | 建议入口 |
| --- | --- |
| 同一物理电路的保留分布与回填分布 | [`Article.average_of_scale`](ArticleComplete.lean#L35) · [`ReviewOracle.depolarizing_mixture`](ReviewOracleSampling.lean#L34) |
| S2 中整数列收缩、缓存、按随机带计时 | [列收缩实现](OperationalCostDot.lean) · [直接循环与参考程序对应](OperationalCostAccess.lean) · [`OperationalCost.laws`](OperationalCostResult.lean#L21) · [`OperationalBinary.physical`](OperationalBinary.lean#L65) |
| S3 中两种矩形宽度的渐近结论 | [`RouteRectangles.fourth_root_program`](RouteRectangles.lean#L60) · [`RouteRectangles.enlarged_program`](RouteRectangles.lean#L67) |
| S4 中不能重复付出的全局误差 | [`RoutePrior.induction_on_first`](RoutePriorInduction.lean#L126) · [`RouteReveal.physical_order`](RouteRevealSelection.lean#L56) · [`LiteralScale.mask_bound`](LiteralScaleMask.lean#L46) |
| S5–S7 读出、均匀选取的固定损失集合与观测值 | [`RouteNonunital.effective_eq`](RouteNonunital.lean#L47) · [`OperationalRates.fixed_binary`](OperationalRates.lean#L46) · [`OperationalRates.product_binary`](OperationalRates.lean#L80) |
| S8 全连接均匀采样的适用条件 | [`OperationalUniform.mean_tv_iff`](OperationalUniformLimit.lean#L71) · [`ShallowUniform.coefficient_counterexample`](ShallowUniform.lean#L70) |
| S9 同一批样本计算 TV 估计和 XEB 的联合概率律 | [`ProtocolWeight.displayed`](ProtocolWeightCounts.lean#L35) · [`ProtocolWeight.Coupled.replay`](ProtocolWeightReplay.lean#L27) |
| S10 切宽、Clifford 约束和图中上界 | [`Empirical.Cuts.last_iff_even`](EmpiricalCutParity.lean#L20) · [`RouteClifford.retained_tv`](RouteClifford.lean#L126) · [`RouteClifford.crossing_gap`](RouteCliffordFigure.lean#L88) |
| S11 壳层、权重、计数与解析余量 | [`LiteralPrice.one_copy`](LiteralPrice.lean#L68) · [`LiteralSigned.joint_of_oneCopy`](LiteralSigned.lean#L49) · [`DepthProof.Precision.finite_exact`](DepthProofReproduction.lean#L30) · [`DepthProof.ExactSchedule.analytic_minimum`](RouteS11NumbersTable.lean#L136) |
| 用户给定输入假设有实例，关键上界有非平凡情形 | [`OperationalReplies.common`](OperationalReplies.lean#L46) · [`OperationalWitness.column`](OperationalWitnessColumn.lean#L24) · [`OperationalWitness.damping_pair`](OperationalWitnessServices.lean#L81) |

[BandClosure.lean](BandClosure.lean) 和 [BandConsequences.lean](BandConsequences.lean) 仍提供带抽象输入的通用引理。本文的具体结果从 [LiteralScale.lean](LiteralScale.lean) 得到适用于物理线路的统一界，沿 [ArticleSampling.lean](ArticleSampling.lean) 和 [ArticleComplete.lean](ArticleComplete.lean) 进入采样结论。核对完整性时要查看最终定理的类型和它所用的构造。

## 历史接口为什么需要单独看

历史接口的反例见 [VacuityAudit.lean](VacuityAudit.lean)。独立的[回归样例](../audit/Contracts.lean)在相同的 $d=2,k=1$ 参数下检查了旧的 `MarkedSweep` 无实例以及修复版有实例。

* 原 `LayerInput.run` 在 $r=0$ 时同时提供 `tag : V → Fin 0` 与 `e : ℕ → V × V`，于是 `tag (e 0).1` 落入空类型。空集合也是 `LayerBoxes.localize` 必须处理的输入，因此 `PairRecords.region` 这一分支无法实例化。旧类型还有边界和混合分支。
* 原 [Animals.side](../FinalLayer/Animals.lean) 允许自环。含四个邻居的内点会被迫拥有至少五条关联边，与度数上限冲突。[FixedInterfaces.lean](FixedInterfaces.lean) 用 `strictSide` 排除自环，并提供独立的零区域构造。`strictRound_inhabited` 适用于任意有限格点集。`strictMarkedSweep_inhabited` 的通用见证假设 $d\ge1,k\le18$。另一个引理 `strict_marked_charges` 在已给出扫掠时使用 $k\le18d$。
* 代表性见证只检查了相应参数。物理模型所需的实例由具体线路证明构造。[Replay.lean](../audit/Replay.lean) 检查重要入口的依赖闭包，拒绝它们依赖指定的旧接口或上述反例。

[历史库](../FinalLayer.lean) 的原始常数和旧编号仅供回溯。当前的 [逐个入口依赖要求](../verify_paper.py) 和 [核验器](../audit/Replay.lean) 对应本次证明版本。
