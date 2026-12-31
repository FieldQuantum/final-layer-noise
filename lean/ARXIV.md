# arXiv 版证明与审查指南

[发布核对表](RELEASE.md) · [有限位入口](Paper/ReleaseSampling.lean#L103) · [统一定理](Paper/ArxivResults.lean#L35) · [独立核心核对](Paper/CoreReview.lean#L42) · [定理 2 的统一常数](Paper/UniformAccuracy.lean#L66) · [限定条件与反例](ARXIV_ERRATA.md) · [逐段索引](audit/ArxivFull.tsv)

## 先读哪份证明

[`Paper.ReleaseEncoding.complete`](Paper/ReleaseSampling.lean#L103) 给出统一入口。先固定深度，接着选取常数，再给出两种直接采样速率及有限位混合程序。对应的 [`Sampling`](Paper/ReleaseSampling.lean#L34) 展开了输入、费用、误差和概率界。[独立类型检查](audit/ArxivStatements.lean) 覆盖下表的 34 个主要声明，另有[展开定义和边界检查](audit/Contracts.lean#L2157)。

[`Paper.ArxivResults.complete`](Paper/ArxivResults.lean#L35) 对每个固定的 $d\ge550$ 先选择 $C,c,W,Z$，再量化边长、门序、精度与输入服务。打开同一文件的 [`Results`](Paper/ArxivResults.lean#L16) 可以逐项查看误差、采样、平均替换数、给定损失数、读出信道和观测量等结论。[`CoreReview.main_results`](Paper/CoreReview.lean#L42) 保留图 1a 的门序与三种直接采样条件，来自[独立核心证明提交](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/805c1ebd912580e5d2c4e66981a025ce0a3c649f)。

模型是开边界 $L\times L$ 方格、初态 $|0^n\rangle$、独立 Haar $\mathrm{SU}(4)$ 双比特门、四种匹配按任意固定顺序循环，$n=L^2$。末层独立去极化的替换概率为 $\gamma$，公平回填时的翻转概率为 $\gamma/2$。对 $1\le w\le L/4$，[两条误差界](Paper/NewBounds.lean#L85) 同时约束保留位的平均 TV 和回填混合后输出的平均 TV。较强的一条为

$$
\mathbb E_{U,S}\,\mathrm{TV}(p_{U,T},q_{U,T,w})
\le C\big(n e^{-cw}+e^{-c n\gamma}\big).
$$

直接程序使用二进制精度输入。输入访问遵循 SM 112 的多项式时间二进制近似模型，求电路平均时输入应答须可测。见[有限应答表与逐条随机带的多项式界](Paper/NewBranch.lean#L143)、[有符号定点格式](Paper/NewBranchWords.lean#L99)和[已编码输入的费用](Paper/NewBranchPrice.lean#L52)。在这些假设下计算误差时，先取固定电路上随机带产生的分布，再计算 TV，最后对电路取平均。定理没有提供从无输入开始计算任意 Haar 实数位的程序。

### 定理 2 的常数

| 所用程序 | 充分条件 | 量词 |
| --- | --- | --- |
| [直接程序](Paper/NewSampler.lean#L72) | $n\gamma\ge Z\log(2/\varepsilon)$ | $Z$ 只依赖固定深度 |
| [直接程序，正文固定精度](Paper/NewSampler.lean#L84) | $n\gamma\ge A\log(1/\varepsilon)$ | 固定 $0<\varepsilon<1$ 后取 $A=Z\log(2/\varepsilon)/\log(1/\varepsilon)$。也可先给定上限 $a<1$，取端点系数 |
| [新增的前缀判断与混合采样程序](Paper/UniformAccuracy.lean#L66) | $n\gamma\ge R\log(1/\varepsilon)$ | 先选 $R>0$，再量化所有 $0<\varepsilon\le1$。程序参数和 $R$ 只依赖深度 |

当 $\varepsilon$ 趋近 1 时，[直接换算的统一系数不存在](Paper/NewLogScale.lean#L145)。新增程序用 [固定长度的二进制前缀](Paper/NewMainCutoff.lean#L56) 选择输出。高容差时用公平位混合两次常精度采样，一次使用实际读出应答，另一次使用按整数计算的辅助掩码。证明分情况估计两份输出中的较优者，程序不比较真实噪声率。[混合误差](Paper/UniformOverlap.lean#L56) 与 [逐条随机带费用](Paper/UniformProgram.lean#L69) 已分别证明。该构造补充了导出稿，引用时须注明。详见[完整说明](ARXIV_ERRATA.md)。

[固定精度实验](Paper/NewSamplerWitness.lean#L64) 在充分阈值处给出与规模无关的精确平均替换数。若实际噪声大于阈值，平均替换数也可更大。[原文五处修订的对照](ARXIV_ERRATA.md) 中，三处仍需条件限定，另两处在新版 S9 已修复。

## 原稿 23 个命题环境

以下行号对应 2026 年 12 月 31 日 21:42 UTC 锁定的 Overleaf 导出稿。`main` 为 `main_arXiv_version.tex`，`SM` 为 `SM_arXiv_version.tex`。点击定理名可读实际类型和证明，表格省略 `Paper.` 前缀。独立的 `CoreReview` 使用根命名空间。仓库 [V2 稿件](../paper/) 有自己的 [22 个命题环境](Paper/README.md)，行号和命题计数分开维护。

| 源码行 | 内容 | 原稿标签 | 主要入口 |
| --- | --- | --- | --- |
| main 234–236 | 定理 1，基础噪声条件 | `thm:main` | [`NewBasic.theorem_one`](Paper/NewBasic.lean#L82) · [`ArxivResults.complete`](Paper/ArxivResults.lean#L35) · [`CoreReview.main_results`](Paper/CoreReview.lean#L42) |
| main 244–246 | 定理 2，固定误差与全区间构造 | `thm:main2` | [`NewSampler.fixed`](Paper/NewSampler.lean#L84) · [`NewSampler.fixed_direct`](Paper/NewSamplerCost.lean#L34) · [`NewLogScale.uniform_sufficient_iff`](Paper/NewLogScale.lean#L145) · [`UniformAccuracy.theorem_two`](Paper/UniformAccuracy.lean#L66) · [`ReleaseUniform.theorem_two`](Paper/ReleaseUniform.lean#L80) · [`ArxivResults.complete`](Paper/ArxivResults.lean#L35) · [`CoreReview.main_results`](Paper/CoreReview.lean#L42) |
| main 331–333 | 推论 1，固定丢失数的边缘采样及置信度 | `cor:fixed` | [`NewFixed.confidence`](Paper/NewFixedConfidence.lean#L132) |
| main 345–347 | 推论 2，固定单比特读出信道 | `cor:readout` | [`NewChannel.corollary`](Paper/NewChannelLimit.lean#L120) |
| main 355–357 | 推论 3，对角观测量估计 | `cor:diagonal` | [`NewObservable.joint`](Paper/NewObservable.lean#L149) |
| SM 124–137 | S1，保留位与回填后的两条误差界 | `sm:thm:retained` | [`NewBounds.joint`](Paper/NewBounds.lean#L85) · [`NewBounds.shared`](Paper/NewBounds.lean#L94) · [`NewBasic.theorem_one`](Paper/NewBasic.lean#L82) · [`NewSampler.uniform`](Paper/NewSampler.lean#L72) · [`ArxivResults.complete`](Paper/ArxivResults.lean#L35) · [`CoreReview.both_bounds`](Paper/CoreReview.lean#L117) |
| SM 471–473 | S3，物理记录的分量交换 | `sm:exchange` | [`ArxivLocalInterface.measurement_exchange`](Paper/ArxivLocalInterfaceExchange.lean#L74) |
| SM 507–514 | S3，单矩形局部抑制 | `sm:local` | [`ReviewS8squareCyclic.fourth_root_family`](Paper/ReviewS8squareCyclic.lean#L27) |
| SM 568–575 | S3，末端电路与外部记录 | `aux:local-cut` | [`ReviewSlideCyclic.terminal_disintegration`](Paper/ReviewSlideCyclicCut.lean#L155) |
| SM 727–729 | S3，输入端的支撑限制 | `aux:local-pauli` | [`ReviewSlideCyclic.Setup.restricted_comparison`](Paper/ReviewSlideCyclicInput.lean#L76) |
| SM 802–808 | S3，增长区域的碰撞估计 | `aux:local-mass` | [`ReviewSlideCyclic.Setup.midpoint`](Paper/ReviewSlideCyclicPath.lean#L58) |
| SM 951–956 | S3，受限历史的总权重 | `aux:local-cost` | [`ArxivLocalInterface.constrained_mass`](Paper/ArxivLocalInterfaceHistory.lean#L117) |
| SM 1106–1112 | S3，缺陷块联合估计 | `sm:defect` | [`ArxivDefect.fourth_root_joint`](Paper/ArxivDefect.lean#L55) |
| SM 1119–1121 | S3，缺陷处的矩形选取 | `aux:defect-rectangle` | [`ArxivBox.auxiliary`](Paper/ArxivBoxPhysical.lean#L82) |
| SM 1194–1200 | S3，联合模式的代价 | `aux:defect-pattern` | [`ArxivPattern.joint_pattern`](Paper/ArxivPatternBase.lean#L61) |
| SM 1267–1272 | S3，平面分离与双点比较 | `sm:planar` | [`ArxivPlanar.planar_pair`](Paper/ArxivPlanar.lean#L83) |
| SM 1294–1296 | S3，边界路径 | `aux:path-boundary` | [`ArxivPlanar.path_boundary`](Paper/ArxivPlanar.lean#L26) |
| SM 1542–1551 | S4，已有损失下的单比特比较 | `sm:one-loss` | [`RoutePrior.uniform_product_loss`](Paper/RoutePriorConditioning.lean#L103) · [`CoreReview.single_qubit`](Paper/CoreReview.lean#L197) |
| SM 1828–1835 | S5，单比特信道与读出效应 | `sm:thm:channel` | [`NewChannel.readout`](Paper/NewChannel.lean#L70) |
| SM 1865–1871 | S6，固定丢失数的均匀抽取 | `sm:cor:fixed` | [`NewFixed.sampling`](Paper/NewFixed.lean#L153) |
| SM 1938–1947 | S7，给定乘积基的采样和估计 | `sm:obsprop` | [`NewObservable.physical`](Paper/NewObservablePhysical.lean#L92) · [`NewObservable.joint`](Paper/NewObservable.lean#L149) |
| SM 2104–2119 | S8，全连接随机匹配系综 | `sm:uniformprop` | [`NewUniform.proposition`](Paper/NewUniform.lean#L28) |
| SM 2257–2259 | S9，充分深度 550 个匹配层 | `sm:depth-prop` | [`LiteralScale.uniform_scale`](Paper/LiteralScale.lean#L73) · [`NewDepth.ending_scale`](Paper/NewDepth.lean#L131) · [`NewBounds.joint`](Paper/NewBounds.lean#L85) |

### 证明路线与侧条件

- **S2** 的[指定宽度版本](Paper/NewCostPhysical.lean#L40)直接接收整数宽度和精度。强误差界、全历史切换、保留位及回填输出费用都可单独查看。[保留位费用](Paper/ReleaseCostStrip.lean#L183)同时给出字长、舍入误差及逐随机带成本。[实际读取与筛选](Paper/ReleaseReaderCharge.lean#L205)和[掩码比较](Paper/ReleaseMaskCharge.lean#L198)分别接回程序的计数器。
- **S3–S4** 的[第四根尺度证明](ARXIV_S3.md)、[单比特比较](Paper/CoreReview.lean#L197)、[逐行误差求和](Paper/NewBandRetained.lean#L87)和[带权子集和](Paper/NewBandSharp.lean#L93)分别保留各自前提。[固定正概率窗口的单点界](Paper/ReleaseRowsSweep.lean#L202)分别从 S3 的渐近结果和 S9 的 550 门槛推出。
- **S5–S7** 分别保留读出信道独立于电路、给定损失数的抽样模型、测量基与观测量输入模型等条件。[一般乘积信道](Paper/ReleaseCorollaryObservable.lean#L120)可随位置变化，[非保幺信道的逆幂精度](Paper/ReleaseCorollaryCost.lean#L95)另有统一结论。
- **S8** 使用全连接的独立均匀完美匹配，偶数 $n\ge2$，Haar $\mathrm U(4)$ 门。[条件均匀性](Paper/ReleaseUniformityHistory.lean#L98)对每个可行揭示历史证明。此处的均匀采样结论有自己的对数深度和噪声条件。
- **S9** 通过[壳层穿越](Paper/NewShell.lean#L69)、[首区间缩放](Paper/NewContour.lean#L99)和[显式分组路线](Paper/NewDepth.lean#L114)得到充分深度 550，单位为一次匹配层。它给出数学上的充分条件，常数的实际大小仍影响可运行规模。
- **S10–S11** 中可推导的数值关系、反例和条件界与实验记录分列。硬件采集、外部文献和优先权没有获得 Lean 认证。[删门反例](Paper/ReleasePatchDeletion.lean#L120)与 [152 点的同时置信界](Paper/ReleaseCliffordGrid.lean#L173)可独立检查。中心行与所有内部行最大切宽的差异见[资源例子](Paper/NewResourcesOrder.lean#L200)。[26 个插值点](Paper/ReleaseRectangularDomain.lean#L83)中有 4 个超出原文给的尺寸条件。用[更弱的行对条件](Paper/ReleaseRectangularCost.lean#L30)仍可证明给出的平均切宽。[所有目标位置的两个反例](Paper/ReleaseRectangularPositions.lean#L72)说明该模型无法给出统一的成本下界。

## 索引、复核与持续集成

[路径核对](RELEASE.md#复核依赖路径)可以逐一跟踪证明正文中的引用。[离线网页生成器](RELEASE.md#重新生成离线网页)会用当前提交的文件交叉核对源码、两份索引和跳转位置。

[逐段表](audit/ArxivFull.tsv) 将正文 652 行和补充材料 3,199 行划分为 915 个无重叠、无遗漏的区间。每行按制表符分为来源、始行、末行、分类、标题、定理名、备注。`checked` 728 段有证明对应，`derived` 7 段按限定或修正后的陈述推导，`empirical` 55 段属于实验，`external` 10 段涉及外部结果，`context` 115 段是背景、注释或排版。分类由人解释，Lean 检查精确定义下的命题。`open` 为零仅表示索引中没有未分类的待办。

从 `lean/` 运行。只有映射和链接检查需要可选的 Overleaf 导出路径。未传路径时，只检查仓库中存储的索引或快照。文稿版本由 [SHA-256 摘要](ARXIV_S3.md#版本校验) 和 [图件清单](audit/ArxivLinks.json) 锁定。

```sh
python3 -B arxiv_full.py --map-only
python3 -B arxiv_full.py --map-only --arxiv-source /path/to/overleaf.zip
python3 -B arxiv_links.py --arxiv-source /path/to/overleaf.zip
python3 -B ci_plan.py --lint-only
```

[链接检查器](arxiv_links.py) 记录 5 个指向已注释图 4 的引用及 1 处陈旧 PDF 标题。`--strict` 会对这些已知问题也返回非零。若收到新导出稿，先比较两份 TeX 和图件，再复核行号、标签、证明引用及修订项。仅替换摘要会丢失版本核对的意义。

如果已有与源码一致的 Lean 对象，可运行以下局部检查。首次准备本地对象可以用 `lake build Paper Unconditional`。导出 JSON 和 JSONL 的目标路径应尚不存在。

```sh
lake env lean -j1 -DwarningAsError=true audit/Contracts.lean
lake env lean -j1 -DwarningAsError=true audit/ArxivStatements.lean
lake env lean -j1 -DwarningAsError=true --run audit/ReleaseSmoke.lean
lake env lean -j1 -DwarningAsError=true --run audit/DepthCheck.lean
lake env lean -j1 -DwarningAsError=true --run audit/Replay.lean arxiv-only
lake env python3 -B arxiv_full.py --json map.json --arxiv-source /path/to/overleaf.zip
lake env python3 -B arxiv_full_review.py --jsonl review.jsonl --arxiv-source /path/to/overleaf.zip
```

`arxiv-only` 检查核心复核及本轮扩展的安全声明、传递公理、旧接口依赖及 103 组证明依赖。此命令依赖已有编译对象，不能识别所有未编译的源码变动。`arxiv_full.py` 将 3,820 个不同的定理名解析到声明位置，核对 23 个命题环境、12 个显式证明块以及 S1–S11 的顺序。逐段对应不自动推出自然语言与形式命题的语义等价。

**离线与 AI 审查** 可直接在保存的 JSONL 上按原文标签、显式证明块、行号、Lean 名或源文件查询。查询只需 Python 标准库和 [查询脚本](arxiv_full_review.py)。索引含定理类型、Lean 片段和能定位的直接项目依赖。第二版索引内含 4,473 个定义片段。用 `--expand-types` 递归查看陈述用到的项目定义，用 `--definition` 单独核对一个定义。导出省略完整 TeX、外部库及部分生成的辅助声明。末尾校验和用于发现截断或损坏。

```sh
python3 -B arxiv_full_review.py --index review.jsonl --label thm:main2 --compact
python3 -B arxiv_full_review.py --index review.jsonl --proof aux:defect-pattern --compact
python3 -B arxiv_full_review.py --index review.jsonl --line SM:1542
python3 -B arxiv_full_review.py --index review.jsonl --theorem Paper.ReleaseEncoding.complete --expand-types
python3 -B arxiv_full_review.py --index review.jsonl --definition Paper.ReleaseEncoding.Sampling
python3 -B arxiv_full_review.py --index review.jsonl --file Paper/UniformAccuracy.lean --lean-line 66
```

[GitHub Actions](../.github/workflows/lean.yml) 默认进行源码、表格和回归检查，并按变更选择最多 64 个项目模块，计入它们所需的项目依赖。步骤摘要列出延后的范围。若需要全量发布审计，手动勾选 `full_audit`，或在本地运行 `lake env python3 -B verify_paper.py -j 2 --arxiv-source /path/to/overleaf.zip`。该命令会从空目录重建项目并执行内核重放。历史日志及默认 CI 结果的适用范围各自独立。
