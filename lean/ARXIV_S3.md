# arXiv 版 S3 的缺陷块证明

读联合缺陷界请从 [`Paper.ArxivDefect.fourth_root_joint`](Paper/ArxivDefect.lean#L55) 开始。与正文公式最接近的版本是 [`Paper.ArxivFigure.defect`](Paper/ArxivFigure.lean#L61)，它直接写出格点支撑、图 1a 的门序和取整后的网格条件。双点结论是 [`Paper.ArxivDefect.fourth_root_hole`](Paper/ArxivDefect.lean#L86)。

本分支以合作者的 V2 提交 `f0138848b8a60d20584194a777c43a4c976a2d41` 为基线。原有 [V2 索引](audit/Claims.tsv) 仍对应仓库里的 `paper/main.tex` 与 `paper/SM.tex`。新增 [arXiv 索引](audit/ArxivS3.tsv) 对应 [按文件摘要锁定的 Overleaf 导出稿](#版本校验)。两份索引的行号和证明对象各自独立。

## 结论和范围

设 $K=\lceil d^{1/4}\rceil$，$N=\max\{1,\lfloor L/(20dK)\rfloor\}$。考虑独立 Haar $\mathrm{SU}(4)$ 两比特门，四种匹配按固定顺序循环，测量基可任取。给定测量集 $M$、其中不同的端点 $i,j$ 和任意指定块集 $W$，在原稿使用单元格划分的 $N\ge2$ 情形，令 $c_{\rm def}=1/4608000$。对充分大的 $d$ 有

$$
\mathcal L\!\left(\prod_{v\in W}B_v\right)
\le 8\exp(-c_{\rm def}d|W|),\qquad
\mathbb E_U\sum_z\sqrt{|D_W(z)|}
=\tfrac14\mathcal L\!\left(\prod_{v\in W}B_v\right)
\le 2\exp(-c_{\rm def}d|W|).
$$

定理同时证明可积性。$W$ 无需非空或相互分离，未指定的块保持自由。一般形式只需未截断的网格数至少为 1。读者可以检查 [`Lcost`、`bitSum` 和归一化](Paper/RouteRectanglesTransfer.lean) 以及 [单元与格点的一致性](Paper/ArxivConsistency.lean)。

对 SM 式 (S8)，取固定的 $F$ 与端点不交，$P$ 是不接触 $F\cup\{i,j\}$ 的完整块的集合。各块位于不同的块行，或位于不同的块列。令 $m=|P|$，$R$ 为端点块的最大坐标距离，$\beta=(d/4608000-\log 2)/24$。自旋协方差和比特增量的上界分别为 $32A$ 和 $16A$，其中

$$
A=N^2\exp(-R\log 2)+\exp(-\beta m).
$$

[单块分支](Paper/ArxivPlanarHole.lean) 用协方差上界处理 $N=1$。它不需要在小格子上强行划分单元格。$R=0$、$m=0$ 和零概率记录也保留在证明中。

四次方根尺度使用 V2 的 [`Local.threshold`](Paper/CycleCircuitLocalRate.lean#L22)，即 $\max(16,\lceil\exp(10^6)\rceil)$。它仅给出一个充分阈值。SM 第 1501 行引用的深度 550 来自 arXiv 稿 S9（第 2255 行起）的另一套壳层估计。相同主题在 V2 仓库稿中编号为 S11。本次索引没有把 550 代入这里的缺陷界，也未据此认证 arXiv 全文。

## 逐步审查

| arXiv 源文件行号 | Lean 入口 | 要核对的细节 |
| --- | --- | --- |
| 正文 171–173，SM 98 | [ArxivFigure](Paper/ArxivFigure.lean) | 图 1a 按左上角从零编号读作 H0、H1、V1、V0。用置换交换最后两种匹配，并保留 V2 编号。图像解释需人工核对 |
| SM 323–402 | [ArxivReveal](Paper/ArxivReveal.lean) | 对每个位置按给定顺序逐位揭示，窗口与遗漏集合分开。舍入误差在真实前缀分布下平均 |
| SM 403–491 | [ArxivLocalInterfaceExchange](Paper/ArxivLocalInterfaceExchange.lean) | 从 Born 加权协方差转到行列式，在取绝对值前交换连通分量 |
| SM 492–1094 | [ArxivLocalInterface](Paper/ArxivLocalInterface.lean)、[轨迹权重](Paper/ArxivLocalInterfaceHistory.lean) | 复用 V2 的终端电路、Pauli 限制和碰撞估计。补全原稿的模三见证、八次计费和改进后的四次计费。路径指数可取 $1/2304$ 或 $1/1152$ |
| SM 1095–1115 | [ArxivBoundaryMark](Paper/ArxivBoundaryMark.lean)、[ArxivConsistency](Paper/ArxivConsistency.lean) | 两副本的并集按不同单元格计数。恰好达到百分之一算密集。混合邻域包含中心和角邻居，其中心可以为空 |
| SM 1116–1183 | [ArxivRectangle](Paper/ArxivRectangle.lean)、[ArxivBox.auxiliary](Paper/ArxivBoxPhysical.lean#L82) | 混合邻域取边相邻的两块。全稀疏时以固定顺序选起点和副本，半径取闭区间内最小的最优解。人工边界的角只计一次，物理边界不重复收费 |
| SM 1184–1222 | [ArxivPattern](Paper/ArxivPatternBase.lean)、[端点归一化](Paper/ArxivPatternEndpoints.lean) | 共用同一组随机门。四个端点切片给出概率归一化，再用 Cauchy–Schwarz 处理两个投影 |
| SM 1223–1252 | [ArxivPartition](Paper/ArxivPartition.lean)、[ArxivJoint](Paper/ArxivJoint.lean) | 模五选取至少 $|W|/25$ 个中心。先证明带符号的图案分解，再取绝对值。逐项核对 $4^{|V|}$ 种图案、$2^{|V|}$ 投影和 $|V|\le9K^2|W|$ |
| SM 1253–1336 | [ArxivPlanar](Paper/ArxivPlanar.lean) | 在开放边界下由四邻域搜索、八邻域搜索及对偶路径构造非空连通边界，得到长连通集或所有未读块的近邻事件 |
| SM 1337–1467 | [带符号容斥](Paper/ArxivPlanarDetailSigned.lean)、[分量删除](Paper/ArxivPlanarDetailComponents.lean)、[物理量估计](Paper/ArxivPlanarDetail.lean) | 保留交集修正，先消去无关分量，再进行形状计数和平均 |
| SM 1468–1501 | [ArxivLocalScale](Paper/ArxivLocalScale.lean)、[ArxivScales](Paper/ArxivScales.lean)、[enlarged](Paper/ArxivDefect.lean#L98) | 对 $K=\lfloor\delta\sqrt d\rfloor$，先固定 $0<\delta\le1/3$ 且 $9\delta^2\log8\le1/4608000$，再选充分大的深度。可取 $\delta=1/10000$ |

**SM 686 的谱重数。** [非恒等双比特 Pauli 的特征多项式](Paper/ReleasePauliSpectrum.lean#L47)为 $(X-1)^2(X+1)^2$。两个根的代数重数各为 2。这里先证明酉共轭轨道，再选取 $Z\otimes I$ 计算多项式。Haar 二阶矩的证明可独立核查。

**为何需要新证明。** 当 $K\ge11$ 且每块只占一个单元格时，所有块都是稀疏且被占用的缺陷块，但 V2 的暴露侧判据给出空集。[`differs_from_exposed`](Paper/ArxivConsistency.lean#L68) 在实际格点子集上给出了该例。这解释了为什么保留两套入口。[重放器](audit/Replay.lean) 对新的主要结论检查实际依赖，防止旧缺陷谓词或旧联合界混入证明。通用几何、归一化和局部抑制定理仍可共用。

**局部抑制的两条证明。** [单副本估计](Paper/ArxivPatternRemainder.lean#L89) 直接复用 V2 的 `ReviewSlideCyclic.Setup.product_le`。同时，[`ArxivLocalInterface.family`](Paper/ArxivLocalInterface.lean#L58) 按 arXiv 稿的计费方法独立推出同一上界。两条路径都保留同一外部平均。

**选择规则。** [稀疏矩形](Paper/ArxivRectangle.lean) 证明原文要求的起点、优先副本和最小半径选择。[联合估计](Paper/ArxivAssignment.lean) 只需每个保留中心存在满足代价与几何界的矩形。它优先使用有可行矩形的第一副本。最终分配允许使用另一组满足这些界的见证，不断言每次都返回此前构造的特定矩形。

## S3 基线核验记录

[全库内核重放日志](audit/ArxivS3-replay.txt) 对应 S3 基线提交 `725184d` 的 1,490 个 Lean 模块。共通过 35,433 个安全声明、121 组依赖检查，包含 27,198 个定理常量。重放只使用 `propext`、`Classical.choice` 和 `Quot.sound`。计数包含 V2、私有证明和自动生成的等式。

以下记录限于该基线。当前导出稿的 11 个 S3 引理及辅助引理均沿用上述证明。全库入口与核验范围见[发布审查指南](RELEASE.md)。

当时先在隔离目录从源码编译 1,448 个不变模块，再编译 41 个新增模块和根文件，核对源码指纹后重放。另一次从空目录开始的联合命令完成全库重编、陈述检查和采样测试，在重复重放时停止。S9 章节号与路径说明的校订未改变 Lean 文件、任何定理引用或对应行号。校订后的 52 项测试通过。

## 复现与机器索引

从仓库根目录进入 `lean/`。准备好锁定的 Lean 4.19.0 和 mathlib 依赖后，使用 Overleaf 的源文件导出包或解压目录。下面以本地的 `/path/to/overleaf.zip` 为例。

```sh
cd lean
lake exe cache get
lake env python3 -B verify_paper.py -j 3 --arxiv-source /path/to/overleaf.zip
```

这条命令在临时空目录编译项目，按错误处理警告，检查声明类型和依赖路径，最后执行内核重放。省略 `--arxiv-source` 时，核验器会明确输出 `map only`，仅检查 arXiv 索引及其定理引用。仓库内的 V2 稿件仍接受完整的原有检查。

若要在本机保留编译对象、运行测试或导出机器可读资料，可继续执行

```sh
lake build Paper
lake env python3 -B -m unittest -v test_verify test_manuscript test_arxiv_s3 test_depth test_empirical
lake env python3 -B arxiv_s3.py --arxiv-source /path/to/overleaf.zip --json s3-index.json
lake env python3 -B arxiv_review.py --arxiv-source /path/to/overleaf.zip --jsonl s3-proofs.jsonl
```

- [`arxiv_s3.py`](arxiv_s3.py) 校验 11 个引理环境的起止位置、标签及核心引用。索引涵盖 SM 第 323–1501 行、SM 第 98 行和正文第 171–173、447–554 行，共 1,291 行。247 条记录中有 222 条数学证明对应、24 条定义和说明、1 条文献比较。引用的 939 个不同定理包含 V2 复用的部分。
- [`arxiv_review.py`](arxiv_review.py) 每行导出一个定理，包括类型、证明源码、位置、原文对应段和项目中的直接依赖。文件名相对 `lean/`，行号从 1 开始且包含首尾。先按 `name` 搜索 `Paper.ArxivDefect.fourth_root_joint`，再沿 `other_proof_dependencies` 查看证明。若直接引用未列入这 939 个定理，可以到源码里查找。
- 直接依赖列表只显示有源码位置的项目声明。核验逻辑依赖要看 [Replay.lean](audit/Replay.lean#L626)。[6 个新增独立类型检查](audit/Contracts.lean#L1645) 将具体的测量、量词次序、几何假设和指数写在实现之外。
- 索引记录人工核对的原文与证明关系。行号连续和引用可解析可以机械检查。数学语义仍需审阅 Lean 的定义和前提。示意图颜色、图中示例数字及文献比较不计入数学证明。

## 版本校验

2026-12-31 21:42 UTC 核对的三份输入如下。正文第 282 行已切换为 `figures-main/Fig3.pdf`，图 3 及其余出版资源的摘要见[文件清单](audit/ArxivLinks.json)。导出文件留在本地，仓库中只记录摘要和定位信息。若输入变化，应先复核受影响的原文、Lean 陈述和索引，再更新锚点与摘要。

| Overleaf 文件 | SHA-256 |
| --- | --- |
| `main_arXiv_version.tex` | `bea925925316ba39c41d54ceb6636ee25ab223e385862742323ac96eb76943c8` |
| `SM_arXiv_version.tex` | `6cd28108915fd4b9005ea49dd2e11e02365feae9fe8cfe72f75c4e2966a372a0` |
| `assets-12-24/Fig1.png` | `2f7393094fec3ce557c9db1c1e5461582afff56819f07ee385572017d2dc5448` |
