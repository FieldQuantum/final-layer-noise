# arXiv 稿的 Lean 发布核对表

本页对应 2026 年 12 月 31 日 21:42 UTC 从 Overleaf 导出的 `main_arXiv_version.tex` 与 `SM_arXiv_version.tex`。[文件摘要](ARXIV_S3.md#版本校验)固定原文及图 1，仓库 `paper/` 保留协作者 V2 稿。引用时请附 Git 提交号及核验记录中的两项 SHA-256。

**主要入口**　[`Paper.ReleaseEncoding.complete`](Paper/ReleaseSampling.lean#L103) 同时给出两个采样速率、三条推论、强弱误差界与有限输入扩展。核对精度、随机性和费用时，展开 [`Sampling`](Paper/ReleaseSampling.lean#L34) 和 [`Results`](Paper/ArxivResults.lean#L16)。完整的 23 个命题见[逐项对照](ARXIV.md#原稿-23-个命题环境)，7 段需限定的推导见[修订说明](ARXIV_ERRATA.md)。

本次相对于五分支合并点 `2093003` 新增 51 个 `Paper.Release*` 模块，共 6,559 行，其中 250 行以 `theorem ` 开头。四个项目库合计 1,746 个 Lean 文件、284,433 行，含注释和空行。核验脚本及 `audit/` 下的独立样例另计。

## 如何核对两条主定理

固定深度 $d\ge550$，先选只依赖该深度的常数，再选输入费用参数、问题规模和精度。格点数 $n=L^2$，开边界，初态 $|0^n\rangle$，四个匹配按给定的固定顺序循环，各次双比特门独立服从 Haar $\mathrm{SU}(4)$。末层每位以概率 $\gamma$ 被替换为公平位，等价翻转概率为 $\gamma/2$。

1. [精确的两条窗口界](Paper/NewBounds.lean#L85)同时给出保留边缘和回填混合。强界为 $C_d(n e^{-c_d w}+e^{-c_d n\gamma})$，条件为 $1\leq w\leq L/4$。在给定电路和掩码下先比较保留分布，回填后比较对掩码混合得到的输出分布。证明确保相应平均 TV 有界。
2. [给定宽度下的位复杂度](Paper/ReleaseCostStrip.lean#L183)涵盖位宽、舍入、读数、扫描和随机位。[直接算法](Paper/NewSampler.lean#L72)对 $n\gamma\ge Z_d\log(2/\varepsilon)$ 给出平均 TV 至多 $\varepsilon$，也处理定理 1 的基本速率。固定 $0<\varepsilon<1$ 可直接改写为 $\log(1/\varepsilon)$，换算系数依赖精度。见[直接换算的边界](Paper/NewLogScale.lean#L142)。
3. [全精度区间的额外构造](Paper/ReleaseUniform.lean#L80)对 $0<\varepsilon\le1$ 先选统一系数 $R_d$，充分条件为 $n\gamma\ge R_d\log(1/\varepsilon)$。高容差时增加前缀判断、一个公平选择位和辅助掩码。若正文只使用直接算法，应保留第 2 步的量词。
4. [摘要中的两个极限](Paper/ReleaseAbstract.lean#L116)共用程序。对固定 $a>0$，取 $\varepsilon=n^{-a}$ 和 $\gamma=c\log n/n$，最终通过给定充分条件当且仅当 $c>Z_d a$。这个[等价](Paper/ReleaseRates.lean#L126)只判定充分条件本身。固定精度时，按阈值取 $\gamma=Z_d\log(2/\varepsilon)/n$ 可得到常数期望替换数。提高实际噪声率会增加期望替换数。
5. [`prepare`](Paper/ReleasePlan.lean#L74) 从精度的有限二进制前缀生成运行参数。[`sample`](Paper/ReleaseSampling.lean#L27) 接收这些参数、两张有符号整数表、选择位和三条随机带。允许二进制精度的两种表示。固定电路后，对随机带取等概率输出律，再与真实噪声分布计算 TV，最后对电路积分。由均值还得到 $\Pr_U[\mathrm{TV}>t]\le\varepsilon/t$，$t>0$。此界允许个别电路误差较大。

## 输入和费用的边界

- 按 SM 112，门、噪声和局域效应可在多项式时间内按位数请求近似。对门取平均时还要求应答随电路可测。[编码存在性](Paper/ReleaseEncoding.lean#L64)证明有合法可测应答，计算这些应答的成本属于输入模型。这里没有从空输入计算任意 Haar 实数所有位的假设。
- [每个输入位都已计费](Paper/ReleaseInputCharge.lean#L89)。[计费恒等式](Paper/ReleaseInputCharge.lean#L133)分开预编码数据和取得应答的附加费用。同一输入和随机带上的输出不随收费参数变化。[逐带预算](Paper/ReleaseInputCharge.lean#L146)对任意 $\gamma\in[0,1]$ 有效。在达到精度条件时，[前缀、表与随机带的总位数](Paper/ReleaseLayout.lean#L63)还满足 $O_d(n^2)$ 界。此处只计算输入和随机位，未给出峰值内存界。
- Methods 617–631 的[实数上取整版](Paper/NewCostPhysical.lean#L40)以给定宽度和精度整数为参数。[有限前缀程序](Paper/OperationalBinary.lean#L68)从二进制输入得到 $1\le\varepsilon M$ 与 $M\le2/\varepsilon$，并计算一个经证明充分的整数窗口上界。两种窗口可能不同。
- [列收缩的逐位读取](Paper/ReleaseReaderCharge.lean#L205)把两份历史、闲置端点、门输入与输出、筛选中被拒绝的项及索引循环接到同一查询预算。程序在每个记录的两个候选位值上给出确切的整数分子。单价采用索引 RAM 的位操作计数约定，地址、字读写、循环和启动操作依照模型计费。见[地址和字宽](Paper/TensorCostCertificate.lean#L32)。
- [模型计入的掩码和回填比较次数](Paper/ReleaseMaskCharge.lean#L44)分别为 $n$ 和 $|S|$。旗标使用严格小于，回填使用小于等于。[三次扫描的费用](Paper/ReleaseMaskCharge.lean#L198)按二进制比较器返回的费用逐次求和，仍受同一多项式约束。实际墙钟时间、编译器栈和硬件资源取决于执行环境。

## 分章节查证

| 稿件 | 直接核对的数学内容 |
| --- | --- |
| Methods，正文 452–470 | [逐分支公式](Paper/ReleaseMethodsReveal.lean#L33)用正质量分母。[加权恒等式](Paper/ReleaseMethodsReveal.lean#L104)覆盖零质量记录。[恒等电路](Paper/ReleaseMethodsReveal.lean#L118)说明仅有旧记录为正仍不够。 |
| S3 | [11 个命题的独立索引](ARXIV_S3.md)按支撑并集判断稀疏性。[联合缺陷估计](Paper/ArxivDefect.lean#L55)在同一电路的两个副本上工作。[谱重数](Paper/ReleasePauliSpectrum.lean#L47)从独立证明的酉共轭轨道推出，非恒等 Pauli 对的特征多项式为 $(X-1)^2(X+1)^2$。 |
| S3、S4、S9 | [成功行条件分布](Paper/ReleaseRowsMoments.lean#L36)和截断矩覆盖整个扫描。[双边均值估计](Paper/ReleaseRowsMoments.lean#L57)要求下半区目标、$16D\le L$、$4w\le L$ 和正概率条件事件。[首行均值为零](Paper/ReleaseRowsMoments.lean#L73)。[S3 渐近深度](Paper/ReleaseRowsSweep.lean#L202)与 [S9 的 550 个匹配层](Paper/ReleaseRowsSweep.lean#L248)分别推出[相同形式的窗口条件界](Paper/ReleaseRowsSweep.lean#L144)。 |
| S5–S7 | [固定大小掩码](Paper/NewFixedConfidence.lean#L131)的置信度针对电路与独立均匀掩码的联合抽样。[乘积信道](Paper/ReleaseCorollaryObservable.lean#L120)允许站点不同，信道及测量基独立于电路，局部效应和函数值按需近似。把采样误差取为 $\varepsilon/3$ 并放大充分常数，得到平均绝对误差至多 $\varepsilon$。[固定非保幺信道](Paper/ReleaseCorollaryCost.lean#L95)满足 $\Phi(I)\ne I$。 |
| S8 | [已揭示边下的条件均匀性](Paper/ReleaseUniformityHistory.lean#L98)用于独立均匀完美匹配与 Haar $\mathrm U(4)$。[渐近判据](Paper/NewUniform.lean#L141)在偶数规模和充分大的对数深度系数下要求 $n\gamma\to\infty$。该模型和方格模型有各自的输入分布。 |
| S9 | [显式深度](Paper/NewDepth.lean#L114)按一次匹配计一层。[数值证书](Paper/RouteS11NumbersTable.lean#L96)给出十行分段参数及余量。不能据此断言更小深度无效。 |
| S10 | [删门反例](Paper/ReleasePatchDeletion.lean#L120)区分分块 XEB 和完整分布。硬件观测、模拟曲线、设备校准和软件性能依赖实证资料。 |
| S11 | [26 个插值点](Paper/ReleaseRectangularDomain.lean#L83)中有 4 个越出原尺寸条件。[代表行公式](Paper/ReleaseRectangularCost.lean#L94)仍覆盖这 26 点及误差棒。[两个有限矩形例子](Paper/ReleaseRectangularPositions.lean#L72)表明几何平均估计对所有位置求和没有统一的上下界。[152 点联合置信界](Paper/ReleaseCliffordGrid.lean#L173)假定解码器正确及各点内独立同分布，允许点间相关。 |

## 如何解释覆盖率

[逐段表](audit/ArxivFull.tsv)将正文 652 行与补充材料 3,199 行连续分成 915 段。23 个带标签的命题环境和 12 个显式证明块均能查到对应声明。34 个主要入口的[独立类型样例](audit/ArxivStatements.lean)把期望的类型直接写在证明之外。另有 [198 个展开定义及边界样例](audit/Contracts.lean)与 [251 组依赖检查](audit/Replay.lean)。全稿索引引用 3,820 个不同的 Lean 定理。独立 S3 索引收录 939 个定理，两者有重叠。

| 类型 | 段数 | 读法 |
| --- | ---: | --- |
| `checked` | 728 | 已对应到一个或多个 Lean 声明。检查每条声明的前提、结论和所用模型。 |
| `derived` | 7 | 按修正或加条件后的命题核对。见正文 185、241、379–380、381–383、452–470 和 SM 227–228、3101。 |
| `empirical` | 55 | 包含实测、拟合或外推。部分算术可由给定记录严格推出。 |
| `external` | 10 | 涉及外部成果、实验或优先权。 |
| `context` | 115 | 记号、标题、注释、排版和其它背景。 |
| `open` | 0 | 表中没有未分类的待办。 |

**发布前需人工确认。** Lean 内核验证形式命题，原文和命题的对应由人解释。原文中 2,000 比特整串采样的说法缺少相应运行记录。存档给出最高 2,304 比特的单站点计时与整串估计。另有三条模拟拟合曲线的原始表未找到。分块 XEB 的吻合不能替代总体 TV 证明。当前导出稿启用了 16 处作者批注，另有 5 处指向已注释图件的引用和 1 处 PDF 元数据题名不一致。[逐条说明](ARXIV_ERRATA.md#实验口径与发布引用)列出修改建议。

## 如何复现

使用仓库锁定的 Lean 4.19.0 和依赖。在 `lean/` 执行下列命令。未取得私有导出稿时省略 `--arxiv-source` 和紧随的路径，仍可验证仓库内的声明、索引结构和已锁定摘要。

```sh
lake exe cache get
python3 -B ci_plan.py --lint-only
python3 -B arxiv_links.py --arxiv-source /path/to/overleaf.zip
lake build Paper.DepthNumbers
lake env python3 -B -m unittest discover -v
lake env python3 -B verify_paper.py -j 3 --arxiv-source /path/to/overleaf.zip
```

[联合核验](verify.py)从空项目对象目录重建，依赖使用锁定版本缓存。任何项目警告都视为错误。程序核对声明、公理清单、原文位置、类型和样例，再[重放](audit/Replay.lean)安全声明。允许的传递公理只有 `propext`、`Classical.choice`、`Quot.sound`。全量结果以[本次核验记录](audit/Release-replay.txt)为准。默认 GitHub CI 的冷编译有数量上限。

**可执行样例。** [逐位采样测试](audit/ReleaseSmoke.lean)直接运行有限位程序。原始解释器在深层测试中会因大字长递归触及栈限制。[等价实现](Paper/ReleaseEvaluation.lean#L89)保留输出和计费值。[整数参考程序](Paper/ReleaseReference.lean#L89)对每组合法输入和每条带只比较输出，省去费用计数。[精确约分](Paper/ReleaseScale.lean#L74)、[带符号的二分舍入](Paper/ReleaseHalf.lean#L17)和[零项跳过](Paper/ReleaseSparse.lean#L90)均有独立证明。参考程序仍枚举位串，无法用它的测试耗时证明多项式复杂度。

[四站点测试](audit/DepthCheck.lean)包括 8 种分支选择、两种相消情形各 16 种掩码、550 层下的全替换和全部保留。输入包含 [恒等与双翻转](Paper/ReleaseExamples.lean#L96)和 [Hadamard 对](Paper/ReleaseInterference.lean#L121)，后者使用 $\gamma=1/2$ 并核对阈值两侧。样例参数固定用于回归，主定理的深度相关常数以存在量词给出。运行样例时自行指定参数，本项目没有从深度自动算出全部充分常数的工具。对照 `lake build Paper Unconditional` 生成的本地对象，可以单独运行这些检查。

```sh
lake env lean -j1 -DwarningAsError=true --run audit/ReleaseSmoke.lean unmasked
lake env lean -j1 -DwarningAsError=true --run audit/DepthCheck.lean
lake env lean -j1 -DwarningAsError=true --run audit/Replay.lean arxiv-only
```

## 给人工和 AI 审查者

从原稿标签开始，查看形式陈述，展开其中的定义，最后核对依赖和反例。按行查询时同时阅读 `status`、`note` 和 Lean 假设。导出内容包含类型、证明源码及可定位的直接项目依赖。完整依赖闭包由 Lean 检查。新导出需要预先构建对象，已有 JSONL 时查询只需 Python 标准库。

```sh
lake env python3 -B arxiv_full_review.py --jsonl review.jsonl --arxiv-source /path/to/overleaf.zip
python3 -B arxiv_full_review.py --index review.jsonl --label thm:main2 --compact
python3 -B arxiv_full_review.py --index review.jsonl --proof aux:defect-pattern --compact
python3 -B arxiv_full_review.py --index review.jsonl --theorem Paper.ReleaseEncoding.complete --expand-types
python3 -B arxiv_full_review.py --index review.jsonl --definition Paper.ReleaseEncoding.Sampling
python3 -B arxiv_full_review.py --index review.jsonl --line SM:3155 --compact
```

### 复核依赖路径

[路径查询](proof_paths.py)从 Lean 内核环境中读取每个项目声明，保留没有源行号的私有声明和自动生成的辅助证明。下列命令从已有对象生成索引，并与本次重放日志核对。查询和比较日志只使用 Python 标准库。

```sh
lake env python3 -B proof_paths.py --export paths.jsonl.gz
python3 -B proof_paths.py --index paths.jsonl.gz --against audit/Release-replay.txt
python3 -B proof_paths.py --index paths.jsonl.gz --why Paper.ReleaseEncoding.complete Paper.NewDepth.uniform_scale
python3 -B proof_paths.py --index paths.jsonl.gz --why Paper.ReleaseRows.sweep Paper.ArxivDefect.fourth_root_hole
python3 -B proof_paths.py --index paths.jsonl.gz --why Paper.ReleaseRows.sweep_550 Paper.NewDepth.geometry
python3 -B proof_paths.py --index paths.jsonl.gz --routes > routes.jsonl
```

251 个起点共指定 1,261 对依赖。每对都能只沿证明项或定义正文中的常量引用找到路径，其中最长的最短路径有 15 步。默认查询沿这些引用前进，加入 `--types` 后还可沿类型和归纳构造子前进。每一步有名称、文件和可用的行号。图在进入外部库时停止。引用可能出现在隐式参数中，因而不能单凭有路径就断言某个引理在数学上不可替代。

**两条独立路线。** [S3 的充分大深度版本](Paper/ReleaseRowsSweep.lean#L202)通过缺陷块和局域估计接入 S4。[S9 的显式深度版本](Paper/ReleaseRowsSweep.lean#L248)用壳层估计接到相同的行扫描结论。统一采样定理的 550 层门槛经 [ArxivResults.complete](Paper/ArxivResults.lean#L35) 来自 [NewDepth.uniform_scale](Paper/NewDepth.lean#L114)。两个扫描定理可分别审查。掩码和列收缩的分项费用证明同样有各自的入口。

### 重新生成离线网页

[生成器](proof_index.py)读取上文导出的两个索引，交叉核对源码片段、声明种类、来源文件、直接引用和项目摘要。它使用[独立模板](audit/ProofIndex.template.html)，页面内嵌 Lean 类型、证明代码及依赖路径，不写入 Overleaf 原文。请在对应证明已提交的工作区运行，使用尚不存在的输出文件。

```sh
python3 -B proof_index.py --review review.jsonl --paths paths.jsonl.gz --output /tmp/ProofIndex.html
```

默认链接指向当前提交。按已发布页面中的证明提交号复现时，另传 `--revision` 和完整的 40 位提交号。选择页面中的“依赖路径”可在两条扫描证明、联合缺陷估计和主结果之间切换。每次更新原文或 Lean 后，请先重新验证并导出两个索引。
