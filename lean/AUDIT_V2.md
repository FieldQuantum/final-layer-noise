# 末层噪声论文的 Lean 形式化与修订

[论文版本 644fb7a](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/644fb7a46d149480a436ca58c72117fa4c8c2700) · [联合定理](Paper/ArticleComplete.lean) · [22 个原文命题的入口](Paper/README.md) · [五处原稿修订](ERRATA.md) · [逐段对应表](audit/Claims.tsv)

本分支基于 [39450cf](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/39450cf68cb57ef1d73a0e71b8cba61902b4b2ec)，沿用 644fb7a 的 `paper/` 目录。五处修改建议单独保存在 [ERRATA.md](ERRATA.md)。论文原文、补充材料和图件均未改动。分支同时保留了主分支上的 [Unconditional 独立推导](Unconditional/README.md)。

## 结论

[`Article.complete`](Paper/ArticleComplete.lean#L42) 将正文主定理和三个推论放在同一组深度常数下。其唯一显式数学前提为 $550\le d$，电路、精度、读出、误差和算法的适用条件都在结论的量词里。证明构造了物理电路所需的局部估计和分带比较，主定理入口无需读者再提供这些估计。

| 此前缺口 | 形式化结论 | 入口 |
| --- | --- | --- |
| 固定精度与常数损失 | 固定 $d,\varepsilon$ 后给出与 $n$ 无关的充分期望替换数，并构造满足平均误差的可测应答实例 | [`Article.constant_mean`](Paper/ArticleLoss.lean#L71) |
| 显式充分深度 | 对任意循环顺序和相位，所有固定 $d\ge550$ 均成立。深度单位是单个匹配层 | [`LiteralScale.uniform_scale`](Paper/LiteralScale.lean#L71) |
| 多项式位复杂度 | 同一程序的实际输出分布、平均 TV、输入精度、随机位数、逐条随机带的费用，包括读入二进制容差 | [`OperationalBinary.physical`](Paper/OperationalBinary.lean#L65) |
| 正文和 S1–S11 | 逐段标注 22 个定理、推论、命题和引理环境及其证明。五处按修订后的条件处理。数据、外部工作与背景另列 | [证明索引](Paper/README.md) |

**不能把原稿原封不动地标为全部正确。** 例如正文对数深度的宽泛读法有 Lean 反例。修订后的范围见 [ERRATA.md](ERRATA.md)。表格中的硬件读数、样本均值、测时以及外部文献的结论仍有各自的来源。给定数据后推出的概率恒等式、舍入区间和资源计算可由 Lean 检查。

## 1. 主结果的条件和量词

令 $n=L^2$，$L\ge1$。开边界方格上的初态为全零态，水平与垂直两种方向各有两种奇偶匹配。任意连续四层恰好使用四个匹配各一次，顺序和起始相位可以任取，双比特门独立地按 $\mathrm{SU}(4)$ Haar 分布抽取。末层各站点独立地以概率 $\gamma\in[0,1]$ 被替换成公平位。这个参数在二元对称读出中对应翻转率 $\gamma/2$。

对每个固定 $d\ge550$，先选取 $C_d\ge1,c_d>0$ 和窗口、损失常数，再量化匹配顺序、相位、尺寸与噪声率。令 $S$ 是丢失位的集合，$T$ 是补集。$p_{U,T}$ 是理想边缘，$q_{U,T,w}$ 用前 $w$ 行和本行已知前缀作条件，$Q_U^{(w)}$ 是混合掩码并回填后的分布。对 $1\le w\le L/4$，精度取整前有

$$
\begin{aligned}
\mathbb E_{U,S}\operatorname{TV}(p_{U,T},q_{U,T,w})
&\le C_d\bigl(n e^{-c_dw}+e^{-c_dn\gamma}\bigr),\\
\mathbb E_U\operatorname{TV}(P_{U,\gamma},Q_U^{(w)})
&\le C_d\bigl(n e^{-c_dw}+e^{-c_dn\gamma}\bigr).
\end{aligned}
$$

先在同一条电路上计算 TV，再取期望。只在窗口截断项前出现 $n$，这一点决定了固定精度下的损失预算。见 [平均误差的两条界](Paper/ArticleComplete.lean#L35)、[统一常数的构造](Paper/LiteralScale.lean#L43) 和 [按原文选宽的平均误差](Paper/ArticleWindowIntegrals.lean#L67)。

对 $0<\varepsilon\le1$ 取

$$
w_*=\left\lceil c_d^{-1}\log(4C_dn/\varepsilon)\right\rceil,\qquad
n\gamma\ge c_d^{-1}\log(4C_d/\varepsilon).
$$

若 $w_*>L/4$，用全历史。其余情况下两个指数项各至多占 $\varepsilon/4$，数值近似再占至多 $\varepsilon/2$。全历史分支消除了窗口截断误差，也有有限精度预算。

- **固定精度。** 可取 $a=Z_d\log(2/\varepsilon)$，对 $n\ge a$ 令 $\gamma=a/n$。证明给出 $\mathbb E|S|=a$、$\gamma\to0$ 和实际有限精度输出的平均 TV 保证。该常数可能很大，结论不保证任意小常数或指定的一位损失足够。
- **逆多项式精度。** 对固定 $\alpha>0$，$\varepsilon=n^{-\alpha}$，[`Article.inverse_accuracy`](Paper/ArticleLoss.lean#L84) 给出充分的对数损失预算。率前系数可依赖 $d,\alpha$。
- **指定损失数。** 对独立于门、均匀选取的 $k$ 元损失集合，[`CyclePrecision.fixed_article`](Paper/CyclePrecisionFixedThreshold.lean#L32) 给出平均误差与高概率版本。若 $a,b>0$ 固定，充分大的 $k\ge C_{d,a,b}\log n$ 使 TV 至多为 $n^{-a}$ 的概率至少为 $1-n^{-b}$。概率对门和掩码取。[`OperationalRates.actual_success`](Paper/OperationalRates.lean#L129) 处理实际程序。任意指定位置的最坏情形保证不在结论中。
- **一般信道和观测量。** [`Article.readout`](Paper/ArticleServices.lean#L26) 使用局部二元效应的有效替换率。[`Article.product_basis`](Paper/ArticleServices.lean#L146) 与 [`OperationalRates.product_binary`](Paper/OperationalRates.lean#L80) 要求测量基固定且独立于电路，特征值在 $[-1,1]$ 并能按模型求值。估计误差对 Haar 门和算法随机性取平均。

## 2. 证明怎样从物理线路接到采样器

1. S3 中的局部矩形估计、平面分离和角点统计有独立的渐近证明。[`RouteRectangles.fourth_root_program`](Paper/RouteRectangles.lean#L60) 与 [`RouteRectangles.enlarged_program`](Paper/RouteRectangles.lean#L67) 使用各自的大深度条件。数值 $550$ 走 S11 的另一条证明。
2. S11 先构造适配最后一层的网格和壳层，处理共同零记录及边界，按轨迹权重控制单副本。见 [`LiteralPeriods.record_common_zero`](Paper/LiteralPeriods.lean#L25)、[`RouteContour.record_pressure`](Paper/RouteContourPhysical.lean#L88)、[`LiteralPrice.one_copy`](Paper/LiteralPrice.lean#L68)。再由 [`LiteralSigned.joint_of_oneCopy`](Paper/LiteralSigned.lean#L49) 处理带符号的双副本展开。
3. 有限计数和分析误差都被纳入证明。[`DepthProof.Precision.finite_exact`](Paper/DepthProofReproduction.lean#L30) 把有限算法接到有理数证书。[`DepthProof.ExactSchedule.analytic_minimum`](Paper/RouteS11NumbersTable.lean#L136) 给出表内唯一最小余量在 $\tau=448$，并证明 $0.0900647935<m<0.0900647945$。这是表内余量的最小值，未求能使整个定理成立的最小深度。[深度 550 的几何参数](Paper/DepthGeometryExamples.lean#L177) 给出块尺度 $S_*=243\,936\,000$。较小尺寸可以增大前置常数统一覆盖，因而该阈值不能用来保证实验尺寸上的实际速度。
4. 两种分带比较依次处理物理行顺序、首个损失和未读区域。见 [`RouteReveal.physical_order`](Paper/RouteRevealSelection.lean#L56)、[`RoutePrior.induction_on_first`](Paper/RoutePriorInduction.lean#L126) 和 [`LiteralScale.mask_bound`](Paper/LiteralScaleMask.lean#L46)。最后统一小格子和大格子的常数。
5. [`OperationalWitness.column`](Paper/OperationalWitnessColumn.lean#L24) 构造具有严格正协方差、上界又严格小于 1 的物理例子。[`OperationalReplies.common`](Paper/OperationalReplies.lean#L46) 给出相容的可测应答。[`OperationalWitness.damping_pair`](Paper/OperationalWitnessServices.lean#L81) 处理实际读出实例。历史库中不可实例化的接口保留作反例，逻辑依赖检查禁止当前结果借用这些接口。

## 3. 计算模型

定理使用 S1 的输入访问约定。对每个精度请求 $p$，门的实部、虚部及所需局部概率可以给出经过认证的二进制近似，服务时间和完整回复长度受 $T(n+p+1)^j$ 控制。对于普通 Haar 期望，选择回复的规则可测。给定这样的输入，程序会计入读入、转换、存储索引、整数运算、列收缩、随机位和输出抽样的费用。[`OperationalCost.laws`](Paper/OperationalCostResult.lean#L21) 证明直接循环与数学分布一致。

输入二进制容差时，令 $r$ 为小数点后首个 1 的位置，$M=2^r$。[`AccuracyInput.budget`](Paper/AccuracyScan.lean#L85) 得到 $1\le\varepsilon M\le2$，对二进制有两种表示的数也成立。取 $s=1+\lfloor\log_2(nM)\rfloor$，用固定整数 $K_d$ 形成候选宽度 $K_ds$，超过 $L/4$ 就回退到 $L$。这样无需计算精确的实数对数。若给定论文中的整数宽度，则还可以使用 [`RouteCostModel.physical`](Paper/RouteCostModelSampling.lean#L31)。

在上述损失条件下，直接循环实际使用的宽度 $w\le 4K_d(2+\log_2(n/\varepsilon))$。由 [`OperationalBinary.physical`](Paper/OperationalBinary.lean#L65)，可选 $B,q$ 使每条随机带耗时至多

$$
 B(n+1)^q 2^{24d(w+d)}.
$$

所以在 $d,T,j$ 固定时，时间是 $n,1/\varepsilon$ 的多项式，所需精度为 $O_d(n)$，所用随机位数为 $O_d(n^2)$。该结论构造的是固定深度下的程序族，常数随深度而变。它没有把任意实数 Haar 门转换为无条件可计算的输入，也没有验证某个编译器、浮点库或 GPU 吞吐量。

## 4. 全文覆盖和证据边界

[索引检查器](manuscript.py) 固定了正文 584 行、补充材料 3,326 行及其图件、参考文献和关联数据的摘要。逐段表覆盖每一行，检查无遗漏、无重复。Lean 将表内名字解析到项目中的定理及其源文件位置。索引有 4,045 个不同的定理引用，不能把定理引用数量等同于独立论文命题的数量。

| 分类 | 段数 | 原稿行数 | 证据 |
| --- | ---: | ---: | --- |
| 已形式化 | 746 | 3,000 | 有对应类型和证明 |
| 修订说明 | 5 | 14 | 反例、补充前提或修补后的推导 |
| 实验数据 | 49 | 195 | 数据作为输入，可核对统计量定义、期望、误差与确定性推论 |
| 外部引用 | 6 | 33 | 指向外部工作，未宣称在本项目重证相关文献 |
| 定义与说明 | 101 | 668 | 包括导言、记号、布局、注释和解释性文字 |
| 合计 | 907 | 3,910 | 22 个原稿定理环境 |

49 个实验段落中有 46 段直接关联数学定理。剩余三段涉及原始实验布局和抽样数、空间校准图及早期硬件分数比较，分别在 [正文 329](../paper/main.tex#L329)、[补充 2456](../paper/SM.tex#L2456) 和 [补充 2584](../paper/SM.tex#L2584)。

S9 的 [`ProtocolWeight.Coupled.replay`](Paper/ProtocolWeightReplay.lean#L27) 处理带权缓存和同批抽样下的两种统计量，包括三个采样计划。S10 的 [`RouteClifford.retained_tv`](Paper/RouteClifford.lean#L126) 区分真实保留分布的 TV 和上界。具体数据的使用方式见 [输入说明](empirical/README.md)。物理设备确实产生这些数据、浮点执行与历史随机抽样完全一致、某项结果具有文献优先性都不在 Lean 结论里。

## 5. 机器核验

### 论文证明与分带证明

以下为合入 34 个独立推导模块之前的核验记录。本次交付保留原有数学源码和该轮摘要，未附合并后的新日志。

本次在 macOS Apple Silicon 上使用 Lean 4.19.0 和锁定的 9 项依赖。联合入口从空目录编译 **1,415 个项目模块**，包括原始 `FinalLayer` 的 76 个模块、分带证明和 `Paper`。全部通过后，Lean 内核从不含项目的基础环境重放 **32,165 个安全声明**，其中含 24,598 个定理常量。该计数含私有引理和生成的等式。证明依赖的公理集合仅为 `propext`、`Classical.choice` 和 `Quot.sound`。

- 核验了 468 个选定入口、84 个独立类型样例、107 组关键依赖要求及 4,045 个原文引用的定理。
- 核验器未发现占位证明、自设逻辑公理、当前证明对禁止的历史接口或反例的依赖。编译器辅助代码不属于重放的逻辑声明，另查安全声明没有引用这些代码。
- 该轮源码的 SHA-256 为 `cf9e2e8c167b99ca4a3d3463df3a55bd8e0189e18389de39ed1cc37bb4837f72`。核验输入为 `611241dce7df6772cb7770ba672886a1c510aa24726a07944ce180eca05ee038`。
- 这是本地联合核验。未把运行结果外推为 GitHub Actions 或其他平台的通过记录。

原文到 Lean 类型的对应由逐段审校标注。机器检查覆盖、名字解析、选定陈述的类型和形式证明。它不能自动判定所有自然语言和形式化陈述在语义上等价。完整复现只需 [核验指南](README.md) 中的联合入口。
