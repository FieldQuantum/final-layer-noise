# arXiv 稿的修订说明与反例

[旧稿五处修订](ERRATA.md)中，**三处仍需限定，两处已在新版 S9 补齐**。定理 2 在固定精度下可以直接换算。要让正文系数在整个精度区间共用，本分支提供了一份额外的采样构造。本页另列新查到的分母、成功行数和实验口径问题。[逐段表](audit/ArxivFull.tsv)标记了七段需要限定或修订的推导。论文源文件保持原样。

下文行号对应[以 SHA-256 锁定的 Overleaf 导出稿](ARXIV_S3.md#版本校验)，从第 1 行起算。正文指 `main_arXiv_version.tex`（652 行），SM 指 `SM_arXiv_version.tex`（3,199 行）。以下 $\gamma$ 表示每位的**替换概率**，公平回填时翻转概率为 $\gamma/2$。对数默认取自然对数。

## 两条主定理的推荐表述

按照正文 220–231、234–248 和 SM 98–136，取边长 $L\ge1$ 的开边界方格，$n=L^2$ 个量子比特的初态为 $\lvert 0^n\rangle$。四种匹配按任意固定顺序循环，每个门独立服从 Haar $\mathrm{SU}(4)$ 分布，噪声仅为末层独立去极化。对每个固定的 $d\ge550$，可以统一选择一个只依赖于 $d$ 的常数 $K_d>0$。对所有 $0<\varepsilon<1$ 和 $0\le\gamma\le1$，下列各条件分别足以使相应采样器满足 $\mathbb E_U\mathrm{TV}(Q_U,P_{U,\gamma})\le\varepsilon$。

| 位置 | 充分条件 | Lean 入口 |
| --- | --- | --- |
| 定理 1 | $n\gamma\ge K_d\log(n/\varepsilon)$ | [`NewBasic.theorem_one`](Paper/NewBasic.lean#L82) |
| 定理 2，精度统一 | $n\gamma\ge K_d\log(2/\varepsilon)$ | [`NewSampler.uniform`](Paper/NewSampler.lean#L72) |
| 定理 2，先固定精度 | $n\gamma\ge A_{d,\varepsilon}\log(1/\varepsilon)$，其中 $A_{d,\varepsilon}=K_d\log(2/\varepsilon)/\log(1/\varepsilon)$ | [`NewSampler.fixed`](Paper/NewSampler.lean#L84) |

[`NewSampler.shared`](Paper/NewSampler.lean#L66) 证明三个条件可共用同一个程序和同一多项式时间上界。Lean 中 $Z$ 表示表中的 $K_d$，另用 $K$ 控制窗口宽度。SM 112 的访问模型要求能在多项式时间内按需给出门、噪声和局部效应的二进制近似。电路平均还要求应答可测。[`NewBasic.actual_of_binary`](Paper/NewBasic.lean#L40) 对每条随机带给出多项式位成本上界，次数和系数可依赖于固定深度和输入服务的成本模型。误差先在同一条电路上计算 TV，再对电路取平均。

正文 300、611–617 和 SM 124–136 的强界 $C_d(ne^{-c_dw}+e^{-c_dn\gamma})$ 适用于 $1\le w\le L/4$ 的精确窗口法。[`NewBounds.joint`](Paper/NewBounds.lean#L85) 同时处理保留位和公平回填后的分布。在 SM 1824 的强界方案中，直接给定宽度 $\lceil K_d\log(2n/\varepsilon)\rceil$，超过 $L/4$ 时改用全历史，见 [`NewCost.physical`](Paper/NewCostPhysical.lean#L40)。上述二进制输入程序另用整数规则选宽，最终平均误差 $\varepsilon$ 已计入取整。

**固定精度的平均替换数。** 在定理 2 的阈值处，令 $m=K_d\log(2/\varepsilon)$，对 $n\ge m$ 取 $\gamma=m/n$。精确噪声模型的平均替换数等于 $m$，随 $n$ 增大保持不变，替换率则趋于零。有限精度程序的平均替换数与 $m$ 相差至多 $\varepsilon/16$。见 [`NewSampler.witness`](Paper/NewSamplerWitness.lean#L64)、[`NewSampler.rounded_mean`](Paper/NewSamplerLaw.lean#L82)。

**直接换算的边界。** 若 $0<\varepsilon\le a<1$，可统一取 $A_{d,a}$，其中 $a=1/2$ 时可取 $2K_d$。这是直接换算所需的最小系数，见 [`NewLogScale.capped_iff`](Paper/NewLogScale.lean#L55) 和 [`NewLogScale.half_iff`](Paper/NewLogScale.lean#L166)。若允许 $\varepsilon\uparrow1$，$A_{d,\varepsilon}$ 的分母趋于零，分子趋于 $K_d\log 2$。[`NewLogScale.uniform_sufficient_iff`](Paper/NewLogScale.lean#L145) 证明对固定 $n\ge2$，能统一推出原充分条件，当且仅当精度集合存在严格小于 1 的上界。[`NewLogScale.rate_counterexample`](Paper/NewLogScale.lean#L125) 给出合法替换率上的反例。反例只排除了用同一个常数推出既有充分条件的做法，不能据此断言算法在更小噪声下必然失败。

**使用新采样器时，可以统一到整个区间。** [`UniformAccuracy.theorem_two`](Paper/UniformAccuracy.lean#L66) 先固定 $d\ge550$，随后选取正数 $R_d$，最后量化 $0<\varepsilon\le1$、$L$ 和 $\gamma$。条件 $n\gamma\ge R_d\log(1/\varepsilon)$ 足以推出电路平均 TV 至多为 $\varepsilon$。相对导出稿，这一结论增加了一个采样步骤。若正文只引用原算法，在固定精度下直接换算即可。若要声称全区间共用一个系数，需另行说明下面的构造。

1. 固定整数 $A\ge\max\{\log(8C_d)/c_d,Z\log 8\}$。在精度参数 $M=4$ 下计算两份输出，一份使用真实读出率的有限精度应答，另一份使用[按整数计算的辅助掩码](Paper/NewBasicTicket.lean#L150)。两次采样使用独立随机位，再用一个公平位选取一份输出。
2. 当 $n\gamma\ge A$ 时，[第一份输出的平均 TV 至多为 $1/4$](Paper/NewSamplerWarm.lean#L48)。当 $n\gamma\le A$ 时，真实输出分布逐点至少是[无噪声分布的 $e^{-A}$ 倍](Paper/NewBoundsFloor.lean#L49)。辅助掩码平均至多替换 $A+1$ 位。用 $4(A+1)$ 截断掩码大小，结合保留位误差和公平回填得到[第二份输出的平均 TV 至多为 $1-\delta$](Paper/NewLogScaleRun.lean#L18)，其中 $\delta=e^{-A}2^{-4(A+1)}/4>0$。由 TV 的凸性，[混合分布的平均 TV 至多为 $1-\delta/2$](Paper/UniformOverlap.lean#L56)。程序无需判断真实的 $n\gamma$ 落在哪一侧。
3. 选定正整数 $k$ 使 $2^{-k}\le\delta/2$，记 $a=1-2^{-k}$。若精度输入的前 $k$ 位全为 1，则 $\varepsilon\ge a$，使用混合分布。否则 $\varepsilon\le a$，使用原程序，取 $R_d=Z\log(2/a)/\log(1/a)$ 即可。边界值的两种二进制展开都适用。[完整程序](Paper/UniformProgram.lean#L27) 计入前缀扫描、两种候选输出和选择的费用，[时间上界](Paper/UniformProgram.lean#L69) 对每条随机带成立。常数可以非常大，该结果没有给出可实际运行的规模估计。

**摘要和正文 127、183、241。** 对每个固定 $a>0$，取 $\varepsilon=n^{-a}$。按定理 1 的阈值取等号时，$\mathbb E|S|=K_d(1+a)\log n$。只假设达到或超过阈值时，可推出 $\mathbb E|S|\ge K_d(1+a)\log n$。例如 $\gamma=1/L$ 最终满足条件且趋于零，但 $\mathbb E|S|=L$，超过任意常数倍的 $\log n$。摘要中的“任意逆多项式精度”应先固定精度族，再按其次数选取充分系数。见 [`NewMain.threshold_count`](Paper/NewMain.lean#L26)、[`NewMain.above_threshold`](Paper/NewMain.lean#L72) 和 [`NewIntro.inverse_polynomial`](Paper/NewIntro.lean#L47)。

[`ReleaseRates.test_iff`](Paper/ReleaseRates.lean#L126) 还给出了精确的系数条件。固定 $Z>0$，令 $\gamma=c\log n/n$、$\varepsilon=n^{-a}$，则 S1 两种充分检验的析取最终成立当且仅当 $c>Za$。相等时差一个 $\log 2$ 项。这个逆命题只针对这两项检验，不给出采样问题的复杂度下界。[有限位程序](Paper/ReleaseSampling.lean#L95)给出额外构造对所有 $0<\varepsilon\le1$ 的位成本、期望及尾界。

## 两处局部公式要补的条件

- **正文 457–463。** 在商式前加上 $p_U(1_j,z)>0$。仅有 $p_U(z)>0$ 时，条件概率的分母仍可能为零。取任意深度、所有门为恒等、旧记录全零，则旧记录质量为 1，揭示 1 的分支质量为 0。可改用乘权恒等式，零质量项对平均误差的贡献为零。见[逐分支证明](Paper/ReleaseMethodsReveal.lean#L33)、[加权求和](Paper/ReleaseMethodsReveal.lean#L104)和[电路反例](Paper/ReleaseMethodsReveal.lean#L118)。
- **SM 226–227。** 双边阶 $\Theta_d(\min\{n\gamma,\sqrt n\})$ 的下界需限制目标位置。足够的条件是 $L\ge16D$、从 1 起算的目标行 $r>L/2$ 和 $1\le w\le L/4$，且条件记录有正概率。首行上方没有完整旧行，此时成功行数恒为零。分别见[二项分布](Paper/ReleaseRowsMoments.lean#L36)、[均值的上下界](Paper/ReleaseRowsMoments.lean#L57)、[首行](Paper/ReleaseRowsMoments.lean#L73)与[带状窗口](Paper/ReleaseRowsBand.lean#L58)。全局证明单独处理靠前的目标。

## 三条推论要保留的条件

| 原稿位置 | 条件与结论 | Lean 入口 |
| --- | --- | --- |
| 正文 331–333，SM 1865–1892 | $S$ 是独立于 $U$ 的均匀 $k$ 元集。固定 $a,b>0$，取 $C_{d,a,b}\log n\le k\le n$，对 $(U,S)$ 以至少 $1-n^{-b}$ 的概率达到 TV 至多 $n^{-a}$。这一保证不覆盖最坏位置的指定掩码。 | [`NewFixed.confidence`](Paper/NewFixedConfidence.lean#L132) |
| 正文 345–347，SM 1828–1859 | 已知单比特信道独立于 $U$，在各位独立同分布地作用。令 $\lambda_-\le\lambda_+$ 是读出结果 0 对应的效应算符的两个特征值。对给定测量基，用 $\gamma_{\rm eff}=1-(\lambda_+-\lambda_-)$ 代入 $\log(2/\varepsilon)$ 条件。每个固定非保幺单比特信道的有效替换率为正，逆多项式精度所需的起始规模可依据信道和精度指数而变。 | [`NewChannel.readout`](Paper/NewChannel.lean#L70)、[`NewChannel.corollary`](Paper/NewChannelLimit.lean#L120) |
| 正文 355–357，SM 1936–1947、2037–2041 | 固定独立于 $U$ 的乘积基，假设基变换和每个 $f(x)\in[-1,1]$ 可高效求值。S7 的取样误差 $\delta$ 给出估计误差至多 $3\delta$。对正文去极化模型取 $\delta=\varepsilon/3$，将系数增至原来的三倍，便得到对电路与算法随机性平均的绝对误差至多 $\varepsilon$。 | [`NewObservable.joint`](Paper/NewObservable.lean#L149) |

**正文 339–341。** 强度为 $\gamma$ 的振幅阻尼在计算基下等价于以概率 $\gamma$ 擦除并填零，包含 $\gamma=0,1$ 两个端点。称其为非保幺信道时需取 $\gamma>0$。改变读出基时，$\gamma_{\rm eff}$ 的取值恰为 $[1-\sqrt{1-\gamma},\gamma]$。见 [`NewApplications.damping_mask`](Paper/NewApplications.lean#L99)、[`NewApplications.damping_unital_iff`](Paper/NewApplications.lean#L25) 和 [`NewApplications.damping_rates`](Paper/NewApplications.lean#L129)。

## 旧稿五处修订逐项复核

### 1. 正文 379，仍需明确全连接系综的深度和噪声

SM 2102–2119 的假设包括偶数 $n\ge2$、各层独立均匀完美匹配和独立 Haar $\mathrm{U}(4)$ 门。给定 $0<\varepsilon<1/2$，取 $d\ge100\log(n/\varepsilon)$ 且 $n\gamma\ge4\log(1/\varepsilon)$，独立公平位即可达到平均 TV 误差至多 $\varepsilon$。见 [`NewUniform.proposition`](Paper/NewUniform.lean#L28)。

**建议的渐近表述**　在该系综中，令 $n$ 沿偶数趋于无穷。若某个固定 $b>15$ 满足最终 $d\ge b\log n$，则公平位采样的平均 TV 误差趋于零当且仅当 $n\gamma\to\infty$。这允许 $\gamma\to0$。这里给出的是充分深度条件，最小深度系数仍未确定。见 [`NewUniform.inverse_exponent`](Paper/NewUniform.lean#L135) 和 [`NewUniform.log_depth_iff`](Paper/NewUniform.lean#L141)。

- 取 $\gamma=1/n$，即使对数深度的系数任意大，平均 TV 仍至少为 $e^{-2}/6$。见 [`OperationalUniform.reciprocal_counterexample`](Paper/OperationalUniformReciprocal.lean#L64)。
- 取 $\gamma=\log n/n$，深度分别为 $\lceil0.1\log n\rceil$ 和 $\lceil200\log n\rceil$ 时，平均 TV 分别趋于 1 和 0。见 [`ShallowUniform.coefficient_counterexample`](Paper/ShallowUniform.lean#L73)。

### 2. 正文 185、381，仍需明确“超多项式优势”的量词

新版讨论固定平均 TV 精度，故必要条件的尺度改为 $1/n$。固定 $d\ge550$、精度、方格系综和 SM 112 的访问模型。比较的算法类须包含上述窗口程序，且须有统一的多项式输入访问保证。下表的程序固定，允许的建议串可依赖规模，须在抽取电路前给定。对给定读出基，$\gamma_{\rm eff}$ 是相应二元测量的有效替换率。

| 失败假设 | 可推出的结论 |
| --- | --- |
| 每个多项式预算下的每个程序都在所有充分大规模上失败 | 存在 $A$，所有充分大规模都有 $n\gamma_{\rm eff}<A$，因而 $\gamma_{\rm eff}=O(1/n)$ |
| 没有一个程序和多项式预算能在所有充分大规模上成功 | 存在 $A$ 和严格递增的规模子列，使该子列上 $n\gamma_{\rm eff}<A$ |

[`NewDiscussion.fixed_necessary`](Paper/NewDiscussion.lean#L35) 给出两种推论。令偶数 $L$ 时 $\gamma=0$，奇数 $L$ 时 $\gamma=1/L$。该速率趋于零，$n\gamma$ 沿偶数边长有界，沿奇数边长发散。见 [`NewDiscussion.oscillating_counts`](Paper/NewDiscussion.lean#L104)。两条推论均来自采样上界的逆否命题。交替速率的例子只区分速率条件，没有证明采样困难性。

### 3. SM 3020、3101、3107–3114，仍需限定切宽的门序与奇偶性

以左上角为零点，$H_i,V_i$ 分别表示从奇偶性为 $i$ 的列、行开始的横边、竖边匹配。正文 171–173 的图 1a 顺序为 $H_0,H_1,V_1,V_0$，见 [`ArxivFigure.figure_edges`](Paper/ArxivFigure.lean#L37) 和 [`ArxivFigure.distinct_third_layer`](Paper/ArxivFigure.lean#L41)。[计算切宽的程序](../numerics/scripts/exp3b_col_sweep_cuts.py#L22) 使用同一组匹配，顺序为 $H_0,H_1,V_0,V_1$，见 [`Empirical.Cuts.schedule_spec`](Paper/EmpiricalTable.lean#L37)。主定理覆盖两种固定顺序。复现表格时应指定数值实验的顺序。

建议将表注中的 “common to all sizes” 改为 “common to even side lengths $L\ge6$”。按该表的门序和切宽定义，对所有 $L\ge6$，最后一行的切宽如下。

| $(d,w)$ | $(4,1)$ | $(4,2)$ | $(4,3)$ | $(6,1)$ | $(6,2)$ | $(8,1)$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 偶数 $L$ | 16 | 16 | 24 | 24 | 28 | 40 |
| 奇数 $L$ | 12 | 20 | 20 | 20 | 32 | 32 |

[`Empirical.Cuts.last_odd`](Paper/EmpiricalCutParity.lean#L15) 和 [`Empirical.Cuts.last_iff_even`](Paper/EmpiricalCutParity.lean#L20) 给出奇数值和适用条件。[`Empirical.Cuts.central_large`](Paper/EmpiricalTable.lean#L112) 确认，在数值实验的门序下，中心行切宽在 $L\ge10$ 时对奇偶边长均与表格一致。

若使用图 1a 的顺序，最后一行的两组数值互换，见 [`NewResources.FigureOrder.last`](Paper/NewResourcesOrder.lean#L70)。在 $L=10$ 时，$(d,w)=(4,3)$ 和 $(8,1)$ 的中心行切宽也会分别从 32、64 变为 28、60，见 [`NewResources.FigureOrder.central_ten`](Paper/NewResourcesOrder.lean#L112)。两种门序的中心行切宽从 $L=12$ 起一致，见 [`NewResources.FigureOrder.central_eventually`](Paper/NewResourcesOrder.lean#L138)。

还需区分中心行与所有内部行最大值。[当前脚本](../numerics/scripts/exp3b_col_sweep_cuts.py) 扫描内部行。$L=8,d=4,w=3$ 时中心行取 24，第 5 行取 32，故内部最大值为 32。见 [`NewResources.row_five`](Paper/NewResourcesOrder.lean#L200)、[`NewResources.interior_small`](Paper/NewResourcesOrder.lean#L192) 和 [`NewResources.interior_large`](Paper/NewResourcesOrder.lean#L179)。建议在复现表格时明确取中心行，并注明这个差异。

### 4. SM 2261、2736，壳层穿越条件已补齐

新版要求终点与起始块的块距离至少为 2。两块相隔至少一个整块。路径每一步在每个坐标方向上至多移动一个单元格，因此路径经过半径 $2,4,\ldots,12000$ 的全部测试壳层。对整条路径的每个访问块，端点分离 $R\ge3$ 保证至少有一端足够远。见 [`NewShell.physical_path`](Paper/NewShell.lean#L69)、[`ShellTransfer.visited_active`](Paper/ShellTransferPath.lean#L29)。原稿“仅离开起始块”的反例 [`DepthGeometry.short_exit`](Paper/DepthGeometryPaths.lean#L37) 不满足新版条件。

### 5. SM 2388–2397，首区间缩放项已补齐

令 $x=d/550\ge1$。新版显式保留了首区间下端点改变带来的线性项，并利用 $1-x^{-2}\le2\log x$ 得到

$$
\frac{4\log x}{0.32}+\frac{10^4(1-x^{-2})}{0.32\cdot1317^2}\le12.54\log x,
\qquad
\frac{48.252+12.54\log x}{\sqrt{x}}\le48.252.
$$

见 [`NewContour.extra`](Paper/NewContour.lean#L29)、[`NewContour.integral`](Paper/NewContour.lean#L99)。深度 550 按单个匹配层计，来自 S9 的独立壳层论证，见 [`NewDepth.uniform_scale`](Paper/NewDepth.lean#L114)。S3 的四次方根局部估计另有充分深度条件。

## 实验口径与发布引用

- **摘要 127，SM 3131–3142。** 存档有最大 2,304 比特电路的单站点耗时。到该规模的整串时间按单站点耗时乘以位数估计，5,000 比特使用拟合外推。若要保留完成 2,000 比特采样的说法，需给出整串执行记录。现有计时只能支持已测站点规模及相应估算。
- **正文 309，SM 3008–3010。** 在硬件均值区间和拟合约定下可推出 8.0%、19.7%、16.6%。模拟端 8.2%、20.1%、15.7% 取自稿件，缺少三条完整拟合曲线的原始表。即使切开后的实验吻合，也不足以确定完整分布。见[相同分块结果与不同完整输出](Paper/ReleasePatchDeletion.lean#L120)。
- **SM 3159–3162。** Clifford 样本的半计数对总体上界无偏，单次估计可能低于真实平均 TV。[两个扫描的 152 点联合界](Paper/ReleaseCliffordGrid.lean#L173)区分总体上界和真实误差，要求每个点内独立同分布，允许点间相关。

- **正文 127、185、284、306–309、373。** 建议明确比较的是校准噪声下各分块 XEB 分数乘积随深度的衰减。[`NewXeb.matching_xeb`](Paper/NewXeb.lean#L95) 展示两个分布的期望 XEB 同为 1 而 TV 为 1 的例子。分块 XEB 一致本身无法保证对完整硬件分布的 TV 逼近。[`NewXeb.cancellation`](Paper/NewXeb.lean#L82) 也给出了平均条件 TV 为 1、混合后 TV 为 0 的例子。
- **正文 309。** 31 比特弱读出的 $0.635$ 应标明为抽样估计。若使用存档中给定的定向舍入区间，相应均值保留三位小数为 $0.634$。见 [`Empirical.WeakRounding.round31`](Paper/EmpiricalWeakRounding.lean#L54)。两者的输入和统计口径需分别保留。
- **SM 3024–3034、3159–3161。** 在给定 Clifford 电路和替换标志时，令 $H$ 是完整前缀能确定位值而窗口不能确定的次数。逐步预测误差之和是 $H/2$，相应保留分布的准确 TV 为 $1-2^{-H}$。上界越过 $0.1$ 不蕴含实际 TV 越过该值。见 [`RouteClifford.retained_tv`](Paper/RouteClifford.lean#L129)、[`RouteClifford.crossing_gap`](Paper/RouteCliffordFigure.lean#L91)。
- **SM 3155。** $16n\,2^{\bar\chi}$ 先平均奇偶行切宽，再取指数，是成本估计。若先计每行的稠密边界项再平均，结果可能更大。例如 $(L,d,w)=(12,4,1)$ 的两行切宽分别为 16 和 24，故 $(2^{16}+2^{24})/2>2^{20}$。见 [`NewResources.parity_proxy`](Paper/NewResourcesCosts.lean#L116)。按原估计公式和存档均值计算，两组插值与成本的舍入值均可复现，见 [`NewResources.eight`](Paper/NewResourcesCosts.lean#L81) 和 [`NewResources.four`](Paper/NewResourcesCosts.lean#L93)。

- **SM 3155 的尺寸条件。** 记矩形行数为 $H$，列数为 $C$。按导出稿的 $H>w^*+2d$ 检查，[26 个插值点中有 4 个例外](Paper/ReleaseRectangularDomain.lean#L18)，均在 $24\times8$、$d=6$。目标 $0.03$ 时遗漏 1 或 2 位，目标 $0.02$ 时遗漏 2 或 4 位。[逐点扰动证明](Paper/ReleaseRectangularDomain.lean#L83)涵盖均值及各点上下一个标准误差范围。建议直接指定代表行。对这两种矩形，从零编号选 $H-3,H-2$ 两行，在各整数插值端点要求 $w+4\le H$。这足以证明[26 个点及误差棒的平均切宽公式](Paper/ReleaseRectangularCost.lean#L29)。
- **SM 3155 的估算方向。** 对 $24\times8$、$d=6$，若把每个位置的峰值切宽分别指数化再相加，所得模型值除以原估算值，在 $w=3$ 时落在 $(6.031,6.032)$，在 $w=4$ 时落在 $(0.750,0.751)$。两例都满足原尺寸条件。见[逐位置求和](Paper/ReleaseRectangularPositions.lean#L72)和[代表行几何平均](Paper/ReleaseRectangularCost.lean#L94)。[绘图脚本注释](../numerics/scripts/plot_extrapolation_and_qec.py#L399)中的 “lower bound” 建议改为 “bulk cost estimate”。两个模型均未证明实际执行时间或总浮点运算数的上下界。

图号与题名可用 [arxiv_links.py](arxiv_links.py) 对照[导出稿清单](audit/ArxivLinks.json)检查，清单也记录了文献键和图件。文献键能解析，仅说明参考文献表中有对应条目。

**导出前检查批注。** 正文第 60 行启用了 `\showPLYnotestrue`，第 61 行定义 `\notePLY`。正文第 131、167、186、242、285、307、310、374 行有 8 条生效的批注。补充材料第 13 行为单独编译提供可见的默认定义，第 238、2883、3011、3021、3134、3156、3162、3189 行另有 8 条。建议先处理意见，再分别检查两份最终 PDF。这些批注未作为待证明命题，引用检查也未将其计入六处已知问题。

- **正文 379。** 深度可随规模增长的二维算法在导出稿中引用待发表工作 `Pu2027`。应保留外部工作标识，本项目的方格采样时间界按固定深度证明。
- **正文 288–296，SM 237、3020、3149、3159、3186。** 导出包保留了 `assets-12-24/Fig4.pdf`，正文图 4 连同 `fig:resource` 标签已注释，SM 仍有五处引用。独立排版时 `\paperref` 可以回退到数字 4，读者仍找不到对应图件。若保留资源分析，建议将资源图和图注放入 S11，给出有效标签（例如 `fig:sm-resources`），将全部五处引用改为补充材料内部引用，并将第 237 和 3020 行的“正文图”说明一并调整。若决定恢复正文图 4，则可直接恢复原标签 `fig:resource`。
- **正文 18、79、643。** PDF 的 `pdftitle` 与首页题名不同。AI 披露段的 GitHub 链接指向 `main/lean`。发布时建议将元数据题名与首页统一，并在披露段用实际发布提交的永久链接，确保引用的 Lean 版本含有上述定理。
