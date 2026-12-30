# 五处会影响证明解读的原稿修订

对应 [正文](../paper/main.tex) 和 [补充材料](../paper/SM.tex) 在 [644fb7a](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/644fb7a46d149480a436ca58c72117fa4c8c2700) 的行号。这里用 $\gamma$ 表示每位被**替换**的概率。公平回填下相应的翻转概率是 $\gamma/2$。下文的 $\log$ 是自然对数。

[逐段索引](audit/Claims.tsv) 的五条 `derived` 记录都附有修订后结论的证明。正文两处需要限定量词，补充材料一处需要补充奇偶性，一处需要给路径加终点条件，一处需要补足估计。方格电路主定理及 $550$ 层的充分性在这些修订下保持成立。

## 1. 全连接电路的均匀采样有两个条件

[正文 401–402](../paper/main.tex#L401) 的简写容易被理解成，只要读出噪声趋零，任意对数深度的全连接电路就可以直接输出公平随机位。请保留 [S8 的定量条件](../paper/SM.tex#L2264)。

以 $n$ 个比特上的均匀分布为 $u_n$。令 $E_{n,d,\gamma}$ 是随机完美匹配和 Haar 门上的 $\mathbb E\,\mathrm{TV}(P_{U,\gamma},u_n)$。对偶数 $n\ge2$、$d\ge1$，有

$$
E_{n,d,\gamma}\ge \frac{(1-\gamma)^n}{6}.
$$

证明先利用单个输出位的三组正交测量基给理想分布建立下界，再控制替换信道对总变差的收缩。取 $\gamma=1/n$ 时，Lean 直接给出所有这些规模都成立的正下界 $e^{-2}/6$。因此即使深度系数很大，仅要求 $\gamma\to0$ 仍然不够。见 [`OperationalUniform.mean_lower`](Paper/OperationalUniformLower.lean#L105) 和 [`OperationalUniform.reciprocal_counterexample`](Paper/OperationalUniformReciprocal.lean#L61)。

若 $n$ 沿偶数趋于无穷且最终 $d\ge b\log n$，其中 $b>100$ 固定，则

$$
E_{n,d,\gamma}\longrightarrow0
\quad\Longleftrightarrow\quad n\gamma\longrightarrow\infty.
$$

[`OperationalUniform.mean_tv_iff`](Paper/OperationalUniformLimit.lean#L71) 对噪声率没有单调性假设。有限尺寸的上界见 [`AllToAll.uniform_sampling_log`](Paper/AllToAll.lean#L142)，其中 $0<\varepsilon<1/2$，充分的深度为 $100\log(n/\varepsilon)$。深度前的常数也有实质作用。取 $n=2(m+1)$、$\gamma=\log n/n$，在同一噪声序列上得到

| 匹配层数 | 平均 TV 的极限 |
| --- | --- |
| $\lceil 0.1\log n\rceil$ | $1$ |
| $\lceil 200\log n\rceil$ | $0$ |

[`ShallowUniform.coefficient_counterexample`](Paper/ShallowUniform.lean#L70) 同时证明了两个取整深度的比值极限和两个误差极限。证明中用到 [不交光锥的选取](Paper/ShallowPack.lean#L133)、[单点矩下界](Paper/ShallowMoment.lean#L44)和[给定日程的距离下界](Paper/ShallowUniformOverlap.lean#L34)。

**可采用的表述**　在 S8 的偶数比特全连接系综中，若 $d\ge200\log n$ 且 $n\gamma\to\infty$，独立公平位的平均 TV 误差趋于零。这个结论允许 $\gamma\to0$。这里没有求最小深度系数，也没有给出任何其他采样算法的复杂度下界。

## 2. “所有充分大规模”与“无穷多个规模”对应不同结论

[正文 403](../paper/main.tex#L403) 的必要条件来自已构造采样器的逆否命题。固定电路系综、$d\ge550$、输入访问模型和平均 TV 精度 $n^{-a}$，其中 $a>0$ 固定。

| 失败假设 | 可推出的有效替换率条件 |
| --- | --- |
| 每个允许的多项式预算最终在所有足够大规模上失败 | 存在 $A$，对所有足够大规模有 $\gamma_{\rm eff}\le A\log(n)/n$ |
| 没有一个这样的预算能对所有足够大规模都成功 | 存在 $A$，在无穷多个规模上有 $\gamma_{\rm eff}<A\log(n)/n$ |

见 [`ReviewS8square.necessary_inverse`](Paper/ReviewS8square.lean#L143)、[`ReviewS8square.necessary_frequently`](Paper/ReviewS8square.lean#L158) 与 [`RouteQuantifiers.inverse_budget`](Paper/RouteQuantifiersAdvice.lean#L133)。具体程序的精度参数可由边长构造，例如 [`RouteQuantifiers.integer_program`](Paper/RouteQuantifiersPrograms.lean#L143)。交替的噪声序列见 [`RouteQuantifiers.oscillating_success`](Paper/RouteQuantifiersOscillation.lean#L97)。这些结果均没有断言多项式采样确实失败。

## 3. 最后一行的切宽依赖边长奇偶性

[补充材料 2753–2757](../paper/SM.tex#L2753) 中“common to all sizes”应限定为偶数边长 $L\ge6$。按表中的顺序，奇数边长对应的值如下。

| $(d,w)$ | $(4,1)$ | $(4,2)$ | $(4,3)$ | $(6,1)$ | $(6,2)$ | $(8,1)$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 奇数 $L\ge7$ 的最后一行 | 12 | 20 | 20 | 20 | 32 | 32 |

[`Empirical.Cuts.last_odd`](Paper/EmpiricalCutParity.lean#L15) 直接对任意奇数边长求值。[`Empirical.Cuts.last_iff_even`](Paper/EmpiricalCutParity.lean#L20) 给出与原表相等的充要条件。原表中实际列出的偶数边长可保留。

## 4. 单步越过块边界不保证穿过所有壳层

[补充材料 2809–2810](../paper/SM.tex#L2809) 中，从块内跨一步到相邻单元时，距离可以只从 0 变到 1。第一个被测壳层的半径已经是 2。[`DepthGeometry.short_exit`](Paper/DepthGeometryPaths.lean#L34) 构造了一个所有测试壳层都未碰到的例子。

**可采用的表述**　若支撑路径从原块出发，终点到该块的单元距离至少为 12,000，且相邻步的距离变化至多为 1，则路径经过全部 $2a$ 壳层，其中 $1\le a\le6000$。见 [`DepthGeometry.all_shells_on_path`](Paper/DepthGeometryPaths.lean#L21)。物理证明使用端点分离给出的距离余量，见 [`ShellTransfer.visited_active`](Paper/ShellTransferPath.lean#L27) 和 [`DepthGeometry.record_witnesses`](Paper/DepthGeometryPeriods.lean#L74)。

## 5. 缩放首区间时还有一个线性项

[补充材料 2932–2935](../paper/SM.tex#L2932) 令 $x=d/550\ge1$，$\ell=\lceil2.4d\rceil$。令 $D$ 是在 $x=1$ 时对 $(a'-a)/p$ 按原文加倍规则求得的和。下端点变为 $10000/x^2$ 后，除对数项 $4\log(x)/0.32$ 外，线性宽度还增加了 $62500(1-x^{-2})$。

由 $D\ge5\cdot10^7$ 和

$$
(\ell-3)^2 \ge (1320x-3)^2 \ge (1317x)^2+3000(x^2-1)
$$

可得

$$
\frac{x^2D+62500(x^2-1)}{2(\ell-3)^2}
\le \frac{D}{2\cdot1317^2}.
$$

这就补上了原文略去的项。原有 $48.252$ 的上界仍然有效。见 [`ShellJoint.Stopping.linear_scaled`](Paper/ShellJointStopPotential.lean#L28)、[`ShellJoint.Stopping.endpoint_scaled`](Paper/ShellJointStopPotential.lean#L47) 和 [`DepthGeometry.integral_budget`](Paper/DepthGeometryIntegral.lean#L153)。

## 图表中另需区分的量

- [正文 285](../paper/main.tex#L285) 的 Clifford 图使用逐步求和上界。给定重置历史和掩码，令 $H$ 是全前缀确定而窗口给出公平位的次数。上界是 $H/2$，准确的保留分布 TV 是 $1-2^{-H}$。[`RouteClifford.retained_tv`](Paper/RouteClifford.lean#L126) 和 [`RouteClifford.crossing_gap`](Paper/RouteCliffordFigure.lean#L88) 表明，这两种量在同一批记录上可能分处 $0.1$ 两侧。由此不能推断总体 TV 的转折点。
- [正文 331](../paper/main.tex#L331) 的 31 比特弱读出值为抽样估计 $0.635$。在存档的方向舍入区间下，相应平均量落在 $[0.633707,0.633715]$ 内，三位小数是 $0.634$。[`Empirical.WeakRounding.round31`](Paper/EmpiricalWeakRounding.lean#L54) 的前提是输入区间成立。保留抽样估计的来源，并标注统计口径，避免直接把两个数当成完全相同的估计。
