# 具体随机线路的 Lean 证明

**arXiv 稿入口**　[版本与审查路线](../ARXIV.md) · [式 (11a)](SpecialRefined.lean) · [定理 2 时间和平均误差](ColumnTheorem.lean#L57) · [计费和输入条件](../THEOREM2.md) · [固定掩码](SpecialMarginal.lean) · [一般信道](SpecialNonunital.lean) · [乘积基](ArxivObservable.lean)

下表保留早期基础界的入口。旧名 `concrete_theorem2_channel` 指同质信道结论。当前 arXiv 的定理 2 讨论固定精度。门序已按图 1a 对齐，基础库的 Haar U(4) 通过 [SpecialHaar](SpecialHaar.lean) 和 [PhaseCircuit](PhaseCircuit.lean) 接到独立 Haar SU(4)。

[正文](../../paper/main.tex)讨论四种近邻匹配循环排列的二维随机线路，[补充材料](../../paper/SM.tex)给出误差和计算成本分析。这里将数学目标分为具体线路的平均误差、有限精度下的输出分布、计算资源三个问题。可以先读 [Contracts.lean](../audit/Contracts.lean) 中独立列出的定理类型，再沿下表检查使用的定义和引理。

设 $n=L^2$，$U$ 为给定深度 $d$ 的独立 Haar 双比特门列，$S$ 为擦除集合，$T$ 为保留集合。每次先对给定的 $U$ 和目标分布计算总变差距离，再对电路取平均。保留位定理还对独立的掩码取平均。

| 要核对的结论 | Lean 入口 | 假设与范围 |
| --- | --- | --- |
| 理想算术下的保留位采样和公平回填 | [MainTheorems.concrete_theorem1_retained](MainTheorems.lean) | $L\ge1$，$w\le\lfloor L/4\rfloor$，$\gamma\in[0,1]$。保留位平均 TV 至多 $C_d n^3(e^{-c_dw}+e^{-c_dn\gamma})$。公平回填后误差不增 |
| 理想算术下的同一单比特信道 | [MainTheorems.concrete_theorem2_channel](MainTheorems.lean) | $L\ge2$。有效替换率为 $1-(\lambda_+-\lambda_-)$。信道非保幺时该值严格为正 |
| 无需预设对数窗口能装入网格 | [AdaptiveWindow.adaptive_retained](AdaptiveWindow.lean) 和 `adaptive_channel` | $n\ge2$，$0<\varepsilon\le1$，$n\gamma\ge K_d\log(n/\varepsilon)$。理想算术下平均误差至多 $\varepsilon/2$，包含全历史分支 |
| 门与条件概率取整后的保留位误差 | [FinitePrecision.concrete_dyadic_retained](PrecisionBounds.lean) | 在相同形式的速率条件下，平均误差至多 $\varepsilon$。常数 $K_d$ 由预测误差界独立给出 |
| 均匀固定 $k$ 个擦除位 | [Consequences.concrete_fixed_count](Consequences.lean) | $K_d\log(n(n+1)/\varepsilon)\le k\le n$。整数逐行采样的平均 TV 至多 $\varepsilon$，联合抽取掩码与电路时 $\Pr[\mathrm{TV}\ge t]\le\varepsilon/t$，$t>0$ |
| 掩码与回填也使用二进制有限精度 | [Readout.finite_channel](Readout.lean) 和 `finite_nonunital` | 用 $\varepsilon/2$ 选择宽度和精度。对每个固定非保幺信道及固定正容差，存在 $L_0$，使所有 $L\ge L_0$ 满足短窗口条件和平均 TV 上界 $\varepsilon$ |

以上渐近结果的深度量词是 $\exists d_0\ge16,\ \forall d\ge d_0$。证明在 [CoarseGrid.exists_d0_feasibility](CoarseGrid.lean) 中得到可行阈值，再在 [LocalEstimateConcrete.lean](LocalEstimateConcrete.lean) 中取它和 4097 的最大值。单独指定 $d=16$ 或 $4097$ 仍缺少可行性的数值证书。

## 从电路到条件预测误差

1. [HaarMeasure.lean](HaarMeasure.lean) 构造 Haar 乘积测度。[Circuit.lean](Circuit.lean) 定义实际门序、振幅和 Born 概率。[LightCone.lean](LightCone.lean) 用因果支撑和乘积初态证明远距区域的 Walsh 因子分解。
2. [CoarseGrid.lean](CoarseGrid.lean)、[LocalGeometry.lean](LocalGeometry.lean) 和 [SwapScheduleConcrete.lean](SwapScheduleConcrete.lean) 把格点、块距离、终端区域与交换更新的几何条件接起来。[CircuitDisintegration.lean](CircuitDisintegration.lean) 对所选的门分解积分。[LocalEstimateConcrete.concrete_two_point_estimate](LocalEstimateConcrete.lean) 构造实际线路的双点记录并证明上界。
3. [SphereAxis.lean](SphereAxis.lean) 与 [SingleSiteConcrete.lean](SingleSiteConcrete.lean) 处理单点 Haar 旋转、单点删除和行掩码耦合。[Sampler.lean](Sampler.lean) 定义顺序、窗口、条件自旋、残差和逐步揭示。[MainTheorems.concrete_prediction_bound](MainTheorems.lean) 给出可在引入数值误差之前使用的预测误差界。同文件还包含条件二阶矩结果。
4. [ChannelsConcrete.lean](ChannelsConcrete.lean) 将同一单比特 CPTP 信道写为测量基旋转、独立掩码和偏置回填。旋转吸收到每个站点最后一次参与的门中。左乘保持 Haar 测度，因而可先处理保留位，再使用随机回填的 TV 收缩性。

### 检查空真风险

历史接口的两个反例原已存在于 [VacuityAudit.lean](VacuityAudit.lean)。独立的[回归样例](../audit/Contracts.lean)在相同的 $d=2,k=1$ 参数下检查了旧的 `MarkedSweep` 无实例以及修复版有实例。

* 原 `LayerInput.run` 在 $r=0$ 时同时提供 `tag : V → Fin 0` 与 `e : ℕ → V × V`，于是 `tag (e 0).1` 落入空类型。空集合也是 `LayerBoxes.localize` 必须处理的输入，因此 `PairRecords.region` 这一分支无法实例化。旧类型还有边界和混合分支。
* 原 [Animals.side](../FinalLayer/Animals.lean) 允许自环。含四个邻居的内点会被迫拥有至少五条关联边，与度数上限冲突。[FixedInterfaces.lean](FixedInterfaces.lean) 用 `strictSide` 排除自环，并提供独立的零区域构造。`strictRound_inhabited` 适用于任意有限格点集。`strictMarkedSweep_inhabited` 的通用见证假设 $d\ge1,k\le18$。另一个引理 `strict_marked_charges` 在已给出扫掠时使用 $k\le18d$。
* 代表性见证只检查了相应参数。物理模型所需的实例由具体线路证明构造。[Replay.lean](../audit/Replay.lean) 检查重要入口的依赖闭包，拒绝它们依赖指定的旧接口或上述反例。

## 有限精度和随机比特

给定保留位目标容差 $\eta$，令 $b=\lceil\log_2(4n/\eta)\rceil$、$m=n+b$、$z=K_d\log(n/\eta)$。若 $\lceil z\rceil\le\lfloor L/4\rfloor$，窗口取 $\lceil z\rceil$，否则取 $L$。[full_history](AdaptiveWindow.lean) 证明全历史的理想采样律与边缘分布逐点相等。数值误差仍需单独控制。

| 环节 | 已证明的关系 |
| --- | --- |
| [Strip.lean](Strip.lean) | 对窗口记录及下一位的每个值，先用原始酉门消去光锥外的门，两个未归一化联合概率均保持不变。每个纵向切口最多有 $d(w+2d+1)$ 个跨列门，同一条边上重复出现的门逐次计数 |
| [GatePrecision.lean](GatePrecision.lean) | 整个门列长度至多 $dn$。保留门的实、虚部分别向下取整到 $r+1$ 位小数，其中 $r=n+1+6dn+m$。`estimate_error` 给出每个联合概率的绝对误差至多 $2^{-m}$，允许取整后矩阵失去酉性。通过整数编码的可数值域证明采样律可测 |
| [IntegerQuery.lean](IntegerQuery.lean) | 在经过 $j$ 个门后，用两个有符号整数表示复振幅，公共分母为 $2^{(r+1)j}$。每个分量的绝对值至多 $2^{(r+4)j}$，事件分子至多 $2^{n+1+2(r+4)j}$。两项分母相消后用整数除法得到产生 false 的种子个数 |
| [SeedSampler.lean](SeedSampler.lean) | 每个保留位分配一个独立均匀的 $b$ 比特字。`output_iff` 证明逐行更新的输出由逐步条件共同刻画。`output_law` 通过计数证明生成某个输出串的种子占比等于 `WindowRule.law`，涵盖空保留集 |
| [FinitePrecision.lean](FinitePrecision.lean) | 对可能带符号的联合估计先裁剪，零总质量时用公平转移，再将条件概率向下取整。使用真实前缀加权，数值贡献至多 $n(2^n2^{-m}+2^{-b})\le\eta/2$，无需假设最小非零条件概率 |
| [PrecisionBounds.lean](PrecisionBounds.lean) | 预测贡献至多 $\eta/2$。与数值贡献相加，再做电路与掩码平均，得到 $\eta$。单独证明可积性，避免借助未定义积分的默认值 |
| [Readout.lean](Readout.lean) | 将掩码率 $\gamma$ 和回填概率 $q$ 分别向下取整为 $g,u$。对任意归一化的保留位采样律，额外 TV 至多 $n((\gamma-g)+(q-u))\le2n2^{-b}$。取 $\eta=\varepsilon/2$ 后，总误差至多 $\varepsilon$。`coin` 给出单个取整概率的有限均匀阈值实现 |

[FixedCount.lean](FixedCount.lean) 处理给定大小的掩码。取 $p=k/n$，比较相邻二项质量时不除以 $p$ 或 $1-p$，因此也覆盖 $k=0,n$。$\Pr(|S|=k)\ge1/(n+1)$，条件化最多将非负误差的上界放大 $n+1$ 倍。取 $\eta=\varepsilon/(n+1)$ 后再条件化即可。[Consequences.lean](Consequences.lean) 还证明对固定正容差且 $L$ 足够大，固定擦除数下限向上取整后介于 1 和 $L/4$ 之间，因而确有同时包含擦除位与保留位的可选参数。

## 资源模型和未覆盖的部分

* [query_cut_polynomial](Strip.lean) 将每个跨列门有 $D\ge1$ 种标签时的赋值数上界写成关于 $n/\eta$ 的多项式，次数只依赖固定深度、窗口常数和 $D$。整数幅度界与这个切口界分别成立。
* [整数参考实现](IntegerQuery.lean) 会枚举计算基配置。[ColumnContract](ColumnContract.lean) 以逐列收缩得到同一分子。[ColumnTheorem](ColumnTheorem.lean) 在显式位成本模型下证明多项式时间，非算术操作按扫描和控制预算计费。
* 新的退极化程序使用有符号定点近似输入。一般信道结论先在数学上精确吸收本征基旋转，然后编码旋转后的门，并使用取整后的读出参数。从任意实数近似接口计算这些编码、谱分解自身的数值误差和耗时均未形式化。
* 上表的信道结果使用同一已知单比特信道。[ProductSampler](ProductSampler.lean) 另覆盖不同站点的信道和乘积基。[ProductRounding](ProductRounding.lean) 对给定掩码和保留串使用逐位二进制阈值，证明整组随机字的分布。补充材料中的五标签实现和近简并谱基的计算仍待验证。

完整命令与信任边界见[验证指南](../README.md)，可复核的最近一次本地联合运行见[验证日志](../paper_verification.txt)。
