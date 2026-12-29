# arXiv 稿的 Lean 证明审查指南

[独立类型样例](audit/Contracts.lean) · [关键依赖检查](audit/Replay.lean) · [论文标签索引](audit/arxiv.json) · [全库验证日志](paper_verification.txt)

## 结论与版本

**已证明定理 2 在固定循环和显式位成本模型下的多项式时间与平均误差保证。** [定理及量词](Paper/ColumnTheorem.lean#L57) · [成本模型和审查路线](THEOREM2.md)。结论适用于充分大的固定深度，显式深度 550 仍待证明。

基准为 2026 年 12 月 29 日 17:02 UTC+8 的 Overleaf arXiv 源码导出。仓库的 `paper/main.tex`、`paper/SM.tex` 和 Overleaf 默认主文件属于其他版本。指纹按 ZIP 中各条目的原始字节计算。归档时间只标识本次导出。

| 导出文件 | SHA-256 |
| --- | --- |
| `main_arXiv_version.tex` | `c298d94d48767bab928fdb3f6f2071decadd30897b0f8088d0e460ffc6cb9d17` |
| `SM_arXiv_version.tex` | `97d45cc1b3471a1342bcbd3332854b608cbf7f6af89da52da12b8b88f69b427e` |
| `assets-12-24/Fig1.png` | `2f7393094fec3ce557c9db1c1e5461582afff56819f07ee385572017d2dc5448` |

### 首先核对数学命题

令 $n=L^2$，$T$ 为从所有站点中删去随机掩码 $S$ 后的集合。对固定电路和固定掩码先计算 TV，再对两者独立取平均。对于所有充分大的固定深度，存在只依赖于深度的 $c_d,C_d>0$，使得对每个 $L\ge2$、$0\le w\le\lfloor L/4\rfloor$ 和 $0\le\gamma\le1$，

$$
\mathbb E_{U,S}\,\mathrm{TV}(p_{U,T},q_{U,T,w})
\le C_d\bigl(n e^{-c_d w}+e^{-c_d n\gamma}\bigr).
$$

| 论文位置 | 首选 Lean 入口 | 审查重点 |
| --- | --- | --- |
| Methods 493–499，SM 123–135 | [ArxivBounds.both](Paper/ArxivBounds.lean#L31) 和 [basic_accuracy](Paper/ArxivBounds.lean#L54) | 在相同测度和常数下串联公平回填、强界和基础界。另证正文定理 1 对应的编码输出误差。 |
| Methods 503–511，SM 1735–1822 | [SpecialRefined.refined](Paper/SpecialRefined.lean#L100) | 两个指数前的系数不同。量词先选深度，再选常数。`retained_transfer` 另证可积性，`filled_le_retained` 控制公平回填后的误差。 |
| `eq:runtime`，正文 514–524 · `sm:eq:time`，SM 238–292 | [ColumnTheorem.polynomial_time](Paper/ColumnTheorem.lean#L57) · [ColumnProgram.sample](Paper/ColumnProgram.lean#L94) | 同一个逐位程序。输入查询按固定多项式计费，每组种子耗时至多 $C(n/\epsilon)^q$，平均 TV 至多 $\epsilon$。 |
| `thm:main2`，正文 237–239，先前的固定编码版本 | [ArxivTwo.depolarizing](Paper/ArxivTwo.lean#L57) | 对 $0<\epsilon\le1$，当 $n\gamma\ge K_d\log(2/\epsilon)$，编码输出的均值 TV 至多为 $\epsilon$。核对 [Readout.error](Paper/Readout.lean#L153) 的两项。 |
| 正文 292，SM 1822 | [ArxivTwo.constant_count](Paper/ArxivTwo.lean#L77) | 固定精度，充分大格子可取等号。实际使用短窗口。理想掩码的期望大小恰等于阈值，取整后不超过该值。 |
| `cor:fixed`，SM 1863 | [SpecialMarginal.marginals](Paper/SpecialMarginal.lean#L193) | 任意实数 $a,b>0$，$k\ge K_d(a+b+3)\log n$ 且 $k\le n$。失败概率对均匀大小为 $k$ 的掩码和电路联合计算。没有逐掩码保证。 |
| `cor:readout`，SM 1826 | [ArxivTwo.channel](Paper/ArxivTwo.lean#L42) 和 [SpecialNonunital](Paper/SpecialNonunital.lean) | 同一固定读出信道下以有效率替代 $\gamma$。非保幺推论包括任意固定正实指数和 $\log(1/\epsilon(n))=o(n)$。 |
| `sm:obsprop`，SM 1936–2040 | [ProductSampler.sampling](Paper/ProductSampler.lean) 和 [ArxivObservable.estimate](Paper/ArxivObservable.lean#L47) | 各站点可有不同信道和基。最小有效率控制平均 TV。对同一电路独立抽样，计算估计量平均绝对误差，包含函数取值近似。 |
| `cor:diagonal`，正文 367–369 | [ArxivObservable.diagonal](Paper/ArxivObservable.lean#L88) | 在退极化下取局部容差 $\epsilon/3$。充分阈值 $3K_d\log(2/\epsilon)$ 对任意固定乘积基都给出总平均绝对误差 $\le\epsilon$。被估量以联合测量结果上的对角函数期望定义。 |
| 正文 365，SM 2053–2058 | [PairedParity.half_error](Paper/PairedParity.lean#L126) | $n=2m$，欧氏算子范数误差 $\le1/2$，至少需要 $(3/4)2^m$ 个乘积项。允许非对角因子。这条下界只涉及表示规模。 |
| SM 1853、1980–1988 | [SingleQubit](Paper/SingleQubit.lean) | $L=1$ 时门列为空，直接抽一次均匀字即可。另给定近似读出概率的证明。 |

## 从结论回溯证明

1. **物理模型。** [Circuit](Paper/Circuit.lean#L73) 按图 1a 的左上角零基坐标采用 H0、H1、V1、V0。基础提交 `39450cf` 的 `Paper` 后两层相反。独立的 `Unconditional` 仍按其原始约定。`audit/Contracts.lean` 对四个匹配的定义逐层检查。
2. **门群。** [SpecialHaar](Paper/SpecialHaar.lean) 将 U(4) 门按行列式相位映到闭子群 SU(4)，证明推前是归一化 Haar 测度，并取独立乘积。[PhaseCircuit](Paper/PhaseCircuit.lean) 证明所有门相位只改变整体相位。对取整后的门，逐项取整可以破坏相位等价。[PhaseMean](Paper/PhaseMean.lean) 在改变相位后的真实输入上重新应用精度估计。[SpecialReadout](Paper/SpecialReadout.lean) 先对 U(4) 做左平移，再对共轭后的可测相位映射使用 [PhaseReady.ready](Paper/PhaseReady.lean)。没有假设取整与相位变换可交换。
3. **两种次序。** [BandGeometry](Paper/BandGeometry.lean) 为同一掩码定义两组前缀和未读块。[BandChain](Paper/BandChain.lean) 用精确前缀概率给出两次比较，覆盖零概率前缀。[BandMean](Paper/BandMean.lean) 和 [BandSum](Paper/BandSum.lean) 对实际电路、掩码取期望，最后将 $\ell^1$ 除以二。采样器始终按物理行序运行。
4. **空间界。** [BandColumns](Paper/BandColumns.lean) 只转置粗网格上的证明对象。分别选择投影互异的代表块，取未读块所占行数与列数的最大值。未读块须避开记录与两个端点。[BandIncrement](Paper/BandIncrement.lean) 对有限批次做逐点揭示。[BandRow](Paper/BandRow.lean) 控制行序误差。[BandReserve](Paper/BandReserve.lean) 把每个完整过去行的第零列块留到最后，容许空批次和与已删除块的重合。
5. **随机擦除。** [BandSplit](Paper/BandSplit.lean) 先固定外部掩码。[BandMask](Paper/BandMask.lean) 对真实过去行上的随机代表调用 [SingleSiteConcrete](Paper/SingleSiteConcrete.lean)，将每个叶子接到 `whole_bound`。成功次数为零和 $\gamma=0,1$ 均允许。与正文推导的差异是先保留未来行数 $f$ 和右侧列数 $t$，只截断随机成功次数。[BandTail](Paper/BandTail.lean) 和 [BandScale](Paper/BandScale.lean) 给出统一的指数常数。
6. **消除多余因子。** [BandCorner](Paper/BandCorner.lean) 证明每个 $(f,t)$ 至多出现 $D_d^2$ 次。几何级数在擦除项上只产生深度常数。[BandAggregate](Paper/BandAggregate.lean) 允许窗口项暂时多付多项式代价。令 $y=n e^{-cw/3}$。若 $y\ge1$，用 TV 上界 1。若 $y\le1$，用 $n^3e^{-cw}=y^3\le y$。这一处理无法消除擦除项前的 $n$，所以必须先证明角落求和。[TheoremTwo.bounds](Paper/TheoremTwo.lean#L94) 构造所有中间前提，小格子通过增大深度常数覆盖。
7. **精度。** $w_*=\lceil K_d\log(2n/\epsilon)\rceil$，若 $w_*>L/4$ 则取全历史。编码版本给窗口项 $\epsilon/2$，给门与保留位转移 $\epsilon/4$，给掩码和回填 $\epsilon/4$。[BandBudget](Paper/BandBudget.lean) 对窗口、输入和整数查询位数、切口赋值数给出独立上界。门系数的具体取整在 [GatePrecision](Paper/GatePrecision.lean)。
8. **定理 2 的运行时间。** [ColumnContract.run_eq](Paper/ColumnContract.lean#L73) 证明后缀表收缩等于全局整数分子。[ColumnBitDraw](Paper/ColumnBitDraw.lean) 与 [ColumnBitSweep](Paper/ColumnBitSweep.lean) 把逐位运算接到完整抽样器。新的退极化入口直接处理原始门和噪声近似，另用 [ColumnAccuracy](Paper/ColumnAccuracy.lean) 证明平均误差。详见 [成本审查指南](THEOREM2.md)。
9. **乘积基。** [ProductEffects](Paper/ProductEffects.lean) 从局部 Kraus 表示推出联合测量恒等式。[ProductKernel](Paper/ProductKernel.lean) 将最小替换率提为共同掩码，包含全部替换的端点。其余替换在完整保留串抽出后进行。[ProductRounding](Paper/ProductRounding.lean) 对给定保留结果的二进制输出概率向下取整。`seed_law` 证明均匀随机字的分布。[ProductLaw](Paper/ProductLaw.lean) 和 [ObservableMean](Paper/ObservableMean.lean) 分别控制后处理和独立样本的均值误差。

## 复核方式

在 `lean/` 下运行。命令使用 Python 3.9 以上版本和项目锁定的 Lean 4.19.0。下方的 ZIP 路径需指向对应的源文件导出。

```sh
python3 check_arxiv.py --zip /path/to/overleaf.zip --claim thm:main2 --check-log
python3 check_arxiv.py --claim eq:refined
lake exe cache get
lake build
python3 check_arxiv.py --claim thm:main2 --trace
python3 check_arxiv.py --claim eq:runtime --trace
python3 check_arxiv.py --claim sm:eq:time --trace
lake env python3 -m unittest -v test_verify test_arxiv
lake env python3 verify_paper.py
```

### 给审查者和自动化工具

`--trace` 由 [Trace.lean](audit/Trace.lean) 从已编译环境读取定理类型、模块、起止行以及两个直接引用列表。`statement_refs` 来自命题本身，`body_refs` 来自证明项，均只包含项目内声明。省略 `--claim` 时返回整个索引，`declarations` 列出登记的已验证入口，`related_declarations` 单列仅有局部关联的参考声明。追溯下一层可传入完全限定的声明名。

```sh
lake env lean --run audit/Trace.lean Paper.TheoremTwo.bounds Paper.TheoremTwo.comparison
```

先读命题量词和 `remaining`，再按证明项展开。对 `eq:refined`，应能从 `Paper.SpecialRefined.refined` 走到 `Paper.TheoremTwo.bounds`。对 `thm:main2`，从 `Paper.ColumnTheorem.polynomial_time` 分别回溯 `Paper.ColumnTime.per_seed` 和 `Paper.ColumnTheorem.mean`。原固定编码结论仍可由 `Paper.ArxivTwo.depolarizing` 经 `channel` 回到 `Paper.PhaseReady.ready`。遇到中间定理的 `PairBound` 或 `Ready` 前提时，要向上查找构造该前提的证明。完整依赖检查由 [Replay.lean](audit/Replay.lean) 执行。导航命令所用的本地构建可能过期，源码行号匹配只是一项诊断。

用 `import Paper` 后的 `#print` 查看精确类型，用 `#print axioms` 查看传递公理。只需检查本次指定入口时可运行

```sh
lake env lean --stdin <<'LEAN'
import Paper
#print Paper.SpecialRefined.refined
#print Paper.ColumnTheorem.polynomial_time
#print axioms Paper.ColumnTheorem.polynomial_time
#print Paper.ArxivTwo.depolarizing
#print Paper.Readout.error
#print axioms Paper.ArxivTwo.depolarizing
#print axioms Paper.ArxivObservable.diagonal
LEAN
```

[check_arxiv.py](check_arxiv.py) 校验版本、定位和登记的定理名。未提供 ZIP 时 `zip_verified` 为假。`--check-log` 核对库源码和验证配置的摘要及成功记录。日志没有签名，独立复核需要重跑 Lean。`--require-full` 遇到未闭合条目返回 2，索引或版本错误返回 1。索引含 24 个带标签环境与 8 个额外论证，`related_only` 只供查找关联代码。`proved` 仅指 `what` 描述的目标，不表示相邻段落也已证明。全文与数学模型的对应仍需人审。

## 待完成的发布条件

- **计算复杂度。** [ColumnTime](Paper/ColumnTime.lean) 对退极化主定理计入输入查询、窗口、整数程序和每个种子的完整开销。非算术操作采用显式扫描和控制预算。编译器、物理机器的逐步执行、其他信道与可观测量的端到端时间未作认证。
- **输入模型。** 退极化采样器采用逐门可测、符合指定绝对精度的定点回答。一般信道的证明仍对精确旋转后的门和读出参数编码。乘积基版本使用条件二进制阈值，SM S7 还给出了五标签实现和近简并谱基处理。后两项未逐条形式化。
- **深度与其余结论。** 结论中的 $16\le d_0$ 是存在阈值的下界。未证 $d_0=550$，也未证所有固定循环次序。S8 的二维远离均匀分布及全连接随机匹配界仍待证明。部分局部引理采用不同证明路线，需核对原文单独陈述的全部参数域、事件和常数。
- **范围。** 数值实验、资源外推和历史分支的所有条件命题不在本次强界认证范围内。全库检查的信任边界见 [验证指南](README.md)。
