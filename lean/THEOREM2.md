# 12 月 29 日稿的定理 2 · 三列整数采样器

这条独立证明来自 [2026 年 12 月 29 日的提交 `ee08158`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/ee08158daed050e5009f8c280eb958248c98f0fe)。统一库保留原采样程序，将对应模块移到 [`Paper/Seeded/`](Paper/Seeded/)，声明使用 `Paper.Seeded` 前缀。[历史索引](audit/arxiv.json) 和 [查询脚本](check_arxiv.py) 中的适用范围与待核内容只对应这份旧稿。

**12 月 30 日稿** 的 23 项命题见 [当前审查指南](ARXIV.md) 和 [全文检查器](arxiv_full.py)。其中 [统一主定理](Paper/ArxivResults.lean#L35) 支持任意固定循环顺序和 $d\ge550$，[统一精度定理](Paper/UniformAccuracy.lean#L66) 覆盖 $0<\epsilon<1$。下文的三列采样器使用固定门序，充分深度由存在性证明给出，单独核验它的时间和误差。

[主声明](Paper/Seeded/ColumnTheorem.lean#L57) · [整数程序](Paper/Seeded/ColumnProgram.lean#L94) · [独立命题检查](audit/Contracts.lean#L2105) · [依赖检查](audit/Replay.lean) · [小规模对照](audit/ColumnSmoke.lean)

## 适用范围

对应 [2026 年 12 月 29 日 17:02（UTC+8）的原稿索引](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/ee08158daed050e5009f8c280eb958248c98f0fe/lean/ARXIV.md) 正文 237–241、503–524 行的 `eq:refined` 和 `eq:runtime`，以及补充材料 S1 的输入模型和 S2 的式 `sm:eq:time`。$n=L^2$，$L\ge2$。采用图 1a 的 H0、H1、V1、V0 循环，门为独立 Haar SU(4)，噪声为末层退极化。可在 [电路定义](Paper/Seeded/Circuit.lean#L73) 中核对层编号。

[`Paper.Seeded.ColumnTheorem.polynomial_time`](Paper/Seeded/ColumnTheorem.lean#L57) 对每个充分大的固定深度给出整数 $t>0$。令 $K=t/\log 2$，取 $0<\epsilon\le1$。若

$$
n\gamma\ge 3K\log(2/\epsilon),
$$

则同一个 [`sample`](Paper/Seeded/ColumnProgram.lean#L94) 满足

$$
\begin{aligned}
  &\forall U,a,\quad \mathrm{time}(U,a)\le C(n/\epsilon)^q,\\
  &\mathbb E_U\,\mathrm{TV}\bigl(P_{U,\mathcal D_\gamma},\mathrm{Law}_a[\mathrm{sample}(U,a)]\bigr)\le\epsilon .
\end{aligned}
$$

时间界适用于每组种子 $a$ 和每份符合假设的电路输入。误差先固定电路，取均匀独立的三组随机字所诱导的分布，再算 TV，最后对电路取平均。$C,q$ 可以依赖固定深度和输入查询成本。它们先于 $\epsilon,L,\gamma$、近似值、电路和种子选定。系数 3 可以吸收进论文的深度常数。证明使用 Methods 的 $\log(2/\epsilon)$，在 $\epsilon$ 接近 1 时仍为正。

## 数值输入和选参

- 公开输入是目标精度指数 $m$。给定实数目标，[`choose`](Paper/Seeded/ColumnParameters.lean) 证明可选 $\epsilon/2\le 2^{-m}\le\epsilon$。程序接收整数 $m$，不读取精确实数 $\epsilon$。深度相关的 $t$ 是定理保证存在的固定参数，代码没有给出最小可用的数值。
- 令 $s=\lfloor\log_2 n\rfloor+1+m$，$b=s+3$。若 $t(s+1)\le\lfloor L/4\rfloor$ 就用该窗口，否则用全历史 $L$。[`align`](Paper/Seeded/ColumnParameters.lean#L74) 证明这与取分析容差 $\delta=n/2^s$ 的实数公式一致。$\epsilon/4\le\delta\le\epsilon$ 解释了额外的常数。两种窗口都已计入时间。
- 令 $p=n+1+6dn+(n+b)$。逐门查询使用同一个可测编码函数 $E$。门的每个实部、虚部用 $p+2$ 位小数，噪声率用 $b+1$ 位小数。允许有符号整数分子，误差可正可负，绝对值至多为相应网格单位。[`Accurate`](Paper/Seeded/ColumnOracle.lean) 给出精确条件，`inhabited_inputs` 证明这些输入条件可满足。输入布局包括按层列出的固定电路连线。
- [`loadCode`](Paper/Seeded/ColumnProgram.lean#L31) 缓存每门 16 个复系数。[`round_cost`](Paper/Seeded/ColumnOracle.lean) 证明二进制右移对负奇数也正确。[`mass_error`](Paper/Seeded/ColumnPrecisionRule.lean#L82) 证明近似联合质量的误差。[`clip_error`](Paper/Seeded/ColumnNoise.lean) 覆盖噪声近似稍微越过 0 或 1 的情形。没有从近似输入推断精确实数向下取整的步骤。
- [`queryBill`](Paper/Seeded/ColumnTime.lean) 对每个 $f$ 位实分量按 $A(n+f+1)^r$ 收费。$A,r$ 是输入模型给定的任意固定自然数。总共至多 $32dn+1$ 次。已有整数输入时可置 $A=0$。这是对 S1 近似访问假设的明确建模。可测性用于定义平均误差，本身不能保证近似器可以多项式时间运行。

## 从程序回溯到整数参考值

| 待核对的等式或数量 | 定理入口 | 检查方法 |
|---|---|---|
| 原算法的联合分子 | [GateHistory.expansion](Paper/Seeded/GateHistory.lean#L247) | 每个门出现位置记录两份输出，第二份权重取共轭。逐站点检查最终串一致、窗口记录和目标位。等式在高斯整数环上成立。 |
| 重新排列求和 | [ColumnPack.sum_packed](Paper/Seeded/ColumnPack.lean#L60) · [query_width](Paper/Seeded/ColumnPack.lean#L143) | 用起点列和该列较早出现次数标记门。重复边保留独立位置。填充槽固定为默认值，使每个全局历史恰好出现一次。 |
| 三列局部性 | [ColumnLocal.local_eq](Paper/Seeded/ColumnLocal.lean#L58) | 输入位取决于此前最后一次写入。起点在列 $c$ 的门只读 $c-1,c,c+1$ 的标签，边界标签可以补默认值。 |
| 收缩值 | [ColumnContract.run_eq](Paper/Seeded/ColumnContract.lean#L73) | 将逐列结果接回 [IntegerQuery.numerator](Paper/Seeded/IntegerQuery.lean)。纸稿从左向右描述收缩，程序反向构造后缀表，测量顺序仍是物理行序。 |
| 逐位实现 | [ColumnFactorBits.cell_spec](Paper/Seeded/ColumnFactorBits.lean#L207) · [ColumnRefine.refine_execute](Paper/Seeded/ColumnRefine.lean#L172) | 局部因子和转移表都用有符号位串加乘。检查地址、对照值和费用三者。 |
| 条件抽样 | [ColumnBitDraw.draw_spec](Paper/Seeded/ColumnBitDraw.lean#L82) · [ColumnBitSweep.run_spec](Paper/Seeded/ColumnBitSweep.lean) | $u+v>0$ 时用 $u2^b<(r+1)(u+v)$ 决定比特。分母为零时按参考算法使用半数阈值。每个保留位算两个分子，先前输出只计算一次。 |
| 含噪输出 | [ColumnSample.law](Paper/Seeded/ColumnSample.lean#L65) · [ColumnProgram.law_eq](Paper/Seeded/ColumnProgram.lean#L103) | 三组 $n$ 个 $b$ 位字分别抽掩码、驱动保留位、回填。总随机位数 $3nb$。遍历所有种子只用于定义概率。 |
| 与精确目标比较 | [ColumnAccuracy.accuracy](Paper/Seeded/ColumnAccuracy.lean#L114) · [ColumnTheorem.mean](Paper/Seeded/ColumnTheorem.lean#L32) | 在精确前缀权重下支付数值误差。退极化在计算基直接分解为公平替换，原门无需再做精确基变换。Haar 转移只对精确 Born 定律使用相位不变性。 |

## 怎样复核时间界

记 $H=d(w+2d+1)$，$Q=16^H$。每个槽存储两份两比特输出。每列最多 $H$ 个槽，未使用槽受填充检验约束。表用相邻两列作键，每次物化 $Q^2$ 个值，之后复用。每格对 $Q$ 个标签求和，读取上一张表时允许线性扫描全部 $Q^2$ 个键。令 $M$ 为一次局部因子的字操作预算。

[`ColumnDP.execute_ops`](Paper/Seeded/ColumnDPCost.lean#L124) 证明一次转移程序的计数器恰为

$$
2Q^2+LQ^2\left[Q(M+Q^2+4)+1\right]+Q(Q^2+2).
$$

该式依次包含终端表、$L$ 张转移表和左端求和。每个未擦除站点要执行两次这样的程序。[`ColumnGrowth.poly_alphabet`](Paper/Seeded/ColumnGrowth.lean#L87) 将 $Q$ 的指数转化为固定深度下的多项式上界，覆盖短窗口和全历史两条分支。这里没有使用任何经验性收缩宽度或实际计时数据。

### 计数器的定义和信任边界

| 成本 | 证明中如何处理 |
|---|---|
| 位运算 | [BinaryCost](Paper/Seeded/BinaryCost.lean) 采用符号位加二进制绝对值，逐位证明进位、借位、比较和移位相乘。[`ColumnArithmetic.correct`](Paper/Seeded/ColumnArithmetic.lean#L261) 处理高斯整数加乘、阈值、地址。绝对值至多 $2^k$ 的输入，每个复合字步骤允许 $16\cdot100(2k+6)^2$ 个基本位操作。 |
| 局部因子 | [`factorOps`](Paper/Seeded/ColumnSchedule.lean#L35) 按过滤出的门数计费。[`setupRate`](Paper/Seeded/ColumnFactorBits.lean) 对每个候选门计入按索引读取整个门列表的预算，未通过过滤的门也计费。[`cell_spec`](Paper/Seeded/ColumnFactorBits.lean#L207) 保证单次局部调用的逐位费用在预留值内。 |
| 输入与中间数 | [`profile`](Paper/Seeded/ColumnProfile.lean#L18) 包含原始输入字长、双列键位数、转换费用、扫描上界和峰值。[`products_le`](Paper/Seeded/ColumnLocal.lean) 先控制任意子积，再由 [`execute_within`](Paper/Seeded/ColumnDPCost.lean#L163) 控制各表、部分和及相消前的乘积。这里采用较宽的多项式寄存器界，没有声称最优字长。 |
| 采样控制 | [`setup_covers`](Paper/Seeded/ColumnSweep.lean#L73) 覆盖真实层列表、窗口和反向光锥。[`overhead`](Paper/Seeded/ColumnSample.lean) 为每个输出位分别预留重建补集的费用。[控制与读出](Paper/Seeded/ColumnBitSweep.lean) 对每一个站点保留固定费用，删除站点可跳过转移。 |
| 总时间 | [`per_seed`](Paper/Seeded/ColumnTime.lean#L47) 汇总查询、参数准备、转换和每个种子的执行费用。[`ColumnBudget.polynomial`](Paper/Seeded/ColumnBudget.lean#L120) 和 [`ColumnTime.polynomial`](Paper/Seeded/ColumnTime.lean) 给出统一多项式。 |

**模型边界。** 定理证明的是代码定义的位成本。算术部分给出有符号位串运算和结果等式。列表操作、循环控制、索引、字段搬运、掩码与回填采用显式的扫描和字操作预算。计数器用于证明，不递归计入维护计数器本身的费用。输入预言机按上表假设收费。这里没有将 Lean 编译产物逐指令对应到通用图灵机、CPU 或真实运行秒数。更换数据结构、查询接口或基础操作价格时，需要重新核对计费。当前证明也没有推导其他读出信道所需的谱分解费用。

## 独立运行和机器审查

在 `lean/` 目录使用锁定工具链运行。`check_arxiv.py --claim` 在本地查询旧索引。使用 `--zip` 时需提供 12 月 29 日的 Overleaf 导出包。旧索引的 `--require-full` 会因旧稿中的待核项返回 2。使用 `--trace` 需要先构建统一库。

`--check-log` 从本地 Git 历史读取 [原始验证日志](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/ee08158daed050e5009f8c280eb958248c98f0fe/lean/paper_verification.txt)，校验日志摘要和 205 个库文件的原始摘要。合并时除了迁移命名空间，还在 [grow_mono](Paper/Seeded/SwapScheduleConcrete.lean#L266) 中将一次 `unfold` 改成 `simp only`，避免重复生成同名的 `FinalLayer.grow.eq_def`。检查旧日志时，脚本精确还原这两项改动。浅克隆可用 `--check-log /path/to/ee08158-report.txt` 指定原始文件。该记录只覆盖当时的构建。检查合并后的代码请使用 `verify_paper.py`，它在临时输出目录重新编译并重放项目声明。

```sh
python3 check_arxiv.py --claim thm:main2
lake build
python3 check_arxiv.py --claim thm:main2 --trace
python3 check_arxiv.py --claim eq:runtime --trace
python3 check_arxiv.py --claim sm:eq:time --trace
lake env lean -DwarningAsError=true audit/Contracts.lean
lake env lean -DwarningAsError=true --run audit/ColumnSmoke.lean
lake env python3 -m unittest -v test_verify test_arxiv
lake env python3 verify_paper.py
```

先用 [`Audit.SeededColumns`](audit/Contracts.lean#L2105) 检查展开后的命题。时间界要读取 `sample` 的 `.ops`，误差界要读取同一次调用的 `.val`。两处的输入、精度和种子类型应完全相同。再按 [Replay 的六组依赖检查](audit/Replay.lean#L996) 复核。

1. [总定理](audit/Replay.lean#L1058) 要分别走到 [逐种子时间](audit/Replay.lean#L1031) 和 [平均误差](audit/Replay.lean#L1044)。时间一侧应检查查询费用、转换、两次联合质量计算和参数的量词顺序。平均误差一侧应检查可测性、原始电路的 Born 分布、输入近似和零分母分支。
2. 从时间一侧检查 [二进制抽样](audit/Replay.lean#L1018)，从误差一侧检查 [整数分子等式](audit/Replay.lean#L996)。全局历史枚举只允许出现在参考值和正确性证明中。要判断实际计算路径，请展开 `ColumnProgram.sample` 的定义，区分程序调用和证明引用。
3. 单独检查 [寄存器与扫描上界](audit/Replay.lean#L1007)。`ColumnProfile.profile` 是并列的资源核查命题，汇集总定理没有直接列出的上界。依赖检查可以发现误接旧实现的情况。证明项中出现某个名字本身不能保证成本模型符合预期。

需要查看某个声明的直接依赖时可以运行

```sh
lake env lean --run audit/Trace.lean Paper.Seeded.ColumnTheorem.polynomial_time Paper.Seeded.ColumnTime.per_seed Paper.Seeded.ColumnProgram.execute_spec Paper.Seeded.ColumnBitDraw.draw_spec
```

[`ColumnSmoke.lean`](audit/ColumnSmoke.lean) 包含一个相消算例。两门分别横跨列切口和作用于最后一列，四个输出振幅为 $0,4,2,-2$。逐项对照全局枚举的整数分子和抽样结果，另测空门列表、零分母、掩码、整套二进制调用和 289 对有符号输入。普遍的等式由 Lean 证明。
