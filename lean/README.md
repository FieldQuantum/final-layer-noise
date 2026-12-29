# 二维浅随机线路末层噪声采样的 Lean 验证

审查 Overleaf 的 arXiv 稿请先读 [逐项索引与复核路线](ARXIV.md)。式 (11a) 见 [SpecialRefined.refined](Paper/SpecialRefined.lean)，定理 2 的多项式时间和平均 TV 保证见 [ColumnTheorem.polynomial_time](Paper/ColumnTheorem.lean#L57) 及[位成本审查指南](THEOREM2.md)。`Paper` 的电路已按图 1a 对齐为 H0、H1、V1、V0。`Unconditional` 保留原来的独立模型。两库的阈值不可直接互换。

具体物理模型的入口是 [Paper 证明指南](Paper/README.md)。[主定理](Paper/MainTheorems.lean)给出理想算术下的误差界，[有限精度推论](Paper/Consequences.lean)把形式化推进到使用有限随机字的保留位采样，[信道读出](Paper/Readout.lean)继续控制掩码和回填概率的取整误差。可以先读[独立类型检查](audit/Contracts.lean)，直接检查结论、量词顺序和假设。

[Unconditional 证明指南](Unconditional/README.md)介绍另一条推导。它针对具体的二维 Haar 线路，给出显式的充分深度阈值 `(10 ^ 32) ^ 4`。导入 `Unconditional` 即可使用 [四条主定理](Unconditional/MainTheorems.lean)。有限精度结论使用给定的误差预算，整数采样器的构造见 `Paper`。

本目录另保留历史库 `FinalLayer`。其中的部分输入类型已被[证明不可构造](Paper/VacuityAudit.lean)。历史库中很多代数与概率引理仍被具体证明复用。下文的历史说明仅描述给定假设下的推导。

## 复现与审计

在仓库根目录执行以下命令。需要 elan、Git 和 Python 3.9 以上版本，首次准备依赖时需要网络。保留 [Lake 锁文件](lake-manifest.json)，工具链为 Lean 4.19.0。

```sh
cd lean
lake exe cache get
lake build
lake env python3 -m unittest -v test_verify test_arxiv
lake env lean -DwarningAsError=true --run audit/SweepSmoke.lean
lake env lean -DwarningAsError=true --run audit/ColumnSmoke.lean
lake env python3 verify_paper.py
```

`lake build` 的默认目标包括 `FinalLayer`、`Paper` 和 `Unconditional`。最后一条命令在独立目录中联合检查这三个库，支持 `-j 1` 限制同时编译的模块数。只需复查历史库时运行 `lake env python3 verify.py`。两个入口生成的日志分别见 [paper_verification.txt](paper_verification.txt) 和 [verification.txt](verification.txt)。并发构建时文件完成顺序可变。仓库提供了 [GitHub Actions 配置](../.github/workflows/lean.yml)。

| 环节 | 自动检查内容 | 解读 |
| --- | --- | --- |
| 源码与依赖 | [verify.py](verify.py) 对照根文件和递归清单，检查重复、遗漏、依赖环、占位符、危险声明和选项。核对 Lean、mathlib 版本，各依赖的 Git 提交与受跟踪文件。联合检查另核对历史库相对 `a445848` 的固定摘要 | 仅允许历史库原有的三处和 `Unconditional` 原有的十处局部心跳预算。静态扫描只作为早期诊断 |
| 独立编译 | 清空项目对象搜索路径，使用临时输出目录，按依赖顺序编译各文件，警告视为错误。结束时重新比较源码与验证配置 | 项目目录里的旧 `.olean` 不能补上漏编模块。外部依赖仍使用其编译缓存 |
| 公开入口 | 逐条核对历史库的 410 条和 `Unconditional` 的 400 条公开定理的公理报告。对[指定入口](verify_paper.py)做单项回归，再编译 [Contracts.lean](audit/Contracts.lean) | 定理名保留而结论变弱、额外要求一个前提等改动可能只在类型检查中暴露 |
| 逻辑依赖 | [Replay.lean](audit/Replay.lean) 从导入模块拥有的声明枚举根，覆盖私有引理、定义和自动生成的安全声明。拒绝项目公理，传递公理限于 `propext`、`Classical.choice`、`Quot.sound`。29 个入口另检查关键依赖并禁用特定旧接口和反例模块 | 入口清单不决定全库审计的覆盖率。依赖检查只能说明某个声明出现于依赖闭包中 |
| 内核重放 | 从仅含外部导入的环境开始，逐模块调用 Lean 的 `Environment.replay`，复核归纳类型、构造器、递归器和证明项，并检查所有目标名称均已加入。两个模块独立生成同名等式定理时，逐项比较包含证明项的整个 `TheoremVal`，仅在完全一致时共用一次重放 | Lean 跳过 unsafe 和 partial 辅助声明。审计会报告其数量，并拒绝任何被安全声明的依赖闭包引用的此类项目声明。计数包括自动生成的声明 |
| 负例与运行测试 | [test_verify.py](test_verify.py) 故意提供残缺报告、遗漏模块和同名同类型但证明项不同的定理等输入，并把含私有公理、私有未完成证明的独立对象直接送入审计器。[SweepSmoke.lean](audit/SweepSmoke.lean) 在两比特 Bell 对上穷举四组联合种子和两组边缘种子。[ColumnSmoke.lean](audit/ColumnSmoke.lean) 对比两种查询、掩码和逐位执行 | 测试检查流程及运行行为，普遍的分布等式见 [SeedSampler.lean](Paper/SeedSampler.lean) |

本地复核信任 Lean 工具链及内核、mathlib 等外部依赖的编译产物和本地运行环境。重放使用同一 Lean 内核。外部缓存未从源码逐项重放。源码摘要用于比较输入，无法替代对定义、物理模型及论文表述的人工核对。单元测试、示例和审计工具独立运行，不计入三个数学库的模块数。

## 增加或复核一条证明

1. 把新数学模块放在 `Paper/` 或 `Unconditional/`，在相应的 [Paper.lean](Paper.lean) 或 [Unconditional.lean](Unconditional.lean) 中直接列出。先运行 `lake build`。联合检查会自行发现所有模块和安全声明，包括私有引理。
2. 对关键结论，在 [Contracts.lean](audit/Contracts.lean) 中从论文的量词和概率空间独立写出预期类型，再用当前定理填充。优先检查先后量词、条件事件的质量、零概率分支、可积性和小尺寸例子。把新增的具名入口加入 [verify_paper.py](verify_paper.py)，便于单独检视它的公理。
3. 若某条几何或概率构造是证明的关键，在 [Replay.lean](audit/Replay.lean) 的 `checkPath` 中列出应当出现的依赖。新增整条检查时同步调整 [verify.py](verify.py) 中预期的路径条数。重构导致路径变化时，先核对替代推导和定理陈述。
4. 运行联合验证与单元测试。更新日志时先把标准输出写入临时文件，成功后再替换已知通过的记录。若失败，先查看首个出错模块。若只有内核重放失败，可对照日志的版本、输入摘要和报错的声明名，检查导入是否来自同一轮构建。

只查看一个定理的类型和逻辑公理时，可在完成 `lake build Paper` 后运行下列命令。它读取当前构建产物，适合定位问题。

```sh
lake env lean --stdin <<'LEAN'
import Paper
#check Paper.Readout.finite_nonunital
#print axioms Paper.Readout.finite_nonunital
#check Paper.Consequences.concrete_fixed_count
#print axioms Paper.Consequences.concrete_fixed_count
LEAN
```

## 历史库的条件定理

旧入口为 [FinalLayer.sampling_of_regions](FinalLayer/Chain.lean)。`PairRecords.region` 要求的 `LayerBoxes` 不可居住。该类型还有 `edge` 和 `mix` 分支，因此不能据此断言每个 `PairRecords` 都为空。具体模型使用 [FixedInterfaces.lean](Paper/FixedInterfaces.lean) 中的修复版本。以下保留旧推导的数学索引，公式编号来自早期稿件。

定理量化了满足几何条件和概率记录条件的模型。对给定的几何参数和块大小上界，存在统一的 $c,K>0$，使得

$$
\mathbb E_U\,\mathrm{TV}_{\rm out}
\le \mathbb E_{U,S}\,\mathrm{TV}_{\rm kept}
\le 24e^2 n^3\left(e^{-cw}+e^{-cn\gamma}\right).
$$

$w$ 为窗口宽度，$\gamma$ 为擦除率。若 $n\ge2$、$0<\varepsilon\le1$ 且 $w,n\gamma\ge K\log(n/\varepsilon)$，得到 $\varepsilon/2$ 的误差预算。此处是对线路和掩码平均的界。式中的概率解释要求把输入的非负权重和前缀表实例化为相应的物理分布。有限精度误差需要另行计入。

该定理仍有条件。上一版 `sampling_of_records` 在 `WholeData.history` 中要求给出双点界 S4。新入口通过 `RegionalHistory` 和 `PairRecords` 接收局部测量与矩形记录，由 `local_pair` 推出

$$
\mathbb E\!\left[\mathrm{mass}\,|\mathrm{spinCov}|\right]
\le 16e\left(N^2 e^{-R}+e^{-s}\right),
$$

其中 $s$ 是互异块行中的未读块数。这个常数对应 `LayerBoxes.scale` 中选择的充分条件。把实际的 Born 加权条件协方差写成左边的量，是构造每一步记录的责任。

## 从主定理回溯证明

| 位置 | 主要入口 | 已核验的推导 |
| --- | --- | --- |
| S1–S3、S40 | `prefix_change`、`whole_of_pairs` | 逐条件更新的 TV 界，揭示比特时的平均绝对增量及其求和 |
| S4–S7 | `local_pair`、`four_values`、`weighted_cov`、`cut_from_grid` | 布尔 Walsh 反演、四格行列式、零概率分支、分离支撑的交换消去 |
| S8–S23 | `rectangle_decay`、`projected_decay`、`endpoint_from_rectangles` | 在路径、支撑及尺度记录下，比较 Pauli 系数，控制正向碰撞量和反向受限交换轨迹，得到局部一阶矩界 |
| S24 | `assign_two_copies`、`joint_of_rectangles` | 模五选取分离子集，估计占据模式数，分别控制两个副本。两个副本可使用同一组随机门 |
| 平面分离、S35–S37 | `separation`、`boolean_cost`、`family_mass`、`pair_of_joint` | 开放方格的边界连通性，布尔函数展开，连通分量与多未读块事件的求和 |
| S41–S47 | `uniform_loss_rate`、`gate_deletion`、`single_data` | 单点删除，独立坐标重采样，反足方向，旋转门乘积测度，带符号测量表的求和 |
| 随机删除与最终误差 | `prediction_bound`、`retained_and_filled`、`sampling_of_regions` | 递推、成功行数二项平均、误差求和、共同随机回填下的 TV 收缩及对数阈值 |

两个证明细节与稿件的写法有差别。`Potential.lean` 和 `Boundary.lean` 用方格离散势函数证明边界连通。`Animals.lean` 在独立公平二元标记下要求一个连通集恰好是根分量。大小为 $a$ 的集合只需固定至多 $9a$ 个标记，由互斥性给出 $512^a$ 的计数上界。这个常数比原稿宽。`Activities.lean` 和 `Families.lean` 配套调整了求和参数。

## 局部线路证明与独立推论

历史入口的 `PairRecords.region` 要求 `LayerBoxes`。它经过 `LayerEndpoint`、`LayerInput`、`BoxSchedule` 追溯到归一化输入向量、门的局部收缩、交换权重及路径记录。原接口中的零区域分支有矛盾，具体构造需要采用修复版。

| 文件 | 结果及输入 |
| --- | --- |
| `Pauli.lean`、`TensorSwap.lean`、`Haar.lean`、`GateUpdate.lean` | 对显式复 Pauli 矩阵证明共轭轨道与双副本完备性。在归一化左不变测度和可积测试下，`haar_pauli_update` 给出 15 项均值，`haar_swap_update` 给出单线交换到恒等与全交换各 $2/5$，`haar_qubit` 给出单比特公式。|
| `Transfer.lean`、`Generated.lean`、`Trajectories.lean`、`Schedules.lean` | 由空系统开始添加比特并做交换更新。`generated_purity` 从核的对偶性导出纯度不等式。`generated_step` 选取最大的后续分支构造四层估计，`scheduleForward` 将满足覆盖与规模记录的调度转为 `Forward`。|
| `GatePass.lean`、`PauliPaths.lean`、`PauliComparison.lean` | `kernel_haar` 验证单边转移核。`sweep_transport` 将单门 Haar 平均沿按海森堡顺序排列的门表迭代。`trace_support` 在有限层中追踪非恒等支撑，允许路径合并。`projected_from_layers` 结合初始逐项控制、松弛展开、联合态交换期望及矩形质量记录构造 `ProjectedMoment`。|
| `Parseval.lean`、`CellFilters.lean`、`Restriction.lean` | `flip_parseval` 用坐标翻转消去交叉项。未占据单元格的投影收缩 $L^1$，占据投影至多付出因子 2，固定两个端点至多付出因子 4。`projection_of_conditioning` 在条件化前后的范数恒等式及系数平方和记录下构造 `LocalProjection`。|
| `EdgeCoefficients.lean`、`BasisChange.lean`、`SwapSeed.lean`、`SwapFlow.lean` | `intertwine` 逐项证明一条边的两种更新相容。`relaxed_expansion` 和 `flow_basis` 从初始系数开始，迭代至整个有限门表。|
| `Partition.lean`、`PartEdge.lean`、`Factoring.lean`、`MarkedRegion.lean` | 给每根线分配区域标签。若每个门的两根线标签相同，`independent_flow` 将交换权重分解为各区域的乘积，允许不同区域的门任意交错。`separated_expansion` 和 `permitted_of_hits` 给出受限 Pauli 比较所需的松弛展开和终端支撑限制。|
| `ManySwap.lean`、`Entangled.lean`、`Purification.lean` | 逐矩阵元验证任意有限子集上的交换展开。`joint_input_swap` 对任意归一化的联合纯化向量证明带有闲置线对角因子时的交换期望上界。允许不同矩形之间有纠缠。|
| `LayerInput.lean`、`LayerBoxes.lean` | `integrated_swap` 允许条件态依赖外部随机变量。`layer_moment` 推出受限矩的系数比较。`local_from_layers`、`endpoint_record` 和 `layer_boxes` 把这些结果接入 S24 到 S4 的证明。|
| `Moments.lean`、`Channels.lean`、`Window.lean` | S52 的协方差平方和控制，共同本征基下的读出分解、幅度阻尼和非保幺参数界，以及指数条带成本在对数宽度下的多项式上界。|

## 两种表示的核验

对交换支撑 $S$，记 $Q_S(p)=2^{-|S|}\mathbf 1_{\mathrm{supp}(p)\subseteq S}$，$K_e(p,q)$ 是单个 Haar 门的 Pauli 转移核。若边 $e$ 两端的交换标签不同，Lean 验证了逐项恒等式

$$
\sum_p Q_S(p)K_e(p,q)=\frac25\left(Q_{S\setminus e}(q)+Q_{S\cup e}(q)\right).
$$

两端标签相同则结果是 $Q_S(q)$。这一步在任意输入态上取期望之前成立。对每个允许占据的站点，初始系数为恒等分量 1、每个非恒等分量 $1/3$。令 $w_i$ 为第 $i$ 个区域的交换权重，$H_i$ 为交换支撑。对任意交错的区域内门表，`separated_expansion` 由此推出

$$
b_t(q)=\sum_{(H_i)}\left(\prod_i w_i(H_i)\right)Q_{\cup_i H_i}(q).
$$

分解的是松弛后的交换权重。`joint_input_swap` 允许在所有矩形上取一个联合输入向量。纯化寄存器可包含闲置线及外部自由度。

## 实际依赖与适用范围

历史库在根文件之外有 75 个模块、410 条公开定理，较最初的 147 条增加 263 条。早期记录用 Lean 的 `CollectAxioms.collect` 从历史入口回溯，访问到其中 373 条，计入主定理自身。其余 37 条包括单比特和交换基下的 Haar 公式、通道推论与复杂度不等式。例如主证明在 Pauli 表示中使用 `kernel_haar`，交换表示中使用给定的核与调度。`haar_swap_update` 单独证明了该核的局部物理来源。`separated_expansion` 对整个有限门表验证两种表示的一致性，这一步依赖 `LayerInput.run` 中每个门两端同属一个区域的几何条件。

## 对照 S8 时要检查的数值条件

设单个矩形的闲置线数为 $j$，前向碰撞对数上界为 $F$，反向完整四层组数为 $g$，占据与空单元格的计数参数为 $k$，期望每个矩形提供的衰减量为 $\ell$。`BoxSchedule.depth` 要求

$$
j\log 2+F+2\ell \le \frac{\log(5/4)}{144}\,gk.
$$

若每个缺陷块最多涉及 $L_0$ 个细分单元格，`LayerBoxes.scale` 还要求 $\ell\ge 50(3L_0+49)$。这两条是形式化证明中采用的充分条件。前者须由实际的正反向传播和几何估计给出，后者吸收模式计数、额外投影及后续连通族求和的开销。仅从 $g$ 随深度线性增长，尚不能推出它们同时成立。
