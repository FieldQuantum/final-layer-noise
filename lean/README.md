# 二维浅随机线路末层噪声采样的 Lean 证明

对应论文 *Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise* 的补充材料。公式编号沿用 2026 年 12 月 15 日的本地稿件。2026 年 12 月 16 日在 Mac 上使用 Lean 4.19.0 和 mathlib v4.19.0 复核。

## 主定理的含义

从 `FinalLayer/Chain.lean` 中的 `FinalLayer.sampling_of_regions` 进入。定理量化了满足几何条件和概率记录条件的模型。对给定的几何参数和块大小上界，存在统一的 $c,K>0$，使得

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

主定理的 `PairRecords.region` 现在要求 `LayerBoxes`。它经过 `LayerEndpoint`、`LayerInput`、`BoxSchedule` 追溯到归一化输入向量、门的局部收缩、交换权重及路径记录。使用者还需证明同一个具体线路生成所有这些记录。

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

全工程有 75 个模块、410 条公开定理，较最初的 147 条增加 263 条。用 Lean 的 `CollectAxioms.collect` 从主定理回溯，访问到其中 373 条，计入主定理自身。其余 37 条包括单比特和交换基下的 Haar 公式、通道推论与复杂度不等式。例如主证明在 Pauli 表示中使用 `kernel_haar`，交换表示中使用给定的核与调度。`haar_swap_update` 单独证明了该核的局部物理来源。`separated_expansion` 对整个有限门表验证两种表示的一致性，这一步依赖 `LayerInput.run` 中每个门两端同属一个区域的几何条件。

## 对照 S8 时要检查的数值条件

设单个矩形的闲置线数为 $j$，前向碰撞对数上界为 $F$，反向完整四层组数为 $g$，占据与空单元格的计数参数为 $k$，期望每个矩形提供的衰减量为 $\ell$。`BoxSchedule.depth` 要求

$$
j\log 2+F+2\ell \le \frac{\log(5/4)}{144}\,gk.
$$

若每个缺陷块最多涉及 $L_0$ 个细分单元格，`LayerBoxes.scale` 还要求 $\ell\ge 50(3L_0+49)$。这两条是形式化证明中采用的充分条件。前者须由实际的正反向传播和几何估计给出，后者吸收模式计数、额外投影及后续连通族求和的开销。仅从 $g$ 随深度线性增长，尚不能推出它们同时成立。

## 具体二维线路仍需验证的内容

1. 从四层周期的门匹配、产品输入和 Born 规则构造概率表与布尔记录。用光锥分离证明 `LocalMoments`，生成 `BlockLayout`，把每个缺陷模式分配给实际矩形并验证 `LayerBoxes.localize`。
2. 证明所选后缀门与外部条件记录的独立性，构造 `LayerEndpoint` 的坐标翻转和条件化恒等式。须将 Walsh 系数平方和表示为初始 Pauli 权重与实际双副本期望的配对。`HaarPass` 需要每个门前后的剩余线路能用同一个可积加性测试描述。目前门表按单边串行给出，还要验证并行匹配的串行化、传播半径与网络收缩的一致性。
3. 从实际几何构造 `BoxSchedule`。须将由 `localWeight` 计算的允许交换权重与 `RectanglePaths` 的路径分支对应，验证与后半段碰撞概率对应的前向调度，给出初末质量、覆盖、见证方框和层数控制。还需证明 `BoxSchedule.depth` 与 `LayerBoxes.scale` 对全部充分大的深度统一成立。这些条件承担了 S8 中从具体电路到数值界的关键部分。
4. 从物理旋转、球面测度和末次接触每根线的门，推出 `AxisLaw` 与 `SingleData.gates` 的 `hb`。从物理掩码生成成功行、均匀代表及 `RegionalSite` 中的误差控制，构造 `PrefixChange` 和真实采样器的前缀分布。
5. 对一般通道构造共同测量本征基。对完整程序证明条带收缩宽度、舍入误差、数值位复杂度与总运行时间。

## 本地复查

安装支持 `lean-toolchain` 的 elan 后，在解压出的项目目录中运行以下命令。首次运行需要取得固定版本的依赖及缓存。

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

本次复核直接使用相同版本的本地 Lean 和 mathlib 缓存，通过 `LEAN_PATH` 指向依赖。`verify.py` 在临时空目录逐模块重建本工程的编译对象，检查文件清单，将警告视为错误，检查源码占位符并核对每个公开定理的 `#print axioms` 输出。它接受无公理依赖的定理，其他定理的依赖限于 `propext`、`Classical.choice` 与 `Quot.sound`。`verification.txt` 保存本次重编译和公理检查的输出，末尾附上从主定理回溯到的工程内公开定理清单。

公理依赖审计检查 Lean 的逻辑依赖。写在形式化定理参数中的物理假设仍然需要逐项证明。定理总数包含辅助引理、不同入口和独立推导。
