# 二维浅随机线路末层噪声采样的 Lean 证明

对应论文 *Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise* 的补充材料。公式编号沿用 2026 年 12 月 15 日的本地稿件。2026 年 12 月 16 日在 Mac 上使用 Lean 4.19.0 和 mathlib v4.19.0 从空输出目录完整复核。

全工程现有 **93 个模块**（原 75 个模块 + 新增 18 个模块，共约 26,923 行）、**774 条公开定理**（较原版 410 条增加 364 条）。所有公开定理均在 `-DwarningAsError=true` 下无错无警告通过，不含任何 `sorry`、`admit`、`axiom`、`opaque`、`unsafe`、`constant` 或 `native_decide`，公理依赖仅限于 Lean 标准公理 `propext`、`Classical.choice` 与 `Quot.sound`（或无公理依赖）。

## 无条件主定理入口

从 `FinalLayer/Unconditional.lean` 进入。与原版依赖抽象几何/记录接口的条件入口 `FinalLayer.sampling_of_regions` 不同，以下四条定理直接针对 `L × L` 方形格点上的 `d` 层最近邻 2D Haar 随机线路（显式四层周期门匹配、真实酉群 Haar 测度 `UnitaryHaar`、产品初态与 Born 规则 `circuitBorn`）以及宽度为 `w` 的行主序滑动窗口序贯采样器 `winLaw` / `winNoisyOutput` 成立，**不再需要调用方构造任何外部记录假设**：

- **`FinalLayer.unconditional_retained_and_fill`**：对任意深度 `d ≥ depthThreshold`（其中 `depthThreshold = (10 ^ 32) ^ 4`），存在常数 `c, C, K_w > 0`，使得对所有格点尺寸 `L ≥ 2`、窗口宽度 `w ≤ L / 4`、擦除率 `0 ≤ γ ≤ 1` 与独立填充偏置 `0 ≤ q ≤ 1`（记 `n = L * L`），

  $$
  \mathbb E_U\,\mathrm{TV}\bigl(\mathrm{noisyOutput}(U,\gamma,q),\,\mathrm{winNoisyOutput}(U,\gamma,q,w)\bigr)
  \le \mathbb E_{U,S}\,\mathrm{TV}_{\rm kept}
  \le C n^3\left(e^{-cw}+e^{-cn\gamma}\right),
  $$

  且当 `0 < ε ≤ 1` 且 `w, nγ ≥ K_w log(n / ε)` 时，期望 TV 误差不超过 `ε / 2`。小尺寸情形 `2 ≤ L < 400 * d * blockSide d` 通过将平凡界 `TV ≤ 1` 吸收进 `C` 与 `K_w` 统一覆盖。
- **`FinalLayer.unconditional_depolarized_sampling`**（正文定理 1）：特化至单比特去极化末层噪声 `q = 1 / 2`，经 `depolarizedOutput_eq_noisyOutput` 给出精确去极化输出 `depolarizedOutput` 与窗口采样器输出间的期望 TV 界及 `ε / 2` 阈值。
- **`FinalLayer.unconditional_channel_sampling`**（正文定理 2）：对任意由 Kraus 算符给出的单比特 CPTP 通道 `N : QubitChannel`（`∑ k, K_k† K_k = I`），通过把效应算符 `N†(|0⟩⟨0|)` 的对角化酉门 `N.diagGate` 吸收进末层两比特 Haar 门（`circuitState_absorb_rotations` 与 `circuitMeasure_absorb_rotations`），证明有效擦除率满足 `0 ≤ N.effRate ≤ 1`、非保幺时严格为正（`¬ N.IsUnital → 0 < N.effRate`），并对 `channelOutput N U` 与 `winChannelOutput N U w` 给出相同的指数衰减与 `ε / 2` 界。
- **`FinalLayer.unconditional_finite_precision_budget`**：将 `unconditional_channel_sampling` 与有限精度截断、Bernoulli 抽样及 POVM 扰动预算（`e_clip ≤ ε / 16`、`e_draws ≤ 3ε / 16`、`e_povm ≤ ε / 8`）合并，给出严格 `< ε` 的总误差上界。

原条件入口 `FinalLayer.sampling_of_regions`（位于 `FinalLayer/Chain.lean`）保持完整并作为 `unconditional_retained_and_fill` 的底层归纳核心被直接调用。

## 已修复的两个空真性（vacuity）缺陷

在核查并实例化原 75 个模块时，发现并修复了两处会导致接口不可满足（从而使条件结论空真）的定义缺陷：

1. **空区域数 `r = 0` 与门序列类型（`SwapFlow.lean`、`Factoring.lean`、`LayerInput.lean`）**：原接口要求门序列 `e : ℕ → V × V` 且存在 `tag : V → Fin r`。当 `r = 0` 且 `V = Empty`（对应零个缺陷矩形的退化分支）时，`V × V` 为空，导致 `ℕ → V × V` 不可构造。现将门序列改为 `e : ℕ → Option (V × V)`（配套 `optMatching`、`optLabelWeight`、`optMoveSwap`、`optPartKernel`），并在 `PauliTwirl.lean` 中由 `layerInput_zero_inhabited` 显式验证 `r = 0` 可实例化。
2. **自反邻接 `side` 与边界连通（`SwapLabels.lean`、`Boxes.lean`）**：原 `spans` 与 `allSides` 要求 `∀ x ∈ V, ∀ y ∈ V, side x y → (x, y) ∈ E ∨ (y, x) ∈ E`。由于 `side` 允许 `x = y`，这会强制每个顶点带有自环，与两比特无自环门及 `degree ≤ 4` 的几何假设冲突。现改为在 `x ≠ y` 前提下要求 `side x y → (x, y) ∈ E ∨ (y, x) ∈ E`，并在 `discord_injective` 与 `side_same` 中单独处理 `x = y`；同时在 `PauliTwirl.lean` 中由 `round_grid2_inhabited` 验证具体 2D 网格实例可构造。

## 新增的 18 个形式化模块

| 模块 | 行数 | 公开定理数 | 主要内容与入口 |
| --- | ---: | ---: | --- |
| `UnitaryHaar.lean` | 175 | 12 | 在紧群 `unitaryGroup` 上直接构造归一化左不变 Haar 概率测度，连接 `haarGate_pauli_update` 与 `haarGate_swap_update` |
| `SphereAxis.lean` | 1,102 | 29 | 构造 Bloch 球面均匀测度 `axisMeasure`、方向映射 `blochDir`、反足翻转 `blochFlip` 与 `sphereAxisLaw : AxisLaw axisMeasure` |
| `ChannelTheory.lean` | 2,246 | 71 | 一般 Kraus 表示单比特 CPTP 通道 `QubitChannel`、效应算符谱分解与对角化门 `diagGate`、有效参数界 `channel_effRate_bounds`、非保幺正性 `channel_nonunital_effRate_pos`、POVM 掩码展开 `povmProb_eq_mask_expansion` 与扰动界 |
| `FinitePrecision.lean` | 738 | 14 | 序贯混合步 `seqLaw_hybrid_step`、有限精度截断混合界 `finite_precision_clipped_hybrid`、二进/复数舍入 `dyadicRound`/`complexRound`、收缩舍入误差、三元权重向下舍入、总误差预算 `total_error_budget` 及条带光锥行数与垂直切宽界 `strip_vertical_cut_width` |
| `GridCircuit.lean` | 1,137 | 43 | `Site L := Fin L × Fin L`、四层周期并行门匹配 `matchingSet`/`matchingList`、乘积 Haar 测度 `circuitMeasure`、线路态 `circuitState`、Born 概率 `circuitBorn` 及末层单比特旋转吸收 `circuitState_absorb_rotations` / `circuitMeasure_absorb_rotations` |
| `LightCone.lean` | 778 | 19 | 基于后向光锥的分离支持分解 `circuitWalsh_factor_far` 与局部矩条件 `circuitWalsh_localMoments` |
| `CellGrid.lean` | 550 | 35 | 多尺度单元格与块划分 `blockSide`、`numBlocks`、`numCells`、`siteCell`、`siteBlock`、`cellRect`、基数与步长界 `blockSites_card_bounds`、`grid_scaling_bounds`、`block_row_span_ge` |
| `PauliTwirl.lean` | 1,436 | 21 | 具体线路下的 Pauli twirl 与松弛家族界 `avgPauliSq_relax_family`，以及 `r = 0` 和 2D 网格的非空性见证 `layerInput_zero_inhabited`、`round_grid2_inhabited` |
| `TerminalCircuit.lean` | 1,127 | 38 | 均匀比特测度 `uniformBits`、边缘分布 `marginalBorn`、带符号 Walsh 翻转律 `signedWalsh_flipLaw`、矩形海森堡门序 `rectHeisSeq`、交换质量 `rectSwapMass`、未触及集合 `rectUntouched` 与近边界 `nearBdy` |
| `Defects.lean` | 634 | 13 | 缺陷块集合 `defectSet`、边界标记性质 `defectSet_markedBoundary`、局部化等价 `defectSet_localize_iff`、缺陷矩形 `DefectRect` 存在性 `exists_defectRect` 与分离块距离 `separated_blocks_siteDist` |
| `GrowingRegion.lean` | 867 | 4 | 交换流与逆向流的比较 `total_swapFlow_le_reverse`、近边界壳层与未触及线数上界 `rectUntouched_card_le`（`2800 * b * d`）及内部单元格不相交性 `interior_cell_disjoint_untouched` |
| `TerminalBridge.lean` | 1,867 | 7 | 将具体矩形与条件态（含闲置线与外部纠缠纯化）桥接为 `terminal_layer_endpoint : LayerEndpoint` |
| `ForwardSchedule.lean` | 919 | 15 | 矩形后半段门列表串行化 `termEdgesRange`、四层覆盖、增长区域 `growRegion` 与前向调度 `rect_forward_schedule` |
| `BackwardWitness.lean` | 1,153 | 2 | 矩形前半段交换轨迹追踪 `trajState` 与反向路径见证 `rect_backward_paths : RectanglePaths` |
| `DepthThreshold.lean` | 487 | 6 | 显式深度阈值 `depthThreshold := (10 ^ 32) ^ 4`、每个 `DefectRect` 的 `defectRect_boxSchedule`（统一验证 `BoxSchedule.depth` 与 `LayerBoxes.scale`）及 `concrete_layerBoxes : LayerBoxes` |
| `SingleSiteBridge.lean` | 751 | 11 | 窗口条件均值 `windowMean`、残差误差 `residErr` 的单调性/可测性/可积性，以及对接 `SphereAxis` 与末层 Haar 门的单点删除 `residErr_singleData : SingleData` |
| `RowSampler.lean` | 2,435 | 19 | 行主序枚举 `rowMajor`、从右向左切换的混合分布 `hybLaw`、`hybLaw_prefixChange`、保留比特随机回填 `retainedFill`、区域历史界 `residErr_regionalHistory` 及基于 `Equiv.Perm` 平均的 `rowSampler_regionalSite : RegionalSite` |
| `Unconditional.lean` | 397 | 5 | 最终四条无条件主定理及 `depolarizedOutput_eq_noisyOutput` |

## 底层抽象归纳核心（原 75 个模块）

| 位置 | 主要入口 | 已核验的推导 |
| --- | --- | --- |
| S1–S3、S40 | `prefix_change`、`whole_of_pairs` | 逐条件更新的 TV 界，揭示比特时的平均绝对增量及其求和 |
| S4–S7 | `local_pair`、`four_values`、`weighted_cov`、`cut_from_grid` | 布尔 Walsh 反演、四格行列式、零概率分支、分离支撑的交换消去 |
| S8–S23 | `rectangle_decay`、`projected_decay`、`endpoint_from_rectangles` | 在路径、支撑及尺度记录下，比较 Pauli 系数，控制正向碰撞量和反向受限交换轨迹，得到局部一阶矩界 |
| S24 | `assign_two_copies`、`joint_of_rectangles` | 模五选取分离子集，估计占据模式数，分别控制两个副本。两个副本可使用同一组随机门 |
| 平面分离、S35–S37 | `separation`、`boolean_cost`、`family_mass`、`pair_of_joint` | 开放方格的边界连通性，布尔函数展开，连通分量与多未读块事件的求和 |
| S41–S47 | `uniform_loss_rate`、`gate_deletion`、`single_data` | 单点删除，独立坐标重采样，反足方向，旋转门乘积测度，带符号测量表的求和 |
| 随机删除与最终误差 | `prediction_bound`、`retained_and_filled`、`sampling_of_regions` | 递推、成功行数二项平均、误差求和、共同随机回填下的 TV 收缩及对数阈值 |
| 局部线路与通道 | `Pauli`、`Haar`、`GateUpdate`、`SwapFlow`、`Factoring`、`Purification`、`LayerInput`、`LayerBoxes`、`Channels`、`Window` | Pauli/交换基 Haar 更新、双表示相容与独立区域分解、任意纯化态交换期望、通用通道掩码展开及对数宽度多项式条带成本 |

两个底层证明细节与稿件的写法保持一致的保守化处理：`Potential.lean` 和 `Boundary.lean` 用方格离散势函数证明边界连通；`Animals.lean` 通过固定至多 $9a$ 个标记给出 $512^a$ 的连通动物计数上界，`Activities.lean` 和 `Families.lean` 配套调整了求和参数。

## 实际依赖与剩余范围说明

在全工程 93 个模块、774 条声明公开定理中，从各主定理沿常量依赖图回溯可达的声明公开定理数（仅计入 `FinalLayer/*.lean` 中以 `^theorem ` 声明的公开定理，不含 Lean 自动生成的内部 `_proof_*` 辅助项）如下：

- `FinalLayer.sampling_of_regions`：373 / 774
- `FinalLayer.unconditional_retained_and_fill`：637 / 774
- `FinalLayer.unconditional_depolarized_sampling`：643 / 774
- `FinalLayer.unconditional_channel_sampling`：671 / 774
- `FinalLayer.unconditional_finite_precision_budget`：673 / 774
- 上述 5 条定理的依赖并集：675 / 774（其余 99 条为独立推论与工具引理，主要分布在 `ChannelTheory`、`FinitePrecision`、`GateUpdate`、`Hybrid`、`GridCircuit`、`CellGrid` 等模块中，如 Bloch 仿射映射性质、二进/复数舍入误差、垂直切宽界与非空性见证）。

**仍在 Lean 之外的内容**：原版 README 列出的 5 项具体二维线路实例化缺口（四层周期门匹配与 Born 规则、光锥分离与 `LocalMoments`、矩形局部化与 `LayerBoxes`、后缀门独立性与 `LayerEndpoint`、`BoxSchedule` 及统一深度阈值、`AxisLaw` 与 `SingleData`、采样器 `RegionalSite` 与 `PrefixChange`、一般 CPTP 通道共同本征基与吸收、以及条带垂直切宽和舍入/截断误差界）均已在上述 18 个模块中完成形式化。目前未纳入 Lean 形式化的仅有：
1. 完整张量网络采样程序在抽象图灵机/RAM 计算模型下的形式化位复杂度与总运行时间上界（`FinitePrecision.lean` 与 `Window.lean` 已给出条带光锥行数、垂直切宽、二进/复数舍入与多项式代价代数界，但未在 Lean 中实现图灵机编码与步数计数）；
2. 数值常数优化：`depthThreshold = (10 ^ 32) ^ 4` 是为保证 `BoxSchedule.depth` 与 `LayerBoxes.scale` 在形式化中严格无歧义成立而取的保守绝对常数，而非物理最优阈值。

## 本地复查

安装支持 `lean-toolchain`（`leanprover/lean4:v4.19.0`）的 elan 后，在 `lean/` 目录中运行：

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

`verify.py` 会在临时空目录中逐模块重建全部 93 个模块及入口文件 `FinalLayer.lean`（不读取本地残留的 `.lake/build`），检查文件清单与拓扑顺序，将所有警告视为错误（`-DwarningAsError=true`），扫描源码占位符（包括注释中的 `sorry` / `admit`），并逐一核对全部 774 条公开定理的 `#print axioms` 输出是否仅限于 `propext`、`Classical.choice` 与 `Quot.sound`。`verification.txt` 保存了本次从空目录完整运行 `verify.py` 的输出及主定理的公开定理依赖清单。
