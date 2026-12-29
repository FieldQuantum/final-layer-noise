# 具体二维线路的显式深度界

[主定理](MainTheorems.lean)沿用提交 `370a241` 的线路、噪声与窗口定义。四条定理都从充分条件 `d ≥ (10 ^ 32) ^ 4` 出发。这个阈值没有给出深度 550 的结论。证明中的公式编号对应此分支原来使用的 12 月 15 日稿件。

```lean
import Unconditional

#check FinalLayer.unconditional_retained_and_fill
#check FinalLayer.unconditional_depolarized_sampling
#check FinalLayer.unconditional_channel_sampling
#check FinalLayer.unconditional_finite_precision_budget
```

前两条分别处理随机擦除与回填、去极化噪声。第三条覆盖一般单比特 CPTP 读出通道，并给出非保幺情况下有效擦除率的严格正性。第四条在给定截断、抽样和 POVM 扰动上界时推出总误差小于 ε。有限随机字和整数采样的构造见 [Paper](../Paper/README.md)。完整收缩算法的运行时间仍待形式化。

## 与历史库的关系

历史库 `FinalLayer` 保持原样，以便[反例](../Paper/VacuityAudit.lean)可以持续复核。当前库的声明位于 `FinalLayer.Repaired`，根文件同时导出上面的四个原名。两个具体证明库可以在同一文件内导入。

- [SwapFlow](SwapFlow.lean)、[Factoring](Factoring.lean)、[LayerInput](LayerInput.lean) 将门序列写为 `ℕ → Option (V × V)`。零个矩形时可以取空顶点集和恒为 `none` 的序列。
- [SwapLabels](SwapLabels.lean) 和 [Boxes](Boxes.lean) 仅要求不同的相邻顶点由边覆盖，避免要求自环。
- [PauliTwirl](PauliTwirl.lean) 给出 `layerInput_zero_inhabited` 和 `round_grid2_inhabited`。依赖新接口的推导一直延伸到 [Chain](Chain.lean) 的 `FinalLayer.Repaired.sampling_of_regions`。

合并时按原分支的 774 条公开定理核对，374 条沿用历史库，400 条在此库中证明。后者包括使用新接口的 36 条同名定理，另有 364 条来自下列 18 个模块。联合检查同时覆盖这些证明和原有反例。运行方法见[复现与审计](../README.md#复现与审计)。

## 具体模型与采样器

| 模块 | 主要内容与入口 |
| --- | --- |
| `UnitaryHaar.lean` | 在紧群 `unitaryGroup` 上直接构造归一化左不变 Haar 概率测度，连接 `haarGate_pauli_update` 与 `haarGate_swap_update` |
| `SphereAxis.lean` | 构造 Bloch 球面均匀测度 `axisMeasure`、方向映射 `blochDir`、反足翻转 `blochFlip` 与 `sphereAxisLaw : AxisLaw axisMeasure` |
| `ChannelTheory.lean` | 一般 Kraus 表示单比特 CPTP 通道 `QubitChannel`、效应算符谱分解与对角化门 `diagGate`、有效参数界 `channel_effRate_bounds`、非保幺正性 `channel_nonunital_effRate_pos`、POVM 掩码展开 `povmProb_eq_mask_expansion` 与扰动界 |
| `FinitePrecision.lean` | 序贯混合步 `seqLaw_hybrid_step`、有限精度截断混合界 `finite_precision_clipped_hybrid`、二进/复数舍入 `dyadicRound`/`complexRound`、收缩舍入误差、三元权重向下舍入、总误差预算 `total_error_budget` 及条带光锥行数与垂直切宽界 `strip_vertical_cut_width` |
| `GridCircuit.lean` | `Site L := Fin L × Fin L`、四层周期并行门匹配 `matchingSet`/`matchingList`、乘积 Haar 测度 `circuitMeasure`、线路态 `circuitState`、Born 概率 `circuitBorn` 及末层单比特旋转吸收 `circuitState_absorb_rotations` / `circuitMeasure_absorb_rotations` |
| `LightCone.lean` | 基于后向光锥的分离支持分解 `circuitWalsh_factor_far` 与局部矩条件 `circuitWalsh_localMoments` |
| `CellGrid.lean` | 多尺度单元格与块划分 `blockSide`、`numBlocks`、`numCells`、`siteCell`、`siteBlock`、`cellRect`、基数与步长界 `blockSites_card_bounds`、`grid_scaling_bounds`、`block_row_span_ge` |
| `PauliTwirl.lean` | 具体线路下的 Pauli twirl 与松弛家族界 `avgPauliSq_relax_family`，以及 `r = 0` 和 2D 网格的非空性见证 `layerInput_zero_inhabited`、`round_grid2_inhabited` |
| `TerminalCircuit.lean` | 均匀比特测度 `uniformBits`、边缘分布 `marginalBorn`、带符号 Walsh 翻转律 `signedWalsh_flipLaw`、矩形海森堡门序 `rectHeisSeq`、交换质量 `rectSwapMass`、未触及集合 `rectUntouched` 与近边界 `nearBdy` |
| `Defects.lean` | 缺陷块集合 `defectSet`、边界标记性质 `defectSet_markedBoundary`、局部化等价 `defectSet_localize_iff`、缺陷矩形 `DefectRect` 存在性 `exists_defectRect` 与分离块距离 `separated_blocks_siteDist` |
| `GrowingRegion.lean` | 交换流与逆向流的比较 `total_swapFlow_le_reverse`、近边界壳层与未触及线数上界 `rectUntouched_card_le`（`2800 * b * d`）及内部单元格不相交性 `interior_cell_disjoint_untouched` |
| `TerminalBridge.lean` | 将具体矩形与条件态（含闲置线与外部纠缠纯化）桥接为 `terminal_layer_endpoint : LayerEndpoint` |
| `ForwardSchedule.lean` | 矩形后半段门列表串行化 `termEdgesRange`、四层覆盖、增长区域 `growRegion` 与前向调度 `rect_forward_schedule` |
| `BackwardWitness.lean` | 矩形前半段交换轨迹追踪 `trajState` 与反向路径见证 `rect_backward_paths : RectanglePaths` |
| `DepthThreshold.lean` | 显式深度阈值 `depthThreshold := (10 ^ 32) ^ 4`、每个 `DefectRect` 的 `defectRect_boxSchedule`（统一验证 `BoxSchedule.depth` 与 `LayerBoxes.scale`）及 `concrete_layerBoxes : LayerBoxes` |
| `SingleSiteBridge.lean` | 窗口条件均值 `windowMean`、残差误差 `residErr` 的单调性/可测性/可积性，以及对接 `SphereAxis` 与末层 Haar 门的单点删除 `residErr_singleData : SingleData` |
| `RowSampler.lean` | 行主序枚举 `rowMajor`、从右向左切换的混合分布 `hybLaw`、`hybLaw_prefixChange`、保留比特随机回填 `retainedFill`、区域历史界 `residErr_regionalHistory` 及基于 `Equiv.Perm` 平均的 `rowSampler_regionalSite : RegionalSite` |
| `MainTheorems.lean` | 最终四条无条件主定理及 `depolarizedOutput_eq_noisyOutput` |
