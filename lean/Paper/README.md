# Concrete End-to-End Lean 4 Formalization (`Paper`)

本目录包含论文 *Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise*（`paper/main.tex` 与 `paper/SM.tex`）的**完整具体化（concrete, end-to-end）Lean 4 形式化与机器验证**，旨在供合作者与同行进行独立、可复现的交叉核验。

原作者的抽象证明骨架 `lean/FinalLayer/` 保持完全不动（`lake env python3 verify.py` 的 410 条定理全部原样可复现）；本库注册为独立的 `[[lean_lib]] name = "Paper"`（入口为 `lean/Paper.lean`），包含 **15 个模块、24,029 行、814 个声明**，全部通过 `lake env lean -DwarningAsError=true`、`lake build Paper` 与干净室公理审计（[verify_paper.py](../verify_paper.py)），零 `sorry` / `admit` / 自定义 `axiom` / `unsafe` / `opaque` / `constant` / `maxHeartbeats` 放宽，仅依赖 Lean 标准公理 `{propext, Classical.choice, Quot.sound}`。

---

## 1. 对原有 `FinalLayer/` 抽象接口的空真（Vacuity）审计

在将具体二维量子线路接入 `FinalLayer/` 时，我们发现并机器证明了原抽象接口中的两处**不可居住（uninhabitable / vacuous）缺陷**（详见 [VacuityAudit.lean](VacuityAudit.lean)）：

1. **`LayerBoxes` / `LayerInput` / `LayerEndpoint` 冲突**：`FinalLayer/LayerBoxes.lean` 的非负性条件与零层/空盒子归约条件互相矛盾，导致存在任意盒子或零层输入时可直接推出 `False`（`Paper.VacuityAudit.layerInput_zero_false`、`layerEndpoint_zero_false`、`layerBoxes_false`）。
2. **`Boundary.side` 自环导致内点度数 $\ge 5$**：`FinalLayer/Boundary.lean` 中的 `side` 允许 $p = q$（自环），使得任意内点在 `allSides` 中度数至少为 5，与 `Forward.Round` / `MarkedSweep` 的度数上界冲突，从而任何含内点的 `Round` 与任何 `MarkedSweep` 均推出 `False`，而 `RectanglePaths` 被迫恒零（`Paper.VacuityAudit.round_with_interior_false`、`markedSweep_false`、`rectanglePaths_forced_zero`）。

我们在 [FixedInterfaces.lean](FixedInterfaces.lean) 中修复了上述全部缺陷（`strictSide` 禁用自环，重证完整可靠性链 `strict_sampling_of_regions`），并给出了所有核心数据结构的显式**可居住性证书**（`strictRound_inhabited`、`strictMarkedSweep_inhabited`、`strictLayerBoxes_zero_grid_inhabited`）。

---

## 2. 模块结构与论文对照（覆盖 `lean/README.md` 全部 5 项遗留构造）

| 模块 | 核心内容与主要定理 | 对应论文位置 |
| :--- | :--- | :--- |
| [VacuityAudit.lean](VacuityAudit.lean) | `FinalLayer/` 两处空真缺陷的机器反例（`layerBoxes_false`、`markedSweep_false`、`round_with_interior_false`） | 对原 Lean 骨架的审计 |
| [HaarMeasure.lean](HaarMeasure.lean) | 基于 Mathlib `haarMeasure` 构造具体 `U(2)`、`U(4)` 与线路乘积测度 `circuitHaar`；`concrete_haar_qubit`、`concrete_haar_pauli_update`、`concrete_haar_swap_update` | SM Sec. II–III |
| [Circuit.lean](Circuit.lean) | $L \times L$ 晶格上 4-匹配周期深 $d$ 二维线路 `circuitEdges`、`circuitState`、`circuitBorn`；Walsh–Born 恒等式 `walsh_bornProb_eq_expectZ`；单比特门吸收 `circuitState_absorb_singles` | 正文 Sec. II / SM Sec. I |
| [LightCone.lean](LightCone.lean) | 具体光锥分解 `circuit_light_cone_factorization` 与距离 $> 2d$ 的多区域严格独立性 `circuit_localMoments` | SM Sec. I–II |
| [Sampler.lean](Sampler.lean) | 具体逐行窗口条件采样器 `rowSampler`、残差表 `residualTable`、混合望远镜界 `rowSampler_tv_bound`、揭示鞅 `revelation_history`、`deltaSite_le_sum_cov` | SM Eqs. (S1), (S38)–(S39) |
| [ChannelsConcrete.lean](ChannelsConcrete.lean) | 具体单比特 CPTP 信道 `QubitChannel`、效应算符谱分解 `concrete_effects_decomposition`、非幺正 $\Rightarrow \gamma_{\mathrm{eff}} > 0$（`nonunital_gammaEff_pos`）、精确掩码展开 `noisyBorn_eq_mask_mixture`、Theorem 2 约化 `noisyCircuit_tv_reduction`、Bloch 收缩 `bloch_contraction_and_S55`、**Table I 全部 6 类信道**、倾斜阻尼 `tilted_damping_bounds`、Weyl 与纠缠 $n$-qubit 扰动 `weyl_gammaEff_perturbation` / `noisyBorn_tv_perturbation` | 正文 Eq. (9), Table I, Theorem 2; SM Sec. VII, Eqs. (S53)–(S56) |
| [SphereAxis.lean](SphereAxis.lean) | 阿基米德帽盒定理（$U(2)$ Haar 球面轴投影均匀性），具体实例 `concreteAxisLaw : FinalLayer.AxisLaw haarU2` | SM Sec. III |
| [SingleSiteConcrete.lean](SingleSiteConcrete.lean) | 块级单点删除 `concrete_block_singleData`、对称化块误差 `symBlockErr_singleData`、下半平面掩码耦合与二项试验归约 `lower_half_mask_coupling` | SM Sec. III, Eq. (S47), Sec. VI.A |
| [FixedInterfaces.lean](FixedInterfaces.lean) | 修复后的无空真接口 `StrictRound` / `StrictMarkedSweep` / `StrictLayerBoxes` / `StrictRegionalSite` 与 `strict_sampling_of_regions` 及可居住证书 | 修复原 Sec. II/VI 骨架 |
| [CoarseGrid.lean](CoarseGrid.lean) | 具体粗粒化尺度 $K_d, N(L,d)$、物理块体积上下界 `blockSites_card_bounds`、行距–块距转换 `row_dist_to_block_dist`、显式可行深度阈值存在性 `exists_d0_feasibility` | SM Sec. II.A |
| [LocalGeometry.lean](LocalGeometry.lean) | 因果路径与终端区 $G$、因果分离 `terminalG_causal_separation`、前向壳层/空闲线计数、具体前向轮次 `concrete_forward_round`、黑白目击盒 `black_witness_boxes` / `white_witness_boxes` | SM Sec. II.B, Eq. (S8) |
| [SwapScheduleConcrete.lean](SwapScheduleConcrete.lean) | 交换流–前向碰撞对偶 `swap_duality_bound`、前后向路径与光锥增量、具体块调度 `concrete_box_schedule` | SM Sec. II.B–C |
| [CircuitDisintegration.lean](CircuitDisintegration.lean) | 精确终端门层解体 `terminal_disintegration`、海森堡平均转移 `heisAvg_haarPass`、选定区域输出 Pauli twirl 界 `output_twirl_selected` | SM Sec. II.C–D |
| [LocalEstimateConcrete.lean](LocalEstimateConcrete.lean) | 真实二维深 $d$ Haar 随机线路上的具体 Proposition 1：`concrete_two_point_estimate`（同时给出 `StrictPairRecords` 与显式界 $\le 16 e (N^2 e^{-R} + e^{-|P|})$） | SM Proposition 1, Eq. (S4) |
| [MainTheorems.lean](MainTheorems.lean) | 精确因子 1 积分恒等式 `pairMean_eq_integral_condCovOn`；上下半平面统一的 `step_error_strictRegionalSite`；**具体 Theorem 1**（`concrete_theorem1_retained`）；**具体 Theorem 2**（`concrete_theorem2_channel`）；**SM Sec. VI.B 条件二阶矩界**（`concrete_second_moment_bound`）；**SM Sec. VI.C 有限精度裁剪 TV 界、总预算与后向光锥条带高度 $\le w + 2d + 1$**（`finite_precision_clipping_tv`、`finite_precision_total_budget`、`backward_cone_strip_height`） | 正文 Theorems 1–2; SM Secs. VI.A–C |

---

## 3. 适用范围与诚实边界说明

1. **深度阈值 $d \ge d_0$**：与 SM Sec. II 的严格证明一致，核心定理 `concrete_two_point_estimate`、`concrete_theorem1_retained`、`concrete_theorem2_channel` 与 `concrete_second_moment_bound` 均严格陈述为 $\exists d_0 \ge 16,\ \forall d \ge d_0$（显式可行下界由 `CoarseGrid.exists_d0_feasibility` 给出，$d_0 \ge 4097$），不对 $1 \le d < d_0$ 做超出证明能力的声称。
2. **全尺寸晶格无缝覆盖**：上述主定理对**全部** $L \ge 1$（Theorem 2 为 $L \ge 2$，保证至少存在一条 2-qubit 边吸收单比特门）、全部 $w \le L/4$、全部 $\gamma \in [0, 1]$ 成立（$N(L,d) < 8$ 的有限尺寸情形通过 $\mathrm{TV} \le 1$ 严格吸收进仅依赖 $d$ 的常数 $C(d), K(d)$）。
3. **经典算法时间复杂度（SM Sec. VI.C）**：本库严格形式化了有限精度裁剪归一化的逐项与全局总变差预算（总误差 $\le \varepsilon / 16$）以及每一步后向光锥的条带高度上界 $\le w + 2d + 1$；未在 Lean 中形式化具体张量网络缩并器的 RAM/图灵机步数语义。

---

## 4. 同行交叉校验复现步骤

在仓库 `lean/` 目录下（Lean 4.19.0 + mathlib v4.19.0）：

```sh
cd lean
lake update
lake exe cache get

# 1. 运行具体形式化库 Paper 的干净室验证（静态卫生 + 严苛编译 + 55 条核心定理公理审计）
lake env python3 verify_paper.py

# 2. 运行原作者 FinalLayer/ 验证脚本（确认未改动，410/410 完整复现）
lake env python3 verify.py
```

干净室验证输出完整记录保存在 [paper_verification.txt](../paper_verification.txt)。
