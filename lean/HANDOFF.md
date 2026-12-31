# 末层读出噪声论文的 Lean 交接文档

> 本页和链接中的 HTML 对应 12 月 30 日的历史版本。12 月 31 日的 Overleaf 导出稿改动了行号和摘要。请按[本次审查指南](RELEASE.md)和[新版索引](ARXIV.md)复核新增结论及其适用条件。

[下载离线证明目录](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/raw/2e69d38f959154226f5c9c80c172d1914fee30a0/lean/ProofIndex.html) · [证明指南](ARXIV.md) · [五处修订与反例](ARXIV_ERRATA.md) · [逐段索引](audit/ArxivFull.tsv)

**只读证明时，下载 [ProofIndex.html](ProofIndex.html) 后用浏览器打开即可。** 这是一个约 11 MB 的独立文件，无需安装 Lean。若 GitHub 显示文件过大或源码预览，请选择 **Download raw file**，保存为 `ProofIndex.html`。只有跳转到 GitHub 查看原文件时需要联网。

- 从“定理 2”进入，在“主要证明”中切换 `CoreReview.main_results` 与 `UniformAccuracy.theorem_two`，可以对照两种误差条件及对应程序。
- 输入 `SM:1540` 可直达单比特损失比较。点击 Lean 类型下方的名称可查看依赖定义。“五处修订”按原稿问题计数，“限定段落”按新版区间计数。

## 版本与工作区

离线目录和下列检查结果对应 [Lean 证明提交 `203fc9f`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/203fc9febc6db53b3e05cab9d73b05013dbc7ae4)。其父提交 [`805c1eb`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/805c1ebd912580e5d2c4e66981a025ce0a3c649f) 包含独立核心核对，上一层 [`725184d`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/725184d627c6fbf062578a0e62ac407cabdb5748) 是 S3 基线。此后若分支继续更新，离线目录仍指向这份快照。

要继续开发，可在新目录中克隆 [统一证明分支](UNIFIED.md)。以下命令仅获取该分支，保留已有工作区。

```sh
git clone --branch codex/lean-unified-arxiv --single-branch \
  https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage.git lean-arxiv-review
cd lean-arxiv-review/lean
```

本轮保留了论文原文、图件和数值原始数据。修订建议单列在 [ARXIV_ERRATA.md](ARXIV_ERRATA.md)。

## 接手先看这三处

1. 从 [`Paper.ArxivResults.complete`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/203fc9febc6db53b3e05cab9d73b05013dbc7ae4/lean/Paper/ArxivResults.lean#L35) 读结论。对每个固定的匹配层深度 d ≥ 550，先选择共同的误差、窗口与噪声系数，再量化格点规模、匹配顺序、精度和输入服务。主定理、三条推论和有限位复杂度一起给出。先计算各电路上分布的 TV，再对电路求平均。输入访问与可测性按 SM 111 和实际 Lean 定义。这个结论不涉及无输入提取任意实数的二进制位。
2. 图 1a 的门序与原始三种阈值见 [`CoreReview.main_results`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/203fc9febc6db53b3e05cab9d73b05013dbc7ae4/lean/Paper/CoreReview.lean#L42)。该文件相对父提交逐字节未改。固定 ε 时，系数是 Z log(2/ε)/log(1/ε)。若 0 < ε ≤ a < 1，可统一取端点 a 的系数。全区间不能由这个换算推出统一系数。S3 的第四根估计另有更高的充分深度，550 的论证走 S9 壳层分组路线。
3. 额外构造见 [`Paper.UniformAccuracy.theorem_two`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/203fc9febc6db53b3e05cab9d73b05013dbc7ae4/lean/Paper/UniformAccuracy.lean#L66)。先固定深度，再选整数宽度系数、辅助掩码参数、前缀长度和正数 R。对所有 0 < ε ≤ 1 和 nγ ≥ R log(1/ε)，同一程序的电路平均 TV 至多为 ε，逐条随机带时间为 n 和 1/ε 的多项式。精度接近 1 时用公平位混合两次常精度采样，程序无需比较未知的真实噪声率。**若引用这条全区间统一结论，应说明增加了采样步骤。** 导出稿的定理 2 本身先固定精度。

## 证明提交 203fc9f 的检查范围

- 从独立核心分支起新增 109 个 Lean 模块。连同独立核心模块共 110 个。复用锁定依赖和此前已构建对象，仅增量编译新增模块与总入口，警告按错误处理。110 项独立类型检查、87 项轻量测试通过。全项目源码扫描包含 1,600 个模块。
- 对上述 110 个模块检查了 1,458 个安全声明的传递依赖，仅见 `propext`、`Classical.choice`、`Quot.sound`。其中 1,211 个定理常量含编译生成的等式。不应按独立数学结论计数。22 条证明路径及 52 个选定入口的公理检查均通过。
- 两份 TeX、图 1 与固定摘要匹配。正文 641 行、补充材料 3,190 行划分为 884 个不重叠区间，23 个命题环境与 12 个显式证明块均有对应。731 段对应 Lean 证明，5 段为限定或修正后的推导，54 段为实证，10 段为外部结果，84 段为背景。全部 3,634 个不同的定理引用都解析到了源码。离线索引已按 23 个原文标签逐项检查。
- 该次检查未从空目录重编整库，也未进行全量内核重放、重跑电路实验或复核旧核验日志。历史日志只涉及各自的提交。逐段索引是解释性对应，硬件数据、文献结论、优先权和自然语言语义等价性不受 Lean 自动认证。
- [GitHub 默认 CI](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/actions/runs/52941961837) **已通过**。源码和索引检查、小型回归测试、有限范围的冷编译均成功。按新分支的默认计划选择 64 个项目模块，其余 1,536 个未纳入本次冷编译。`full_audit` 未启用。

## 五处修订与额外发布事项

旧稿五处修订指下表前五行，其中三处仍需限定，两处已修。新版索引的五个 `derived` 区间是正文 180、235、368–369、370–372 和 SM 3096，按原稿行段计数。

| 原文位置 | 结论与后续处理 |
| --- | --- |
| 正文 368 | 全连接系综沿偶数 n 趋于无穷且最终 d ≥ b log n、b > 15 时，均匀采样的平均 TV 趋于零当且仅当 nγ 趋于无穷。须保留该系综和深度前提。 |
| 正文 180、370–372 | 若每个多项式程序均最终失败，可得最终的 nγ_eff 上界。若只知没有程序最终总能成功，仅可推出无穷子列上的上界。 |
| SM 3096 | 记录门序、边长奇偶与中心行定义。L = 8、d = 4、w = 3 时，中心行是 24，脚本扫描内部行可取到 32。 |
| SM 2259、2734 | 新版已补齐壳层路径的远端分离条件。 |
| SM 2386–2395 | 新版已补齐缩放首区间的线性项。 |
| 正文 235、300 及实验结论 | 阈值处的平均替换数不自动约束所有更大噪声。31 比特的 0.635 抽样值应与 0.634 区间均值区分。XEB 符合不能推出 TV 保证。 |
| 正文 18、280–288、632，SM 236、3016、3143、3152、3178 | PDF 元数据标题过时，图 4 被注释后留下五处引用。将来正式发布时可改用固定 Lean 提交链接。此次未改原文。 |

## 原稿与索引维护

本轮对应 2026 年 12 月 30 日的 Overleaf 导出稿 `main_arXiv_version.tex` 和 `SM_arXiv_version.tex`。仓库 [paper/](../paper/) 中的 V2 稿使用另一套行号。收到更新的导出稿后，先核对[版本摘要](ARXIV_S3.md#版本校验)和图件，再按原文差异检查命题、前提与索引。论文原文的修改另行处理。

以下命令均在仓库的 `lean/` 目录运行。前两条仅检查索引结构、源码清单和引用，无需重建 Lean 对象。

```sh
python3 -B arxiv_full.py --map-only
python3 -B ci_plan.py --lint-only
```

若已有与源码一致的 Lean 编译对象，可核对类型和证明依赖，并按需要生成机器可读索引。两个导出文件请使用尚不存在的路径。

```sh
lake env lean -j1 -DwarningAsError=true audit/Contracts.lean
lake env lean -j1 -DwarningAsError=true --run audit/Replay.lean arxiv-only
lake env python3 -B arxiv_full.py --json arxiv-map.json
lake env python3 -B arxiv_full_review.py --jsonl arxiv-review.jsonl
```

如有原始导出包，可在两条导出命令末尾加上 `--arxiv-source /path/to/overleaf.zip`，同时校验版本。生成 JSONL 后，以下查询只需 Python、[查询脚本](arxiv_full_review.py) 和索引文件。

```sh
python3 -B arxiv_full_review.py --index arxiv-review.jsonl --label thm:main2 --compact
python3 -B arxiv_full_review.py --index arxiv-review.jsonl --theorem Paper.ArxivResults.complete
python3 -B arxiv_full_review.py --index arxiv-review.jsonl --line SM:1540
```

全量发布审计的选项见[证明指南](ARXIV.md#索引复核与持续集成)。单独阅读 [离线证明目录](ProofIndex.html) 不需要执行以上命令。

离线文件的 SHA-256 为 `48844505acf5114fc0b7b49c3db53bee1db36a85e21878f8b5a253e4a59a8868`。
