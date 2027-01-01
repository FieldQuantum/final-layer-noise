# 末层读出噪声论文的 Lean 审查交接

**当前对象**　2026 年 12 月 31 日 21:42 UTC 的 Overleaf arXiv 导出稿。请以[正文与补充材料的文件摘要](ARXIV_S3.md#版本校验)辨认版本。仓库 `paper/` 仍保存 V2，两个版本的标签和行号不同。

[证明提交 `5b48f82a`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/5b48f82ac8910efc094788acf9f721d7b158b4bf) · [发布核对表](RELEASE.md) · [内核日志](audit/Release-replay.txt) · [原文修订清单](ARXIV_ERRATA.md)

## 不安装 Lean 时如何查证

下载 [ProofIndex.html](ProofIndex.html) 后用浏览器打开。如果 GitHub 没有预览，使用 **Download raw file** 保存到本地。搜索和展开证明均可离线完成。标有 ↗ 的链接指向固定提交。页面包含 Lean 片段和原文定位信息，受限的 Overleaf 源文件由项目成员另行提供。

1. 打开“统一定理”，查看 `Paper.ReleaseEncoding.complete` 及其中的 `Sampling` 和 `ArxivResults.Results`。定理先选仅依赖深度的参数，再量化输入和误差。均值针对随机电路，费用上界对每条随机带成立。
2. 打开“定理 2”，比较 `NewSampler.fixed` 和 `ReleaseUniform.theorem_two`。全精度统一结论额外使用前缀判断与公平混合。
3. 输入 `SM:1194` 查 S3 两个副本的联合模式，输入 `SM:1542` 查 S4 单比特比较。在“依赖路径”中比较“S3 接入 S4”和“S9 接入 S4”。显式的 550 层门槛来自 S9。
4. 点“限定段落”逐条看需要修订的七段推导，再检查 S10、S11 的实证范围。特别关注正文对成功概率、分母、目标行和固定精度的限定。

## 复现这次验证

在独立目录签出证明提交，保留已有开发工作区。默认 GitHub 检查的编译量有上限，下面的最后一条命令才会从空项目对象目录重建并执行内核重放。

```sh
git clone --branch codex/lean-unified-arxiv --single-branch \
  https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage.git lean-arxiv-review
cd lean-arxiv-review
git switch --detach 5b48f82ac8910efc094788acf9f721d7b158b4bf
cd lean
lake exe cache get
lake build Paper.DepthNumbers
lake env python3 -B -m unittest discover -v
python3 -B arxiv_links.py --arxiv-source /path/to/overleaf.zip
lake env python3 -B verify_paper.py -j 3 --arxiv-source /path/to/overleaf.zip
```

无权访问导出稿的审查者可以省略 `--arxiv-source`。程序仍会检查索引和 Lean 证明，报告中会明确标注没有比对外部稿件。核对源文件时，若摘要变化，先比较两份 TeX 及图件，再检查受影响的陈述、证明和索引。

## 用 AI 审查

[生成 JSONL](RELEASE.md#给人工和-ai-审查者) 后，先按原文标签查 `primary`，再读具体定义、证明本身以及 `status` 和 `note`。每条证明对应的直接声明带有源码位置。[依赖路径查询](RELEASE.md#复核依赖路径)可跨过没有源码行号的自动生成声明。从源码生成索引前需要 `lake build Paper Unconditional`。单独检查[34 个主要声明的类型](audit/ArxivStatements.lean)和[198 个边界及展开检查](audit/Contracts.lean)。引用可达性不保证叙述与 Lean 语义等价，仍需审查量词和模型。

当前 HTML 单独提交，链接固定在上方的证明提交。用该提交的[生成器](proof_index.py)和[重建步骤](RELEASE.md#重新生成离线网页)可在本地生成同一页面。此前版本的[交接说明](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/2e69d38f959154226f5c9c80c172d1914fee30a0/lean/HANDOFF.md)及[旧目录](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/blob/2e69d38f959154226f5c9c80c172d1914fee30a0/lean/ProofIndex.html)仍可按历史提交读取。
