# Vanishing noise erases quantum sampling advantage

[Manuscript (PDF)](paper/main.pdf) · [Supplemental Material (PDF)](paper/SM.pdf) · [Combined PDF](paper/combined/main_12_21.pdf) · [LaTeX sources](paper/) · [Version history](manuscript-versions/) · [Proof optimizations](proof-optimizations/) · [Lean project](lean/) · [Numerical verification](numerics/README.md) · [Window cost benchmark](numerics/window_cost_benchmark/README.md)

## Manuscript

The repository preserves the V2 manuscript in [main.tex](paper/main.tex) and [SM.tex](paper/SM.tex). The Lean release also covers the [separately identified Overleaf arXiv export](lean/ARXIV_S3.md#版本校验) of 31 December 2026. Use its own [statement index](lean/ARXIV.md#原稿-23-个命题环境) when reviewing the latest proofs. The [combined build](paper/combined/main_12_21.tex) reads these two sources and shares their figures. To build all three PDFs with pdfLaTeX and BibTeX, run the following from the repository root.

```sh
cd paper
latexmk -pdf main.tex
latexmk -pdf SM.tex
cd combined
latexmk -pdf main_12_21.tex
```

The separate builds use printed cross-references when auxiliary files are unavailable. The combined build checks the printed numbers and uses a single bibliography.

The main text gives the single-site error estimate in Methods. Theorem S1 in the supplement also gives the stronger bound from two orders of comparison within a block row. At fixed accuracy and sufficiently large fixed depth, its sufficient mean number of independent replacements is constant in the lattice size.

The [numerical verification script](paper/verification.py) and the figure data are in the same directory.

## Lean proofs

The [branch comparison](lean/UNIFIED.md) lists the five proof branches now available through `import Paper`. The [fixed-order column sampler](lean/THEOREM2.md) retains its own depth and precision hypotheses. [SeededBridge](lean/Paper/SeededBridge.lean) proves that the two Figure 1a models agree on the ordered gates, input measure and physical output distributions.

Open the [offline proof index](lean/ProofIndex.html) in a browser after using **Download raw file**. The page embeds the proof snippets and dependency paths for [commit `5b48f82a`](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/commit/5b48f82ac8910efc094788acf9f721d7b158b4bf).

Start with the [release audit](lean/RELEASE.md), the [arXiv proof guide](lean/ARXIV.md), the [revisions and counterexamples](lean/ARXIV_ERRATA.md) and the [line map](lean/audit/ArxivFull.tsv). The locked arXiv export has 23 statement environments. Its line numbers differ from those of the [22 statements in the repository manuscript](lean/Paper/README.md).

- [`Paper.ReleaseEncoding.complete`](lean/Paper/ReleaseSampling.lean#L103) combines the two sampling rates, all three corollaries and the uniform finite-input extension. The program consumes a precision prefix, signed tables and random bits. [Its statement](lean/Paper/ReleaseSampling.lean#L34) separates mean total variation over circuits from worst-case cost over tapes.
- The [34 primary signatures](lean/audit/ArxivStatements.lean) cover all 23 statement environments. Each of the 12 explicit proof blocks can be located separately in the [offline review index](lean/arxiv_full_review.py).
- [`Paper.ArxivResults.complete`](lean/Paper/ArxivResults.lean#L35) gives simultaneous bounds at each fixed depth $d\ge550$ in the stated binary input and cost model. [`CoreReview.main_results`](lean/Paper/CoreReview.lean#L42) specializes the direct sampler to the gate order in Figure 1a.
- [`Paper.NewBranch.polynomial_time`](lean/Paper/NewBranch.lean#L143) bounds the running time of the finite-input sampling loop on every tape. [`Paper.UniformAccuracy.theorem_two`](lean/Paper/UniformAccuracy.lean#L66) proves a depth-only coefficient for $\log(1/\varepsilon)$ using an additional high-tolerance sampling construction. The direct conversion of logarithmic thresholds requires an upper cap below one.
- [Type contracts](lean/audit/Contracts.lean) and [dependency checks](lean/audit/Replay.lean) guard selected proof statements and paths. The line map separates derived statements, experimental records, external claims and context. Source coverage alone cannot certify the interpretation of prose, experiments or external literature.

The [recorded kernel audit](lean/audit/Release-replay.txt) lists the Lean and verifier fingerprints. The [path query tool](lean/proof_paths.py) traces each of 1,261 required pairs through proof terms and definition bodies. The [S3 route](lean/Paper/ReleaseRowsSweep.lean#L202) has its own sufficiently large depth hypothesis. The [S9 route](lean/Paper/ReleaseRowsSweep.lean#L248) supplies the explicit sufficient depth of 550 matching layers.

For a quick check with Python, run from the repository root.

```sh
cd lean
python3 -B arxiv_full.py --map-only
python3 -B ci_plan.py --lint-only
```

The [verification guide](lean/README.md) describes the pinned Lean toolchain, the historical library and the [independent derivation](lean/Unconditional/README.md). Default [CI](.github/workflows/lean.yml) uses a bounded build. The [joint verifier](lean/verify_paper.py) is the separate full rebuild and kernel replay. The [joint log](lean/paper_verification.txt) and [historical log](lean/verification.txt) record earlier revisions.

## Numerical verification

The [numerical supplement](numerics/README.md) contains simulation scripts, saved [Clifford and Haar circuit results](numerics/results/), and [figures](numerics/figures/). Its equation numbers refer to the manuscript version used for these experiments.

With NumPy and Matplotlib installed, run these commands from the repository root to regenerate the supplemental figures and runtime and error-correction plots from saved data.

```sh
python3 numerics/scripts/plot_figures.py
python3 numerics/scripts/plot_extrapolation_and_qec.py
```

## Sliding-window cost benchmark

The [benchmark](numerics/window_cost_benchmark/README.md) compares sliding-window and full-history tensor contractions. The [point table](numerics/window_cost_benchmark/results/table_point_costs.csv) marks 63 of 252 parameter combinations as `exact_verified`. For the other 189, the exact reference calculation was infeasible. The [fixed-window costs](numerics/window_cost_benchmark/results/table_fixed_window_costs.csv) alone do not establish that a window meets the requested TV tolerance.

To rebuild the tables and figures from the saved checkpoints, install NumPy, Matplotlib and cotengra, then run the following from the repository root.

```sh
python3 numerics/window_cost_benchmark/analyze_and_plot.py
```
