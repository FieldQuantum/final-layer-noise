# Vanishing noise erases quantum sampling advantage

[Manuscript (PDF)](paper/main.pdf) · [Supplemental Material (PDF)](paper/SM.pdf) · [Combined PDF](paper/combined/main_12_21.pdf) · [LaTeX sources](paper/) · [Version history](manuscript-versions/) · [Proof optimizations](proof-optimizations/) · [Lean project](lean/) · [Numerical verification](numerics/README.md) · [Window cost benchmark](numerics/window_cost_benchmark/README.md)

## Manuscript

The working manuscript uses [main.tex](paper/main.tex) for the text maintained in Overleaf as `main_12_21.tex` and [SM.tex](paper/SM.tex) for the supplement. The [combined build](paper/combined/main_12_21.tex) reads these two sources and shares their figures. To build all three PDFs with pdfLaTeX and BibTeX, run the following from the repository root.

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

[ArXiv proof guide](lean/ARXIV.md) · [Claim index](lean/audit/arxiv.json) · [Joint verification log](lean/paper_verification.txt) · [Historical audit](proof-optimizations/2026-12-24_214417/#lean-handoff)

The arXiv review uses a separate source snapshot identified in the [claim index](lean/audit/arxiv.json). For the H0, H1, V1, V0 cycle with independent Haar SU(4) gates, [SpecialRefined.refined](lean/Paper/SpecialRefined.lean) proves Eq. (11a). [ArxivTwo.depolarizing](lean/Paper/ArxivTwo.lean) gives the mean TV guarantee at the fixed-accuracy threshold with encoded inputs. [ArxivObservable.diagonal](lean/Paper/ArxivObservable.lean) bounds the mean absolute error of product-basis estimation. See the [statement checks](lean/audit/Contracts.lean) for the quantifiers. [ColumnTheorem.polynomial_time](lean/Paper/ColumnTheorem.lean#L57) proves a uniform polynomial time bound and the mean TV guarantee for the same seeded depolarizing sampler. It uses a polynomial input tariff, signed binary arithmetic, and explicit scan and control budgets. The [cost guide](lean/THEOREM2.md) details this model. The depth threshold is existential. The value 550 remains open.

[Consequences.lean](lean/Paper/Consequences.lean) covers a fixed number of erasures and the large-grid limit for a fixed nonunital channel. Its sampler uses a finite array of uniform random words. [Readout.lean](lean/Paper/Readout.lean) includes rounding the erasure and fill probabilities. [SeedSampler.lean](lean/Paper/SeedSampler.lean) proves the output law of the integer sweep. [Strip.lean](lean/Paper/Strip.lean) bounds crossing gate counts and [IntegerQuery.lean](lean/Paper/IntegerQuery.lean) bounds integer magnitudes. [ColumnContract.run_eq](lean/Paper/ColumnContract.lean#L73) identifies the shared column transfer with the enumerating reference. [ColumnProgram.sample](lean/Paper/ColumnProgram.lean#L94) takes signed additive approximations and uses integer window selection.

The [Unconditional proof guide](lean/Unconditional/README.md) describes an independent derivation with an explicit sufficient depth of `(10 ^ 32) ^ 4`. Use `import Unconditional` for the four `FinalLayer.unconditional_*` theorems in [MainTheorems.lean](lean/Unconditional/MainTheorems.lean). Its finite-precision result combines assumed error budgets. The `Paper` library above gives the integer sampler construction.

The [historical library](lean/README.md) includes conditional theorems. [VacuityAudit.lean](lean/Paper/VacuityAudit.lean) proves that some of their proposed inputs cannot exist. The concrete proofs use [repaired interfaces](lean/Paper/FixedInterfaces.lean). The audit keeps the historical sources fixed as a negative control.

With elan and Python 3.9 or later, run from the repository root. The project uses Lean 4.19.0 and the locked mathlib checkout.

```sh
cd lean
python3 check_arxiv.py --claim thm:main2
lake exe cache get
lake build
lake env python3 -m unittest -v test_verify test_arxiv
lake env lean -DwarningAsError=true --run audit/SweepSmoke.lean
lake env lean -DwarningAsError=true --run audit/ColumnSmoke.lean
lake env python3 verify_paper.py
```

The [joint verifier](lean/verify_paper.py) recompiles all three libraries in a fresh directory, checks statement types and transitive dependencies, and replays the project declarations in the Lean kernel. The [verification guide](lean/README.md) describes the trusted inputs and the separate historical check. See the [joint log](lean/paper_verification.txt) and [historical log](lean/verification.txt).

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
