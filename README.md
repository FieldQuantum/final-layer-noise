# Efficient Classical Simulation of Shallow Quantum Random Circuits

[Manuscript (PDF)](paper/main.pdf) · [Supplemental Material (PDF)](paper/SM.pdf) · [LaTeX sources](paper/) · [Lean project](lean/) · [Verification log](lean/verification.txt) · [Concrete Lean formalization (`Paper`)](lean/Paper/README.md) · [Concrete verification log](lean/paper_verification.txt) · [Numerical verification](numerics/README.md)

## Manuscript

Build [main.tex](paper/main.tex) and [SM.tex](paper/SM.tex) separately with pdfLaTeX and BibTeX. Run these commands from the repository root.

```sh
cd paper
latexmk -pdf main.tex
latexmk -pdf SM.tex
```

The [latexmkrc](paper/latexmkrc) file generates the manuscript labels when you build the supplement first. Keep both PDFs in the same folder so links from the supplement can open the manuscript.

The [numerical verification script](paper/verification.py) and the figure data are in the same directory.

## Lean proofs

The main formal statement is [`FinalLayer.sampling_of_regions`](lean/FinalLayer/Chain.lean). It derives the sampling bound under explicit hypotheses on circuit geometry, measurement records and the sampling process. The [proof guide](lean/README.md) lists the hypotheses that still require a construction for the physical circuit.

The project pins Lean and mathlib v4.19.0. With elan and Python 3 installed, run the following from the repository root.

```sh
cd lean
lake update
lake exe cache get
lake env python3 verify.py
```

### Concrete end-to-end Lean formalization (`Paper`)

For independent peer cross-checking of the concrete physical model, [`lean/Paper/`](lean/Paper/) provides a separate, self-contained 15-module Lean 4 library (`Paper`, 24,029 lines, zero `sorry`/custom axioms/`maxHeartbeats` overrides) while keeping `lean/FinalLayer/` completely unchanged:

- **Vacuity audit of `FinalLayer/`** ([`Paper/VacuityAudit.lean`](lean/Paper/VacuityAudit.lean)): machine-checked counterexamples showing that `FinalLayer.LayerBoxes`, `FinalLayer.MarkedSweep`, and `FinalLayer.Forward.Round` (with interior points) are uninhabitable due to self-loops in `Boundary.side` and conflicting zero-layer constraints.
- **Repaired interfaces & end-to-end concrete proofs** ([`Paper/README.md`](lean/Paper/README.md)): concrete $L \times L$ depth-$d$ 2D Haar-random circuits, light-cone factorization, sequential row sampler, general CPTP channels (including all 6 Table I channels, Bloch contraction, Weyl and entangled perturbations), spherical `AxisLaw`, single-site deletion & lower-half mask coupling, repaired Section II geometry/swap schedules with explicit depth threshold $d_0$, concrete Proposition 1, Main Text Theorems 1 & 2 (`Paper.MainTheorems.concrete_theorem1_retained`, `Paper.MainTheorems.concrete_theorem2_channel`), and SM Secs. VI.B–C bounds.

To verify both libraries independently from `lean/`:

```sh
cd lean
lake update
lake exe cache get
lake env python3 verify_paper.py   # Concrete `Paper` library (16 files, 55 headline axioms audited)
lake env python3 verify.py         # Original `FinalLayer` library (410/410 theorems untouched)
```

## Numerical verification

[`numerics/`](numerics/README.md) provides standalone simulation scripts, saved JSON outputs, and Supplemental Material figures (styled to match main-text Fig. 3 in Times New Roman / STIX, using the bit convention of Eqs. (3), (12)–(15), and (17)) verifying Theorem 1 and Corollaries 1–3 across Clifford circuits (up to 4,096 qubits) and exact Haar circuits (up to 200 qubits at $d=6$ and 64 qubits at $d=8$). Re-generate all figures from the saved data without a GPU:

```sh
python numerics/scripts/plot_figures.py
```
