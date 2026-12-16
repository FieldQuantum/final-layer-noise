# Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise

[Manuscript and Supplemental Material (PDF)](paper/Final-Layer-Noise.pdf) · [LaTeX sources](paper/) · [Lean project](lean/) · [Verification log](lean/verification.txt)

## Manuscript

[main.tex](paper/main.tex) includes the supplement [SM.tex](paper/SM.tex) after the references. Build with pdfLaTeX and BibTeX from the repository root.

```sh
cd paper
latexmk -pdf main.tex
```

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
