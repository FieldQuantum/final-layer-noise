# Efficient Classical Simulation of Shallow Quantum Random Circuits

[Manuscript (PDF)](paper/main.pdf) · [Supplemental Material (PDF)](paper/SM.pdf) · [LaTeX sources](paper/) · [Lean project](lean/) · [Verification log](lean/verification.txt) · [Concrete Lean formalization (`Paper`)](lean/Paper/README.md) · [Concrete verification log](lean/paper_verification.txt)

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

Start with the [concrete proof guide](lean/Paper/README.md) and the [statement checks](lean/audit/Contracts.lean). The two error bounds for the physical Haar circuit and its noisy output are `Paper.MainTheorems.concrete_theorem1_retained` and `Paper.MainTheorems.concrete_theorem2_channel` in [MainTheorems.lean](lean/Paper/MainTheorems.lean). Both quantify over all sufficiently large depths. The proof supplies an existence threshold.

[Consequences.lean](lean/Paper/Consequences.lean) covers a fixed number of erasures and the large-grid limit for a fixed nonunital channel. Its sampler uses a finite array of uniform random words. [Readout.lean](lean/Paper/Readout.lean) includes rounding the erasure and fill probabilities. [SeedSampler.lean](lean/Paper/SeedSampler.lean) proves the output law of the integer sweep. [Strip.lean](lean/Paper/Strip.lean) bounds crossing gate counts and [IntegerQuery.lean](lean/Paper/IntegerQuery.lean) bounds integer magnitudes. The reference routine enumerates configurations. A polynomial-time contraction implementation and its running-time proof remain open.

The [historical library](lean/README.md) includes conditional theorems. [VacuityAudit.lean](lean/Paper/VacuityAudit.lean) proves that some of their proposed inputs cannot exist. The concrete proofs use [repaired interfaces](lean/Paper/FixedInterfaces.lean). The audit keeps the historical sources fixed as a negative control.

With elan and Python 3.9 or later, run from the repository root. The project uses Lean 4.19.0 and the locked mathlib checkout.

```sh
cd lean
lake exe cache get
lake build
lake env python3 -m unittest -v test_verify
lake env lean -DwarningAsError=true --run audit/SweepSmoke.lean
lake env python3 verify_paper.py
```

The [joint verifier](lean/verify_paper.py) recompiles both libraries in a fresh directory, checks statement types and transitive dependencies, and replays the project declarations in the Lean kernel. The [verification guide](lean/README.md) describes the trusted inputs and the separate historical check. See the [joint log](lean/paper_verification.txt) and [historical log](lean/verification.txt).
