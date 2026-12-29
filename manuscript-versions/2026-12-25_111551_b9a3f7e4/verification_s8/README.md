# Reproducing the connected-circuit figures and Table S1

The [standalone supplement](../SM.pdf) and [LaTeX source](../SM.tex) contain the reviewed S8. The eleven [result files](../../numerics/results/) are the original summaries from Zihang Li's [numerical experiments](https://github.com/FieldQuantum/final-layer-noise/tree/a6be234c38d22ce8f478489571656a5c73c3c05c/numerics). The plotting script adapts that work to the bit and spin conventions used in the supplement.

## Redraw from the saved summaries

Run from the repository root. The checks used Python 3.12 and NumPy 2.3.5. Redrawing also uses Matplotlib 3.10.8.

```sh
S8_FIG_DIR=build/s8 python3 paper/verification_s8/plot_figures.py
python3 paper/verification_s8/strip_check.py
python3 paper/verification_s8/cuts_check.py
```

The first command writes three vector PDFs to a separate directory for comparison. Omitting S8_FIG_DIR writes to [figures-SM](../figures-SM/). The strip check refits the natural logarithm of each mean in Fig. S9(c) and compares the three protocols in Fig. S10(b). The cut check walks the light cone backwards for each of 36 geometries, counts binary legs for both row choices, and checks the 23 reported time estimates against the saved V100 measurements.

## Independent CPU calculations

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 paper/verification_s8/sim_check.py 512
python3 paper/verification_s8/channel_check.py
python3 paper/verification_s8/retained_check.py
python3 paper/verification_s8/output_check.py
```

These programs reuse the experiment seeds. They compare implementations on the same circuits. Sampling uncertainty across circuits is a separate quantity.

| Script | Comparison |
| --- | --- |
| sim_check.py | Fig. S10(c), all 512 circuits and all subsets of sizes 0, 1, 2 and 4. The fraction of the full reduction is (A0 − A1)/(A0 − A4). |
| channel_check.py | Six channels on 32 three-by-four circuits using a sum over the middle-row masks. Also checks the four-by-four noiseless baseline. |
| retained_check.py | Fig. S11(a) and the retained-site reference in S11(b), using conditional row marginals for the sampled masks. |
| output_check.py | Fig. S11(b,c), using the conditional independence of the outer rows given the retained middle rows in the two-row sampler. |

The CPU calculations above cover the small-system tests. The Clifford sweeps, large Haar strips, and two-site covariance curves are plotted from saved aggregates. Reproducing the V100 timing estimates on hardware requires the original benchmark implementation.

## Paper files

The supplement loads Lemma2-figures.tex before SM-block-figures.tex because the latter uses the former's TikZ styles. The three macros DefectRectangles, PlanarBoundaries and RowLosses draw Figs. S6, S7 and S8. Their captions and cross-references remain in SM.tex. Figs. S9–S11 use the redrawn PDFs.

The [main-text figure directory](../figures-main/) contains the assets for the current Overleaf manuscript. The earlier standalone manuscript in this repository retains its own figures.tex. The combined draft is a separate snapshot.
