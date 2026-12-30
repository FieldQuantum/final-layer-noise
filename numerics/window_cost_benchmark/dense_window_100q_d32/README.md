# Dense window scan for 100 qubits at depth 32

[中文说明](README.zh-CN.md) · [Window selection (PDF)](output/pdf/window_selection.pdf) · [Cost (PDF)](output/pdf/dense_cost.pdf) · [Full scan (gzip CSV)](results/dense_scan.csv.gz)

This experiment varies the inverse readout replacement probability on a 10 × 10 open square lattice with 32 layers of local Haar gates. It reweights existing circuit statistics at 187,913 noise levels, with 0.0001 spacing in the two transition regions. The three tolerances give 563,739 window decisions. All noise levels share the same circuit batches.

![Selected history width and two magnified transition regions](results/window_selection.png)

## Reading the steps

The replacement probability is γ = 2p, where p is the symmetric bit-flip probability. Moving right on the 1/γ axis decreases noise. A width of zero keeps the current row prefix. Nine previous rows give full history. We compute TV conditional on the replacement mask and then average over masks and circuits. Averaging the output distributions before computing TV can give a smaller error.

The selected width is the smallest one whose empirical upper bound on mean conditional TV meets the target. These selections are already nondecreasing on the scan. No monotonicity correction was needed. Each point with a uniquely determined minimum retains that value.

| Mean TV target | Selected widths, in order | Range of 1/γ selecting widths 1–6 | Range with unresolved minimum |
|---|---|---|---|
| 0.10 | 0 → 1 → 2 → 3 → 4 → 5 → 6 → 9 | 20.46888–20.49389 | 20.46888–22.75951 |
| 0.20 | 0 → 1 → 2 → 3 → 4 → 5 → 6 → 9 | 42.19788–42.25049 | 42.19788–48.50887 |
| 0.50 | 0 throughout | None | None |

**No intermediate minimum was uniquely resolved.** The intermediate steps depend on the absolute allowance used for the sampled moments. Changing it from 0.00001 to 0.000001 gives a direct 0 → 9 selection at both tighter tolerances. The empirical bounds carry no formal finite-sample coverage guarantee. See the [sensitivity table](results/sensitivity.csv) and [candidate intervals](results/candidate_intervals.csv).

![Geometric cost of the selected windows](results/dense_cost.png)

The [geometric cost table](input/windows.csv) supplies the estimated real FLOPs per sample for each selected width. This table holds the geometry fixed at each width. Some intermediate paths cost more than the full-history path. The narrow peaks reflect that path choice. These estimates do not measure elapsed time or establish an optimal simulation cost.

## Data and reproduction

- [Window steps](results/window_steps.csv) gives continuous crossing points and the first and last sampled positions in each step.
- [Run summary](results/summary.json) lists decision counts and unresolved intervals.
- [Compressed scan](results/dense_scan.csv.gz) has one row per noise level. The suffixes 10, 20 and 50 denote TV targets of 0.10, 0.20 and 0.50. The selected width and the uniquely determined minimum have separate columns. Blank minima are unresolved.
- [Bounds by number of replacements](results/bounds_by_K.npz) contains the 101 × 10 lower and upper bounds for the primary and stress settings. Each noise point mixes these layers with the binomial law for 100 independent replacements.
- [Input statistics](input/tv/raw/) and the accompanying Python modules reproduce the scan without cluster access.

Run the following commands from this directory with Python 3.11 or later and NumPy. Check the files before regenerating results. The scan writes an uncompressed CSV. Plotting additionally uses ReportLab, Times New Roman and Arial. Set FONT_DIR to the directory holding their TrueType files on other systems. Poppler can render the PNG previews.

    shasum -a 256 -c SHA256SUMS
    python3 -B scan.py
    python3 -B figures.py
    pdftoppm -singlefile -scale-to 2450 -png output/pdf/window_selection.pdf results/window_selection
    pdftoppm -singlefile -scale-to 2450 -png output/pdf/dense_cost.pdf results/dense_cost

The SHA-256 digest of the uncompressed CSV distributed here is 500cf061d2da16a917d8fbd479357b42c07fd0a61a45706ca4b431708fdaf6eb. Floating-point rounding in regenerated files can vary across platforms.
