# 32-cycle readout benchmark

Start with the [34 selected conditions](latest/checked34.csv) and [complete window scan](latest/checked_scan.csv). The scan covers 46 size and window combinations at seven replacement probabilities, giving 322 rows. The two tables use the same costs wherever the conditions coincide.

## Interpretation

- Costs are estimated real FLOPs per independent sample for unsliced contraction trees with caching within each physical row. The estimates exclude path search, memory traffic and random number generation. Large intermediate tensors can exceed available memory. These estimates do not establish wall time or optimal classical complexity.
- The readout flip probability is `p`. The independent replacement probability is `gamma = 2p`. The history window `w` runs from 1 through `R-1`, where `R` is the physical row count. At zero noise a shorter history is a truncation diagnostic. No full-string TV threshold was verified. The 34-point selection uses the empirical window fractions stored in [config.json](config.json).
- `C0` gives the ideal full-history baseline before readout. `Cfull` uses the same noise as the selected window but retains all available history. `Cwin` uses the specified window. Both ratios put the window cost in the numerator. All costs retain their original values even when a different method is cheaper.
- Every row uses the causal cone of the unsuppressed window. The same tree is valid for all masks by restoring trace edges at replaced history sites and leaving replaced target sites traced. This policy may retain gates that further mask-specific simplification could cancel.

## Search and averaging

The 233 distinct row networks share work across windows. Each network has 12 seeded searches with two guide representations, two objectives and 24 trials per combination. Folded guides are expanded into explicit trees for counting. A deterministic time-ordered contraction gives a 49th candidate, shared by both search halves. It frequently wins on the 67- and 83-qubit layouts. Agreement of the halves therefore does not establish optimality.

`C_fixed` selects a path per row by its analytically integrated mask cost. `Cwin` and `Cfull` select the cheapest available path separately for each local mask. The calculation enumerates every mask with zero, one or two local replacements. Higher replacement counts are integrated exactly where possible, otherwise using two independent samples of up to 512 masks each per count, without replacement. Weights follow the exact binomial probabilities. Masks are shared across noise settings for each row.

For up to 24 qubits the checked tables use exhaustive or analytic averaging. At larger sizes a control variate estimates savings relative to a path whose conditional mean is known exactly. The [original 34-point estimates](latest/primary34.csv), [original scan](latest/window_scan.csv), [row data](latest/rows.csv) and [exhaustive comparison](latest/exact_small.csv) are retained. Seven raw estimates among the 34 fall outside the deterministic interval for this path library. The checked estimator was applied consistently without clipping. The interval does not bound a different optimizer. `mask_SE` only describes mask sampling.

[48-seed](latest/stability48.csv) and [96-seed](latest/stability96.csv) checks measure fixed-path sensitivity independently of the 12-seed production budget. The final split test uses 48 seeds for 8 and 31 qubits, 96 for 16 and 24, and 12 for 67 and 83. Five diagnostic scan points exceed a 10% split gap. The column `large_search_gap` includes the corresponding references. [Quality metrics](latest/checks.json) and [initial screening flags](latest/status.json) refer to different stages.

## Offline reproduction

From this directory, use Python 3.12 with the packages in [requirements.txt](requirements.txt).

```sh
python3 -m pip install -r requirements.txt
python3 -B reproduce.py
```

This checks the [record hashes](manifest.json), reconstructs the eight CSV files under `reproduced/`, exhaustively checks the small-size residual strata and compares the outputs with `latest/`. No cluster access is needed. For additional independent numerical tests, install PyTorch (tested with 2.12.0) and run the following commands.

```sh
PYTHONPATH=.. python3 -B verify_paths.py
PYTHONPATH=.. python3 -B test_adaptive.py
```

Each XZ file in [records](records/) is a JSON object indexed by row key. It stores per-seed costs and path hashes, the 867 surviving trees across all sizes, the replacement-count strata and the additional fixed-path search results. Redundant or dominated trees and supplementary searches retain their costs and hashes without the full contraction sequence. The original run signatures are preserved as provenance. Machine names have been replaced with partition labels, so a fresh path search has a different run signature.

The numerical search and averaging code is in [paths.py](paths.py), [integration.py](integration.py), [analytic.py](analytic.py) and [adaptive.py](adaptive.py). To run an optional fresh search for the first partition in a clean copy, use the following commands. The integration step follows a successful search and writes data to `rows/` and leaves the published records intact.

```sh
export PYTHONHASHSEED=0 PYTHONPATH=.. OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -B paths.py part1 8 && echo 0 > paths.rc && python3 -B integration.py part1 8
```

## Circuit sources

[USTC Zuchongzhi 3.0](https://quantum.ustc.edu.cn/en/node/1196) supplies the full 31- and 83-qubit schedules. The 8-, 16- and 24-qubit subgraphs retain all internal gates. The 67-qubit schedule is derived from Morvan et al., [Data for “Phase transition in Random Circuit Sampling”](https://doi.org/10.5281/zenodo.11663206), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). We converted the full circuit in `n67_full.zip`, instance 000, to indexed gate pairs and physical rows. The included layouts omit numeric gate parameters because only dimensions and connectivity enter these cost estimates.
