# Readout-noise experiments

The two experiments measure different errors. The [96-qubit strip tables](tx2/results/lastrow/thresholds.csv) report last-row conditional prediction error at depths 4 and 6. The square-grid runs estimate full retained-string conditional total variation at depth 4.

- `tx2/results/lastrow/` contains 256 circuits per depth for the 16 × 6 strip.
- `tx1/results/square/` contains the 10 × 10 grid. `tx2/results/square/` contains the other side lengths from 4 through 12. Each side length has 20 circuits. The earlier [100-qubit TV estimates](../results/tv_cache/tv_L10_d4.json) supply the higher-noise points for that grid.
- `tx1/results/mask_cost/` and `tx1/results/bernoulli_cost/` give per-sample arithmetic estimates for independent contractions.

[The run manifest](jobs.json) records the noise convention, job arguments and source hashes. The command lines omit machine-specific scheduling, paths and process identifiers. Each partition wrote to its own `results/` directory. Only production data are included. [The completion record](status.json) gives expected and observed counts.

The original source archive is rooted at the level of `numerics/`. It preserves the version of `advantage_study/run_dir1_strips_haar.py` used in this batch. Unpack it in a separate directory to reproduce that version. Additional scripts are listed under `extra_source_sha256`.
