# Row reuse at a full-string TV target of 0.1

[Priority comparisons](priority.csv) cover replacement probabilities 0.1 and 0.2 for square Haar circuits at depth 4. [All comparisons](comparison.csv) cover nine grid sizes, eight probabilities and three row schedules. The validation set comprises 424 fresh circuits. Earlier [readout experiments](../readout_supplement/) supply pilot windows and independent-contraction costs.

- [TV by window](tv_windows.csv) reports Monte Carlo estimates averaged over circuits, erasure masks and samples. The target is applied to estimated conditional TV on the full retained string. Finite-sample estimates do not certify the target for each circuit.
- [Costs by window](cost_windows.csv) gives estimated real FLOPs per sample. Path search, memory traffic and wall time are outside this metric.
- In the comparison tables, `w_mean` is the first window meeting the target by mean TV. `w_conservative` uses an approximate upper confidence limit adjusted across windows. Cost ratios divide baseline cost by window cost. Values above one favor the window method. `paired_MPS_over_window` uses the order-flexible ideal paired-column sampler with classical readout noise.

## Regenerate the four tables

Run from this directory with the analysis dependencies listed in [jobs.json](jobs.json). The final analysis uses 20,000 bootstrap replicates and checks that all 216 comparisons are complete.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python3 -B compare.py --final
```

The [manifest](jobs.json) contains the protocol, software versions, source hashes and job arguments. Machine-specific paths, scheduling waits and process identifiers have been removed. The two partitions wrote separate `results/` directories, stored here as `tx1/results/` and `tx2/results/`. [Completion counts](status.json) are provided for both. The source archive is rooted at the level of `window_cost_benchmark/`.
