# Fixed inputs to S9 and S10

The [proof report](../AUDIT_V2.md) separates identities, deductions from supplied numbers and physical observations. The Lean statements and aggregate checks use the records described below. Repeating a stochastic circuit simulation is unnecessary for checking the proofs.

## S9 patch data

[patch_reference.json](patch_reference.json) records six fields for each patch in each instance, grouped by device and cycle count. It includes the input file digests. The USTC source is the [Zuchongzhi data release](https://quantum.ustc.edu.cn/node/1196). The Sycamore source is the [Morvan et al. data release](https://zenodo.org/records/11663206). The release and the archived decimal records are part of the input provenance. The proofs do not certify the measurement hardware, floating-point state vectors or original random draws.

[patch_checks.py](patch_checks.py) uses rational arithmetic on the archived decimals. It checks 1,880 patch rows, the 25 fitted hardware means, 100 directed weak and intact endpoints and the excluded four-cycle Sycamore point against [ReviewIterateHardware](../Paper/ReviewIterateHardware.lean) and [EmpiricalWeakRoundingData](../Paper/EmpiricalWeakRoundingData.lean). The 31-qubit weak-readout result from the supplied intervals rounds to 0.634. The manuscript quotes a sampling estimate of 0.635. See [the rounding theorem](../Paper/EmpiricalWeakRounding.lean).

[ProtocolWeightReplay](../Paper/ProtocolWeightReplay.lean) proves expectations of the two scores on a common array of shots. It models independent location draws, a strictly intermediate no-fault probability and Z-only terminal effects for labels declared invisible. The entire patch XEB score receives the weight. The product of patch weights multiplies the positive part of the TV statistic. The result bounds a modeled mean TV. Individual finite-sample estimates can differ.

## S10 and the resource figure

[reference.json](reference.json) pins fifteen JSON files and five figure PDFs to the [numerical branch revision](https://github.com/FieldQuantum/vanishing-noise-erases-quantum-sampling-advantage/tree/af5aa4067b8bfbf5a12fdc90b8c0da9ac92f3e54). The repository includes the Exp3a, Exp8a, Exp8b and Exp8c summaries from that revision. The [table checker](cuts_check.py) uses the Exp3b geometry and Exp8a recorded per-site timing. It does not time a new GPU run.

The [retained Clifford law](../Paper/RouteClifford.lean) and [finite-sample inequalities](../Paper/RouteCliffordFigure.lean) distinguish the TV of the conditional distribution, the sum of conditional error bounds and the expected TV after mixing over histories and masks. The archived crossing of the sum bound is an input to a resource estimate.

## Optional inspection

From the repository root, these standard-library commands inspect only stored data and exact numerical consequences.

```sh
python3 -B lean/empirical/patch_checks.py
python3 -B lean/empirical/check.py
```

The second command accepts `--git` when the pinned numerical revision is present locally, and `--lean` after `lake build Paper` in the Lean project. The [joint proof audit](../README.md) is independent of historical sampled trajectories.
