# Numerical Verification Supplement

This folder provides independent numerical simulations and precomputed results verifying the main results of the manuscript on open 2D four-matching random quantum circuits. All scripts use the spin convention $X_i=(-1)^{x_i}$ of `paper/SM.tex` (and `paper/main.tex`), where $\Delta_i = \mathbb{E}|\mathbb{E}[X_i\mid X_{B_i},X_{C_i}] - \mathbb{E}[X_i\mid X_{B_i}]| = 2\,\mathbb{E}|p_{\rm full}(1_i)-p_{\rm win}(1_i)|$ and the telescoping bound is $\mathrm{TV}(p_{U,T}, q_{U,T,w}) \le \frac{1}{2}\sum_{i\in T}\Delta_i$. The manuscript sources in [`paper/`](../paper/) and Lean proofs in [`lean/`](../lean/) are untouched.

## What is verified

- **Two-term error decay & threshold (Theorem 1, Corollary 1):** In the noiseless hard phase ($d > d_c$), sliding-window sampling stalls at an $O(1)$ error plateau. Introducing sparse final-layer erasures drives an exponential drop with erasure count $k$. Across system sizes up to 4,096 Clifford qubits, constant erasures remain $O(1)$ while $\gamma = \Theta((\log n)/n)$ decays polynomially in $n$.
- **Exact Haar verification in deep & wide regimes:** Zero-truncation simulations confirm the same noiseless hard phase and exponential erasure decay in true Haar circuits—both in the deep hard phase ($d=8$, up to 64 qubits) and on wide strips ($d=6$, up to $20\times 10 = 200$ qubits).
- **Proof mechanisms (Eqs. 5, 6, 13):** Simulations directly verify isolated-erasure suppression strictly inside the far past $C_i$, the single-site comparison lemma (Eq. 13), global suppression of two-point conditional covariance (Eq. 6), and $L$-independent strip cut width for tensor-network contraction (Eq. 5).
- **General channels & global observables (Theorem 2, Corollary 2):** Six single-qubit readout channels collapse onto a single curve in $n\gamma_{\mathrm{eff}}$ (with pure $Z$ dephasing inert at $\gamma_{\mathrm{eff}}=0$), follow the expected output TV hierarchy, and yield accurate estimates of non-factorizing global observables well below the $2\,\mathrm{TV}$ bound.

## Figures

All four figures in [`figures/`](figures/) are generated directly from [`results/`](results/):

| Figure | Contents |
|---|---|
| [`fig_main_candidate.png`](figures/fig_main_candidate.png) | Overview: two-term decay (Clifford & 192-qubit Haar), isolated vs. block erasures in $C_i$, and six-channel collapse onto $n\gamma_{\mathrm{eff}}$ |
| [`fig_s1_clifford.png`](figures/fig_s1_clifford.png) | Clifford scaling up to 4,096 qubits: $d_c$ phase transition, cross-size scaling ($k=O(1)$ vs. $(\log n)/n$), universal $2^{-k}$ decay, and Eq. (6) covariance |
| [`fig_s2_haar_deep_wide_tn.png`](figures/fig_s2_haar_deep_wide_tn.png) | Exact Haar beyond small grids: deep $d=8$ (48–64 qubits), wide $d=6$ strips (up to $20\times 10$), and tensor-network cut width / GPU runtime (Eq. 5) |
| [`fig_s3_mechanisms_cor2.png`](figures/fig_s3_mechanisms_cor2.png) | Exact Haar Eq. (6) covariance, single-site lemma Eq. (13), Theorem 2 output TV hierarchy, and zero-shot-noise Corollary 2 observables |

## Directory layout

- [`scripts/`](scripts/) — Simulation and plotting scripts (`fq_common.py`, `exp1`–`exp7`, `plot_figures.py`). Built-in unit tests cross-check every large-scale engine against exact `FieldStateVector` statevectors.
- [`results/`](results/) — Saved JSON datasets from all seven experiment suites.
- [`figures/`](figures/) — Final 300-DPI figures produced by `plot_figures.py`.

## Reproducing the figures (no GPU required)

Using the saved datasets in `results/`:

```sh
pip install numpy matplotlib
python numerics/scripts/plot_figures.py
```

## Re-running the simulations

Simulations use the [FieldQuantum](https://github.com/FieldQuantum) simulators (`FieldStateVector`, `FieldStabilizer`, `FieldTensorNetwork`, `FieldDensityMatrix`) together with `stim`, `numba`, `cotengra`, and PyTorch CUDA (see [`requirements.txt`](requirements.txt) for pinned commits).

```sh
pip install -r numerics/requirements.txt
# Also install FieldStateVector, FieldStabilizer, FieldTensorNetwork, and FieldDensityMatrix
# from the repositories pinned in numerics/requirements.txt.

python numerics/scripts/exp1_clifford_large_scale.py   # CPU: Clifford phase diagram & decay
python numerics/scripts/exp5_clifford_ultra.py         # CPU: Clifford scaling up to 4,096 qubits
python numerics/scripts/exp2_haar_exact_gpu.py         # GPU: Exact small-grid Haar & channels
python numerics/scripts/exp3_haar_tn_large.py          # GPU: Exact d=6 Haar strips & TN scaling
python numerics/scripts/exp4_deep_and_highstat.py      # CPU/GPU: High-stat Clifford, Haar & Cor. 2
python numerics/scripts/exp6_haar_large_highstat.py    # GPU: High-stat 192-qubit & 200-qubit Haar
python numerics/scripts/exp7_haar_deep_d8_and_highstat.py  # GPU: Exact deep d=8 Haar (48–64q) & high-stat upgrades
```
