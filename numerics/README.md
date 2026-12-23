# Numerical Verification Supplement (Supplemental Material Figures)

This folder provides independent numerical simulations, saved datasets, and Supplemental Material figures verifying the main theoretical results of the manuscript (*Classical Sampling of Shallow Two-Dimensional Random Circuits*, `main_12_21.tex` and Supplemental Material) on open 2D four-matching random quantum circuits.

All scripts, datasets, and figures follow the **exact bit convention, formula factors, and terminology of the main text / Methods** (`main_12_21.tex`):
- **Local prediction error (Eq. (3)):** $\Delta_i = \mathbb{E}_{x\sim p_{U,T}}\big|p_U(1_i\mid x_{B_i},x_{C_i}) - p_U(1_i\mid x_{B_i})\big|$ for retained qubits $i\in T$ ($\Delta_i = 0$ for replaced qubits $i\in S$), with telescoping TV upper bound $\mathrm{TV}(Q_{U,S}, p_{U,T}) \le \sum_{i\in T}\Delta_i$ (Eqs. (3) & (17); SM Section S3 notes that spin notation $X_i=(-1)^{x_i}$ scales $\Delta_i$ by $2$ and the covariance by $4$, leaving the total TV bound unchanged).
- **Two-point conditional covariance (Eqs. (5) & (12)):** $\mathbb{E}_{U,z}|\mathrm{Cov}(x_i, x_j\mid z)|$ for binary outcomes $x_i, x_j\in\{0,1\}$.
- **Weighted shift & single-qubit loss comparison (Eqs. (13)–(15)):** $h(b, y) = p_U(1_i, b, y) - p_U(1_i\mid b)\,p_U(b, y)$, $\Delta_i = \|T_E h\|_1$, and $\mathbb{E}_{U,J}\|T_{\{J\}}h\|_1 \le (1-\eta)\mathbb{E}_U\|h\|_1 + (\eta/r)\mathbb{E}_U\|T_V h\|_1$.
- **General readout channels & global observables (Corollaries 2–3; SM Theorem S2, Proposition S1):** effective replacement rate $\gamma_{\mathrm{eff}} = 1 - (\lambda_+ - \lambda_-)$, pair-parity observable $f_{\mathrm{pair}}$, and majority observable $O_{\mathrm{maj}} = \operatorname{sgn}(\sum_i Z_i)$.

The manuscript sources in [`paper/`](../paper/) and Lean proofs in [`lean/`](../lean/) are untouched.

## What is verified

- **Two-term error decay & threshold (Theorem 1, Eq. (17), Corollary 1; SM Theorem S1, Corollary S1):** In the noiseless volume-law hard phase ($d > d_c$), sliding-window sampling stalls at an $O(1)$ error plateau. Introducing sparse final-layer replacements drives an exponential drop with missing outcome count $k = |S|$. Across system sizes up to 4,096 Clifford qubits, constant $k$ remains $O(1)$ while $\gamma = \Theta((\log n)/n)$ decays polynomially in $n$.
- **Exact Haar verification in deep & wide regimes:** Zero-truncation simulations confirm the same behavior in true Haar-random $\mathrm{SU}(4)$ circuits—both in the deep hard phase ($d=8$, up to $16\times 4 = 64$ qubits with independent full-lattice masks and all last-row targets) and on wide strips ($d=6$, up to $20\times 10 = 200$ qubits).
- **Proof mechanisms (Eqs. (12)–(15); SM Eq. (S5)):** Simulations verify isolated-loss suppression strictly inside the far past $C_i$ (with block-tiled and random-in-$C_i$ losses aligned on identical row support), the single-qubit loss comparison (Eqs. (13)–(15)), suppression of two-point conditional covariance (Eq. (12)), and $L$-independent interior-bulk column-sweep strip cut width and per-site V100 contraction time (SM Eq. (S5)).
- **General readout channels & global observables (Corollaries 2–3; SM Theorem S2, Proposition S1):** Six single-qubit readout channels (exact `complex128` Kraus form, per-circuit eigenbasis rotation $V^\dagger$, and direct $3\times 4$ Kraus density-matrix verification) collapse onto a single curve in $n\gamma_{\mathrm{eff}}$ (with pure $Z$ dephasing inert at $\gamma_{\mathrm{eff}}=0$), satisfy the output TV hierarchy, and yield accurate estimates of $f_{\mathrm{pair}}$ and tie-zero $O_{\mathrm{maj}}$ well below the $2\,\mathrm{TV}$ bound.

## Supplemental Material Figures

All four 300-DPI figures in [`figures/`](figures/) are styled to match main-text Fig. 3 (Times New Roman + STIX math, bold sans-serif panel letters, closed thin axes with inward ticks, and matching palette):

| Figure | Contents |
|---|---|
| [`fig_s1_overview.png`](figures/fig_s1_overview.png) | Overview: two-term decay on 1,024-qubit Clifford (Thm. 1 / Eq. (17)) and 192-qubit exact Haar (Eq. (3)), isolated vs. block losses in $C_i$ with Eq. (15) inset, and six-channel collapse onto $n\gamma_{\mathrm{eff}}$ (Cor. 2) |
| [`fig_s2_clifford_scaling.png`](figures/fig_s2_clifford_scaling.png) | Large-scale Clifford verification up to $L=64$ (4,096 qubits): noiseless depth transition $d_c$, system-size scaling ($k=O(1)$ vs. $(\log n)/n$, Cor. 1), universal $2^{-k}$ decay, and Eq. (12) two-point conditional covariance |
| [`fig_s3_haar_deep_wide_tn.png`](figures/fig_s3_haar_deep_wide_tn.png) | Exact Haar beyond small grids: deep $d=8$ ($12\times 4$ and $16\times 4$ up to 64 qubits), wide $d=6$ strips (up to $20\times 10 = 200$ qubits), and interior-bulk column-sweep cut width / per-site V100 runtime (SM Eq. (S5)) |
| [`fig_s4_mechanisms_observables.png`](figures/fig_s4_mechanisms_observables.png) | Exact Haar Eq. (12) two-point covariance, Eqs. (13)–(15) single-qubit loss comparison, Cor. 2 readout output TV hierarchy, and zero-shot-noise Cor. 3 global observables ($f_{\mathrm{pair}}$ and $O_{\mathrm{maj}}$) |

## Directory layout

- [`scripts/`](scripts/) — Simulation and plotting scripts (`fq_common.py`, `exp1`–`exp7`, `exp3b_col_sweep_cuts.py`, `plot_figures.py`). Built-in unit tests cross-check every large-scale engine against exact `FieldStateVector` statevectors and direct Kraus density-matrix evolution.
- [`results/`](results/) — Saved JSON datasets from all experiment suites (bit convention matching `main_12_21.tex`).
- [`figures/`](figures/) — Final 300-DPI Supplemental Material figures produced by `plot_figures.py`.

## Reproducing the figures & exact cut widths (no GPU required)

Using the saved datasets in `results/`:

```sh
pip install numpy matplotlib
python numerics/scripts/exp3b_col_sweep_cuts.py   # Pure Python: exact interior-bulk & boundary cut widths
python numerics/scripts/plot_figures.py           # Re-renders all 4 SM figures in Fig. 3 style (Times New Roman / STIX)
```

## Re-running the simulations

Simulations use the [FieldQuantum](https://github.com/FieldQuantum) simulators (`FieldStateVector`, `FieldStabilizer`, `FieldTensorNetwork`, `FieldDensityMatrix`) together with `stim`, `numba`, `cotengra`, and PyTorch CUDA (see [`requirements.txt`](requirements.txt) for pinned commits).

```sh
pip install -r numerics/requirements.txt
# Also install FieldStateVector, FieldStabilizer, FieldTensorNetwork, and FieldDensityMatrix
# from the repositories pinned in numerics/requirements.txt.

python numerics/scripts/exp3b_col_sweep_cuts.py            # CPU (pure Python): exact bulk & boundary TN cuts
python numerics/scripts/exp1_clifford_large_scale.py       # CPU: Clifford phase diagram & decay
python numerics/scripts/exp5_clifford_ultra.py             # CPU: Clifford scaling up to 4,096 qubits
python numerics/scripts/exp2_haar_exact_gpu.py             # GPU: Exact small-grid Haar, rotated channels & Cor. 3
python numerics/scripts/exp3_haar_tn_large.py              # GPU: Exact d=6 Haar strips & bulk/boundary TN scaling
python numerics/scripts/exp4_deep_and_highstat.py          # CPU/GPU: High-stat Clifford, Haar & zero-shot-noise Cor. 3
python numerics/scripts/exp6_haar_large_highstat.py        # GPU: High-stat 192-qubit & 200-qubit Haar
python numerics/scripts/exp7_haar_deep_d8_and_highstat.py  # GPU: Exact deep d=8 Haar (48–64q, i.i.d. masks, full last row) & high-stat upgrades
python numerics/scripts/plot_figures.py                    # Re-render all 4 SM figures
```
