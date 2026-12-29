# Numerical Verification Supplement (Supplemental Material Figures)

This folder provides independent numerical simulations, saved datasets, three focused $1\times 3$ Supplemental Material figures, and ready-to-compile LaTeX ([`sm_verification_section.tex`](sm_verification_section.tex)) verifying the main theoretical results of *Classical Sampling of Shallow Two-Dimensional Random Circuits* (`main_12_21.tex` and `SM.tex`) on connected open 2D four-matching random quantum circuits.

All scripts, datasets, and figures follow the **exact bit convention, formula factors, and terminology of the main-text Methods** (`main_12_21.tex`):
- **Local prediction error (Eq. (3)):** $\Delta_i = \mathbb{E}_{x\sim p_{U,T}}\big|p_U(1_i\mid x_{B_i},x_{C_i}) - p_U(1_i\mid x_{B_i})\big|$ for $i\in T$ ($\Delta_i = 0$ for $i\in S$), with telescoping TV upper bound $\mathrm{TV}(Q_{U,S}, p_{U,T}) \le \sum_{i\in T}\Delta_i$ (Eqs. (3) & (17)).
- **Two-point conditional covariance (Eqs. (5) & (12)):** $\mathbb{E}_{U,z}|\mathrm{Cov}(x_i, x_j\mid z)|$ for binary outcomes $x_i, x_j\in\{0,1\}$.
- **Weighted shift & single-qubit loss comparison (Eqs. (13)–(15)):** $h(b, y) = p_U(1_i, b, y) - p_U(1_i\mid b)\,p_U(b, y)$, $\Delta_i = \|T_E h\|_1$, and $\mathbb{E}_{U,J}\|T_{\{J\}}h\|_1 \le (1-\eta)\mathbb{E}_U\|h\|_1 + (\eta/r)\mathbb{E}_U\|T_V h\|_1$.
- **General readout channels & global observables (Corollaries 2–3; SM Theorem S2, Proposition S1):** effective replacement rate $\gamma_{\mathrm{eff}} = 1 - (\lambda_+ - \lambda_-)$, pair-parity observable $f_{\mathrm{pair}}$, and majority observable $O_{\mathrm{maj}} = \operatorname{sgn}(\sum_i Z_i)$.

The manuscript sources in [`paper/`](../paper/) and Lean proofs in [`lean/`](../lean/) are untouched.

## Supplemental Material Figures (Fig. 3 Style, $1\times 3$ Strips)

All three 300-DPI figures in [`figures/`](figures/) are styled to match main-text Fig. 3 (Times New Roman + STIX math, bold sans-serif panel letters `a`–`c`, closed thin axes with inward ticks, matching color palette, zero redundant panels or cluttered insets); interior-bulk contraction cuts and V100 timings are reported in a compact table in [`sm_verification_section.tex`](sm_verification_section.tex):

| Figure | Contents |
|---|---|
| [`fig_window.png`](figures/fig_window.png) | **Two-term decay & threshold:** (a) $32\times 32$ Clifford ($d=8$) two-term decay (Eq. (17)); (b) $L=16\text{–}64$ ($4{,}096$q) scaling separating fixed $k$ from $\gamma=\Theta((\log n)/n)$ and Cor. 1; (c) exact Haar $k$-decay in deep ($d=8$, 48–64q) and wide ($d=6$, 192–200q) strips |
| [`fig_losses.png`](figures/fig_losses.png) | **Proof mechanisms in exact Haar circuits:** (a) Eq. (12) two-point conditional covariance ($6\times 4, d=8$, 128c); (b) unread $2\times 2$ blocks vs. isolated single-qubit losses strictly inside $C_i$ (none in $B_i$, $24\times 8, n=192, w=3$); (c) Eqs. (13)–(15) single-qubit loss comparison ($4\times 5$, 512c) |
| [`fig_channels.png`](figures/fig_channels.png) | **Applications:** (a) six-channel collapse onto $n\gamma_{\mathrm{eff}}$ (Cor. 2 / Thm. S2, 256c); (b) readout output TV hierarchy (Cor. 2, 256c); (c) zero-shot-noise estimation bias for $f_{\mathrm{pair}}$ and tie-zero $O_{\mathrm{maj}}$ vs. $2\,\mathrm{TV}$ bound (Cor. 3 / Prop. S1, 64c) |
| [`fig_runtime_extrapolation.png`](figures/fig_runtime_extrapolation.png) | **Single-V100 per-site contraction time & $5{,}000$-qubit sample estimate:** (a) directly measured `complex128` per-site contraction time $t_{\mathrm{site}}$ vs. $L=\sqrt{n}$ at $d=4$ up to $L=48$ ($n=2{,}304$) on `1 x NVIDIA Tesla V100-SXM2-32GB`; (b) independent-strip sample-time estimate $n\,t_{\mathrm{site}}$ extrapolated to $n=5{,}000$ qubits |
| [`fig_cost_vs_error_qec.png`](figures/fig_cost_vs_error_qec.png) | **Classical sampling cost & mid-circuit Clifford surface-code benchmark:** (a) column-sweep FLOP lower bound $16n\,2^{\bar{\chi}(d,w^*)}$ vs. readout noise strength $\gamma$ from 192q ($d=6, w\le 22$) & 96q ($d=4$) Haar strips with $\pm 1\,\mathrm{SE}$ bars, `NISQ readout` band, and V100/Exascale budgets; (b) mid-circuit 2Q gate + readout Clifford TV bound up to $n_L = 4{,}096$; (c) required rotated-surface-code physical qubits $N_{\mathrm{phys}} = 2 d_{\mathrm{code}}^2 n_L$ ($d_{\mathrm{code}}$ cycles/2Q gate, $1$ cycle/readout) |

## Directory layout

- [`scripts/`](scripts/) — Simulation and plotting scripts (`fq_common.py`, `exp1`–`exp8`, `exp3b_col_sweep_cuts.py`, `plot_figures.py`, `plot_extrapolation_and_qec.py`). Built-in unit tests cross-check every large-scale engine against exact `FieldStateVector` statevectors and direct Kraus density-matrix evolution.
- [`results/`](results/) — Saved JSON datasets from all experiment suites (bit convention matching `main_12_21.tex`).
- [`figures/`](figures/) — Overleaf vector PDFs (`fig_window.pdf`, `fig_losses.pdf`, `fig_channels.pdf`, `fig_runtime_extrapolation.pdf` / `fig_runtime_v100.pdf`, `fig_cost_vs_error_qec.pdf`) and matching 300-DPI PNG previews (`fig_window.png`, `fig_losses.png`, `fig_channels.png`, `fig_runtime_extrapolation.png`, `fig_cost_vs_error_qec.png`).
- [`sm_verification_section.tex`](sm_verification_section.tex) — Draft SM verification section LaTeX.

## Reproducing the figures & exact cut widths (no GPU required)

```sh
pip install numpy matplotlib
python numerics/scripts/exp3b_col_sweep_cuts.py   # Pure Python: exact interior-bulk & boundary cut widths
python numerics/scripts/plot_figures.py           # Re-renders fig_window, fig_losses, fig_channels (PDF + PNG)
```

## Re-running the simulations

Simulations use the [FieldQuantum](https://github.com/FieldQuantum) simulators (`FieldStateVector`, `FieldStabilizer`, `FieldTensorNetwork`, `FieldDensityMatrix`) together with `stim`, `numba`, `cotengra`, and PyTorch CUDA (see [`requirements.txt`](requirements.txt) for pinned commits).

```sh
pip install -r numerics/requirements.txt
python numerics/scripts/exp3b_col_sweep_cuts.py            # CPU (pure Python): exact bulk & boundary TN cuts
python numerics/scripts/exp1_clifford_large_scale.py       # CPU: Clifford phase diagram & decay
python numerics/scripts/exp5_clifford_ultra.py             # CPU: Clifford scaling up to 4,096 qubits
python numerics/scripts/exp2_haar_exact_gpu.py             # GPU: Exact small-grid Haar, rotated channels & Cor. 3
python numerics/scripts/exp3_haar_tn_large.py              # GPU: Exact d=6 Haar strips & bulk/boundary TN scaling
python numerics/scripts/exp4_deep_and_highstat.py          # CPU/GPU: High-stat Clifford, Haar & zero-shot-noise Cor. 3
python numerics/scripts/exp6_haar_large_highstat.py        # GPU: High-stat 192-qubit & 200-qubit Haar
python numerics/scripts/exp7_haar_deep_d8_and_highstat.py  # GPU: Exact deep d=8 Haar (48–64q, i.i.d. masks, full last row) & high-stat upgrades
python numerics/scripts/exp8_supplement_runs.py            # GPU/CPU: Single-V100 scaling to 2,304q, 192q Haar w=12–22, & mid-circuit QEC thresholds to 4,096q
python numerics/scripts/plot_figures.py                    # Re-render fig_window, fig_losses, fig_channels (PDF + PNG)
python numerics/scripts/plot_extrapolation_and_qec.py      # Re-render runtime extrapolation & QEC physical-qubit figures
```
