# 2D Sliding-Window Classical Advantage Diagnostic & Scaling Study

This directory contains three zero-approximation numerical studies supplementing the baseline `window_cost_benchmark/` (`PROMPT.md`) suite. All heavy simulations were executed on `tx1` / `tx2` (Tesla V100-SXM2-32GB GPUs and multi-core Xeon CPUs) without modifying any baseline benchmark files.

## Summary of the Three Studies

1. **Direction 1 — Rectangular 2D Strip Lattices with Exact Haar Conditional TV (`run_dir1_strips_haar.py`, `figures/fig_hint1_strip_haar.{pdf,png}`)**:
   - Evaluates exact zero-truncation global conditional total variation distance $\overline{D}(w)$ on rectangular 2D Haar-random $\mathrm{SU}(4)$ brick-wall circuits ($d = 4$) across $L_{\mathrm{row}} \times 8$ ($n = 64 \dots 512$) and $L_{\mathrm{row}} \times 10$ ($n = 100 \dots 400$), verifying full-history machine precision ($\max\lvert\overline{D}(L_{\mathrm{row}}-1)\rvert \le 1.42 \times 10^{-12}$).
   - Confirms sublinear/logarithmic window saturation ($w^*(n) \le 10$ at $\gamma = 0.10$ up to $n = 512$ vs. `Full TN` $w = 63$) while diagnosing the narrow-strip effect (fixing narrow width $W \le 10$ simultaneously collapses `Full TN` to a quasi-1D $\mathrm{poly}(n)$ contraction).

2. **Direction 2 — Deconstructing the $2^{26}$ Slicing Ceiling & Intra-Row Column-Environment Reuse (`run_dir2_unsliced_and_reuse.py`, `run_colsweep_fast.py`, `figures/fig_hint2_unsliced_reuse.{pdf,png}`)**:
   - Compares `Full TN` ($2^{26}$-sliced and unsliced) against fixed window $w = 2$ on open 2D square lattices $L \times L$ ($n = 16 \dots 1{,}024$) across all four depths $d \in \{4, 8, 12, 16\}$ under (i) `PROMPT.md`'s $2^{26}$-sliced un-reused rule, (ii) unsliced `cotengra` contraction, and (iii) exact intra-row left–right column-environment sweep reuse (verified against `core.contract_marginal_exact` across all 25 sites of a $5\times 5, d=4$ Haar circuit to $5.55 \times 10^{-16}$).
   - Demonstrates $10^{19.4}\times$ ($d=4, n=1{,}024$, peak tensor $\le 2^{24} < 2^{26}$), $10^{35.1}\times$ ($d=8, n=576$), and $10^{34.6}\times$ ($d=12, n=400$) speedups over unsliced `Full TN` (and up to $10^{358}\times$ over $2^{26}$-sliced `Full TN`).

3. **Direction 3 — Post-Mixing Physical Output TV, Gate Depolarizing Noise, and 1,024-Qubit Exact 2D Certification (`run_dir3_realistic_and_clifford.py`, `figures/fig_hint3_realistic_large2d.{pdf,png}`)**:
   - **(3a)** Exact zero-variance post-mixing physical noisy output TV $\mathrm{TV}(P_{U,\mathcal{D}_\gamma}, Q_{U,w,\gamma})$ vs. unmixed conditional bound $\overline{D}(w)$ over all $2^{16}$ outcomes on $4 \times 4$ Haar circuits ($d \in \{4, 8, 12, 16\}$).
   - **(3b)** Exact $4096 \times 4096$ `complex128` mixed-state density-matrix Haar evolution on $4 \times 3$ ($n = 12$) with mid-circuit two-qubit gate depolarizing noise $p_{\mathrm{gate}} \in \{0, 0.5\%, 1.5\%, 3.0\%\}$.
   - **(3c–d)** Exact closed-form global conditional TV $\mathrm{TV}(P_S, Q_{w,S}) = 1 - 2^{-(m_{\mathrm{full}} - m_w)}$ (verified against exact density-matrix evolution to $0.00 \times 10^0$) on open 2D square grids $L \times L$ from $n = 16$ up to $n = 1{,}024$ ($32 \times 32$) across $d \in \{4, 8, 12, 16\}$ (`H0, H1, V1, V0` 2-design random Clifford circuits), resolving the $n \le 25$ small-grid depth paradox and demonstrating $w^*(n) = 0$ collapse at $d = 12, 16$ for all $n \in [36, 1{,}024]$.

## Reproducing Figures & Report

From cached simulation outputs in `results/` and `results_w12/`:

```bash
python3 plot_and_report_hints.py
```

This regenerates `figures/fig_hint{1,2,3}_*.{pdf,png}`, `results/hints_summary.json`, and compiles the standalone report `classical_advantage_hints_report.pdf`.
