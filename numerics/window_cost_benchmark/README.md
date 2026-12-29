# 2D Random Quantum Circuit Sliding-Window Accuracy & Computational Cost Benchmark

Complete, zero-truncation numerical implementation and data/figure pipeline for benchmarking the conditional total-variation (TV) accuracy and unified tensor-network contraction cost (estimated real FLOPs per sample) of 2D sliding-window sampling against full-history 2D tensor-network contraction (`Full TN`) and dense statevector evolution.

---

## 1. Experimental Specification & Design Guarantees

1. **Circuit Architecture & Gate Cycle**:
   - Open-boundary $L \times L$ square grid ($n = L^2$), initial state $|0\rangle^{\otimes n}$, 0-indexed rows and columns $r, c \in \{0, \dots, L-1\}$ (`site = r * L + c`).
   - Strict 4-layer nearest-neighbor gate cycle **`H0, H1, V1, V0`**:
     - `H0` (`t % 4 == 0`): horizontal edges $(r, c)\text{--}(r, c+1)$ with **even** starting column $c$.
     - `H1` (`t % 4 == 1`): horizontal edges $(r, c)\text{--}(r, c+1)$ with **odd** starting column $c$.
     - `V1` (`t % 4 == 2`): vertical edges $(r, c)\text{--}(r+1, c)$ with **odd** starting row $r$.
     - `V0` (`t % 4 == 3`): vertical edges $(r, c)\text{--}(r+1, c)$ with **even** starting row $r$.
   - Independent Haar-random $\mathrm{SU}(4)$ two-qubit gates in `complex128`, redrawn every layer, retaining all cross-row and cross-column gates (zero artificial patch cutting).
   - Depths $d \in \{4, 8, 12, 16\}$ (on $10 \times 10$, exact two-qubit gate counts $N_{\mathrm{gates}} = 180, 360, 540, 720$).
   - **Prefix sharing**: At fixed $L$ and circuit index $c \in \{0, \dots, 19\}$, layer $t$ uses deterministic `SeedSequence([20261228, 101, L, c, t])`, so depths $d = 4, 8, 12, 16$ share identical gate prefixes (inducing positive cross-depth correlation at fixed $L$). All seeds are logged in `results/random_seeds_manifest.json`.

2. **Noise Model, Conditional TV Estimator, & Integer Window Selection**:
   - For each $(L, d)$, $20$ random circuits $\times 1{,}000$ ideal $n$-bit strings $= 20{,}000$ exact records.
   - Each record draws an independent per-bit uniform vector $u \in [0, 1)^n$ (`SeedSequence([20261228, 303, L, d, c])`) defining nested replacement masks $S(\gamma) = \{i : u_i < \gamma\}$ across all $\gamma$ (equivalent to symmetric readout bit-flip rate $\gamma / 2$). All windows $w$ and TV tolerances $\varepsilon_{\mathrm{TV}}$ share the exact same records, and overlapping Figure 1 / Figure 2 parameter points ($n = 100, \varepsilon_{\mathrm{TV}} = 0.10, \gamma \in \{0.10, 0.20, 0.50\}$) are computed once.
   - Sampling proceeds in row-major order ($r = 0 \dots L-1$, $c = 0 \dots L-1$). At window width $w \in \{0, \dots, L-1\}$, each step conditions on the retained prefix of the current row $r$ together with all retained bits in the preceding $w$ rows ($\max(0, r-w) \dots r-1$); $w = 0$ still conditions on the current-row prefix, and $w = L - 1$ conditions on the full history.
   - Mask-averaged conditional TV distance:
     $$D(w) = \mathbb{E}_{U, S} \mathrm{TV}(P_S, Q_{w,S}) = \mathbb{E}_{U, S, x \sim P_S} \max\!\big(0, 1 - \exp(\ln Q_{w,S}(x) - \ln P_S(x))\big),$$
     averaging the $1{,}000$ draws within each circuit first and then averaging equally over the $20$ circuits. Verified to satisfy $D(L-1) = 0$ (`max |\ln Q_{L-1,S} - \ln P_S| <= 1.39e-12` across all verified datasets).
   - **Strict integer window selection**: $w^* = \min\{w \in \{0, \dots, L-1\} : \overline{D}(w) \le \varepsilon_{\mathrm{TV}}\}$ (no fractional windows, cost interpolation, or forced monotonization), paired with $2{,}000$ circuit-level bootstrap resamples (resampling the $20$ circuits with replacement, re-selecting integer $w^*$ on each replicate, and reporting the 16th–84th percentile FLOPs band and bootstrap $w^*$ frequencies).

3. **Unified Contraction-Path & Real-FLOPs Accounting**:
   - Both sliding-window ($w$) and `Full TN` ($w = L - 1$) use the exact same row-major site order, probability-query task ($2$ scalar weights per site across all $n$ sites, including replaced positions, without cross-query environment reuse in the primary comparison), `cotengra` search budget (`max_repeats = 24`, `slice_repeats = 1`, dual FLOPs-targeted + size-targeted `RandomGreedyOptimizer` + `subtree_reconfigure(size=4)`), deterministic seeds, and memory ceiling ($\le 2^{26}$ complex elements per intermediate tensor).
   - Both **`explicit_gate`** (separate ket and bra binary-leg networks) and **`folded_gate`** (merged ket-bra dimension-4 superoperator networks) are optimized at every site, taking the lower effective real FLOPs.
   - Each binary contraction producing $M$ complex outputs with $K$ summed complex products per output counts $M(8K - 2)$ real FLOPs per slice, and across $S$ slices counts $S \sum M(8K - 2) + 2(S - 1)$.

---

## 2. Repository Layout

- `core.py` — Exact `H0, H1, V1, V0` geometry, prefix-shared Haar $\mathrm{SU}(4)$ generator, `explicit_gate` and `folded_gate` double-layer marginal network builders, `cotengra` dual-objective optimizer with $2^{26}$ slicing, and $M(8K-2) + 2(S-1)$ FLOPs counter.
- `test_and_probe.py` — 5-part machine-precision (`< 1e-12`) cross-verification suite ($2^n$ statevector vs. `explicit_gate` vs. `folded_gate` vs. $d=4$ row-supersite solver vs. brute-force $2^{|T|}$ TV enumeration) plus empirical GPU feasibility probe (`results/feasibility_100q_report.json`).
- `compute_flops_paths.py` — Multi-core parallel, resumable contraction-path optimizer caching atomic per-$(L, d, w)$ results and representative SSA paths in `results/flops_cache/flops_L{L}_d{d}_w{w}.json`.
- `run_exact_tv.py` — Multi-GPU resumable exact conditional-TV engine (`small_sv` for $L = 4, 5$ across $d \in \{4, 8, 12, 16\}$; `d4_batched` exact 1D row-pair supersite solver strictly restricted to $d = 4$ for $L = 6, 8, 10$), writing per-circuit checkpoints `results/tv_cache/partial_L{L}_d{d}_c{c}.json` and final summaries `results/tv_cache/tv_L{L}_d{d}.json`.
- `analyze_and_plot.py` — 2,000-replicate integer-window circuit bootstrap, OLS scaling fits and Full-TN model comparisons, crossover/ratio analysis, standalone seed/path/missing-point exports, and publication figure rendering (`figures/*.{pdf,png}`).
- `captions_and_results.md` — Publication-ready English captions for Figure 1 and Figure 2, manuscript-ready English Results section paragraphs, and complete bottleneck & next-step resource summary.

---

## 3. Resumable Reproduction Commands

All scripts check existing atomic JSON checkpoints and automatically resume without recomputing completed circuits or $(L, d, w)$ points:

```bash
# 1. Run unit tests (< 1e-12 cross-checks) and 100-qubit GPU feasibility probe (run on V100 GPU node)
python3 test_and_probe.py

# 2. Compute / resume unified contraction paths and real FLOPs cache (parallel across CPU workers)
python3 compute_flops_paths.py --tier small_medium --workers 80
python3 compute_flops_paths.py --tier large --workers 80

# 3. Compute / resume exact zero-truncation conditional TV datasets (run on V100 GPU node)
python3 run_exact_tv.py --mode small_sv --L 4 --all-fig1-gammas
python3 run_exact_tv.py --mode small_sv --L 5 --all-fig1-gammas
python3 run_exact_tv.py --mode d4_batched --L 6
python3 run_exact_tv.py --mode d4_batched --L 8
python3 run_exact_tv.py --mode d4_batched --L 10 --all-fig1-gammas

# 4. Run 2,000-replicate bootstrap, scaling fits, tables, manifests, and render all PDF/PNG figures
python3 analyze_and_plot.py
```

---

## 4. Output Figures & Datasets

### Figures (`figures/`, Vector PDF + 300 DPI PNG)
- `fig1_cost_vs_noise.{pdf,png}` — **Main Figure 1**: $n = 100$ ($10 \times 10$) estimated real FLOPs per sample vs. readout replacement rate $\gamma \in [10^{-3}, 0.5]$ across $\varepsilon_{\mathrm{TV}} \in \{0.10, 0.20, 0.50\}$ on a continuous piecewise-logarithmic y-axis (`12:1` decade display height below $10^{14}$ FLOPs).
- `fig1_cost_vs_noise_stdlog.{pdf,png}` — **Figure 1 Standard-Log Verification Version**: identical data on an uncompressed logarithmic y-axis.
- `fig2_cost_vs_qubits.{pdf,png}` — **Main Figure 2**: $2 \times 2$ log-log scaling of estimated real FLOPs per sample vs. $n = L^2$ at $\varepsilon_{\mathrm{TV}} = 0.10$ ($d = 4, 8, 12, 16$), comparing TV-verified sliding-window curves ($\gamma = 0.10, 0.20, 0.50$) against `Full TN`.
- `fig2_wstar_vs_qubits.{pdf,png}` — **Figure 2 Companion**: selected integer window width $w^*(n)$ (with 16th–84th bootstrap percentile bands and $L - 1$ full-history reference) across verified lattice sizes.
- `fig2_fixed_window_vs_qubits.{pdf,png}` — **Figure 2 Fixed-Window Scaling Comparison**: contraction-path FLOPs scaling of fixed windows $w = 1, 2, 3$ vs. `Full TN` across extended system sizes up to $n = 1{,}024$ ($32 \times 32$).

### Structured Tables & Manifests (`results/`, CSV + JSON)
- `table_window_tv.{csv,json}` — Per-window ($w = 0 \dots L-1$) exact conditional TV mean, standard error, FLOPs, peak intermediate tensor sizes, slice counts, and $D(L-1)$ machine-precision error check.
- `table_point_costs.{csv,json}` — Complete point-by-point summary for all Figure 1 and Figure 2 design points ($L, n, d, \gamma, \varepsilon_{\mathrm{TV}}, w^*, D(w^*), \mathrm{SE}$, window FLOPs, 16th/84th bootstrap bounds, bootstrap $w^*$ frequency histogram, `Full TN` FLOPs, cost ratio, peak tensor size, slice count, and verification status).
- `table_fixed_window_costs.{csv,json}` — Fixed-window ($w = 1, 2, 3$) and `Full TN` ($w = L - 1$) exact integer FLOPs strings, $\log_{10}(\mathrm{FLOPs})$, $\log_{10}(C_{\mathrm{full}}/C_w)$, unsliced/sliced peak sizes, slice counts, and `explicit_gate` vs. `folded_gate` site win counts.
- `table_scaling_fits.{csv,json}` — OLS power-law fits $\ln C = a + p \ln n$ (with $\mathrm{SE}(p)$, $R^2$, RMSE, AIC, and leave-start-out stability) plus `Full TN` comparisons across $\ln n$, $\sqrt{n}$, $n$, $p\ln n + b\sqrt{n}$, and $p\ln n + b n$ on identical size sets.
- `table_crossovers_and_ratios.{csv,json}` — Exact size brackets $[n_1, n_2]$ straddling `Full TN` / sliding-window cost crossovers and full per-$n$ $\log_{10}(C_{\mathrm{full}}/C_{\mathrm{win}})$ trajectories.
- `feasibility_100q_report.json` — Empirical Tesla V100-SXM2-32GB single-scalar timings, VRAM footprints, sustained GFLOP/s, and projected 20k-sample GPU-hours across $n = 64, 100$ and $d = 4, 8, 12, 16$.
- `missing_and_intractable_points.{csv,json}` — Complete inventory of unverified exact-TV points, algebraic/treewidth/VRAM bottlenecks, and next-step hardware/GPU-hour requirements.
- `random_seeds_manifest.json` — All deterministic `SeedSequence` entropies and 64-bit tags for circuits, prefix-shared gate layers, bitstring samples, nested masks, contraction paths, and bootstrap resamples.
- `representative_contraction_paths.json` — Curated center-site and corner-site `cotengra` SSA contraction paths and sliced index sets (with full per-point archives in `results/flops_cache/`).
