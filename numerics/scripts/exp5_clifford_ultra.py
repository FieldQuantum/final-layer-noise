"""Experiment 5 (Ultra-High-Statistics Clifford Suite on 64 CPU cores):
  - Exp 5A: Cross-size scaling across L = 16, 20, 24, 28, 32, 40, 48, 64 (n = 256 .. 4096 qubits!)
            with 2048 circuits (L<=32), 1024 circuits (L=40,48), 512 circuits (L=64)!
            Cleanly resolves gamma = 0, fixed k = 1, 2, 4, and logarithmic gamma = c * log(n) / n
            (c = 0.5, 1.0, 1.5, 2.0) — both Bernoulli and fixed-k — with full TV upper bound!
  - Exp 5B: Ultra-high-stat (2048 circuits!) Two-Point Conditional Covariance Eq. (9) / SM Eq. (S8)
            on L = 32 at d = 6, 8, 10 across R = 1..24 and k = 0, 1, 2, 4, 8, 12 isolated erasures!
  - Exp 5C: Ultra-high-stat k-decay (2048/1024/512 circuits) on L = 32 (d=8), L = 48 (d=10), L = 64 (d=10)
            for smooth resolution of the 2^{-k} exponential tail!
"""
from __future__ import annotations

import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from exp1_clifford_large_scale import (
    compute_exact_deltas_for_windows,
    compute_last_row_only,
    sample_clifford_gx_packed,
)
from exp4_deep_and_highstat import clifford_two_point_cov


def _worker_5a(args):
    L, depth, windows, mask_specs, seeds = args
    n = L * L
    win_arr = np.array(windows, dtype=np.int64)
    res_tv = {lbl: [] for lbl, _, _ in mask_specs}
    res_ld = {lbl: [] for lbl, _, _ in mask_specs}
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 1000033 + 17)
        for lbl, mode, param in mask_specs:
            if mode == "fixed_k":
                k = int(param)
                kept = np.ones(n, dtype=np.uint8)
                if k > 0:
                    kept[rng.choice(n, size=min(k, n), replace=False)] = 0
            else:
                kept = (rng.random(n) >= float(param)).astype(np.uint8)
            sd, ld, _ = compute_exact_deltas_for_windows(cols, kept, L, L, win_arr)
            res_tv[lbl].append(0.5 * sd)
            res_ld[lbl].append(ld)
    return {lbl: (np.array(res_tv[lbl]), np.array(res_ld[lbl])) for lbl, _, _ in mask_specs}


def _worker_5b_cov(args):
    L, depth, R_list, k_list, seeds = args
    n = L * L
    ci = L // 2
    site_i = (L - 1) * L + ci
    out = {(R, k): [] for R in R_list for k in k_list}
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 999961 + 53)
        for R in R_list:
            site_j = (L - 1 - R) * L + ci
            other = np.array([q for q in range(n) if q != site_i and q != site_j], dtype=np.int64)
            for k in k_list:
                if k == 0:
                    F = other
                else:
                    drop = set(rng.choice(other, size=min(k, len(other)), replace=False).tolist())
                    F = np.array([q for q in other if q not in drop], dtype=np.int64)
                out[(R, k)].append(clifford_two_point_cov(cols, site_i, site_j, F))
    return out


def _worker_5c_kdecay(args):
    L, depth, windows, k_list, seeds = args
    n = L * L
    win_arr = np.array(windows, dtype=np.int64)
    res_ld = {k: [] for k in k_list}
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 1000037 + 71)
        for k in k_list:
            kept = np.ones(n, dtype=np.uint8)
            if k > 0:
                kept[rng.choice(n, size=min(k, n), replace=False)] = 0
            res_ld[k].append(compute_last_row_only(cols, kept, L, L, win_arr))
    return {k: np.array(v) for k, v in res_ld.items()}


def summ(arr: np.ndarray) -> dict:
    return {
        "mean": arr.mean(axis=0).tolist(),
        "se": (arr.std(axis=0, ddof=1) / np.sqrt(len(arr))).tolist(),
        "n_samples": int(len(arr)),
    }


def main():
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    n_cpu = min(64, os.cpu_count() or 16)
    print(f"[Exp 5] Starting Ultra-High-Stat Clifford Suite on {os.uname().nodename} ({n_cpu} CPU workers)")
    t0 = time.time()

    # Warmup Numba
    _d = np.zeros((16, 1), dtype=np.uint64)
    compute_exact_deltas_for_windows(_d, np.ones(16, dtype=np.uint8), 4, 4, np.array([1], dtype=np.int64))
    compute_last_row_only(_d, np.ones(16, dtype=np.uint8), 4, 4, np.array([1], dtype=np.int64))
    clifford_two_point_cov(_d, 0, 15, np.array([1, 2], dtype=np.int64))

    # =========================================================================
    # Exp 5A: Cross-Size Scaling L = 16 .. 64 (n = 256 .. 4096) at d = 10
    # =========================================================================
    print("\n=== Running Exp 5A: Ultra-High-Stat Cross-Size Scaling (L=16..64, n=256..4096, d=10) ===")
    t1 = time.time()
    Ls_cfg = [
        (16, 2048), (20, 2048), (24, 2048), (28, 2048),
        (32, 2048), (40, 1024), (48, 1024), (64, 512),
    ]
    windows_5a = [6, 8]
    exp5a = {"depth": 10, "windows": windows_5a, "Ls": [L for L, _ in Ls_cfg], "data": {}}

    for L, n_circ in Ls_cfg:
        tc = time.time()
        n = L * L
        logn = float(np.log(n))
        mask_specs = [
            ("gamma=0",      "fixed_k",   0),
            ("k=1",          "fixed_k",   1),
            ("k=2",          "fixed_k",   2),
            ("k=4",          "fixed_k",   4),
            ("bern_0.5logn", "bernoulli", min(1.0, 0.5 * logn / n)),
            ("bern_1logn",   "bernoulli", min(1.0, 1.0 * logn / n)),
            ("bern_1.5logn", "bernoulli", min(1.0, 1.5 * logn / n)),
            ("bern_2logn",   "bernoulli", min(1.0, 2.0 * logn / n)),
            ("fixed_1logn",  "fixed_k",   int(round(1.0 * logn))),
            ("fixed_1.5logn","fixed_k",   int(round(1.5 * logn))),
            ("fixed_2logn",  "fixed_k",   int(round(2.0 * logn))),
        ]
        chunks = 64 if n_circ >= 1024 else 32
        per = n_circ // chunks
        base = 1000000 + L * 10000
        tasks = [(L, 10, windows_5a, mask_specs, list(range(base + c * per, base + (c + 1) * per))) for c in range(chunks)]
        agg_tv = {lbl: [] for lbl, _, _ in mask_specs}
        agg_ld = {lbl: [] for lbl, _, _ in mask_specs}
        with ProcessPoolExecutor(max_workers=n_cpu) as ex:
            for d_out in ex.map(_worker_5a, tasks):
                for lbl, (tv_a, ld_a) in d_out.items():
                    agg_tv[lbl].append(tv_a)
                    agg_ld[lbl].append(ld_a)
        reg = {}
        for lbl, _, param in mask_specs:
            tv_all = np.vstack(agg_tv[lbl])
            ld_all = np.vstack(agg_ld[lbl])
            reg[lbl] = {"param": param, "tv_ub": summ(tv_all), "last_row_delta": summ(ld_all)}
        exp5a["data"][f"L{L}"] = {"L": L, "n": n, "logn": logn, "n_circuits": n_circ, "regimes": reg}
        print(f"  L={L:2d} (n={n:4d}, {n_circ:4d} circ, {time.time()-tc:5.1f}s) w=6 TV_ub: "
              f"g=0:{reg['gamma=0']['tv_ub']['mean'][0]:.4f} | k=1:{reg['k=1']['tv_ub']['mean'][0]:.4f} | "
              f"k=4:{reg['k=4']['tv_ub']['mean'][0]:.4f} | 1logn:{reg['bern_1logn']['tv_ub']['mean'][0]:.5f} | "
              f"1.5logn:{reg['bern_1.5logn']['tv_ub']['mean'][0]:.5f} | 2logn:{reg['bern_2logn']['tv_ub']['mean'][0]:.6f}")

    with (out_dir / "exp5a_scaling_ultra.json").open("w") as f:
        json.dump(exp5a, f, indent=2)
    print(f"Exp 5A done in {time.time()-t1:.1f}s")

    # =========================================================================
    # Exp 5B: Ultra-High-Stat (2048 circuits!) Two-Point Covariance Eq. (6)
    # =========================================================================
    print("\n=== Running Exp 5B: Ultra-High-Stat Two-Point Covariance Eq. (6) (L=32, 2048 circuits) ===")
    t2 = time.time()
    R_list = [1, 2, 3, 4, 6, 8, 12, 16, 24]
    k_cov = [0, 1, 2, 4, 8, 12]
    exp5b = {"L": 32, "R_list": R_list, "k_list": k_cov, "depths": {}}
    for depth in (6, 8, 10):
        tc = time.time()
        n_circ = 2048
        chunks = 64
        per = n_circ // chunks
        base = 2000000 + depth * 10000
        tasks = [(32, depth, R_list, k_cov, list(range(base + c * per, base + (c + 1) * per))) for c in range(chunks)]
        agg = {(R, k): [] for R in R_list for k in k_cov}
        with ProcessPoolExecutor(max_workers=n_cpu) as ex:
            for r in ex.map(_worker_5b_cov, tasks):
                for key, vals in r.items():
                    agg[key].extend(vals)
        exp5b["depths"][f"d{depth}"] = {
            "n_circuits": n_circ,
            "mean": {f"k={k}": [float(np.mean(agg[(R, k)])) for R in R_list] for k in k_cov},
            "se": {f"k={k}": [float(np.std(agg[(R, k)], ddof=1) / np.sqrt(len(agg[(R, k)]))) for R in R_list] for k in k_cov},
        }
        print(f"  L=32 d={depth:2d} ({time.time()-tc:.1f}s) R=16: " +
              ", ".join(f"k={k}:{exp5b['depths'][f'd{depth}']['mean'][f'k={k}'][R_list.index(16)]:.5f}" for k in k_cov))
    with (out_dir / "exp5b_cov_ultra.json").open("w") as f:
        json.dump(exp5b, f, indent=2)

    # =========================================================================
    # Exp 5C: Ultra-High-Stat k-Decay up to L=64 (n=4096)
    # =========================================================================
    print("\n=== Running Exp 5C: Ultra-High-Stat k-Decay (L=32 d=8, L=48 d=10, L=64 d=10) ===")
    t3 = time.time()
    ks_5c = [0, 1, 2, 3, 4, 6, 8, 10, 12]
    exp5c = {"k_list": ks_5c, "data": {}}
    for idx_c, (tag, L, depth, n_circ) in enumerate([("L32_d8", 32, 8, 2048), ("L48_d10", 48, 10, 1024), ("L64_d10", 64, 10, 1024)]):
        tc = time.time()
        chunks = 64
        per = n_circ // chunks
        base = 3000000 + idx_c * 10000
        tasks = [(L, depth, [8], ks_5c, list(range(base + c * per, base + (c + 1) * per))) for c in range(chunks)]
        agg = {k: [] for k in ks_5c}
        with ProcessPoolExecutor(max_workers=n_cpu) as ex:
            for d_out in ex.map(_worker_5c_kdecay, tasks):
                for k in ks_5c:
                    agg[k].append(d_out[k])
        entry = {"L": L, "n": L * L, "depth": depth, "w": 8, "n_circuits": n_circ, "by_k": {}}
        for k in ks_5c:
            a = np.vstack(agg[k])[:, 0]
            entry["by_k"][str(k)] = {"mean": float(a.mean()), "se": float(a.std(ddof=1) / np.sqrt(len(a)))}
        exp5c["data"][tag] = entry
        print(f"  {tag:8s} (n={L*L:4d}, {n_circ} circ, {time.time()-tc:.1f}s) w=8: " +
              ", ".join(f"k={k}:{entry['by_k'][str(k)]['mean']:.6f}" for k in [0, 1, 2, 4, 6, 8, 10]))
    with (out_dir / "exp5c_kdecay_ultra.json").open("w") as f:
        json.dump(exp5c, f, indent=2)

    print(f"\n[Exp 5 COMPLETE] Total time: {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
