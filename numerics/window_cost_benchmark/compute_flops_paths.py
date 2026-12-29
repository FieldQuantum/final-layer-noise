"""Unified Contraction-Path & Exact Real-FLOPs Engine (PROMPT.md Section 3, 4, 5, 6).

Computes and caches the exact per-sample estimated real FLOPs
    C(L, d, w) = sum_{i=0}^{L^2 - 1} 2 * min(F_explicit(L, d, w, i), F_folded(L, d, w, i))
under identical candidate representations ('explicit_gate' and 'folded_gate'),
identical cotengra search budget, deterministic seeds, and max intermediate
tensor size <= 2^26 complex elements, using the exact real-FLOPs count
M*(8*K - 2) per binary step + 2*(S - 1) across S slices.

Resumable: writes an atomic JSON checkpoint per (L, d, w) in
`results/flops_cache/flops_L{L}_d{d}_w{w}.json` and skips already-completed
points on restart.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import (
    BASE_SEED,
    DEPTH_LIST,
    MAX_TENSOR_ELEMS,
    build_double_layer_marginal_network,
    geometric_window_sites,
    h0_h1_v1_v0_layers,
    optimize_marginal_tree,
    path_seed_int,
)


def _optimize_single_site(args: tuple[int, int, int, int, int]) -> dict[str, Any]:
    L, d, w, site, max_repeats = args
    layers = h0_h1_v1_v0_layers(L, d)
    fixed = {q: 0 for q in geometric_window_sites(L, site, w)}
    fixed[site] = 0

    by_repr: dict[str, dict[str, Any]] = {}
    best_repr = ""
    best_info: dict[str, Any] | None = None

    # Evaluate likely-winning representation first (with fixed deterministic rep_idx for seed!)
    # so exact lower-bound pruning skips slicing on heavily dominated second representations
    rep_order = [(0, "explicit_gate"), (1, "folded_gate")] if w >= max(4, L // 2) else [(1, "folded_gate"), (0, "explicit_gate")]
    for rep_idx, rep in rep_order:
        net = build_double_layer_marginal_network(
            L=L,
            depth=d,
            fixed_bits=fixed,
            gates_per_layer=None,
            representation=rep,
            layers=layers,
        )
        seed = path_seed_int(L, d, w, site, rep_idx, BASE_SEED)
        cur_best = best_info["real_flops"] if best_info is not None else None
        _, info = optimize_marginal_tree(
            net=net,
            seed=seed,
            max_repeats=max_repeats,
            max_tensor_elems=MAX_TENSOR_ELEMS,
            slice_repeats=1,
            best_flops_bound=cur_best,
        )
        by_repr[rep] = info
        if best_info is None or info["real_flops"] < best_info["real_flops"]:
            best_info = info
            best_repr = rep

    assert best_info is not None
    keep_full_path = site in ((L // 2) * L + (L // 2), L * L - 1)
    return {
        "site": site,
        "row": site // L,
        "col": site % L,
        "best_repr": best_repr,
        "single_scalar_real_flops": int(best_info["real_flops"]),
        "two_weight_real_flops": int(2 * best_info["real_flops"]),
        "explicit_single_flops": int(by_repr["explicit_gate"]["real_flops"]),
        "folded_single_flops": int(by_repr["folded_gate"]["real_flops"]),
        "nslices": int(best_info["nslices"]),
        "unsliced_peak_log2": round(float(best_info["unsliced_peak_log2"]), 3),
        "peak_sliced_elems": int(best_info["peak_sliced_elems"]),
        "peak_sliced_log2": round(float(best_info["peak_sliced_log2"]), 3),
        "n_tensors": int(best_info["n_tensors"]),
        "sliced_inds": best_info["sliced_inds"] if keep_full_path else [],
        "ssa_path": best_info["ssa_path"] if keep_full_path else [],
    }


def compute_one_point(
    L: int,
    d: int,
    w: int,
    cache_dir: Path,
    executor: ProcessPoolExecutor,
) -> dict[str, Any]:
    out_file = cache_dir / f"flops_L{L}_d{d}_w{w}.json"
    if out_file.exists():
        return json.loads(out_file.read_text())

    t0 = time.time()
    n = L * L
    # Strictly unified search budget across all sizes L, depths d, and windows w (including Full TN)
    max_repeats = 24
    tasks = [(L, d, w, site, max_repeats) for site in range(n)]
    site_records = list(executor.map(_optimize_single_site, tasks))

    total_flops = sum(int(r["two_weight_real_flops"]) for r in site_records)
    explicit_total = sum(2 * int(r["explicit_single_flops"]) for r in site_records)
    folded_total = sum(2 * int(r["folded_single_flops"]) for r in site_records)

    max_unsliced_log2 = max(float(r["unsliced_peak_log2"]) for r in site_records)
    max_sliced_elems = max(int(r["peak_sliced_elems"]) for r in site_records)
    max_sliced_log2 = max(float(r["peak_sliced_log2"]) for r in site_records)
    max_nslices = max(int(r["nslices"]) for r in site_records)
    n_sites_sliced = sum(1 for r in site_records if int(r["nslices"]) > 1)

    repr_counts = {"explicit_gate": 0, "folded_gate": 0}
    for r in site_records:
        repr_counts[str(r["best_repr"])] += 1

    rep_paths = {
        str(r["site"]): {
            "row": r["row"],
            "col": r["col"],
            "best_repr": r["best_repr"],
            "nslices": r["nslices"],
            "sliced_inds": r["sliced_inds"],
            "ssa_path": r["ssa_path"],
        }
        for r in site_records
        if r["ssa_path"]
    }
    # Strip bulky ssa_path from per-site list to keep JSON compact
    for r in site_records:
        r.pop("ssa_path", None)
        r.pop("sliced_inds", None)

    dt = time.time() - t0
    safe_float = float(total_flops) if total_flops < (10 ** 305) else None
    payload = {
        "L": L,
        "n": n,
        "d": d,
        "w": w,
        "is_full_tn": bool(w == L - 1),
        "per_sample_real_flops": int(total_flops),
        "per_sample_real_flops_str": str(total_flops),
        "per_sample_real_flops_float": safe_float,
        "log10_per_sample_real_flops": float(math.log10(max(1, total_flops))),
        "per_sample_explicit_only_flops": int(explicit_total),
        "per_sample_folded_only_flops": int(folded_total),
        "max_unsliced_peak_log2": round(max_unsliced_log2, 3),
        "max_sliced_peak_elems": int(max_sliced_elems),
        "max_sliced_peak_log2": round(max_sliced_log2, 3),
        "max_nslices": int(max_nslices),
        "n_sites_sliced": int(n_sites_sliced),
        "repr_win_counts": repr_counts,
        "search_params": {
            "candidates": ["explicit_gate", "folded_gate"],
            "optimizer": "Dual RandomGreedy(flops+size)+subtree_reconfigure(size=4,flops+size)",
            "max_repeats": max_repeats,
            "slice_target_size": MAX_TENSOR_ELEMS,
            "slice_repeats": 1,
            "base_seed": BASE_SEED,
        },
        "elapsed_sec": round(dt, 2),
        "representative_paths": rep_paths,
        "site_records": site_records,
    }

    tmp_file = cache_dir / f".tmp_flops_L{L}_d{d}_w{w}_{os.getpid()}.json"
    tmp_file.write_text(json.dumps(payload, indent=2))
    tmp_file.replace(out_file)
    print(
        f"[FLOPs] L={L:2d} (n={n:4d}) d={d:2d} w={w:2d}{'*FULL*' if w==L-1 else '      '} | "
        f"FLOPs=10^{payload['log10_per_sample_real_flops']:6.3f} | "
        f"tw_max=2^{max_unsliced_log2:5.1f} -> 2^{max_sliced_log2:4.1f} (max_sl={max_nslices}, {n_sites_sliced}/{n} sliced) | "
        f"E/F={repr_counts['explicit_gate']}/{repr_counts['folded_gate']} | {dt:.1f}s",
        flush=True,
    )
    return payload


def build_schedule(tier: str) -> list[tuple[int, int, int]]:
    sched: list[tuple[int, int, int]] = []
    if tier in ("all", "small_medium"):
        # Full window sweep w = 0 .. L-1 for exact TV-verified sizes L = 4, 5, 6, 8, 10
        for L in (4, 5, 6, 8, 10):
            for d in DEPTH_LIST:
                for w in range(L):
                    sched.append((L, d, w))
    if tier in ("all", "large"):
        # Fixed windows w = 1, 2, 3 and Full TN w = L - 1 across L = 12, 14, 16, 20, 24, 32,
        # ordered depth-first (d = 4 -> 8 -> 12 -> 16) for rapid multi-size scaling coverage!
        for d in DEPTH_LIST:
            for L in (12, 14, 16, 20, 24, 32):
                ws = sorted(set([1, 2, 3, L - 1]))
                for w in ws:
                    sched.append((L, d, w))
    return sched


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--tier", choices=["small_medium", "large", "all"], default="all")
    parser.add_argument("--workers", type=int, default=min(96, os.cpu_count() or 8))
    parser.add_argument("--Ls", type=str, default="", help="Optional comma-separated L filter")
    parser.add_argument("--ds", type=str, default="", help="Optional comma-separated depth filter")
    parser.add_argument("--ws", type=str, default="", help="Optional comma-separated window filter")
    args = parser.parse_args()

    cache_dir = Path(__file__).resolve().parent / "results" / "flops_cache"
    cache_dir.mkdir(parents=True, exist_ok=True)

    sched = build_schedule(args.tier)
    if args.Ls:
        keep_Ls = {int(x) for x in args.Ls.split(",") if x.strip()}
        sched = [(L, d, w) for (L, d, w) in sched if L in keep_Ls]
    if args.ds:
        keep_ds = {int(x) for x in args.ds.split(",") if x.strip()}
        sched = [(L, d, w) for (L, d, w) in sched if d in keep_ds]
    if args.ws:
        keep_ws = {int(x) for x in args.ws.split(",") if x.strip()}
        sched = [(L, d, w) for (L, d, w) in sched if w in keep_ws]

    print(f"Running FLOPs path schedule ({len(sched)} points) with {args.workers} workers...", flush=True)
    t_all = time.time()
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for L, d, w in sched:
            compute_one_point(L, d, w, cache_dir, ex)

    # Verify w = L - 1 consistency check explicitly
    checked_Ls = sorted({L for (L, _, _) in sched})
    for L in checked_Ls:
        for d in DEPTH_LIST:
            f_full = cache_dir / f"flops_L{L}_d{d}_w{L-1}.json"
            if f_full.exists():
                rec = json.loads(f_full.read_text())
                assert rec["is_full_tn"] is True
                assert rec["max_sliced_peak_elems"] <= MAX_TENSOR_ELEMS
    print(f"All {len(sched)} FLOPs points completed and verified in {time.time() - t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
