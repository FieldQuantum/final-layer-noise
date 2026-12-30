"""Fast exact multi-core evaluation of left-right column-environment sweep FLOPs across depths d in {8, 12, 16}.

Note: Across every column cut `(c-1) | c`, every wire in `explicit_gate` is an exact `(ket, bra)` pair
of the corresponding size-4 wire in `folded_gate` (verified on L=20, d=16: 128 size-2 wires = 64 size-4 wires,
identical 10^48.17 FLOPs, while `folded_gate` stays within cotengra's <=64-leg uint64 bitmask fast path and runs 10x faster).
"""

from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import math
from pathlib import Path
import sys
import time
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from core import BASE_SEED, path_seed_int
from run_dir2_unsliced_and_reuse import _optimize_tree_unsliced, build_row_column_buckets


def _fast_sweep_row_worker(args: tuple[int, int, int, int, int]) -> dict[str, Any]:
    L, depth, w, target_row, max_repeats = args
    start_row = max(0, target_row - w)
    fixed_prev = {q: 0 for q in range(start_row * L, target_row * L)}

    reps = ((1, "folded_gate"), (0, "explicit_gate")) if depth <= 8 else ((1, "folded_gate"),)
    best_total = None
    best_peak = None
    best_rep = ""

    for rep_idx, rep in reps:
        info = build_row_column_buckets(L, depth, target_row, fixed_prev, None, rep)
        sd = info["size_dict"]
        b_ix = info["base_buckets_ix"]
        tr_ix = info["traced_extra_ix"]
        fx_ix = info["fixed_extra_ix"]
        n_sc_col = info["n_scalar_by_col"]

        col_traced = [b_ix[c] + tr_ix[c] for c in range(L)]
        col_fixed = [b_ix[c] + fx_ix[c] for c in range(L)]
        vars_traced = [set().union(*col_traced[c]) if col_traced[c] else set() for c in range(L)]
        vars_fixed = [set().union(*col_fixed[c]) if col_fixed[c] else set() for c in range(L)]

        cut_wires: list[tuple[str, ...]] = []
        for c_cut in range(L - 1):
            left_u = set().union(*vars_fixed[: c_cut + 1])
            right_u = set().union(*vars_traced[c_cut + 1 :])
            cut_wires.append(tuple(sorted(left_u & right_u)))

        total_fl = 0
        max_pk = 0.0
        seed_base = path_seed_int(L, depth, w, target_row * L, rep_idx + 10, BASE_SEED)

        for c in range(L - 1, 0, -1):
            in_r = ([cut_wires[c]] if (c < L - 1 and len(cut_wires[c]) > 0) else []) + col_traced[c]
            out_r = cut_wires[c - 1]
            fl, pk = _optimize_tree_unsliced(in_r, out_r, sd, n_sc_col[c], seed_base + 3 * c, max_repeats)
            total_fl += fl
            max_pk = max(max_pk, pk)

        for c in range(L):
            l_env = [cut_wires[c - 1]] if (c > 0 and len(cut_wires[c - 1]) > 0) else []
            r_env = [cut_wires[c]] if (c < L - 1 and len(cut_wires[c]) > 0) else []

            in_m = l_env + col_fixed[c] + r_env
            fl_m, pk_m = _optimize_tree_unsliced(in_m, (), sd, n_sc_col[c] if c == 0 else 0, seed_base + 3 * c + 1, max_repeats)
            total_fl += 2 * fl_m
            max_pk = max(max_pk, pk_m)

            if c < L - 1:
                in_l = l_env + col_fixed[c]
                out_l = cut_wires[c]
                fl_l, pk_l = _optimize_tree_unsliced(in_l, out_l, sd, 0, seed_base + 3 * c + 2, max_repeats)
                total_fl += fl_l
                max_pk = max(max_pk, pk_l)

        if best_total is None or total_fl < best_total:
            best_total = total_fl
            best_peak = max_pk
            best_rep = rep

    assert best_total is not None and best_peak is not None
    return {
        "row": target_row,
        "best_repr": best_rep,
        "row_col_sweep_flops": int(best_total),
        "row_col_sweep_peak_log2": round(float(best_peak), 3),
    }


def main() -> None:
    t0 = time.time()
    # Dispatch heaviest (largest L, largest d) jobs FIRST so there is zero long-pole tail at the end!
    row_jobs: list[tuple[int, int, int, int, int]] = []
    for d in [16, 12, 8]:
        ws = [1, 2, 3] if d == 8 else [0, 2]
        Ls = [32] if d == 8 else [32, 24, 20, 16, 14, 12, 10, 8, 6, 5, 4]
        for L in Ls:
            for w in ws:
                if w < L:
                    for r in range(L):
                        row_jobs.append((L, d, w, r, 4))

    print(f"Dispatching {len(row_jobs)} exact column-sweep row jobs (largest-first) across 80 workers...", flush=True)
    by_key: dict[tuple[int, int, int], list[dict[str, Any]]] = defaultdict(list)
    done_cnt = 0
    with ProcessPoolExecutor(max_workers=80) as ex:
        fut_map = {ex.submit(_fast_sweep_row_worker, job): (job[0], job[1], job[2]) for job in row_jobs}
        for fut in as_completed(fut_map):
            key = fut_map[fut]
            by_key[key].append(fut.result())
            done_cnt += 1
            if done_cnt % 100 == 0 or done_cnt == len(row_jobs):
                print(f"  progress: {done_cnt}/{len(row_jobs)} ({time.time()-t0:.1f}s)", flush=True)

    out: dict[str, dict[str, Any]] = {}
    for (L, d, w), recs in sorted(by_key.items()):
        assert len(recs) == L
        tot = sum(int(v["row_col_sweep_flops"]) for v in recs)
        pk = max(float(v["row_col_sweep_peak_log2"]) for v in recs)
        out[f"L{L}_d{d}_w{w}"] = {
            "col_sweep_flops": str(tot),
            "log10_col_sweep": round(math.log10(max(1, tot)), 4),
            "pk": round(pk, 2),
        }
        if L in (10, 16, 20, 24, 32):
            print(f"d={d:2d} w={w} L={L:2d} (n={L*L:4d}) -> colSweep=10^{math.log10(tot):.2f} (pk=2^{pk:.0f})", flush=True)

    out_path = Path(__file__).resolve().parent / "results" / "colsweep_all_depths.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"COLSWEEP_ALL_DONE in {time.time()-t0:.1f}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
