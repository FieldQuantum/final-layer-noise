"""Estimate TN arithmetic costs for actual, paired, fixed-cardinality readout masks.

Each retained site requires two scalar contractions with all erased outcomes
traced out. We run both representations on the same support, under the same
budget. Identical queries share a path search, never contraction arithmetic.
The full-history masked sampler and an ideal full sample followed by classical
noise are both included. These are FLOP estimates, not timings or TV tests.

Example:
    python -B mask_cost.py --L 6,8,10 --k 0,1,2,4,8,16 --masks 4 --workers 8
Increase --masks to extend a run. A different search budget creates a new run.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import statistics
import sys
import time

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

import cotengra
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import core


def numbers(value):
    return sorted(set(int(x) for x in value.split(",")))


def search(job):
    L, depth, seed, repeats, support = job
    site = support[-1]
    # Use a canonical seed for identical supports even if the requested
    # window extends farther into a completely erased row.
    width = site // L - support[0] // L
    if support[0] < L:
        width = L - 1
    layers = core.h0_h1_v1_v0_layers(L, depth)
    best = None
    for rep_id, rep in enumerate(("explicit_gate", "folded_gate")):
        net = core.build_double_layer_marginal_network(
            L=L, depth=depth, fixed_bits=dict.fromkeys(support, 0),
            gates_per_layer=None, representation=rep, layers=layers,
        )
        path_seed = core.path_seed_int(L, depth, width, site, rep_id, seed)
        _, info = core.optimize_marginal_tree(
            net, seed=path_seed, max_repeats=repeats,
            max_tensor_elems=core.MAX_TENSOR_ELEMS, slice_repeats=1,
            best_flops_bound=None if best is None else best["cost"] // 2,
        )
        cost = 2 * int(info["real_flops"])
        if best is None or cost < best["cost"]:
            assert not info.get("pruned_by_exact_lower_bound")
            assert info["peak_sliced_elems"] <= core.MAX_TENSOR_ELEMS
            best = dict(cost=cost, representation=rep, path_seed=path_seed,
                        peak=int(info["peak_sliced_elems"]), slices=int(info["nslices"]))
    return support, best


def footprints(L, retained, windows):
    """An ordered list of actual conditioned sites plus target for every query."""
    queries = {w: [] for w in windows}
    for site in range(L * L):
        if not retained[site]:
            continue
        for w in windows:
            prefix = core.retained_window_sites(L, site, w, retained)
            queries[w].append(tuple(prefix + [site]))
    return queries


def point(args, L, windows, k, draw, folder, pool, cache):
    path = folder / f"L{L}_k{k}_mask{draw:04d}.json"
    n = L * L
    # Shared permutations across k, independent across draws. For each k,
    # the subset is uniform without replacement.
    ss = [args.seed, 560, L, args.d, draw]
    erased = sorted(map(int, np.random.default_rng(ss).permutation(n)[:k]))
    retained = np.ones(n, dtype=bool)
    retained[erased] = False
    queries = footprints(L, retained, windows)
    if path.exists():
        saved = json.loads(path.read_text())
        if saved["erased"] != erased or sorted(map(int, saved["windows"])) != windows:
            raise ValueError(f"Checkpoint mismatch: {path}")
        for rec in saved["queries"]:
            cache[tuple(rec["support"])] = rec["plan"]
        return saved["windows"]

    started = time.monotonic()
    unique = list(dict.fromkeys(s for supports in queries.values() for s in supports))
    jobs = [(L, args.d, args.seed, args.repeats, s) for s in unique if s not in cache]
    # Put large marginal networks early to keep worker loads balanced.
    jobs.sort(key=lambda job: -len(job[-1]))
    cache.update(pool.map(search, jobs))
    ids = {s: i for i, s in enumerate(unique)}
    costs = {}
    for w, supports in queries.items():
        assert len(supports) == n - k
        plans = [cache[s] for s in supports]
        costs[str(w)] = dict(
            per_sample_flops=sum(p["cost"] for p in plans),
            peak_complex_elements=max((p["peak"] for p in plans), default=0),
            sliced_sites=sum(p["slices"] > 1 for p in plans),
            max_slices=max((p["slices"] for p in plans), default=0),
            query_ids=[ids[s] for s in supports],
        )
    elapsed = time.monotonic() - started
    payload = dict(L=L, n=n, d=args.d, k=k, draw=draw, seed_sequence=ss,
                   erased=erased, windows=costs, new_path_searches=len(jobs),
                   elapsed_s=elapsed,
                   queries=[dict(support=s, plan=cache[s]) for s in unique])
    tmp = path.with_suffix(f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(payload) + "\n")
    tmp.replace(path)
    print(f"L={L} d={args.d} k={k} draw={draw} sites={n-k} "
          f"searches={len(jobs)} elapsed={elapsed:.1f}s", flush=True)
    return costs


def summarize(args, L, windows, rows, folder):
    target = folder / f"summary_L{L}.csv"
    tmp = target.with_suffix(f".{os.getpid()}.tmp")
    ideal = rows[0][0][str(L - 1)]["per_sample_flops"]
    with tmp.open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["L", "n", "d", "k", "w", "masks", "mean_flops", "se_flops",
                         "masked_full_mean_flops", "ideal_full_then_noise_flops",
                         "mean_minus_masked_full", "se_paired_difference"])
        for k, batch in sorted(rows.items()):
            full = [p[str(L - 1)]["per_sample_flops"] for p in batch]
            def se(values):
                if k in (0, L * L):
                    return 0.0
                return statistics.stdev(values) / len(values)**0.5 if len(values) > 1 else ""
            for w in windows:
                values = [p[str(w)]["per_sample_flops"] for p in batch]
                diff = [a-b for a, b in zip(values, full)]
                writer.writerow([L, L*L, args.d, k, w, len(batch), statistics.mean(values),
                                 se(values), statistics.mean(full), ideal,
                                 statistics.mean(diff), se(diff)])
    tmp.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--L", type=numbers, default="6,8,10")
    parser.add_argument("--d", type=int, default=4)
    parser.add_argument("--k", type=numbers, default="0,1,2,4,8,16")
    parser.add_argument("--windows", default="all", help="Comma-separated values or all")
    parser.add_argument("--masks", type=int, default=4)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--repeats", type=int, default=24)
    parser.add_argument("--seed", type=int, default=core.BASE_SEED)
    parser.add_argument("--out", type=Path, default=Path(__file__).parent / "results/mask_cost")
    args = parser.parse_args()
    if min(args.L) < 2 or min(args.k) < 0 or args.seed < 0 or min(
            args.d, args.masks, args.workers, args.repeats) < 1:
        parser.error("Invalid lattice, k, seed, depth or search parameters")
    requested = None if args.windows == "all" else numbers(args.windows)
    if requested and (requested[0] < 0 or requested[-1] >= max(args.L)):
        parser.error("Invalid window")
    config = dict(
        depth=args.d, seed=args.seed, repeats=args.repeats,
        windows=requested, max_tensor_elems=core.MAX_TENSOR_ELEMS,
        mask_sampling="uniform k-subsets, paired across windows and nested across k",
        counting="all retained sites, two scalar weights, no environment reuse, "
                 "minimum of explicit and folded, excluding classical readout overhead",
        path_seed_width="full if first conditioned row=0, else target row minus first conditioned row",
        numpy=np.__version__, cotengra=cotengra.__version__,
        python=sys.version.split()[0], hashseed=os.environ.get("PYTHONHASHSEED"),
        sources={Path(p).name: hashlib.sha256(Path(p).read_bytes()).hexdigest()
                 for p in (__file__, core.__file__)},
    )
    meta = json.dumps(config, indent=2, sort_keys=True) + "\n"
    folder = args.out / hashlib.sha256(meta.encode()).hexdigest()[:12]
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "config.json").write_text(meta)
    print(f"Output: {folder}  Workers: {args.workers}", flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for L in args.L:
            windows = list(range(L)) if requested is None else sorted(
                {w for w in requested if w < L} | {L-1})
            ks = sorted(set(k for k in args.k if k <= L * L) | {0})
            cache, rows = {}, {}
            for draw in range(args.masks):
                for k in ks:
                    if draw and k in (0, L * L):
                        continue
                    row = point(args, L, windows, k, draw, folder, pool, cache)
                    rows.setdefault(k, []).append(row)
                    summarize(args, L, windows, rows, folder)
            print(f"Completed L={L}: {folder}/summary_L{L}.csv", flush=True)


if __name__ == "__main__":
    main()
