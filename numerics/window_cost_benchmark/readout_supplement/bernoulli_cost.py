"""Paired TN path costs for independent Bernoulli readout replacements.

Draws are independent. Within each draw one uniform vector couples all gamma
thresholds and all windows. Each retained site costs two scalar marginals,
without environment reuse. These are FLOP estimates, not wall times or TV.
"""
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

import mask_cost as mc  # caps BLAS and OpenMP threads before importing NumPy
from mask_cost import core, np


def read_plans(path, cache, erased, L, d):
    data = json.loads(path.read_text())
    if (data["L"], data["d"], data["erased"]) != (L, d, erased):
        raise ValueError(f"Invalid checkpoint {path}")
    if sorted(map(int, data["windows"])) != list(range(L)):
        raise ValueError(f"Incomplete windows {path}")
    for query in data["queries"]:
        cache[tuple(query["support"])] = query["plan"]
    return data["windows"]


def ideal_cost(args, L, folder, pool, cache, config):
    """Reuse a fixed-count k=0 checkpoint only under identical search settings."""
    name = f"L{L}_k0_mask0000.json"
    if args.ideal_dir and (args.ideal_dir / name).is_file():
        prev = json.loads((args.ideal_dir / "config.json").read_text())
        keys = ("depth", "seed", "repeats", "max_tensor_elems", "numpy",
                "cotengra", "python", "hashseed")
        if (all(prev.get(k) == config[k] for k in keys)
                and all(prev["sources"].get(k) == config["sources"][k]
                        for k in ("core.py", "mask_cost.py"))
                and prev["windows"] in (None, list(range(L)))):
            costs = read_plans(args.ideal_dir / name, cache, [], L, args.d)
            (folder / name).write_bytes((args.ideal_dir / name).read_bytes())
            print(f"Reused {args.ideal_dir / name}", flush=True)
            return costs[str(L-1)]["per_sample_flops"]
    costs = mc.point(args, L, list(range(L)), 0, 0, folder, pool, cache)
    return costs[str(L-1)]["per_sample_flops"]


def point(args, L, draw, gamma, seed, uniforms, folder, pool, cache):
    path = folder / f"L{L}_g{gamma}_mask{draw:04d}.json"
    keep = uniforms >= gamma
    erased = np.flatnonzero(~keep).tolist()
    if path.exists():
        return read_plans(path, cache, erased, L, args.d)
    start = time.monotonic()
    queries = mc.footprints(L, keep, range(L))
    unique = list(dict.fromkeys(s for group in queries.values() for s in group))
    jobs = [(L, args.d, args.seed, args.repeats, s) for s in unique if s not in cache]
    jobs.sort(key=lambda job: -len(job[-1]))
    cache.update(pool.map(mc.search, jobs))
    ids = {s: i for i, s in enumerate(unique)}
    costs = {}
    for w, supports in queries.items():
        plans = [cache[s] for s in supports]
        costs[str(w)] = dict(
            per_sample_flops=sum(p["cost"] for p in plans),
            peak_complex_elements=max((p["peak"] for p in plans), default=0),
            sliced_sites=sum(p["slices"] > 1 for p in plans),
            max_slices=max((p["slices"] for p in plans), default=0),
            query_ids=[ids[s] for s in supports],
        )
    elapsed = time.monotonic() - start
    payload = dict(L=L, n=L*L, d=args.d, gamma=gamma, draw=draw, seed_sequence=seed,
                   k=len(erased), erased=erased, windows=costs, elapsed_s=elapsed,
                   queries=[dict(support=s, plan=cache[s]) for s in unique],
                   new_path_searches=len(jobs))
    tmp = path.with_suffix(f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(payload) + "\n")
    tmp.replace(path)
    print(f"L={L} gamma={gamma} draw={draw} k={len(erased)} "
          f"searches={len(jobs)} elapsed={elapsed:.1f}s", flush=True)
    return costs


def se(values):
    return statistics.stdev(values) / len(values)**0.5 if len(values) > 1 else ""


def summary(folder, L, d, rows, ideal):
    target = folder / f"summary_L{L}.csv"
    tmp = target.with_suffix(f".{os.getpid()}.tmp")
    with tmp.open("w", newline="") as out:
        writer = csv.writer(out)
        writer.writerow(["L", "n", "d", "gamma", "w", "masks", "mean_flops", "se_flops",
                         "masked_full_mean_flops", "masked_full_se_flops",
                         "ideal_full_then_noise_flops", "mean_minus_masked_full",
                         "se_paired_difference", "mean_minus_ideal", "se_minus_ideal"])
        for gamma, points in sorted(rows.items()):
            full = [p[str(L-1)]["per_sample_flops"] for p in points]
            for w in range(L):
                values = [p[str(w)]["per_sample_flops"] for p in points]
                diff = [a-b for a, b in zip(values, full)]
                writer.writerow([L, L*L, d, gamma, w, len(points), statistics.mean(values),
                                 se(values), statistics.mean(full), se(full), ideal,
                                 statistics.mean(diff), se(diff),
                                 statistics.mean([v-ideal for v in values]), se(values)])
    tmp.replace(target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--L", type=mc.numbers, default="4,5,6,8,10,12")
    parser.add_argument("--gamma", type=lambda s: sorted(set(map(float, s.split(",")))),
                        default="0.1,0.2,0.5")
    parser.add_argument("--masks", type=int, default=4)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--repeats", type=int, default=24)
    parser.add_argument("--seed", type=int, default=core.BASE_SEED)
    parser.add_argument("--d", type=int, default=4)
    parser.add_argument("--out", type=Path, default=Path(__file__).parent / "results/bernoulli_cost")
    parser.add_argument("--ideal-dir", type=Path, help="Fixed-k folder containing config.json")
    args = parser.parse_args()
    if (min(args.L) < 2 or any(not 0 <= x <= 1 for x in args.gamma) or args.seed < 0
            or min(args.d, args.masks, args.workers, args.repeats) < 1):
        parser.error("Invalid grid, sampling, or path settings")
    config = dict(depth=args.d, seed=args.seed, repeats=args.repeats, gamma=args.gamma,
                  max_tensor_elems=core.MAX_TENSOR_ELEMS, numpy=np.__version__,
                  cotengra=mc.cotengra.__version__, python=sys.version.split()[0],
                  hashseed=os.environ.get("PYTHONHASHSEED"), method=__doc__,
                  sources={Path(p).name: hashlib.sha256(Path(p).read_bytes()).hexdigest()
                           for p in (__file__, mc.__file__, core.__file__)})
    meta = json.dumps(config, indent=2, sort_keys=True) + "\n"
    folder = args.out / hashlib.sha256(meta.encode()).hexdigest()[:12]
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "config.json").write_text(meta)
    print(f"Output: {folder}  Workers: {args.workers}", flush=True)
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for L in args.L:
            cache, rows = {}, {}
            ideal = ideal_cost(args, L, folder, pool, cache, config)
            for draw in range(args.masks):
                ss = [args.seed, 561, L, args.d, draw]
                uniforms = np.random.default_rng(ss).random(L*L)
                for gamma in args.gamma:
                    row = point(args, L, draw, gamma, ss, uniforms, folder, pool, cache)
                    rows.setdefault(gamma, []).append(row)
                    summary(folder, L, args.d, rows, ideal)
            print(f"Completed L={L}: {folder}/summary_L{L}.csv", flush=True)


if __name__ == "__main__":
    main()
