"""Last-row prediction error on open, connected d=4/6 Haar strips.

Uses the same H0,H1,V0,V1 circuit convention and replacement-rate definition as
exp3a. Stores all shot x mask x integer-window errors. This is not global TV.
The low-noise estimator mixes fixed-k conditional *errors*, before selecting w.
The omitted binomial mass is an additive error bound, separate from sampling SE.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time

import numpy as np
import torch

SCRIPTS = Path(__file__).resolve().parents[2] / "scripts"
sys.path.insert(0, str(SCRIPTS))
from exp8_supplement_runs import ExactShallowHaarCircuit, _exact_sv_probs_cpu


def outcomes(bits, kept):
    """Boolean indicator of the row integers consistent with a measured record."""
    weights = 1 << np.arange(bits.shape[1] - 1, -1, -1)
    masks = kept @ weights
    values = (bits & kept) @ weights
    return (np.arange(1 << bits.shape[1])[None, :] & masks[:, None]) == values[:, None]


def tensor(x, circ):
    return torch.as_tensor(x, device=circ.device)


def normalize(rho):
    return rho / rho.diagonal(dim1=-2, dim2=-1).real.sum(-1)[..., None, None]


def advance(circ, m, rho, xs, keep):
    """Advance all current start rows, introduce one even and one odd start."""
    r = 2 * m + 1
    D, nx = circ.D, circ.nx
    N, W = rho.shape[:2]
    # K[o,e,c,a] maps input a to output c for the two observed row integers.
    # Precompute all D^2 outcomes once per pair. D <= 64 bounds K to 256 MiB.
    bo, be = circ.H_post_mat[r], circ.H_post_mat[r + 1]
    bras = torch.einsum("oa,eb->oeab", bo, be).reshape(D * D, D * D).conj()
    T = circ._apply_v2_pair(bras, m, adjoint=True).reshape(D * D, D, D).conj()
    del bras
    pp = circ.psi_pairs[m + 1]
    K = (T @ pp).transpose(-1, -2).contiguous()
    del T

    # If the window starts on the even row, sum over the entirely unread odd
    # row first. The incoming odd density is the unconditioned pair marginal.
    prior = circ.psi_pairs[m].T @ circ.psi_pairs[m].conj()
    even = ((K @ prior) @ K.mH).reshape(D, D, D, D).sum(0)
    ea = slice((r + 1) * nx, (r + 2) * nx)
    compatible = outcomes(xs[:, ea], keep[:, ea])
    out = rho.new_empty((N, W + 2, D, D))
    out[:, W] = (tensor(compatible, circ).to(K.dtype) @ even.reshape(D, -1)).view(N, D, D)
    out[:, W + 1] = pp.T @ pp.conj()

    # For previous starts, sum compatible K rho K* over lost sites. Grouping
    # by completion count avoids padding common clean pairs to the worst case.
    pair = slice(r * nx, (r + 2) * nx)
    good = outcomes(xs[:, pair], keep[:, pair])
    counts = good.sum(1)
    limit = max(1, (1 << 22) // (W * D * D))
    for count in np.unique(counts):
        group = np.flatnonzero(counts == count)
        stride = max(1, limit // int(count))
        for j in range(0, len(group), stride):
            rows = group[j:j + stride]
            ix = tensor(rows, circ)
            inds = np.nonzero(good[rows])[1].reshape(len(rows), count)
            acc = None
            for start in range(0, count, limit):
                ops = K[tensor(inds[:, start:start + limit], circ)][:, :, None]
                block = ((ops @ rho[ix, None]) @ ops.mH).sum(1)
                acc = block if acc is None else acc + block
            out[ix, :W] = acc
    return normalize(out)


def predict(circ, xs, keep):
    """Exact final-row conditionals for all widths. Lost targets are zero."""
    N, nx, D = len(xs), circ.nx, circ.D
    psi = circ.H_post_mat[0] @ circ.psi_pairs[0]
    compatible = tensor(outcomes(xs[:, :nx], keep[:, :nx]), circ)
    first = psi.T @ (compatible[:, :, None] * psi.conj())
    prior = circ.psi_pairs[0].T @ circ.psi_pairs[0].conj()
    rho = normalize(torch.stack([first, prior.expand(N, D, D)], dim=1))
    for m in range(circ.ny // 2 - 1):
        rho = advance(circ, m, rho, xs, keep)

    # Index starts in descending row order to get w=0,...,ny-1.
    H = circ.H_post_mat[-1]
    p = ((H @ rho) * H.conj()).sum(-1).real.flip(1).cpu().numpy()
    if not np.all(np.isfinite(p)) or p.min() < -1e-10 or np.max(abs(p.sum(-1) - 1)) > 1e-10:
        raise ArithmeticError("Final-row marginal normalization or positivity failure")
    p = np.maximum(p, 0.0)
    bit_table = (np.arange(D)[:, None] >> np.arange(nx - 1, -1, -1)) & 1
    result = np.zeros((N, circ.ny, nx))
    for col in range(nx):
        valid = keep[:, -nx + col]
        b = bit_table[:, col]
        result[valid, :, col] = (p[valid] @ b) / p[valid].sum(-1)
        p[valid] *= (b == xs[valid, -nx + col, None])[:, None, :]
    if not np.isfinite(result).all():
        raise ArithmeticError("Invalid conditioning probabilities")
    return result


def self_test(device):
    worst = 0.0
    for depth in (4, 6):
        ny, nx = 6, 2
        c = ExactShallowHaarCircuit(ny, nx, depth, 23391 + depth, device)
        p = _exact_sv_probs_cpu(c.n, c.gate_list_global)
        rng = np.random.default_rng(depth)
        xs = c.sample_ideal_bitstrings(10, torch.Generator(device=device).manual_seed(depth))
        keep = rng.random(xs.shape) >= np.linspace(0, 1, len(xs))[:, None]
        pred = predict(c, xs, keep)
        for j in range(len(xs)):
            for w in range(ny):
                for col in range(nx):
                    q = (ny - 1) * nx + col
                    target = 0.
                    if keep[j, q]:
                        idx = [slice(None)] * c.n
                        for t in range((ny - 1 - w) * nx, q):
                            if keep[j, t]:
                                idx[t] = int(xs[j, t])
                        denom = p[tuple(idx)].sum()
                        idx[q] = 1
                        target = p[tuple(idx)].sum() / denom
                    worst = max(worst, abs(pred[j, w, col] - target))
    if worst > 1e-11:
        raise ArithmeticError(f"statevector comparison failed: {worst}")
    print(f"Self-test passed, max absolute difference {worst:.3e}", flush=True)
    return worst


def run_one(cfg, i, device):
    seed = cfg["seed"] + i
    d, shots = cfg["depth"], cfg["shots"]
    circ = ExactShallowHaarCircuit(cfg["rows"], cfg["cols"], d, seed, device)
    sampler = torch.Generator(device=device).manual_seed(seed * 733 + 11)
    xs = circ.sample_ideal_bitstrings(shots, sampler)
    uniforms = np.random.default_rng(seed * 99991 + 7).random(xs.shape)
    ranks = uniforms.argsort(axis=1).argsort(axis=1)
    masks = [ranks >= k for k in range(cfg["max_k"] + 1)]
    masks.extend(uniforms >= g for g in cfg["direct"])
    keep = np.array(masks).reshape(-1, circ.n)
    y = np.tile(xs, (len(masks), 1))
    pred = predict(circ, y, keep)
    errors = np.abs(pred - pred[:, -1:]).mean(axis=-1)
    return dict(seed=seed, ideal_bits=xs, uniforms=uniforms,
                errors=errors.reshape(len(masks), shots, circ.ny))


def stats(samples, paired):
    def se(x):
        return (x.std(axis=0, ddof=1) / np.sqrt(len(x))).tolist() if len(x) > 1 else None
    return dict(mean=samples.mean(axis=0).tolist(), se=se(samples),
                change_from_zero=paired.mean(axis=0).tolist(), paired_se=se(paired))


def summarize(cfg, data):
    n = cfg["rows"] * cfg["cols"]
    high = cfg["max_k"] + 1
    by_k = {k: stats(data[:, k], data[:, k] - data[:, 0]) for k in range(high)}
    curves = []
    for g in cfg["weighted"]:
        weights = np.array([math.comb(n, k) * g**k * (1-g)**(n-k) for k in range(n+1)])
        mean = data[:, :high].copy()
        weighted = np.einsum("ckw,k->cw", mean, weights[:high])
        curves.append(dict(gamma=g, method="binomial_partial_sum",
                           omitted_mass_bound=float(weights[high:].sum()),
                           **stats(weighted, weighted - data[:, 0])))
    for j, g in enumerate(cfg["direct"], high):
        curves.append(dict(gamma=g, method="bernoulli_mc",
                           **stats(data[:, j], data[:, j] - data[:, 0])))
    return dict(config=cfg, n_circuits=len(data), by_k=by_k, by_gamma=curves)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--rows", type=int, default=16)
    parser.add_argument("--cols", type=int, default=6)
    parser.add_argument("--depths", type=int, nargs="+", default=[4, 6])
    parser.add_argument("--circuits", type=int, default=64)
    parser.add_argument("--shots", type=int, default=16)
    parser.add_argument("--seed", type=int, default=90000)
    parser.add_argument("--max-k", type=int, default=12)
    parser.add_argument("--weighted", type=float, nargs="+",
                        default=[0., 1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 3e-4, .001, .003, .005, .01])
    parser.add_argument("--direct", type=float, nargs="*",
                        default=[.015, .02, .03, .04, .06, .08, .10, .15, .20])
    parser.add_argument("--device", default="cuda:0" if torch.cuda.is_available() else "cpu")
    parser.add_argument("--threads", type=int, default=1)
    parser.add_argument("--self-test-only", action="store_true")
    args = parser.parse_args()
    if args.rows < 4 or args.rows % 2 or not 1 <= args.cols <= 6:
        parser.error("Use even rows >=4 and cols 1..6")
    if not 0 <= args.max_k <= args.rows * args.cols or min(args.shots, args.circuits) < 1:
        parser.error("Invalid sample size or fixed-k range")
    if not all(0 <= g <= 1 for g in args.direct + args.weighted) or set(args.depths) - {4, 6}:
        parser.error("Invalid depth or replacement probability")
    torch.set_num_threads(args.threads)
    if args.device.startswith("cuda"):
        torch.cuda.set_device(args.device)
    with torch.inference_mode():
        worst = self_test(args.device)
        if args.self_test_only:
            return
        hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in
                  [Path(__file__), SCRIPTS / "exp8_supplement_runs.py", SCRIPTS / "fq_common.py"]}
        for d in args.depths:
            cfg = dict(rows=args.rows, cols=args.cols, depth=d, seed=args.seed + (d-4)*500,
                       shots=args.shots, weighted=args.weighted, direct=args.direct, max_k=args.max_k,
                       windows=list(range(args.rows)), matching_order="H0 H1 V0 V1",
                       metric="mean absolute final-row prediction error, lost targets zero",
                       errors_axes="k=0..max_k then direct gamma in list order, shot, window",
                       device_type=args.device.split(":")[0], numpy=str(np.__version__),
                       torch=str(torch.__version__), source_sha256=hashes)
            folder = args.out / f"{args.rows}x{args.cols}_d{d}"
            folder.mkdir(exist_ok=True, parents=True)
            records = []
            for i in range(args.circuits):
                dst = folder / f"circuit_{i:04d}.npz"
                if not dst.exists():
                    start = time.monotonic()
                    result = run_one(cfg, i, args.device)
                    elapsed = time.monotonic() - start
                    tmp = dst.with_suffix(f".{os.getpid()}.npz")
                    np.savez_compressed(tmp, config=json.dumps(cfg), wall_s=elapsed,
                                        self_test_max_error=worst, **result)
                    tmp.replace(dst)
                    print(f"{folder.name} circuit {i+1}/{args.circuits} in {elapsed:.2f}s", flush=True)
                with np.load(dst, allow_pickle=False) as archive:
                    if json.loads(str(archive["config"])) != cfg or int(archive["seed"]) != cfg["seed"] + i:
                        raise RuntimeError(f"Config or seed mismatch: {dst}. Use another --out.")
                    records.append(archive["errors"].mean(axis=1))
            summary = summarize(cfg, np.asarray(records))
            tmp = folder / f"summary.{os.getpid()}.json"
            tmp.write_text(json.dumps(summary, indent=2, allow_nan=False))
            tmp.replace(folder / "summary.json")
            print(f"Saved {folder}/summary.json", flush=True)


if __name__ == "__main__":
    main()
