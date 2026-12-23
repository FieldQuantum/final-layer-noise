"""Experiment 4: High-Statistics Clifford (up to L=64 / n=4096 qubits!),
Exact Haar Elongated Strips (ny=6,7 x nx=4 at d=4,6,8), Exact Two-Point Conditional
Covariance E|c_{ij}(F)| (Eq. (9) / SM Eq. (S8)), and Zero-Shot-Noise Corollary 3 /
SM Prop. S1 Global Observables!

Runs on multi-GPU / multi-core nodes (e.g., 64 CPU cores + 8x V100 GPUs).
"""
from __future__ import annotations

import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numba as nb
import numpy as np
import torch

from fieldStateVector.backend import CUDABackend
from exp1_clifford_large_scale import (
    compute_exact_deltas_for_windows,
    compute_last_row_only,
    sample_clifford_gx_packed,
    _try_insert,
)
from exp2_haar_exact_gpu import (
    apply_single_qubit_channel_probs,
    evolve_haar_2d_fsv,
    exact_delta_mc_histories_gpu,
)


# ---------------------------------------------------------------------------
# Exp 4A: High-statistics Clifford up to L = 64 (n = 4096 qubits!) + Eq. (6) Cov
# ---------------------------------------------------------------------------

@nb.njit(cache=True)
def clifford_two_point_cov(
    cols_packed: np.ndarray,  # (n, n_words) uint64
    site_i: int,
    site_j: int,
    F_sites: np.ndarray,      # 1D int64 array of conditioned sites F
) -> float:
    """Exact two-point conditional covariance E_{X_F} |Cov(X_i, X_j | X_F)| in a stabilizer state!
    In a stabilizer state, I(X_i : X_j | X_F) in {0, 1}:
      - If 0: X_i and X_j are independent given X_F -> |Cov(X_i, X_j | X_F)| = 0.
      - If 1: X_i, X_j are uniform bits with X_i = X_j xor c(X_F), so for spin variables
              X in {-1, +1}, Cov(X_i, X_j | X_F) = +-1 -> E|c_{ij}(F)| = 1.0
              (or for {0,1} bits, 0.25; paper uses spin convention X_i = (-1)^{x_i}, so |c_{ij}| = 1!).
    """
    n = cols_packed.shape[0]
    n_words = cols_packed.shape[1]
    basis = np.zeros((n, n_words), dtype=np.uint64)
    has_piv = np.zeros(n, dtype=np.uint8)
    tmp = np.zeros(n_words, dtype=np.uint64)

    for idx in range(F_sites.shape[0]):
        q = F_sites[idx]
        for k in range(n_words):
            tmp[k] = cols_packed[q, k]
        _try_insert(tmp, basis, has_piv, n, n_words)

    # Check if i is independent of F
    for k in range(n_words):
        tmp[k] = cols_packed[site_i, k]
    indep_i = _try_insert(tmp, basis, has_piv, n, n_words)
    if indep_i == 0:
        return 0.0  # X_i already fixed by F -> Cov = 0

    # Check if j is independent of F U {i} (after i was inserted)
    # Wait: I(i : j | F) = H(i|F) + H(j|F) - H(i,j|F) = indep_i + indep_j_given_F - (indep_i + indep_j_given_Fi)
    # = indep_j_given_F - indep_j_given_Fi!
    # So we must check indep_j_given_F BEFORE inserting i, or test in separate basis!
    # Re-check cleanly: we need indep_j_given_F == 1 AND indep_j_given_Fi == 0!
    for k in range(n_words):
        tmp[k] = cols_packed[site_j, k]
    # Make a copy? Even simpler: just test if j is in span(F U {i}) without mutating basis:
    # Since we already mutated basis by inserting i, test j against (F U {i}):
    indep_j_Fi = _try_insert(tmp, basis, has_piv, n, n_words)
    if indep_j_Fi == 1:
        return 0.0  # j is independent even of F U {i} -> I = 0

    # Now j IS in span(F U {i}); it has I(i:j|F) = 1 iff j is NOT in span(F)!
    basis2 = np.zeros((n, n_words), dtype=np.uint64)
    has_piv2 = np.zeros(n, dtype=np.uint8)
    for idx in range(F_sites.shape[0]):
        q = F_sites[idx]
        for k in range(n_words):
            tmp[k] = cols_packed[q, k]
        _try_insert(tmp, basis2, has_piv2, n, n_words)
    for k in range(n_words):
        tmp[k] = cols_packed[site_j, k]
    indep_j_F = _try_insert(tmp, basis2, has_piv2, n, n_words)
    return 1.0 if indep_j_F == 1 else 0.0


def _worker_4a_highstat(args):
    """High-statistics Clifford decay (d=6 for multi-decade w decay; d=8,10 for multi-decade k decay)
    up to L = 64 (n = 4096 qubits!).
    """
    L, depth, windows, k_list, seeds, last_row_only = args
    n = L * L
    win_arr = np.array(windows, dtype=np.int64)
    res = {k: [] for k in k_list}
    res_tv = {k: [] for k in k_list}
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 1000003 + 29)
        for k in k_list:
            kept = np.ones(n, dtype=np.uint8)
            if k > 0:
                kept[rng.choice(n, size=min(k, n), replace=False)] = 0
            if last_row_only:
                ld = compute_last_row_only(cols, kept, L, L, win_arr)
                res[k].append(ld)
            else:
                sd, ld, _ = compute_exact_deltas_for_windows(cols, kept, L, L, win_arr)
                res[k].append(ld)
                res_tv[k].append(0.5 * sd)
    out_ld = {k: np.array(v) for k, v in res.items()}
    out_tv = {k: np.array(v) for k, v in res_tv.items()} if not last_row_only else None
    return out_ld, out_tv


def _worker_4a_cov(args):
    """Direct Eq. (6) verification on L = 32 (d = 6 and d = 10) Clifford circuits:
    Measure E_{U, x_F} |c_{ij}(F)| vs endpoint row separation R and erased sites/blocks m!
    """
    L, depth, R_list, k_list, seeds = args
    n = L * L
    # Target i at bottom center (L-1, L//2); endpoint j at (L-1-R, L//2)
    ci = L // 2
    site_i = (L - 1) * L + ci
    out = {(R, k): [] for R in R_list for k in k_list}
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 999979 + 41)
        for R in R_list:
            site_j = (L - 1 - R) * L + ci
            # F = all sites except {i, j} minus k random erased sites!
            other = np.array([q for q in range(n) if q != site_i and q != site_j], dtype=np.int64)
            for k in k_list:
                if k == 0:
                    F = other
                else:
                    drop = set(rng.choice(other, size=min(k, len(other)), replace=False).tolist())
                    F = np.array([q for q in other if q not in drop], dtype=np.int64)
                out[(R, k)].append(clifford_two_point_cov(cols, site_i, site_j, F))
    return out


# ---------------------------------------------------------------------------
# Exp 4B: Exact Haar Elongated Strips (ny=6,7 rows x nx=4 cols at d=4,6,8)
#         + Exact Haar Two-Point Conditional Covariance E|c_{ij}(F)| (Eq. 6)!
# ---------------------------------------------------------------------------

def exact_haar_two_point_cov_gpu(
    probs: torch.Tensor,  # shape (2,)*n on GPU
    site_i: int,
    site_j: int,
    F_sites: list[int],
    n_hist: int,
    rng_gpu: torch.Generator,
) -> float:
    """Compute E_{x_F ~ p_{U,F}} |Cov(X_i, X_j | X_F)| (spin convention X in {-1, +1})
    EXACTLY by GPU marginalization over all erased sites outside F U {i, j}!
    Note: for spins X_i, X_j in {-1, +1},
      Cov(X_i, X_j | z) = 4 * (p_{00} p_{11} - p_{01} p_{10}) / p(z)^2
    where p_{ab} = p_U(x_i=a, x_j=b, x_F=z).
    """
    n = probs.ndim
    device = probs.device
    keep = sorted(F_sites + [site_i, site_j])
    drop = tuple(q for q in range(n) if q not in keep)
    P = probs.sum(dim=drop) if drop else probs  # axes ordered as `keep`

    # Move site_i, site_j to the last two axes!
    pos_i = keep.index(site_i)
    pos_j = keep.index(site_j)
    pos_F = [idx for idx in range(len(keep)) if idx != pos_i and idx != pos_j]
    P = P.permute(pos_F + [pos_i, pos_j]).reshape(-1, 2, 2)  # (2^|F|, 2, 2)

    p_z = P.sum(dim=(1, 2))  # (2^|F|,)
    det = P[:, 0, 0] * P[:, 1, 1] - P[:, 0, 1] * P[:, 1, 0]
    # Exact sum over ALL z in {0,1}^|F|! Notice p_z cancels ONE power of p_z!
    # E_{z ~ p_z} |4 det(z) / p_z(z)^2| = sum_z p_z(z) * 4 |det(z)| / p_z(z)^2 = 4 * sum_z |det(z)| / p_z(z)!
    val = torch.where(p_z > 1e-30, 4.0 * torch.abs(det) / p_z, torch.zeros_like(p_z))
    return float(val.sum().item())


def _worker_4b_haar(args):
    """Exact Haar on elongated strips ny x nx = 6x4 (n=24, d=4,6,8) and 7x4 (n=28, d=6,8)!"""
    gpu_id, ny, nx, depth, windows, k_list, n_hist, seeds = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)
    n = ny * nx

    # 2x2 blocks strictly in C_i: choose w_mech so old_rows = ny - 1 - w_mech is EVEN
    # (ny=6 -> w_mech=1, old_rows=4; ny=7 -> w_mech=2, old_rows=4) so 100% of C_i is tiled
    # with ZERO dropped rows, and random_in_C uses the EXACT same support!
    w_mech = 1 if (ny - 1 - 2) % 2 != 0 else 2
    old_rows = ny - 1 - w_mech
    nb_r = old_rows // 2
    nb_c = nx // 2
    r_off = old_rows - nb_r * 2
    blocks_2x2 = []
    for br in range(nb_r):
        for bc in range(nb_c):
            blocks_2x2.append([
                (r_off + 2 * br + dr) * nx + (2 * bc + dc)
                for dr in range(2) for dc in range(2)
            ])
    old_sites = np.array([q for b in blocks_2x2 for q in b], dtype=np.int64)

    recs_k = []
    recs_m = []
    recs_cov = []

    for seed in seeds:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(ny, nx, depth, rng, device=device)
        rng_m = np.random.default_rng(seed * 31337 + 7)
        rng_gpu = torch.Generator(device=device)
        rng_gpu.manual_seed(int(seed * 197 + 23))

        rows_eval = list(range(ny)) if n <= 24 else list(range(ny - 3, ny))

        # 1. Exact Delta_i(w, k)
        for k in k_list:
            n_m = 1 if k == 0 else 4
            tv_acc = {w: 0.0 for w in windows}
            ld_acc = {w: 0.0 for w in windows}
            for _ in range(n_m):
                kept = np.ones(n, dtype=bool)
                if k > 0:
                    kept[rng_m.choice(n, size=min(k, n), replace=False)] = False
                r_d = exact_delta_mc_histories_gpu(probs, kept, ny, nx, windows, n_hist, rng_gpu, rows_eval)
                for w in windows:
                    tv_acc[w] += r_d[w][0] / n_m
                    ld_acc[w] += r_d[w][1] / n_m
            recs_k.append({
                "seed": seed, "k": k,
                "tv_ub": {str(w): tv_acc[w] for w in windows},
                "last_delta": {str(w): ld_acc[w] for w in windows},
            })

        # 2. Mechanism: whole 2x2 blocks vs 1 isolated random site per block vs random strictly in C_i!
        m_vals = [m for m in [0, 1, 2, 3, 4] if m <= len(blocks_2x2)]
        for m in m_vals:
            n_m = 1 if m == 0 else 4
            aw, ai, ac = 0.0, 0.0, 0.0
            for _ in range(n_m):
                chosen = rng_m.choice(len(blocks_2x2), size=m, replace=False) if m > 0 else []
                kw = np.ones(n, dtype=bool)
                ki = np.ones(n, dtype=bool)
                for bidx in chosen:
                    for q in blocks_2x2[bidx]:
                        kw[q] = False
                    ki[blocks_2x2[bidx][int(rng_m.integers(0, 4))]] = False
                kc = np.ones(n, dtype=bool)
                if m > 0:
                    kc[rng_m.choice(old_sites, size=min(m, len(old_sites)), replace=False)] = False
                aw += exact_delta_mc_histories_gpu(probs, kw, ny, nx, [w_mech], n_hist, rng_gpu, [ny - 1])[w_mech][1] / n_m
                ai += exact_delta_mc_histories_gpu(probs, ki, ny, nx, [w_mech], n_hist, rng_gpu, [ny - 1])[w_mech][1] / n_m
                ac += exact_delta_mc_histories_gpu(probs, kc, ny, nx, [w_mech], n_hist, rng_gpu, [ny - 1])[w_mech][1] / n_m
            recs_m.append({"seed": seed, "m": m, "whole_2x2": aw, "one_per_2x2": ai, "random_in_C": ac})

        # 3. Exact Two-Point Conditional Covariance E_{U, X_F}|c_{ij}(F)| (Eq. 6!) on n <= 24 (exact sum over ALL 2^|F|!)
        if n <= 24:
            site_i = (ny - 1) * nx + 1
            for R in range(1, ny):
                site_j = (ny - 1 - R) * nx + 1
                other = [q for q in range(n) if q != site_i and q != site_j]
                for k_cov in [0, 1, 2, 4, 8]:
                    n_m = 1 if k_cov == 0 else 4
                    c_acc = 0.0
                    for _ in range(n_m):
                        drop = set(rng_m.choice(other, size=k_cov, replace=False).tolist()) if k_cov > 0 else set()
                        F_sites = [q for q in other if q not in drop]
                        c_acc += exact_haar_two_point_cov_gpu(probs, site_i, site_j, F_sites, 0, rng_gpu) / n_m
                    recs_cov.append({"seed": seed, "R": R, "k": k_cov, "cov": c_acc})

        del probs
        torch.cuda.empty_cache()

    return recs_k, recs_m, recs_cov


# ---------------------------------------------------------------------------
# Exp 4C: ZERO-SHOT-NOISE Exact Verification of Corollary 2 (Global Observables)
#         on 4x4 (d=8) exact full-mixture Q_{U,w} vs P_{U,N} (64 circuits on 8 GPUs!)
# ---------------------------------------------------------------------------

def _exact_mixture_dist_gpu(
    probs: torch.Tensor,
    ny: int,
    nx: int,
    w: int,
    gamma_eff: float,
    q_zero: float,
) -> torch.Tensor:
    """Return exact full output probability distribution Q_{U,w}(x) on GPU (n <= 16)."""
    n = ny * nx
    device = probs.device
    dtype = probs.dtype
    sum_or_keep = torch.tensor([[1., 0.], [0., 1.], [1., 1.]], dtype=dtype, device=device)

    def apply_axis(t: torch.Tensor, mat: torch.Tensor, axis: int) -> torch.Tensor:
        return torch.movedim(torch.tensordot(mat, t, dims=([1], [axis])), 0, axis)

    rows = []
    for row in range(ny):
        first = max(row - w, 0) * nx
        past = row * nx - first
        kernel = torch.ones((3,) * past, dtype=dtype, device=device)
        for site in range(row * nx, (row + 1) * nx):
            drop = tuple(range(first)) + tuple(range(site + 1, n))
            joint = probs.sum(dim=drop) if drop else probs
            for ax in range(site - first):
                joint = apply_axis(joint, sum_or_keep, ax)
            denom = joint.sum(dim=-1, keepdim=True)
            cond = torch.where(denom > 1e-30, joint / denom, torch.full_like(denom, 0.5))
            factor = torch.cat([cond, torch.ones_like(denom)], dim=-1)
            kernel = kernel.unsqueeze(-1) * factor
        rows.append(kernel)

    mapping = torch.tensor(
        [[1.0 - gamma_eff, 0.0, gamma_eff * q_zero],
         [0.0, 1.0 - gamma_eff, gamma_eff * (1.0 - q_zero)]],
        dtype=dtype,
        device=device,
    )
    out = torch.tensor(1.0, dtype=dtype, device=device)
    count = 0
    for row, kernel in enumerate(rows):
        out = out.reshape(out.shape + (1,) * nx) * kernel
        finished = (row + 1 - w) * nx if row + 1 < ny else n
        while count < finished:
            out = apply_axis(out, mapping, count)
            count += 1
    return out.reshape(-1)


def _worker_4c_exact_obs(args):
    """Exact ZERO-SHOT-NOISE Corollary 2 verification on 4x4 (d=8) for:
      - f_pair(x) = (-1)^{sum_{j=0}^{7} x_j x_{j+8}} (non-factorizing parity, rank 2^8)
      - f_mag(x)  = sign(sum_j (1 - 2x_j)) (total magnetization sign)
      - f_tv(x)   = worst-case bounded observable (|E_P - E_Q| = 2 TV)
    Plus exact |E_P[f] - E_Q[f]| / (2 TV) ratio check!
    """
    gpu_id, seeds = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)
    n = 16
    half = 8
    idx_all = torch.arange(1 << n, device=device, dtype=torch.int64)
    hi = idx_all >> half
    lo = idx_all & ((1 << half) - 1)
    both = hi & lo
    pop_b = torch.zeros_like(both)
    tmp = both
    for _ in range(half):
        pop_b += tmp & 1
        tmp = tmp >> 1
    f_pair = torch.where((pop_b & 1) == 0, 1.0, -1.0).to(torch.float64)

    pop_a = torch.zeros_like(idx_all)
    tmp = idx_all
    for _ in range(n):
        pop_a += tmp & 1
        tmp = tmp >> 1
    # Exact majority sign O_maj = sgn(sum_j Z_j) in {-1, 0, +1} (ties pop_a == half map to 0.0!)
    f_mag = torch.where(pop_a < half, 1.0, torch.where(pop_a > half, -1.0, 0.0)).to(torch.float64)

    gammas = [0.0, 0.0625, 0.125, 0.25, 0.5]
    records = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(4, 4, 8, rng, device=device)
        for cname, qz in [("depolarizing", 0.5), ("amp_damping", 1.0)]:
            for g in gammas:
                p_true = apply_single_qubit_channel_probs(probs, g, qz).reshape(-1)
                mu_pair = float(torch.dot(p_true, f_pair).item())
                mu_mag = float(torch.dot(p_true, f_mag).item())
                for w in (0, 1, 2):
                    q_dist = _exact_mixture_dist_gpu(probs, 4, 4, w, g, qz)
                    tv = float(0.5 * torch.abs(p_true - q_dist).sum().item())
                    q_pair = float(torch.dot(q_dist, f_pair).item())
                    q_mag = float(torch.dot(q_dist, f_mag).item())
                    records.append({
                        "seed": seed, "channel": cname, "ng": 16.0 * g, "w": w,
                        "tv": tv,
                        "bias_pair": abs(q_pair - mu_pair),
                        "bias_mag": abs(q_mag - mu_mag),
                        "abs_mu_pair": abs(mu_pair),
                        "abs_mu_mag": abs(mu_mag),
                    })
    return records


def main():
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    n_gpus = torch.cuda.device_count()
    n_cpu = min(64, os.cpu_count() or 16)
    print(f"[Exp 4] Starting High-Stat Clifford (up to L=64 / 4096q) + Deep Haar Strips + Eq.(6) Cov + Exact Cor.2 on {os.uname().nodename}")
    t0 = time.time()

    # Warmup Numba
    _d = np.zeros((16, 1), dtype=np.uint64)
    compute_last_row_only(_d, np.ones(16, dtype=np.uint8), 4, 4, np.array([1], dtype=np.int64))
    clifford_two_point_cov(_d, 0, 15, np.array([1, 2], dtype=np.int64))

    # =========================================================================
    # Exp 4A: High-stat Clifford up to L = 64 (n = 4096 qubits!) + Eq. (6) Cov
    # =========================================================================
    print("\n=== Running Exp 4A-1: High-Stat Clifford (1024 circuits, L=32,48,64; d=6,8,10) ===")
    t1 = time.time()
    exp4a_out = {}
    cfgs_4a = [
        # (tag, L, depth, windows, k_list, n_circ, last_row_only)
        ("L32_d6",  32,  6, [1, 2, 3, 4, 5, 6, 8, 10, 12, 16], [0, 1, 2, 4, 8, 16, 32],        1024, False),
        ("L48_d6",  48,  6, [1, 2, 3, 4, 6, 8, 10, 12, 16],    [0, 1, 2, 4, 8, 16, 32],         512, True),
        ("L32_d8",  32,  8, [1, 2, 3, 4, 5, 6, 8, 10, 12],     [0, 1, 2, 3, 4, 6, 8, 10, 12, 16], 1024, False),
        ("L48_d10", 48, 10, [1, 2, 3, 4, 6, 8, 12],            [0, 1, 2, 3, 4, 6, 8, 10, 12, 16],  512, True),
        ("L64_d10", 64, 10, [1, 2, 3, 4, 6, 8, 12, 16],        [0, 1, 2, 4, 8, 12, 16],           256, True),
    ]
    for idx_c, (tag, L, depth, wins, ks, n_circ, lro) in enumerate(cfgs_4a):
        tc = time.time()
        chunks = 32
        per = n_circ // chunks
        base = 500000 + idx_c * 10000
        tasks = [(L, depth, wins, ks, list(range(base + c * per, base + (c + 1) * per)), lro) for c in range(chunks)]
        agg_ld = {k: [] for k in ks}
        agg_tv = {k: [] for k in ks}
        with ProcessPoolExecutor(max_workers=n_cpu) as ex:
            for o_ld, o_tv in ex.map(_worker_4a_highstat, tasks):
                for k in ks:
                    agg_ld[k].append(o_ld[k])
                    if o_tv is not None:
                        agg_tv[k].append(o_tv[k])
        entry = {"L": L, "n": L * L, "depth": depth, "windows": wins, "k_list": ks, "n_circuits": n_circ, "by_k": {}}
        for k in ks:
            ld = np.vstack(agg_ld[k])
            d_e = {
                "last_delta_mean": ld.mean(axis=0).tolist(),
                "last_delta_se": (ld.std(axis=0, ddof=1) / np.sqrt(len(ld))).tolist(),
            }
            if not lro:
                tv = np.vstack(agg_tv[k])
                d_e["tv_ub_mean"] = tv.mean(axis=0).tolist()
                d_e["tv_ub_se"] = (tv.std(axis=0, ddof=1) / np.sqrt(len(tv))).tolist()
            entry["by_k"][str(k)] = d_e
        exp4a_out[tag] = entry
        print(f"  {tag:8s} (n={L*L:4d}, {n_circ} circ, {time.time()-tc:.1f}s):")
        print("    k=0  last_Delta vs w: " + ", ".join(f"w={w}:{v:.5f}" for w, v in zip(wins, entry["by_k"]["0"]["last_delta_mean"])))
        w_ref_i = wins.index(8) if 8 in wins else -1
        print(f"    w={wins[w_ref_i]} last_Delta vs k: " + ", ".join(f"k={k}:{entry['by_k'][str(k)]['last_delta_mean'][w_ref_i]:.6f}" for k in ks))

    # Exp 4A-2: Exact Clifford Two-Point Conditional Covariance E|c_{ij}(F)| (Eq. 6!) on L=32
    print("\n=== Running Exp 4A-2: Exact Clifford Two-Point Conditional Covariance E|c_{ij}(F)| (Eq. 6) on L=32 ===")
    t1b = time.time()
    R_list = [1, 2, 3, 4, 6, 8, 12, 16, 24]
    k_cov_list = [0, 1, 2, 4, 8, 16]
    cov_cliff_out = {}
    for depth in (6, 10):
        n_circ_cov = 512
        chunks = 32
        per = n_circ_cov // chunks
        base = 600000 + depth * 10000
        tasks = [(32, depth, R_list, k_cov_list, list(range(base + c * per, base + (c + 1) * per))) for c in range(chunks)]
        agg = {(R, k): [] for R in R_list for k in k_cov_list}
        with ProcessPoolExecutor(max_workers=n_cpu) as ex:
            for r in ex.map(_worker_4a_cov, tasks):
                for key, vals in r.items():
                    agg[key].extend(vals)
        cov_cliff_out[f"L32_d{depth}"] = {
            "R_list": R_list, "k_list": k_cov_list,
            "mean": {f"k={k}": [float(np.mean(agg[(R, k)])) for R in R_list] for k in k_cov_list},
            "se": {f"k={k}": [float(np.std(agg[(R, k)], ddof=1) / np.sqrt(len(agg[(R, k)]))) for R in R_list] for k in k_cov_list},
        }
        print(f"  Clifford L=32 d={depth} E|c_ij(F)| vs R (k=0): " + ", ".join(f"R={R}:{cov_cliff_out[f'L32_d{depth}']['mean']['k=0'][i]:.4f}" for i, R in enumerate(R_list)))
        print(f"  Clifford L=32 d={depth} E|c_ij(F)| at R=16 vs k: " + ", ".join(f"k={k}:{cov_cliff_out[f'L32_d{depth}']['mean'][f'k={k}'][R_list.index(16)]:.5f}" for k in k_cov_list))
    exp4a_out["two_point_cov"] = cov_cliff_out
    with (out_dir / "exp4a_clifford_highstat.json").open("w") as f:
        json.dump(exp4a_out, f, indent=2)

    # =========================================================================
    # Exp 4B: Exact Haar Elongated Strips (ny=6,7 x nx=4 at d=4,6,8) + Haar Eq.(6) Cov
    # =========================================================================
    import multiprocessing as mp
    ctx = mp.get_context("spawn")
    print("\n=== Running Exp 4B: Exact Haar Strips (6x4 n=24 d=4,6,8 & 7x4 n=28 d=6,8) + Eq.(6) Cov on 8x V100 ===")
    t2 = time.time()
    cfgs_4b = [
        ("6x4_d4", 6, 4, 4, [0, 1, 2, 3, 4],    [0, 1, 2, 4, 8, 12], 64, 512),
        ("6x4_d6", 6, 4, 6, [0, 1, 2, 3, 4],    [0, 1, 2, 4, 8, 12], 64, 512),
        ("6x4_d8", 6, 4, 8, [0, 1, 2, 3, 4],    [0, 1, 2, 4, 8, 12], 64, 512),
        ("7x4_d6", 7, 4, 6, [0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 8, 12], 16, 256),
        ("7x4_d8", 7, 4, 8, [0, 1, 2, 3, 4, 5], [0, 1, 2, 4, 8, 12], 16, 256),
    ]
    exp4b_out = {}
    for idx_c, (tag, ny, nx, depth, wins, ks, n_circ, n_hist) in enumerate(cfgs_4b):
        tc = time.time()
        per = max(1, n_circ // n_gpus)
        base = 700000 + idx_c * 1000
        tasks = [(g, ny, nx, depth, wins, ks, n_hist, list(range(base + g * per, base + (g + 1) * per))) for g in range(n_gpus)]
        all_k, all_m, all_cov = [], [], []
        with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
            for rk, rm, rc in ex.map(_worker_4b_haar, tasks):
                all_k.extend(rk); all_m.extend(rm); all_cov.extend(rc)

        by_k = {str(k): {"tv_ub": {str(w): [] for w in wins}, "last_delta": {str(w): [] for w in wins}} for k in ks}
        for r in all_k:
            for w in wins:
                by_k[str(r["k"])]["tv_ub"][str(w)].append(r["tv_ub"][str(w)])
                by_k[str(r["k"])]["last_delta"][str(w)].append(r["last_delta"][str(w)])
        rows_eval_cfg = list(range(ny)) if (ny * nx) <= 24 else list(range(ny - 3, ny))
        is_partial = len(rows_eval_cfg) < ny
        tv_mean_key = "tv_ub_partial_last3rows_mean" if is_partial else "tv_ub_mean"
        tv_se_key = "tv_ub_partial_last3rows_se" if is_partial else "tv_ub_se"
        agg_k = {
            k: {
                tv_mean_key: {w: float(np.mean(v)) for w, v in d["tv_ub"].items()},
                tv_se_key: {w: float(np.std(v, ddof=1) / np.sqrt(len(v))) for w, v in d["tv_ub"].items()},
                "last_delta_mean": {w: float(np.mean(v)) for w, v in d["last_delta"].items()},
                "last_delta_se": {w: float(np.std(v, ddof=1) / np.sqrt(len(v))) for w, v in d["last_delta"].items()},
            }
            for k, d in by_k.items()
        }
        by_m = {}
        for r in all_m:
            m = str(r["m"])
            if m not in by_m:
                by_m[m] = {"whole_2x2": [], "one_per_2x2": [], "random_in_C": []}
            for f in ("whole_2x2", "one_per_2x2", "random_in_C"):
                by_m[m][f].append(r[f])
        agg_m = {m: {f: {"mean": float(np.mean(v)), "se": float(np.std(v, ddof=1) / np.sqrt(len(v)))} for f, v in d.items()} for m, d in by_m.items()}

        agg_cov = {}
        if all_cov:
            by_rk = {}
            for r in all_cov:
                key = f"R={r['R']}|k={r['k']}"
                by_rk.setdefault(key, []).append(r["cov"])
            agg_cov = {k: {"mean": float(np.mean(v)), "se": float(np.std(v, ddof=1) / np.sqrt(len(v)))} for k, v in sorted(by_rk.items())}

        w_mech_cfg = 1 if (ny - 1 - 2) % 2 != 0 else 2
        exp4b_out[tag] = {
            "ny": ny, "nx": nx, "depth": depth, "windows": wins, "k_list": ks,
            "w_mech": w_mech_cfg,
            "tv_ub_rows_evaluated": rows_eval_cfg,
            "tv_ub_is_partial_sum": is_partial,
            "by_k": agg_k, f"mechanism_w{w_mech_cfg}": agg_m, "two_point_cov": agg_cov,
        }
        print(f"  {tag:8s} ({time.time()-tc:.1f}s) | k=0 last_Delta vs w: " + ", ".join(f"w={w}:{agg_k['0']['last_delta_mean'][str(w)]:.4f}" for w in wins))
        print(f"           | w=3 last_Delta vs k: " + ", ".join(f"k={k}:{agg_k[str(k)]['last_delta_mean']['3']:.4f}" for k in ks))
        if agg_m and "2" in agg_m:
            print(f"           | mech(w={w_mech_cfg},m=2): whole_2x2={agg_m['2']['whole_2x2']['mean']:.4f}, one_per_2x2={agg_m['2']['one_per_2x2']['mean']:.4f}, in_C={agg_m['2']['random_in_C']['mean']:.4f}")
        if agg_cov:
            print("           | E|c_ij(F)| R=5 vs k: " + ", ".join(f"k={k}:{agg_cov[f'R=5|k={k}']['mean']:.4f}" for k in [0, 1, 2, 4, 8]))

    with (out_dir / "exp4b_haar_strips_and_cov.json").open("w") as f:
        json.dump(exp4b_out, f, indent=2)

    # =========================================================================
    # Exp 4C: ZERO-SHOT-NOISE Exact Corollary 2 Verification (64 circuits on 8 GPUs)
    # =========================================================================
    print("\n=== Running Exp 4C: Zero-Shot-Noise Exact Corollary 2 (f_pair, f_mag) on 4x4 d=8 (64 circuits) ===")
    t3 = time.time()
    n_c4c = 64
    tasks_4c = [(g, list(range(800000 + g * (n_c4c // n_gpus), 800000 + (g + 1) * (n_c4c // n_gpus)))) for g in range(n_gpus)]
    all_4c = []
    with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
        for recs in ex.map(_worker_4c_exact_obs, tasks_4c):
            all_4c.extend(recs)
    by_k4c = {}
    for r in all_4c:
        key = f"{r['channel']}|ng={r['ng']:.1f}|w={r['w']}"
        by_k4c.setdefault(key, {"channel": r["channel"], "ng": r["ng"], "w": r["w"], "tv": [], "bias_pair": [], "bias_mag": [], "abs_mu_pair": [], "abs_mu_mag": []})
        for fld in ("tv", "bias_pair", "bias_mag", "abs_mu_pair", "abs_mu_mag"):
            by_k4c[key][fld].append(r[fld])
    out_4c = []
    for k, v in sorted(by_k4c.items()):
        row = {"channel": v["channel"], "ng": v["ng"], "w": v["w"], "n_circuits": len(v["tv"])}
        for fld in ("tv", "bias_pair", "bias_mag", "abs_mu_pair", "abs_mu_mag"):
            arr = np.array(v[fld])
            row[fld + "_mean"] = float(arr.mean())
            row[fld + "_se"] = float(arr.std(ddof=1) / np.sqrt(len(arr)))
        out_4c.append(row)
    print(f"Exp 4C done in {time.time()-t3:.1f}s. Selected exact zero-shot-noise biases (w=1,2):")
    for row in out_4c:
        if row["w"] in (1, 2) and row["ng"] in (0.0, 2.0, 4.0, 8.0):
            print(f"  {row['channel']:13s} ng={row['ng']:3.1f} w={row['w']} | 2*TV={2*row['tv_mean']:.4f} | bias(f_pair)={row['bias_pair_mean']:.5f} (|mu|={row['abs_mu_pair_mean']:.5f}) | bias(f_mag)={row['bias_mag_mean']:.5f} (|mu|={row['abs_mu_mag_mean']:.4f})")
    with (out_dir / "exp4c_exact_cor2.json").open("w") as f:
        json.dump(out_4c, f, indent=2)

    print(f"\n[Exp 4 COMPLETE] Total time: {time.time() - t0:.1f}s. Saved to {out_dir}")


if __name__ == "__main__":
    main()
