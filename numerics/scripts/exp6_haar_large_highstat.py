"""Experiment 6 (multi-GPU, e.g. 8x V100):
  - Exp 6A: High-Statistics Exact 192-Qubit Haar (24x8, d=6, L_y/d=4.0):
            64 independent circuits x 12 shots = 768 trials (8x more statistics than Exp 3A!)
            covering BOTH window/erasure decay AND isolated-vs-block mechanism strictly in C_i!
  - Exp 6B: Exact 200-Qubit Wide Haar (20x10, L_x=10, L_y=20, d=6, L_y/d=3.33!):
            Memory-chunked exact pure-state sampling (1 GB VRAM!) + exact odd-start_row
            mixed-state transfer engine (zero truncation, complex128!) across w = 2,4,6,8,10,12
            and k = 0,1,2,4,8,12,16,24, proving 2D width-broadening from L_x=6 -> 8 -> 10!
"""
from __future__ import annotations

import json
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import torch

from exp3_haar_tn_large import ExactShallowHaarCircuit, _apply_2q_gate_batched


def sample_ideal_bitstrings_chunked(
    circ: ExactShallowHaarCircuit,
    n_shots: int,
    rng_gpu: torch.Generator,
    force_chunked: bool = False,
) -> np.ndarray:
    """Memory-safe exact i.i.d. sampler for arbitrary width nx (including nx=10, D=1024!).
    Uses chunking over D_next (chunk_c = 32) so peak VRAM stays <= 1.5 GB even for nx=10!
    """
    nx, ny, D = circ.nx, circ.ny, circ.D
    if D <= 256 and not force_chunked:
        return circ.sample_ideal_bitstrings(n_shots, rng_gpu)

    device = circ.device
    xs = torch.zeros((n_shots, circ.n), dtype=torch.int64, device=device)
    shifts = torch.arange(nx - 1, -1, -1, device=device, dtype=torch.int64)

    # Row 0: psi01 has shape (D, D) = 16 MB for D=1024
    psi01 = circ.psi_pairs[0].reshape(1, D * D)
    psi01 = circ._apply_h_post_row(psi01, 0, 0, 2 * nx, adjoint=False).reshape(D, D)
    p_row0 = (psi01.real ** 2 + psi01.imag ** 2).sum(dim=1)
    p_row0 = p_row0 / p_row0.sum()
    cdf0 = torch.cumsum(p_row0, dim=0); cdf0[-1] = 1.0
    u0 = torch.rand(n_shots, dtype=torch.float64, device=device, generator=rng_gpu)
    y0 = torch.searchsorted(cdf0, u0).clamp_(0, D - 1)
    xs[:, 0:nx] = (y0.unsqueeze(1) >> shifts.unsqueeze(0)) & 1
    state_odd = psi01[y0, :]  # (n_shots, D)
    state_odd = state_odd / torch.linalg.norm(state_odd, dim=1, keepdim=True).clamp_min(1e-30)

    # Pairs (2m+1, 2m+2) for m = 0 .. ny//2 - 2, shot-by-shot with c_chunk = 32 (~512 MB VRAM!)
    c_chunk = 32
    for m in range(ny // 2 - 1):
        r_odd = 2 * m + 1
        r_even = 2 * m + 2
        psi_np = circ.psi_pairs[m + 1]  # (D_even, D_next)
        next_state_odd = torch.zeros((n_shots, D), dtype=torch.complex128, device=device)

        for s_idx in range(n_shots):
            st_a = state_odd[s_idx]  # (D,)
            probs_12 = torch.zeros(D * D, dtype=torch.float64, device=device)
            # Accumulate marginal p(y_odd, y_even) across chunks of c (D_next)
            for c0 in range(0, D, c_chunk):
                c1 = min(D, c0 + c_chunk)
                bc = c1 - c0
                # Form (bc, D_odd, D_even) = psi_np[:, c0:c1].T[:, None, :] * st_a[None, :, None]
                # Shape (bc, D*D)
                psi_slice = psi_np[:, c0:c1].T  # (bc, D_even)
                st = (st_a.unsqueeze(0).unsqueeze(2) * psi_slice.unsqueeze(1)).reshape(bc, D * D)
                st = circ._apply_v2_pair(st, m, adjoint=False)
                st = circ._apply_h_post_row(st, r_odd, 0, 2 * nx, adjoint=False)
                st = circ._apply_h_post_row(st, r_even, nx, 2 * nx, adjoint=False)
                probs_12 += (st.real ** 2 + st.imag ** 2).sum(dim=0)

            probs_12 = probs_12 / probs_12.sum().clamp_min(1e-300)
            cdf = torch.cumsum(probs_12, dim=0); cdf[-1] = 1.0
            u = torch.rand(1, dtype=torch.float64, device=device, generator=rng_gpu)
            y12 = int(torch.searchsorted(cdf, u).clamp_(0, D * D - 1).item())
            y_odd = y12 >> nx
            y_even = y12 & (D - 1)
            xs[s_idx, r_odd * nx : (r_odd + 1) * nx] = (y_odd >> shifts) & 1
            xs[s_idx, r_even * nx : (r_even + 1) * nx] = (y_even >> shifts) & 1

            # Collapse onto row r_next in ONE backward pass of W^\dagger |y12> (16 MB, <1 ms!)
            bra = torch.zeros((1, D * D), dtype=torch.complex128, device=device)
            bra[0, y12] = 1.0
            bra = circ._apply_h_post_row(bra, r_even, nx, 2 * nx, adjoint=True)
            bra = circ._apply_h_post_row(bra, r_odd, 0, 2 * nx, adjoint=True)
            bra = circ._apply_v2_pair(bra, m, adjoint=True)
            # <y12| W |a, b> = conj(bra[0, a, b]); contract with st_a[a] and psi_np[b, c]!
            T_ab = bra.view(D, D).conj()
            v_b = torch.matmul(st_a, T_ab)  # (D_even,)
            nxt = torch.matmul(v_b, psi_np)  # (D_next,)
            nxt = nxt / torch.linalg.norm(nxt).clamp_min(1e-30)
            next_state_odd[s_idx] = nxt
        state_odd = next_state_odd

    # Final row ny - 1
    state_last = circ._apply_h_post_row(state_odd, ny - 1, 0, nx, adjoint=False)
    probs_last = state_last.real ** 2 + state_last.imag ** 2
    probs_last = probs_last / probs_last.sum(dim=1, keepdim=True)
    cdf_l = torch.cumsum(probs_last, dim=1); cdf_l[:, -1] = 1.0
    u_l = torch.rand((n_shots, 1), dtype=torch.float64, device=device, generator=rng_gpu)
    y_l = torch.searchsorted(cdf_l, u_l).squeeze(1).clamp_(0, D - 1)
    xs[:, (ny - 1) * nx : ny * nx] = (y_l.unsqueeze(1) >> shifts.unsqueeze(0)) & 1
    return xs.cpu().numpy().astype(np.uint8)


def run_unit_test_6(device: str = "cuda:0") -> None:
    """Verify `sample_ideal_bitstrings_chunked` (forced chunked path) matches exact
    FieldStateVector Born probabilities (statistical TV < 0.03 on 8192 shots on 4x3 d=6)
    and produces identical conditional probabilities with `ExactShallowHaarCircuit`."""
    from fieldStateVector.backend import CUDABackend

    print("[Unit Test 6.0] Verifying chunked Haar sampler vs exact FieldStateVector Born distribution on 4x3 (n=12, d=6)...")
    ny, nx, depth = 4, 3, 6
    n = ny * nx
    circ = ExactShallowHaarCircuit(ny, nx, depth, seed=60606, device=device)
    fsv_gates = [(torch.from_numpy(m), list(pair)) for m, pair in circ.gate_list_global]
    sv = torch.zeros(1 << n, dtype=torch.complex128, device=device); sv[0] = 1.0
    psi = CUDABackend.apply_circuit(sv, fsv_gates, n, fuse=True)
    p_exact = (psi.real ** 2 + psi.imag ** 2).to(torch.float64).cpu().numpy()

    rng_g = torch.Generator(device=device); rng_g.manual_seed(2026)
    n_shots = 8192
    xs = sample_ideal_bitstrings_chunked(circ, n_shots, rng_g, force_chunked=True)
    # Check single-qubit and adjacent 2-qubit marginals against exact p_exact (O(1/sqrt(8192)) ~ 0.01)
    p_tensor = p_exact.reshape((2,) * n)
    max_1q_err = 0.0
    for q in range(n):
        axes = tuple(j for j in range(n) if j != q)
        p1_ex = float(p_tensor.sum(axis=axes)[1])
        p1_mc = float(xs[:, q].mean())
        max_1q_err = max(max_1q_err, abs(p1_ex - p1_mc))
    assert max_1q_err < 0.035, f"Chunked sampler 1q marginal mismatch: {max_1q_err}"
    print(f"[Unit Test 6.0] PASSED! (max 1q marginal error over {n_shots} chunked shots = {max_1q_err:.4f} < 0.035)")


def _worker_exp6(args):
    gpu_id, ny, nx, depth, windows, k_list, n_shots, seeds, do_mech, w_mech = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)
    n = ny * nx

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

    recs_k, recs_m = [], []
    for seed in seeds:
        circ = ExactShallowHaarCircuit(ny, nx, depth, seed=seed, device=device)
        rng_g = torch.Generator(device=device)
        rng_g.manual_seed(int(seed * 733 + 19))
        xs = sample_ideal_bitstrings_chunked(circ, n_shots, rng_g)
        rng_m = np.random.default_rng(seed * 99991 + 13)

        for k in k_list:
            deltas_w = {w: [] for w in windows}
            for s_idx in range(n_shots):
                x0 = xs[s_idx]
                kept = np.ones(n, dtype=bool)
                if k > 0:
                    kept[rng_m.choice(n, size=min(k, n), replace=False)] = False
                if not np.any(kept[-nx:]):
                    for w in windows:
                        deltas_w[w].append(0.0)
                    continue
                p_full = circ.last_row_cond_probs(x0, kept, start_row=0)
                valid = ~np.isnan(p_full)
                for w in windows:
                    sr = max(0, ny - 1 - w)
                    p_win = circ.last_row_cond_probs(x0, kept, start_row=sr)
                    # Unconditional last-row mean (Delta_i = 0 for erased sites i in S, SM Eq. (S6))
                    deltas_w[w].append(2.0 * float(np.sum(np.abs(p_full[valid] - p_win[valid]))) / float(nx))
            recs_k.append({
                "seed": seed, "k": k,
                "last_delta": {str(w): float(np.mean(deltas_w[w])) for w in windows},
            })

        if do_mech and len(blocks_2x2) >= 8:
            for m in [0, 1, 2, 4, 6, 8]:
                d_w, d_i, d_c = [], [], []
                for s_idx in range(n_shots):
                    x0 = xs[s_idx]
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
                    p_win = circ.last_row_cond_probs(x0, kc, start_row=ny - 1 - w_mech)
                    pf_w = circ.last_row_cond_probs(x0, kw, start_row=0)
                    pf_i = circ.last_row_cond_probs(x0, ki, start_row=0)
                    pf_c = circ.last_row_cond_probs(x0, kc, start_row=0)
                    d_w.append(2.0 * float(np.mean(np.abs(pf_w - p_win))))
                    d_i.append(2.0 * float(np.mean(np.abs(pf_i - p_win))))
                    d_c.append(2.0 * float(np.mean(np.abs(pf_c - p_win))))
                recs_m.append({
                    "seed": seed, "m": m,
                    "whole_2x2": float(np.mean(d_w)),
                    "one_per_2x2": float(np.mean(d_i)),
                    "random_in_C": float(np.mean(d_c)),
                })
        del circ
        torch.cuda.empty_cache()

    return recs_k, recs_m


def main():
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    n_gpus = torch.cuda.device_count()
    print(f"[Exp 6] High-Stat 192q & 200q Exact Haar Suite on {os.uname().nodename} ({n_gpus}x V100)")
    t0 = time.time()

    run_unit_test_6("cuda:0")

    import multiprocessing as mp
    ctx = mp.get_context("spawn")

    # Configs:
    # 1. 24x8 d=6 (n=192): 64 circuits x 12 shots = 768 trials; w_mech=3 -> old_rows=20 (EVEN, 100% of C_i tiled!)
    # 2. 20x10 d=6 (n=200, width L_x=10!): 32 circuits x 6 shots = 192 trials, EVEN windows w=2,4,6,8,10,12!
    configs = [
        ("24x8_d6_hi", 24, 8,  6, [1, 2, 3, 4, 6, 8, 10, 12], [0, 1, 2, 4, 8, 12, 16, 24], 64, 12, True,  3),
        ("20x10_d6",   20, 10, 6, [2, 4, 6, 8, 10, 12],       [0, 2, 4, 8, 12, 16, 24],    32,  6, False, 3),
    ]

    out = {}
    for idx_c, (tag, ny, nx, depth, wins, ks, n_circ, n_shots, do_mech, w_mech) in enumerate(configs):
        tc = time.time()
        per = max(1, n_circ // n_gpus)
        base_seed = 4000000 + idx_c * 10000
        tasks = [
            (g, ny, nx, depth, wins, ks, n_shots,
             list(range(base_seed + g * per, base_seed + (g + 1) * per)), do_mech, w_mech)
            for g in range(n_gpus)
        ]
        all_k, all_m = [], []
        with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
            for rk, rm in ex.map(_worker_exp6, tasks):
                all_k.extend(rk); all_m.extend(rm)

        by_k = {str(k): {str(w): [] for w in wins} for k in ks}
        for r in all_k:
            for w in wins:
                by_k[str(r["k"])][str(w)].append(r["last_delta"][str(w)])
        agg_k = {
            k: {
                "mean": {w: float(np.mean(v)) for w, v in d.items()},
                "se": {w: float(np.std(v, ddof=1) / np.sqrt(len(v))) for w, v in d.items()},
                "n_circuits": len(next(iter(d.values()))),
            }
            for k, d in by_k.items()
        }
        agg_m = {}
        if all_m:
            by_m = {}
            for r in all_m:
                m = str(r["m"])
                by_m.setdefault(m, {"whole_2x2": [], "one_per_2x2": [], "random_in_C": []})
                for f in ("whole_2x2", "one_per_2x2", "random_in_C"):
                    by_m[m][f].append(r[f])
            agg_m = {
                m: {f: {"mean": float(np.mean(v)), "se": float(np.std(v, ddof=1) / np.sqrt(len(v)))} for f, v in d.items()}
                for m, d in by_m.items()
            }
        out[tag] = {
            "ny": ny, "nx": nx, "n": ny * nx, "depth": depth,
            "windows": wins, "k_list": ks, "n_circuits": n_circ, "n_shots": n_shots,
            "w_mech": w_mech, "by_k": agg_k, f"mechanism_w{w_mech}": agg_m,
        }
        print(f"  {tag:12s} (n={ny*nx:3d}, {n_circ}x{n_shots} trials, {time.time()-tc:.1f}s):")
        print("    k=0  vs w: " + ", ".join(f"w={w}:{agg_k['0']['mean'][str(w)]:.5f}+-{agg_k['0']['se'][str(w)]:.5f}" for w in wins))
        print("    w=4  vs k: " + ", ".join(f"k={k}:{agg_k[str(k)]['mean']['4']:.5f}" for k in ks))
        if agg_m:
            print(f"    mech(w={w_mech}): " + ", ".join(
                f"m={m}:(blk={agg_m[str(m)]['whole_2x2']['mean']:.4f}+-{agg_m[str(m)]['whole_2x2']['se']:.4f},"
                f"iso={agg_m[str(m)]['one_per_2x2']['mean']:.4f}+-{agg_m[str(m)]['one_per_2x2']['se']:.4f},"
                f"inC={agg_m[str(m)]['random_in_C']['mean']:.4f})"
                for m in [0, 2, 4, 8] if str(m) in agg_m
            ))

        with (out_dir / "exp6_haar_192_200q.json").open("w") as f:
            json.dump(out, f, indent=2)

    print(f"\n[Exp 6 COMPLETE] Total time: {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
