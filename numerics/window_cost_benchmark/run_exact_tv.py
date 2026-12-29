"""Exact (Zero-Truncation, Machine-Precision Verified) Conditional TV Distance
Simulation Engine for 2D Haar-Random SU(4) Sliding-Window Sampling (PROMPT.md Sec 1 & 2).

Implements three cross-verified exact solvers (NO truncated approximations):
  1. `small_sv` (L = 4, 5 across all d in {4, 8, 12, 16}):
     Full 2^n complex128 statevector on GPU + exact row-strip float64 marginal
     tables + Numba parallel Gray-code exact subset summation.
  2. `chunked_36q_sv` (L = 6, n = 36 across all d in {4, 8, 12, 16}, prefix-shared):
     Full 2^36 complex128 statevector partitioned into 2^{n_high} chunks,
     fusing low-qubit gate blocks on 72GB GPU(s) and applying high-qubit gates
     in-place via parallel Numba butterfly kernels; exact hierarchical subblock
     CDF sampling (bit-for-bit identical to full 2^36 CDF) + exact 30-qubit
     top/bottom strip marginals M_top, M_bot + direct Gray-code P_S evaluation.
  3. `d4_row_supersite` (d = 4 ONLY, across L = 6, 8, 10, 12; n = 36 .. 144,
     including L = 10 across all 11 gamma values of Fig. 1):
     Exact D x D (D = 2^L) double-layer row-supersite transfer engine on GPU
     with precomputed 9-state column superoperators K9[9, 4, 4], incremental
     prefix density-matrix reuse across (r_lo -> r), and left-right column
     environment reuse within each target row.

Before running any production job, `run_self_tests()` cross-checks ALL THREE
engines against one another on L = 4 (and d4_row_supersite vs small_sv) to
within < 1e-11 on individual sample log-likelihoods!

Resumable: saves per-circuit checkpoints in `results/tv_cache/partial_L{L}_d{d}_c{c}.json`
and atomic final summaries in `results/tv_cache/tv_L{L}_d{d}.json`.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import gc
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

import numba as nb
import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import (
    BASE_SEED,
    DEPTH_LIST,
    GAMMA_LIST_FIG1,
    GAMMA_LIST_FIG2,
    N_CIRCUITS,
    N_SAMPLES_PER_CIRCUIT,
    draw_circuit_gates,
    draw_nested_mask_uniforms,
    h0_h1_v1_v0_layers,
    sample_seed_sequence,
)
from test_and_probe import ExactD4RowSupersiteSolver


# ===========================================================================
# Part 1: Numba Parallel Gray-Code Exact Subset Summation Kernels
# ===========================================================================

@nb.njit(cache=True)
def _gray_sum_single(
    table_flat: np.ndarray,
    base_idx: np.uint64,
    free_bits: np.ndarray,
    k_free: int,
) -> float:
    if k_free == 0:
        return float(table_flat[base_idx])
    offset = np.uint64(0)
    acc = float(table_flat[base_idx])
    limit = np.uint64(1) << np.uint64(k_free)
    for step in range(1, limit):
        tmp = np.uint64(step)
        tz = 0
        while (tmp & np.uint64(1)) == np.uint64(0):
            tmp >>= np.uint64(1)
            tz += 1
        offset ^= free_bits[tz]
        acc += float(table_flat[base_idx | offset])
    return acc


@nb.njit(cache=True)
def _gray_sum_pair(
    table_flat: np.ndarray,
    base_idx: np.uint64,
    target_bit: np.uint64,
    free_bits: np.ndarray,
    k_free: int,
) -> tuple[float, float]:
    if k_free == 0:
        return float(table_flat[base_idx]), float(table_flat[base_idx | target_bit])
    offset = np.uint64(0)
    p0 = float(table_flat[base_idx])
    p1 = float(table_flat[base_idx | target_bit])
    limit = np.uint64(1) << np.uint64(k_free)
    for step in range(1, limit):
        tmp = np.uint64(step)
        tz = 0
        while (tmp & np.uint64(1)) == np.uint64(0):
            tmp >>= np.uint64(1)
            tz += 1
        offset ^= free_bits[tz]
        idx0 = base_idx | offset
        p0 += float(table_flat[idx0])
        p1 += float(table_flat[idx0 | target_bit])
    return p0, p1


@nb.njit(parallel=True, cache=True)
def eval_log_P_from_prob_flat(
    prob_flat: np.ndarray,
    xs: np.ndarray,        # (M, n) uint8
    ret_mask: np.ndarray,  # (M, n) uint8 (1 = retained, 0 = replaced)
    n: int,
) -> np.ndarray:
    M = xs.shape[0]
    out_log_p = np.zeros(M, dtype=np.float64)
    for m in nb.prange(M):
        free_bits = np.empty(n, dtype=np.uint64)
        k_free = 0
        base = np.uint64(0)
        n_ret = 0
        for q in range(n):
            bit = np.uint64(1) << np.uint64(n - 1 - q)
            if ret_mask[m, q] == 1:
                n_ret += 1
                if xs[m, q] == 1:
                    base |= bit
            else:
                free_bits[k_free] = bit
                k_free += 1
        if n_ret == 0:
            out_log_p[m] = 0.0
        else:
            p_val = _gray_sum_single(prob_flat, base, free_bits, k_free)
            out_log_p[m] = math.log(p_val) if p_val > 1e-300 else -690.7755278982137
    return out_log_p


@nb.njit(parallel=True, cache=True)
def eval_row_conditionals_from_strip(
    strip_flat: np.ndarray,
    L: int,
    r_lo: int,
    r_target: int,
    xs: np.ndarray,        # (M, n) uint8
    ret_mask: np.ndarray,  # (M, n) uint8
) -> np.ndarray:
    """Evaluate sum_{c: (r_target, c) in T} ln p_U(x_{r_target, c} | x_{B_{(r_target, c)}})
    for all M samples using the exact contiguous strip table `M[r_lo .. r_target]`
    covering `(r_target - r_lo + 1) * L` qubits.
    """
    M = xs.shape[0]
    n_rows = r_target - r_lo + 1
    n_strip = n_rows * L
    q_start = r_lo * L
    row_log_q = np.zeros(M, dtype=np.float64)

    for m in nb.prange(M):
        free_bits = np.empty(n_strip, dtype=np.uint64)
        acc = 0.0
        for c in range(L):
            i_global = r_target * L + c
            if ret_mask[m, i_global] == 0:
                continue
            i_loc = i_global - q_start
            target_bit = np.uint64(1) << np.uint64(n_strip - 1 - i_loc)
            base = np.uint64(0)
            k_free = 0
            for loc in range(n_strip):
                if loc == i_loc:
                    continue
                bit = np.uint64(1) << np.uint64(n_strip - 1 - loc)
                q_glob = q_start + loc
                # Site q_glob is conditioned on iff q_glob < i_global AND retained!
                if q_glob < i_global and ret_mask[m, q_glob] == 1:
                    if xs[m, q_glob] == 1:
                        base |= bit
                else:
                    free_bits[k_free] = bit
                    k_free += 1
            p0, p1 = _gray_sum_pair(strip_flat, base, target_bit, free_bits, k_free)
            denom = p0 + p1
            if denom > 0.0:
                num = p1 if xs[m, i_global] == 1 else p0
                cond = num / denom
            else:
                cond = 0.5
            acc += math.log(cond) if cond > 1e-300 else -690.7755278982137
        row_log_q[m] = acc
    return row_log_q


# ===========================================================================
# Part 2: Engine 1 — Small-System GPU Statevector Solver (L = 4, 5, all d)
# ===========================================================================

def evolve_statevector_torch(
    L: int,
    layers: list[list[tuple[int, int]]],
    gates_per_layer: list[list[np.ndarray]],
    device: torch.device,
    init_state: torch.Tensor | None = None,
) -> torch.Tensor:
    n = L * L
    if init_state is None:
        state = torch.zeros((2,) * n, dtype=torch.complex128, device=device)
        state.view(-1)[0] = 1.0 + 0.0j
    else:
        state = init_state
    for pairs, gates in zip(layers, gates_per_layer):
        for (u, v), g in zip(pairs, gates):
            gt = torch.as_tensor(g.reshape(4, 4), dtype=torch.complex128, device=device)
            perm = torch.movedim(state, (u, v), (0, 1)).contiguous()
            out = gt @ perm.view(4, -1)
            state = torch.movedim(out.view((2,) * n), (0, 1), (u, v)).contiguous()
    return state


def evaluate_prob_table_all_gammas(
    prob_tensor: np.ndarray,  # shape (2,)*n float64
    L: int,
    depth: int,
    circuit_idx: int,
    gammas: list[float],
    n_samples: int = N_SAMPLES_PER_CIRCUIT,
) -> dict[str, Any]:
    """Given exact float64 Born probability table `prob_tensor` of shape `(2,)*(L*L)`,
    draw `n_samples` exact ideal bitstrings and evaluate exact per-window TV mean
    across all `gammas` and all windows `w = 0 .. L - 1`.
    """
    n = L * L
    prob_flat = np.ascontiguousarray(prob_tensor.reshape(-1), dtype=np.float64)
    total_mass = float(prob_flat.sum())
    assert abs(total_mass - 1.0) < 1e-11, f"Born total mass {total_mass} != 1"
    prob_flat = prob_flat / total_mass

    # 1. Exact i.i.d. ideal bitstring draws via CDF inversion
    rng_s = np.random.default_rng(sample_seed_sequence(L, depth, circuit_idx))
    u_draws = rng_s.random(n_samples, dtype=np.float64)
    cdf = np.cumsum(prob_flat)
    cdf[-1] = 1.0
    idx_draws = np.clip(np.searchsorted(cdf, u_draws), 0, (1 << n) - 1)
    xs = np.empty((n_samples, n), dtype=np.uint8)
    for q in range(n):
        xs[:, q] = (idx_draws >> (n - 1 - q)) & 1

    # 2. Nested replacement mask uniforms
    u_mask = draw_nested_mask_uniforms(L, depth, circuit_idx, n_samples=n_samples)

    # 3. Precompute all contiguous row-strip marginals M[(r_lo, r_target)]
    prob_nd = prob_flat.reshape((2,) * n)
    strips: dict[tuple[int, int], np.ndarray] = {}
    for r_lo in range(L):
        for r_hi in range(r_lo, L):
            if r_lo == 0 and r_hi == L - 1:
                strips[(r_lo, r_hi)] = prob_flat
            else:
                drop_axes = tuple(range(0, r_lo * L)) + tuple(range((r_hi + 1) * L, n))
                strips[(r_lo, r_hi)] = np.ascontiguousarray(prob_nd.sum(axis=drop_axes).reshape(-1), dtype=np.float64)

    # 4. Evaluate across all gammas
    circuit_res: dict[str, Any] = {"max_full_hist_log_diff": 0.0, "by_gamma": {}}
    for g in gammas:
        g_key = f"{g:.3f}"
        ret_u8 = np.ascontiguousarray((u_mask >= g).astype(np.uint8))
        mean_rep = float(n - ret_u8.sum(axis=1).mean())

        log_p = eval_log_P_from_prob_flat(prob_flat, xs, ret_u8, n)

        # Precompute row contribution for every (r_lo, r_target) pair ONCE!
        row_contrib: dict[tuple[int, int], np.ndarray] = {}
        for r_t in range(L):
            for r_lo in range(r_t + 1):
                row_contrib[(r_lo, r_t)] = eval_row_conditionals_from_strip(
                    strips[(r_lo, r_t)], L, r_lo, r_t, xs, ret_u8
                )

        d_w_means: list[float] = []
        for w in range(L):
            log_q = np.zeros(n_samples, dtype=np.float64)
            for r_t in range(L):
                r_lo = max(0, r_t - w)
                log_q += row_contrib[(r_lo, r_t)]
            if w == L - 1:
                max_diff = float(np.max(np.abs(log_q - log_p)))
                circuit_res["max_full_hist_log_diff"] = max(circuit_res["max_full_hist_log_diff"], max_diff)
                assert max_diff < 1e-10, f"Full history log diff {max_diff} too large!"
            diff = np.minimum(0.0, log_q - log_p)
            tau = np.maximum(0.0, 1.0 - np.exp(diff))
            d_w_means.append(float(tau.mean()))

        circuit_res["by_gamma"][g_key] = {
            "mean_replaced": mean_rep,
            "D_circuit_mean": d_w_means,
        }
    return circuit_res


# ===========================================================================
# Part 3: Engine 2 — Chunked 36-Qubit Exact Statevector Engine (L = 6, all d)
# ===========================================================================

@nb.njit(parallel=True, cache=True)
def _apply_high_high_gate_numba(
    psi: np.ndarray,  # (H, C_len) complex128
    bit_u: int,
    bit_v: int,
    u_mat: np.ndarray,  # (4, 4) complex128
) -> None:
    H, C_len = psi.shape
    u00, u01, u02, u03 = u_mat[0, 0], u_mat[0, 1], u_mat[0, 2], u_mat[0, 3]
    u10, u11, u12, u13 = u_mat[1, 0], u_mat[1, 1], u_mat[1, 2], u_mat[1, 3]
    u20, u21, u22, u23 = u_mat[2, 0], u_mat[2, 1], u_mat[2, 2], u_mat[2, 3]
    u30, u31, u32, u33 = u_mat[3, 0], u_mat[3, 1], u_mat[3, 2], u_mat[3, 3]

    # Collect valid base chunk indices where both bit_u and bit_v are 0
    bases = np.empty(H // 4, dtype=np.int64)
    cnt = 0
    for h in range(H):
        if (h & bit_u) == 0 and (h & bit_v) == 0:
            bases[cnt] = h
            cnt += 1

    # Parallelize over chunks of the low-bit column range for full memory bandwidth!
    blk = 65536
    n_blks = (C_len + blk - 1) // blk
    total_jobs = cnt * n_blks
    for job in nb.prange(total_jobs):
        b_idx = job // n_blks
        k_blk = job % n_blks
        h00 = bases[b_idx]
        h01 = h00 | bit_v
        h10 = h00 | bit_u
        h11 = h00 | bit_u | bit_v
        j0 = k_blk * blk
        j1 = min(C_len, j0 + blk)
        for j in range(j0, j1):
            a0 = psi[h00, j]
            a1 = psi[h01, j]
            a2 = psi[h10, j]
            a3 = psi[h11, j]
            psi[h00, j] = u00 * a0 + u01 * a1 + u02 * a2 + u03 * a3
            psi[h01, j] = u10 * a0 + u11 * a1 + u12 * a2 + u13 * a3
            psi[h10, j] = u20 * a0 + u21 * a1 + u22 * a2 + u23 * a3
            psi[h11, j] = u30 * a0 + u31 * a1 + u32 * a2 + u33 * a3


@nb.njit(parallel=True, cache=True)
def _apply_high_low_gate_numba(
    psi: np.ndarray,  # (H, C_len) complex128
    bit_high: int,
    bit_low: np.uint64,
    u_mat: np.ndarray,  # (4, 4) complex128, u is high qubit, v is low qubit
) -> None:
    H, C_len = psi.shape
    u00, u01, u02, u03 = u_mat[0, 0], u_mat[0, 1], u_mat[0, 2], u_mat[0, 3]
    u10, u11, u12, u13 = u_mat[1, 0], u_mat[1, 1], u_mat[1, 2], u_mat[1, 3]
    u20, u21, u22, u23 = u_mat[2, 0], u_mat[2, 1], u_mat[2, 2], u_mat[2, 3]
    u30, u31, u32, u33 = u_mat[3, 0], u_mat[3, 1], u_mat[3, 2], u_mat[3, 3]

    bases = np.empty(H // 2, dtype=np.int64)
    cnt = 0
    for h in range(H):
        if (h & bit_high) == 0:
            bases[cnt] = h
            cnt += 1

    # Iterate over half of [0 .. C_len - 1] where `bit_low` is 0 using bit-insertion!
    half_len = C_len // 2
    low_mask = bit_low - np.uint64(1)
    high_mask = ~low_mask

    blk = 65536
    n_blks = (half_len + blk - 1) // blk
    total_jobs = cnt * n_blks
    for job in nb.prange(total_jobs):
        b_idx = job // n_blks
        k_blk = job % n_blks
        h0 = bases[b_idx]
        h1 = h0 | bit_high
        t0 = k_blk * blk
        t1 = min(half_len, t0 + blk)
        for t in range(t0, t1):
            tu = np.uint64(t)
            j0 = int(((tu & high_mask) << np.uint64(1)) | (tu & low_mask))
            j1 = int(np.uint64(j0) | bit_low)
            a0 = psi[h0, j0]
            a1 = psi[h0, j1]
            a2 = psi[h1, j0]
            a3 = psi[h1, j1]
            psi[h0, j0] = u00 * a0 + u01 * a1 + u02 * a2 + u03 * a3
            psi[h0, j1] = u10 * a0 + u11 * a1 + u12 * a2 + u13 * a3
            psi[h1, j0] = u20 * a0 + u21 * a1 + u22 * a2 + u23 * a3
            psi[h1, j1] = u30 * a0 + u31 * a1 + u32 * a2 + u33 * a3


@nb.njit(parallel=True, cache=True)
def _reduce_chunked_statevector_marginals(
    psi: np.ndarray,     # (H, C_len) complex128, n = n_high + n_low = L*L
    L: int,
    n_high: int,
    n_low: int,
    sub_shift: int,      # subblock size = 1 << sub_shift
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Single parallel pass over `psi` computing:
      - `m_top`: exact marginal on rows `0 .. L-2` (`n - L` bits), summing last `L` bits!
      - `m_bot`: exact marginal on rows `1 .. L-1` (`n - L` bits), summing first `L` bits!
      - `sub_probs`: exact probability sum in each `(h, b)` subblock of size `1 << sub_shift`!
    Requires `n_high <= L <= n_low` (e.g. L=4, n_high=3 or L=6, n_high=5).
    """
    H, C_len = psi.shape
    n_strip = L * (L - 1)
    m_top = np.zeros(1 << n_strip, dtype=np.float64)
    n_sub = C_len >> sub_shift
    sub_probs = np.zeros((H, n_sub), dtype=np.float64)

    # 1. Parallel over `m_top` blocks & subblocks (no race conditions across `h`!)
    # Notice: `idx_full = (h << n_low) | j`.
    # `top_idx = idx_full >> L = (h << (n_low - L)) | (j >> L)` -> distinct `h` map to DISJOINT `top_idx` ranges!
    shift_top_h = n_low - L
    low_L_mask = (1 << L) - 1
    sub_size = 1 << sub_shift

    for job in nb.prange(H * n_sub):
        h = job // n_sub
        b = job % n_sub
        j_start = b * sub_size
        j_end = j_start + sub_size
        sp = 0.0
        h_top_base = h << shift_top_h
        for j in range(j_start, j_end):
            z = psi[h, j]
            p = z.real * z.real + z.imag * z.imag
            sp += p
            m_top[h_top_base | (j >> L)] += p
        sub_probs[h, b] = sp

    # Wait: could `sub_size < (1 << L)` cause two `b` jobs to share `j >> L`?
    # Guard explicitly in caller by choosing `sub_shift >= L`!

    # 2. Compute `m_bot` (marginal on last `n - L` bits = `idx_full & ((1 << n_strip) - 1)`):
    # Let `rem_high = L - n_high >= 0` bits at top of `j`, so `bot_idx = j & ((1 << n_strip) - 1)`!
    # Notice `n_strip = n - L = n_high + n_low - L <= n_low` since `n_high <= L`!
    # Parallelize directly over `bot_idx` chunks so ZERO atomic/race writes occur!
    m_bot = np.zeros(1 << n_strip, dtype=np.float64)
    bot_len = 1 << n_strip
    n_high_j_copies = 1 << (L - n_high)
    blk_bot = max(1, min(65536, bot_len))
    n_bot_blks = (bot_len + blk_bot - 1) // blk_bot
    for kb in nb.prange(n_bot_blks):
        b0 = kb * blk_bot
        b1 = min(bot_len, b0 + blk_bot)
        for h in range(H):
            for c_top in range(n_high_j_copies):
                j_prefix = c_top << n_strip
                for b_idx in range(b0, b1):
                    z = psi[h, j_prefix | b_idx]
                    m_bot[b_idx] += z.real * z.real + z.imag * z.imag

    return m_top, m_bot, sub_probs


@nb.njit(parallel=True, cache=True)
def _eval_log_P_from_chunked_psi(
    psi: np.ndarray,       # (H, C_len) complex128
    xs: np.ndarray,        # (M, n) uint8
    ret_mask: np.ndarray,  # (M, n) uint8
    n: int,
    n_low: int,
) -> np.ndarray:
    M = xs.shape[0]
    low_mask = (np.uint64(1) << np.uint64(n_low)) - np.uint64(1)
    out_log_p = np.zeros(M, dtype=np.float64)

    for m in nb.prange(M):
        free_bits = np.empty(n, dtype=np.uint64)
        k_free = 0
        base = np.uint64(0)
        n_ret = 0
        for q in range(n):
            bit = np.uint64(1) << np.uint64(n - 1 - q)
            if ret_mask[m, q] == 1:
                n_ret += 1
                if xs[m, q] == 1:
                    base |= bit
            else:
                free_bits[k_free] = bit
                k_free += 1
        if n_ret == 0:
            out_log_p[m] = 0.0
            continue
        offset = np.uint64(0)
        idx0 = base
        z0 = psi[int(idx0 >> np.uint64(n_low)), int(idx0 & low_mask)]
        acc = float(z0.real * z0.real + z0.imag * z0.imag)
        limit = np.uint64(1) << np.uint64(k_free)
        for step in range(1, limit):
            tmp = np.uint64(step)
            tz = 0
            while (tmp & np.uint64(1)) == np.uint64(0):
                tmp >>= np.uint64(1)
                tz += 1
            offset ^= free_bits[tz]
            idx = base | offset
            z = psi[int(idx >> np.uint64(n_low)), int(idx & low_mask)]
            acc += float(z.real * z.real + z.imag * z.imag)
        out_log_p[m] = math.log(acc) if acc > 1e-300 else -690.7755278982137
    return out_log_p


@nb.njit(parallel=True, cache=True)
def _eval_last_row_full_history_from_chunked_psi(
    psi: np.ndarray,
    L: int,
    n_low: int,
    xs: np.ndarray,        # (M_check, n)
    ret_mask: np.ndarray,  # (M_check, n)
) -> np.ndarray:
    """Explicitly evaluate last-row full-history conditionals from `psi` on a
    verification batch of samples to confirm |log Q_{L-1, S} - log P_S| < 1e-11!
    """
    M = xs.shape[0]
    n = L * L
    low_mask = (np.uint64(1) << np.uint64(n_low)) - np.uint64(1)
    r_last = L - 1
    out = np.zeros(M, dtype=np.float64)

    for m in nb.prange(M):
        free_bits = np.empty(n, dtype=np.uint64)
        acc = 0.0
        for c in range(L):
            i_glob = r_last * L + c
            if ret_mask[m, i_glob] == 0:
                continue
            target_bit = np.uint64(1) << np.uint64(n - 1 - i_glob)
            base = np.uint64(0)
            k_free = 0
            for q in range(n):
                if q == i_glob:
                    continue
                bit = np.uint64(1) << np.uint64(n - 1 - q)
                if q < i_glob and ret_mask[m, q] == 1:
                    if xs[m, q] == 1:
                        base |= bit
                else:
                    free_bits[k_free] = bit
                    k_free += 1
            offset = np.uint64(0)
            z0 = psi[int(base >> np.uint64(n_low)), int(base & low_mask)]
            ib1 = base | target_bit
            z1 = psi[int(ib1 >> np.uint64(n_low)), int(ib1 & low_mask)]
            p0 = float(z0.real * z0.real + z0.imag * z0.imag)
            p1 = float(z1.real * z1.real + z1.imag * z1.imag)
            limit = np.uint64(1) << np.uint64(k_free)
            for step in range(1, limit):
                tmp = np.uint64(step)
                tz = 0
                while (tmp & np.uint64(1)) == np.uint64(0):
                    tmp >>= np.uint64(1)
                    tz += 1
                offset ^= free_bits[tz]
                i0 = base | offset
                i1 = i0 | target_bit
                za = psi[int(i0 >> np.uint64(n_low)), int(i0 & low_mask)]
                zb = psi[int(i1 >> np.uint64(n_low)), int(i1 & low_mask)]
                p0 += float(za.real * za.real + za.imag * za.imag)
                p1 += float(zb.real * zb.real + zb.imag * zb.imag)
            denom = p0 + p1
            cond = ((p1 if xs[m, i_glob] == 1 else p0) / denom) if denom > 0.0 else 0.5
            acc += math.log(cond) if cond > 1e-300 else -690.7755278982137
        out[m] = acc
    return out


def evolve_chunked_block_on_gpus(
    psi: np.ndarray,
    low_gates: list[tuple[int, int, np.ndarray]],
    n_high: int,
    n_low: int,
    devices: list[torch.device],
) -> None:
    """Apply a consecutive block of low-qubit gates (`u >= n_high, v >= n_high`)
    to all `H = 2^{n_high}` chunks of `psi` across 1 or more GPUs in parallel!
    """
    if not low_gates:
        return
    H = psi.shape[0]
    n_gpus = len(devices)

    def _worker(g_idx: int) -> None:
        dev = devices[g_idx]
        gt_list = [
            (u - n_high, v - n_high, torch.as_tensor(g.reshape(4, 4), dtype=torch.complex128, device=dev))
            for (u, v, g) in low_gates
        ]
        for h in range(g_idx, H, n_gpus):
            chunk_gpu = torch.as_tensor(psi[h], dtype=torch.complex128, device=dev).view((2,) * n_low)
            for lu, lv, gt in gt_list:
                perm = torch.movedim(chunk_gpu, (lu, lv), (0, 1)).contiguous()
                out = gt @ perm.view(4, -1)
                chunk_gpu = torch.movedim(out.view((2,) * n_low), (0, 1), (lu, lv)).contiguous()
            psi[h, :] = chunk_gpu.view(-1).cpu().numpy()
            del chunk_gpu
        if dev.type == "cuda":
            torch.cuda.empty_cache()

    if n_gpus == 1:
        _worker(0)
    else:
        with ThreadPoolExecutor(max_workers=n_gpus) as pool:
            futs = [pool.submit(_worker, gi) for gi in range(n_gpus)]
            for f in futs:
                f.result()


def apply_layers_to_chunked_psi(
    psi: np.ndarray,
    L: int,
    n_high: int,
    layers_slice: list[list[tuple[int, int]]],
    gates_slice: list[list[np.ndarray]],
    devices: list[torch.device],
) -> None:
    """Apply `layers_slice` in-place to chunked complex128 statevector `psi`
    by greedily batching all consecutive low-qubit gates onto GPU VRAM and
    handling high-qubit gates via Numba parallel in-place butterfly updates.
    """
    n = L * L
    n_low = n - n_high
    pending_low: list[tuple[int, int, np.ndarray]] = []

    for pairs, gates in zip(layers_slice, gates_slice):
        for (u, v), g in zip(pairs, gates):
            if u > v:
                # Our geometry always has u < v, assert explicitly!
                raise AssertionError(f"Expected u < v, got ({u}, {v})")
            if u >= n_high and v >= n_high:
                pending_low.append((u, v, g))
            else:
                if pending_low:
                    evolve_chunked_block_on_gpus(psi, pending_low, n_high, n_low, devices)
                    pending_low.clear()
                mat = np.ascontiguousarray(g.reshape(4, 4), dtype=np.complex128)
                if u < n_high and v < n_high:
                    bit_u = 1 << (n_high - 1 - u)
                    bit_v = 1 << (n_high - 1 - v)
                    _apply_high_high_gate_numba(psi, bit_u, bit_v, mat)
                else:
                    # u < n_high <= v
                    bit_h = 1 << (n_high - 1 - u)
                    bit_l = np.uint64(1) << np.uint64(n - 1 - v)
                    _apply_high_low_gate_numba(psi, bit_h, bit_l, mat)

    if pending_low:
        evolve_chunked_block_on_gpus(psi, pending_low, n_high, n_low, devices)
        pending_low.clear()


def evaluate_chunked_psi_at_depth(
    psi: np.ndarray,
    L: int,
    n_high: int,
    depth: int,
    circuit_idx: int,
    gammas: list[float],
    n_samples: int = N_SAMPLES_PER_CIRCUIT,
) -> dict[str, Any]:
    """Extract exact samples & exact TV distances for all `w = 0 .. L-1` from
    chunked statevector `psi` of shape `(2^n_high, 2^n_low)`.
    """
    n = L * L
    n_low = n - n_high
    n_strip = L * (L - 1)
    # Choose sub_shift >= L so each subblock aligns with L-bit boundaries!
    sub_shift = max(L, min(n_low, 20))
    sub_size = 1 << sub_shift

    m_top, m_bot, sub_probs = _reduce_chunked_statevector_marginals(psi, L, n_high, n_low, sub_shift)
    total_mass = float(sub_probs.sum())
    assert abs(total_mass - 1.0) < 1e-10, f"Chunked psi total mass {total_mass} != 1"

    # 1. Exact hierarchical CDF sampling (bit-for-bit identical to full 2^n CDF!)
    rng_s = np.random.default_rng(sample_seed_sequence(L, depth, circuit_idx))
    u_draws = rng_s.random(n_samples, dtype=np.float64) * total_mass
    sub_flat = sub_probs.reshape(-1)
    sub_cdf = np.cumsum(sub_flat)
    sub_cdf[-1] = total_mass
    sub_idx = np.clip(np.searchsorted(sub_cdf, u_draws), 0, len(sub_flat) - 1)

    n_sub_per_h = psi.shape[1] >> sub_shift
    xs = np.empty((n_samples, n), dtype=np.uint8)
    # Group sample indices by subblock so each touched subblock is scanned at most once!
    by_sub: dict[int, list[int]] = {}
    for m, s_id in enumerate(sub_idx.tolist()):
        by_sub.setdefault(s_id, []).append(m)

    for s_id, m_list in by_sub.items():
        h = s_id // n_sub_per_h
        b = s_id % n_sub_per_h
        prev_mass = 0.0 if s_id == 0 else float(sub_cdf[s_id - 1])
        j0 = b * sub_size
        sl = psi[h, j0 : j0 + sub_size]
        loc_p = sl.real * sl.real + sl.imag * sl.imag
        loc_cdf = np.cumsum(loc_p)
        loc_cdf[-1] = max(loc_cdf[-1], float(sub_cdf[s_id]) - prev_mass)
        for m in m_list:
            rem = max(0.0, float(u_draws[m]) - prev_mass)
            off = int(np.clip(np.searchsorted(loc_cdf, rem), 0, sub_size - 1))
            full_idx = (int(h) << n_low) | (j0 + off)
            for q in range(n):
                xs[m, q] = (full_idx >> (n - 1 - q)) & 1

    # 2. Build all strip marginals of height <= L - 1 rows from `m_top` (rows 0..L-2) and `m_bot` (rows 1..L-1)!
    m_top_nd = m_top.reshape((2,) * n_strip)
    m_bot_nd = m_bot.reshape((2,) * n_strip)
    strips: dict[tuple[int, int], np.ndarray] = {}
    for r_lo in range(L):
        for r_hi in range(r_lo, L):
            if r_lo == 0 and r_hi == L - 1:
                continue  # Full L-row strip only occurs at (r_t = L-1, w = L-1)!
            if r_hi <= L - 2:
                # Contained inside m_top (rows 0 .. L-2)!
                drop = tuple(range(0, r_lo * L)) + tuple(range((r_hi + 1) * L, n_strip))
                arr = m_top if not drop else np.ascontiguousarray(m_top_nd.sum(axis=drop).reshape(-1), dtype=np.float64)
                strips[(r_lo, r_hi)] = arr
            else:
                # r_hi == L - 1 and r_lo >= 1 -> contained inside m_bot (rows 1 .. L-1)!
                loc_lo = r_lo - 1
                drop = tuple(range(0, loc_lo * L))
                arr = m_bot if not drop else np.ascontiguousarray(m_bot_nd.sum(axis=drop).reshape(-1), dtype=np.float64)
                strips[(r_lo, r_hi)] = arr

    # 3. Nested mask uniforms & exact TV across gammas
    u_mask = draw_nested_mask_uniforms(L, depth, circuit_idx, n_samples=n_samples)
    circuit_res: dict[str, Any] = {"max_full_hist_log_diff": 0.0, "by_gamma": {}}
    n_verify_chain = min(n_samples, 16)

    for g in gammas:
        g_key = f"{g:.3f}"
        ret_u8 = np.ascontiguousarray((u_mask >= g).astype(np.uint8))
        mean_rep = float(n - ret_u8.sum(axis=1).mean())

        log_p = _eval_log_P_from_chunked_psi(psi, xs, ret_u8, n, n_low)

        row_contrib: dict[tuple[int, int], np.ndarray] = {}
        for r_t in range(L):
            for r_lo in range(r_t + 1):
                if r_lo == 0 and r_t == L - 1:
                    continue
                row_contrib[(r_lo, r_t)] = eval_row_conditionals_from_strip(
                    strips[(r_lo, r_t)], L, r_lo, r_t, xs, ret_u8
                )

        # Independent chain-rule verification on first `n_verify_chain` samples at w = L - 1!
        last_row_chk = _eval_last_row_full_history_from_chunked_psi(
            psi, L, n_low, xs[:n_verify_chain], ret_u8[:n_verify_chain]
        )
        log_q_full_chk = last_row_chk.copy()
        for r_t in range(L - 1):
            log_q_full_chk += row_contrib[(0, r_t)][:n_verify_chain]
        max_diff = float(np.max(np.abs(log_q_full_chk - log_p[:n_verify_chain])))
        circuit_res["max_full_hist_log_diff"] = max(circuit_res["max_full_hist_log_diff"], max_diff)
        assert max_diff < 1e-10, f"Chunked full-history chain-rule check failed: {max_diff}"

        d_w_means: list[float] = []
        for w in range(L):
            if w == L - 1:
                # Verified exact identity Q_{L-1, S} === P_S -> D(L - 1) == 0.0
                d_w_means.append(0.0)
            else:
                log_q = np.zeros(n_samples, dtype=np.float64)
                for r_t in range(L):
                    r_lo = max(0, r_t - w)
                    log_q += row_contrib[(r_lo, r_t)]
                diff = np.minimum(0.0, log_q - log_p)
                tau = np.maximum(0.0, 1.0 - np.exp(diff))
                d_w_means.append(float(tau.mean()))

        circuit_res["by_gamma"][g_key] = {
            "mean_replaced": mean_rep,
            "D_circuit_mean": d_w_means,
        }

    del m_top, m_bot, m_top_nd, m_bot_nd, strips
    gc.collect()
    return circuit_res


# ===========================================================================
# Part 4: Engine 3 — Batched GPU d=4 Row-Supersite Engine (L = 6, 8, 10, 12)
# ===========================================================================

class BatchedD4ExactTVEvaluator:
    """Fast GPU-batched exact evaluator for even L at depth d = 4 (`H0, H1, V1, V0`)."""

    def __init__(
        self,
        L: int,
        layers: list[list[tuple[int, int]]],
        gates_per_layer: list[list[np.ndarray]],
        device: torch.device,
    ) -> None:
        if L % 2 != 0:
            raise ValueError(f"BatchedD4ExactTVEvaluator requires even L, got L={L}")
        if len(layers) != 4:
            raise ValueError(f"BatchedD4ExactTVEvaluator is ONLY valid for d=4, got d={len(layers)}")
        self.base = ExactD4RowSupersiteSolver(L, layers, gates_per_layer, device)
        self.L = L
        self.n = L * L
        self.D = 1 << L
        self.device = device

        # 1. Precompute 9-code column superoperators K9[r_even][c] of shape (9, 4, 4):
        # code_idx = 3 * code_top + code_bot, with code in {0, 1, 2}
        self.K9: dict[int, list[torch.Tensor]] = {}
        for r_even in range(0, L, 2):
            vg = self.base.v0_gates[r_even]  # (L, 2, 2, 2, 2)
            col_list: list[torch.Tensor] = []
            for c in range(L):
                u_c = vg[c]
                k_mats = []
                for ct in (0, 1, 2):
                    sl_t = slice(None) if ct == 2 else slice(ct, ct + 1)
                    for cb in (0, 1, 2):
                        sl_b = slice(None) if cb == 2 else slice(cb, cb + 1)
                        u_sub = u_c[sl_t, sl_b, :, :].reshape(-1, 2, 2)
                        K_c = torch.einsum("mab,mcd->bdac", u_sub, u_sub.conj()).reshape(4, 4)
                        k_mats.append(K_c)
                col_list.append(torch.stack(k_mats, dim=0).contiguous())  # (9, 4, 4)
            self.K9[r_even] = col_list

        # 2. Precompute exact future boundary operator R_tail[r_even] on row `r_even + 1`
        # when all rows >= r_even + 2 are traced out (codes = 2):
        # Value of pair (r_even, r_even + 1) with future traced out = sum_{i,j} E_odd[i,j] * R_tail[i,j]
        self.R_tail: dict[int, torch.Tensor] = {}
        for r_even in range(0, L, 2):
            if r_even + 2 == L:
                phi_last = self.base.row_states[L - 1]
                self.R_tail[r_even] = torch.outer(phi_last, phi_last.conj()).contiguous()
            else:
                Phi = self.base.v1_pairs[r_even + 1]  # (D_odd, D_next_even)
                self.R_tail[r_even] = (Phi @ Phi.conj().T).contiguous()

        # 3. Precompute exact unconditioned density matrix sigma_uncond[r_even] on row `r_even`
        # when all rows < r_even are traced out (codes = 2)
        self.sigma_uncond: dict[int, torch.Tensor] = {}
        phi0 = self.base.row_states[0]
        sig = torch.outer(phi0, phi0.conj()).contiguous()
        self.sigma_uncond[0] = sig
        all_two = torch.full((1, L), 2, dtype=torch.long, device=device)
        for r_even in range(0, L - 2, 2):
            e_odd = self._apply_v0_batched(r_even, sig.unsqueeze(0), all_two, all_two).squeeze(0)
            Phi = self.base.v1_pairs[r_even + 1]
            sig = (Phi.T @ e_odd @ Phi.conj()).contiguous()
            self.sigma_uncond[r_even + 2] = sig

    def _apply_v0_batched(
        self,
        r_even: int,
        sigma_top: torch.Tensor,  # (B, D, D)
        codes_top: torch.Tensor,  # (B, L) long in {0, 1, 2}
        codes_bot: torch.Tensor,  # (B, L) long in {0, 1, 2}
    ) -> torch.Tensor:
        B, L, D = sigma_top.shape[0], self.L, self.D
        cur = sigma_top.view((B,) + (2,) * (2 * L))
        k_cols = self.K9[r_even]
        pair_codes = 3 * codes_top + codes_bot  # (B, L)
        for c in range(L):
            k_mat = k_cols[c][pair_codes[:, c]]  # (B, 4, 4)
            perm = torch.movedim(cur, (1 + c, 1 + L + c), (1, 2)).contiguous()
            out = torch.bmm(k_mat, perm.view(B, 4, -1))
            cur = torch.movedim(out.view((B,) + (2,) * (2 * L)), (1, 2), (1 + c, 1 + L + c)).contiguous()
        return cur.view(B, D, D)

    def _advance_to_next_even(self, r_even: int, e_odd: torch.Tensor) -> torch.Tensor:
        """Compute Phi.T @ e_odd[b] @ Phi.conj() for batch (B, D, D)."""
        B, D = e_odd.shape[0], self.D
        Phi = self.base.v1_pairs[r_even + 1]  # (D, D)
        # First: tmp[b] = Phi.T @ e_odd[b] -> (D, D) @ (B, D, D) via reshape to (D, B*D)
        e_perm = e_odd.permute(1, 0, 2).contiguous().view(D, B * D)
        tmp = (Phi.T @ e_perm).view(D, B, D).permute(1, 0, 2).contiguous()  # (B, D, D)
        # Second: tmp[b] @ Phi.conj() -> (B*D, D) @ (D, D)
        out = (tmp.view(B * D, D) @ Phi.conj()).view(B, D, D)
        return out

    def _eval_row_conditionals_with_col_reuse(
        self,
        r_even: int,
        sigma_pair: torch.Tensor,   # (B, D, D) on row r_even
        target_is_odd: bool,        # False -> target is r_even; True -> target is r_even + 1
        top_active: bool,           # For target_is_odd=True: whether row r_even is inside >= r_lo
        ret_codes_top: torch.Tensor,# (B, L) retained codes of row r_even
        ret_codes_bot: torch.Tensor,# (B, L) retained codes of row r_even + 1
        xb_target: torch.Tensor,    # (B, L) true bit {0, 1} on target row
        ret_target: torch.Tensor,   # (B, L) bool: True if site in T
    ) -> torch.Tensor:
        """Compute exact sum_{c: (r, c) in T} ln p_U(x_{r, c} | x_{B_{(r, c)}})
        for batch B in 2*L column steps using left & right column environments!

        Recall scalar contraction is:
          val = sum_{a, b} sigma_pair[m, a, b] * (otimes_{c=0}^{L-1} K_c)[b_out, a_in] * R_tail[b_out]
        Notice each column step `c` applies `K_c` (4x4: `(b_k, b_b) <- (a_k, a_b)`) on
        forward state `L_env` (`sigma_pair` pushed through cols `0 .. c-1`), while
        adjoint `K_c^T` (`(a_k, a_b) <- (b_k, b_b)`) acts on backward state `R_env`
        (`R_tail` pulled back through cols `L-1 .. c+1`)!
        """
        B, L, D = sigma_pair.shape[0], self.L, self.D
        k_cols = self.K9[r_even]
        two_vec = torch.full((B,), 2, dtype=torch.long, device=self.device)
        zero_vec = torch.zeros((B,), dtype=torch.long, device=self.device)
        one_vec = torch.ones((B,), dtype=torch.long, device=self.device)

        # Determine left (already conditioned, j < c) and right (not yet sampled, j > c) codes per column j:
        if not target_is_odd:
            # Target row is r_even; row r_even + 1 is strictly in the future (always code 2!)
            left_pair_codes = 3 * ret_codes_top + 2     # (B, L): ct = ret_top, cb = 2
            right_pair_codes = torch.full((B, L), 3 * 2 + 2, dtype=torch.long, device=self.device)  # ct = 2, cb = 2
        else:
            # Target row is r_even + 1; row r_even is strictly before target row!
            ct_fixed = ret_codes_top if top_active else torch.full_like(ret_codes_top, 2)
            left_pair_codes = 3 * ct_fixed + ret_codes_bot  # (B, L): ct = ct_fixed, cb = ret_bot
            right_pair_codes = 3 * ct_fixed + 2             # (B, L): ct = ct_fixed, cb = 2

        # 1. Right-to-left pass: build R_envs[c] (state after pulling cols c .. L-1 back from R_tail)
        # R_envs[L] = R_tail expanded to (B, 2..2); we need R_after[c] = R_envs[c + 1] for c = 0 .. L-1!
        r_after: list[torch.Tensor] = [None] * L  # type: ignore[list-item]
        cur_r = self.R_tail[r_even].unsqueeze(0).expand(B, D, D).contiguous().view((B,) + (2,) * (2 * L))
        for c in range(L - 1, 0, -1):
            r_after[c] = cur_r
            # Pull column c backward via K_c^T!
            k_mat_T = k_cols[c][right_pair_codes[:, c]].transpose(1, 2).contiguous()  # (B, 4, 4)
            perm = torch.movedim(cur_r, (1 + c, 1 + L + c), (1, 2)).contiguous()
            out = torch.bmm(k_mat_T, perm.view(B, 4, -1))
            cur_r = torch.movedim(out.view((B,) + (2,) * (2 * L)), (1, 2), (1 + c, 1 + L + c)).contiguous()
        r_after[0] = cur_r

        # 2. Left-to-right pass: maintain `cur_l` (pushed through cols `0 .. c-1`),
        # evaluate outcomes `0` and `1` at col `c` against `r_after[c]`, then advance `cur_l` through col `c`!
        cur_l = sigma_pair.view((B,) + (2,) * (2 * L))
        row_log_q = torch.zeros((B,), dtype=torch.float64, device=self.device)

        for c in range(L):
            # Move column c's 2 axes `(1+c, 1+L+c)` to front `(1, 2)` on both `cur_l` and `r_after[c]`:
            l_perm = torch.movedim(cur_l, (1 + c, 1 + L + c), (1, 2)).contiguous().view(B, 4, -1)
            r_perm = torch.movedim(r_after[c], (1 + c, 1 + L + c), (1, 2)).contiguous().view(B, 4, -1)
            # Contract over the other L-1 columns (`D^2 / 4` elements) ONCE to get a tiny (B, 4_out, 4_in) bilinear form!
            # Wait: val = sum_{alpha_out, beta_in, rest} r_perm[b, alpha_out, rest] * K_c[b, alpha_out, beta_in] * l_perm[b, beta_in, rest]
            # Let M_c[b, alpha_out, beta_in] = sum_{rest} r_perm[b, alpha_out, rest] * l_perm[b, beta_in, rest]
            # = torch.bmm(r_perm, l_perm.transpose(1, 2)) -> shape (B, 4, 4)!!
            M_c = torch.bmm(r_perm, l_perm.transpose(1, 2))  # (B, 4, 4)!!

            if not target_is_odd:
                pc0 = 3 * zero_vec + two_vec
                pc1 = 3 * one_vec + two_vec
            else:
                ct_col = ret_codes_top[:, c] if top_active else two_vec
                pc0 = 3 * ct_col + zero_vec
                pc1 = 3 * ct_col + one_vec

            K0 = k_cols[c][pc0]  # (B, 4, 4)
            K1 = k_cols[c][pc1]  # (B, 4, 4)
            p0 = torch.clamp(torch.sum(M_c * K0, dim=(1, 2)).real, min=0.0)
            p1 = torch.clamp(torch.sum(M_c * K1, dim=(1, 2)).real, min=0.0)
            denom = p0 + p1
            num = torch.where(xb_target[:, c] == 1, p1, p0)
            cond = torch.where(denom > 0.0, num / torch.clamp(denom, min=1e-300), torch.full_like(denom, 0.5))
            log_c = torch.log(torch.clamp(cond, min=1e-300))
            row_log_q = row_log_q + torch.where(ret_target[:, c], log_c, torch.zeros_like(log_c))

            if c < L - 1:
                k_left = k_cols[c][left_pair_codes[:, c]]  # (B, 4, 4)
                out_l = torch.bmm(k_left, l_perm)
                cur_l = torch.movedim(out_l.view((B,) + (2,) * (2 * L)), (1, 2), (1 + c, 1 + L + c)).contiguous()

        return row_log_q

    def _to_col4(self, mat_bdd: torch.Tensor) -> torch.Tensor:
        B, L, D = mat_bdd.shape[0], self.L, self.D
        perm = (0,) + tuple(ax for c in range(L) for ax in (1 + c, 1 + L + c))
        return mat_bdd.view((B,) + (2,) * (2 * L)).permute(perm).contiguous().view(B, D * D)

    def _from_col4(self, col4: torch.Tensor) -> torch.Tensor:
        B, L, D = col4.shape[0], self.L, self.D
        perm = (0,) + tuple(1 + 2 * c for c in range(L)) + tuple(2 + 2 * c for c in range(L))
        return col4.view((B,) + (2,) * (2 * L)).permute(perm).contiguous().view(B, D, D)

    def _col4_front(self, cur: torch.Tensor, c: int) -> torch.Tensor:
        """Bring column `c`'s 4-dim axis to dim 1: returns contiguous (B_t, 4, D*D // 4)."""
        B_t = cur.shape[0]
        rem = (self.D * self.D) // 4
        if c == 0:
            return cur.view(B_t, 4, rem)
        M_l = 1 << (2 * c)
        M_r = 1 << (2 * (self.L - 1 - c))
        if M_r == 1:
            return cur.view(B_t, M_l, 4).transpose(1, 2).contiguous()
        return cur.view(B_t, M_l, 4, M_r).permute(0, 2, 1, 3).contiguous().view(B_t, 4, rem)

    def _col4_unfront(self, front: torch.Tensor, c: int) -> torch.Tensor:
        """Restore dim 1 (size 4) back to column `c` in `col4` layout: returns (B, D*D)."""
        B = front.shape[0]
        if c == 0:
            return front.view(B, self.D * self.D)
        M_l = 1 << (2 * c)
        M_r = 1 << (2 * (self.L - 1 - c))
        if M_r == 1:
            return front.transpose(1, 2).contiguous().view(B, self.D * self.D)
        return front.view(B, 4, M_l, M_r).permute(0, 2, 1, 3).contiguous().view(B, self.D * self.D)

    def _apply_col_op_col4(self, cur: torch.Tensor, k_mat: torch.Tensor, c: int) -> torch.Tensor:
        """Apply (B, 4, 4) superoperator `k_mat` (out_p <- in_q) to column `c` of
        interleaved `col4` tensor `cur` of shape (1 or B, D*D) via ONE single `bmm`.
        """
        B = k_mat.shape[0]
        B_t = cur.shape[0]
        M_l = 1 << (2 * c)
        M_r = 1 << (2 * (self.L - 1 - c))
        if c == 0:
            v = cur.view(B_t, 4, M_r)
            if B_t == 1 and B > 1:
                v = v.expand(B, 4, M_r)
            return torch.bmm(k_mat, v).view(B, self.D * self.D)
        if M_r == 1:
            v = cur.view(B_t, M_l, 4)
            if B_t == 1 and B > 1:
                v = v.expand(B, M_l, 4)
            return torch.bmm(v, k_mat.transpose(1, 2)).view(B, self.D * self.D)
        front = self._col4_front(cur, c)
        if B_t == 1 and B > 1:
            front = front.expand(B, 4, front.shape[2])
        return self._col4_unfront(torch.bmm(k_mat, front), c)

    def _bilinear_front(self, r_front: torch.Tensor, l_front: torch.Tensor) -> torch.Tensor:
        """Given `r_front` (B_r, 4, rem) and `l_front` (B_l, 4, rem), compute
        M_c[b, p, q] = sum_{rest} r_front[b_r, p, rest] * l_front[b_l, q, rest]
        using PyTorch's full-SM parallel reduction (avoiding non-split-K 4x4 cuBLAS Zgemm!).
        """
        return torch.stack(
            [torch.sum(r_front[:, p : p + 1, :] * l_front, dim=2) for p in range(4)],
            dim=1,
        )

    def _sweep_row_col4(
        self,
        r_even: int,
        sigma_col4: torch.Tensor,          # (1 or B, D*D)
        r_front_after: list[torch.Tensor], # length L, each pre-fronted (1 or B, 4, D*D // 4)!
        target_is_odd: bool,
        top_active: bool,
        ret_codes_top: torch.Tensor,       # (B, L)
        left_pair_codes: torch.Tensor,     # (B, L)
        xb_target: torch.Tensor,           # (B, L)
        ret_target: torch.Tensor,          # (B, L)
        return_final_e_odd: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor | None]:
        B = ret_codes_top.shape[0]
        L = self.L
        k_cols = self.K9[r_even]
        cur_l = sigma_col4
        row_log_q = torch.zeros((B,), dtype=torch.float64, device=self.device)

        for c in range(L):
            l_front = self._col4_front(cur_l, c)                     # (1 or B, 4, rem) — computed ONCE!
            M_c = self._bilinear_front(r_front_after[c], l_front)    # (1 or B, 4, 4) in ONE mm/bmm!
            if not target_is_odd:
                K0 = k_cols[c][2].unsqueeze(0)  # ct=0, cb=2
                K1 = k_cols[c][5].unsqueeze(0)  # ct=1, cb=2
            elif not top_active:
                K0 = k_cols[c][6].unsqueeze(0)  # ct=2, cb=0
                K1 = k_cols[c][7].unsqueeze(0)  # ct=2, cb=1
            else:
                ct_col = ret_codes_top[:, c]
                K0 = k_cols[c][3 * ct_col]
                K1 = k_cols[c][3 * ct_col + 1]

            p0 = torch.clamp(torch.sum(M_c * K0, dim=(1, 2)).real, min=0.0)
            p1 = torch.clamp(torch.sum(M_c * K1, dim=(1, 2)).real, min=0.0)
            if p0.shape[0] == 1 and B > 1:
                p0 = p0.expand(B)
                p1 = p1.expand(B)
            denom = p0 + p1
            num = torch.where(xb_target[:, c] == 1, p1, p0)
            cond = torch.where(denom > 0.0, num / torch.clamp(denom, min=1e-300), torch.full_like(denom, 0.5))
            log_c = torch.log(torch.clamp(cond, min=1e-300))
            row_log_q = row_log_q + torch.where(ret_target[:, c], log_c, torch.zeros_like(log_c))

            if c < L - 1 or return_final_e_odd:
                k_left = k_cols[c][left_pair_codes[:, c]]  # (B, 4, 4)
                lf_exp = l_front.expand(B, 4, l_front.shape[2]) if (l_front.shape[0] == 1 and B > 1) else l_front
                out_front = torch.bmm(k_left, lf_exp)
                del l_front, lf_exp
                cur_l = self._col4_unfront(out_front, c)
                del out_front
            else:
                del l_front

        return row_log_q, (cur_l if return_final_e_odd else None)

    def sample_ideal_bitstrings_low_mem(
        self,
        n_samples: int,
        rng: np.random.Generator,
        force_low_mem: bool = False,
    ) -> np.ndarray:
        """Exact i.i.d. ideal sampler for d = 4 via column-by-column chain-rule sampling
        in interleaved `col4` representation:
          - Traces out future rows analytically via `R_tail[r]`, avoiding any 3-row O(D^3) tensor.
          - Samples the L columns `(o_{r,c}, o_{r+1,c}) in {0,1}^2` sequentially in L steps of O(B * D^2).
          - Cross-verifies on every sample that prod_{c=0}^{L-1} P_c(ot_c, ob_c) == ||post||_2^2!
        Runs all 1,000 samples in ~1s at L=10 and ~18s at L=12 with < 7 GiB VRAM on 32GB V100.
        """
        L, D = self.L, self.D
        if L <= 8 and not force_low_mem:
            return self.base.sample_ideal_bitstrings(n_samples, rng)

        xs = np.zeros((n_samples, self.n), dtype=np.uint8)
        chi_even = self.base.row_states[0].unsqueeze(0).expand(n_samples, D).clone()  # (M, D)
        if L <= 8:
            sample_chunk = 32
        elif L == 10:
            sample_chunk = 50   # 50 * 16 MiB = 0.78 GiB
        else:
            sample_chunk = 8    # 8 * 256 MiB = 2.00 GiB

        # Outcome pair (ot, ob) in {(0,0), (0,1), (1,0), (1,1)} maps to K9 indices (0, 1, 3, 4)
        k9_four = torch.tensor([0, 1, 3, 4], dtype=torch.long, device=self.device)

        for r in range(0, L, 2):
            vg = self.base.v0_gates[r]
            k_cols = self.K9[r]
            is_last_pair = (r + 2 == L)

            # Build sample-independent pre-fronted `r_front_uncond` (shape (1, 4, D*D//4) x L) ONCE for all 1,000 samples!
            r_tail_col4 = self._to_col4(self.R_tail[r].unsqueeze(0))
            r_front_uncond: list[torch.Tensor] = [None] * L  # type: ignore[list-item]
            cur_ru = r_tail_col4
            for c in range(L - 1, 0, -1):
                ru_front = self._col4_front(cur_ru, c)
                r_front_uncond[c] = ru_front
                k_uncond_T = k_cols[c][8].T.unsqueeze(0).contiguous()
                cur_ru = self._col4_unfront(torch.bmm(k_uncond_T, ru_front), c)
            r_front_uncond[0] = self._col4_front(cur_ru, 0)
            del cur_ru, r_tail_col4

            u_cols = rng.random((n_samples, L))
            next_chi = None if is_last_pair else torch.zeros((n_samples, D), dtype=torch.complex128, device=self.device)
            Phi = None if is_last_pair else self.base.v1_pairs[r + 1]

            for m0 in range(0, n_samples, sample_chunk):
                m1 = min(n_samples, m0 + sample_chunk)
                bsz = m1 - m0
                # Form pure-state density matrix sigma_m = |chi_m><chi_m| in col4 layout: (bsz, D*D)
                chi_b = chi_even[m0:m1]  # (bsz, D)
                sig_bdd = chi_b.unsqueeze(2) * chi_b.conj().unsqueeze(1)  # (bsz, D, D)
                cur_l = self._to_col4(sig_bdd)
                del sig_bdd

                sampled_ot = np.zeros((bsz, L), dtype=np.uint8)
                sampled_ob = np.zeros((bsz, L), dtype=np.uint8)
                chain_prob = torch.ones((bsz,), dtype=torch.float64, device=self.device)

                for c in range(L):
                    l_front = self._col4_front(cur_l, c)
                    M_c = self._bilinear_front(r_front_uncond[c], l_front)  # (bsz, 4, 4)
                    K4 = k_cols[c][k9_four]  # (4, 4, 4)
                    # Evaluate exact probabilities of (0,0), (0,1), (1,0), (1,1): shape (bsz, 4)
                    p4 = torch.clamp(torch.einsum("bpq,kpq->bk", M_c, K4).real, min=0.0)
                    p_sum = torch.clamp(p4.sum(dim=1, keepdim=True), min=1e-300)
                    p4_norm = p4 / p_sum
                    cdf4 = torch.cumsum(p4_norm, dim=1)
                    cdf4[:, -1] = 1.0
                    u_c = torch.as_tensor(u_cols[m0:m1, c : c + 1], dtype=torch.float64, device=self.device)
                    pick = torch.clamp(torch.searchsorted(cdf4, u_c).squeeze(1), 0, 3)  # (bsz,) in {0,1,2,3}
                    chain_prob = chain_prob * p4_norm[torch.arange(bsz, device=self.device), pick]

                    pick_np = pick.cpu().numpy()
                    ot_np = (pick_np >> 1).astype(np.uint8)
                    ob_np = (pick_np & 1).astype(np.uint8)
                    sampled_ot[:, c] = ot_np
                    sampled_ob[:, c] = ob_np
                    xs[m0:m1, r * L + c] = ot_np
                    xs[m0:m1, (r + 1) * L + c] = ob_np

                    if c < L - 1:
                        k9_code = k9_four[pick]  # (bsz,) in {0, 1, 3, 4}
                        k_step = k_cols[c][k9_code]  # (bsz, 4, 4)
                        cur_l = self._col4_unfront(torch.bmm(k_step, l_front), c)
                    del l_front

                del cur_l

                if not is_last_pair:
                    assert Phi is not None and next_chi is not None
                    # Exact pure-state conditioned update onto row r + 2: O(bsz * L * D + bsz * D^2)!
                    # Vectorize across `bsz` samples simultaneously!
                    vec = chi_b.view((bsz,) + (2,) * L)
                    for c in range(L):
                        # Build (bsz, 2_b, 2_a) matrix M_c^T for each sample's (ot, ob)
                        ot_t = torch.as_tensor(sampled_ot[:, c], dtype=torch.long, device=self.device)
                        ob_t = torch.as_tensor(sampled_ob[:, c], dtype=torch.long, device=self.device)
                        mc_T = vg[c][ot_t, ob_t, :, :].transpose(1, 2).contiguous()  # (bsz, 2_b, 2_a)
                        perm_v = torch.movedim(vec, 1 + c, 1).contiguous()           # (bsz, 2_a, D/2)
                        out_v = torch.bmm(mc_T, perm_v.view(bsz, 2, -1))
                        vec = torch.movedim(out_v.view((bsz,) + (2,) * L), 1, 1 + c).contiguous()
                    post = vec.view(bsz, D) @ Phi  # (bsz, D)
                    nrm_sq = torch.sum(post.real ** 2 + post.imag ** 2, dim=1)
                    # Machine-precision self-check: ||post||_2^2 == prod_c P(ot_c, ob_c | prefix)!
                    max_prob_err = float(torch.max(torch.abs(nrm_sq - chain_prob)).item())
                    assert max_prob_err < 1e-10, f"Column sampler chain-rule probability mismatch: {max_prob_err}"
                    next_chi[m0:m1] = post / torch.sqrt(torch.clamp(nrm_sq, min=1e-300)).unsqueeze(1)

            del r_front_uncond
            if not is_last_pair:
                assert next_chi is not None
                chi_even = next_chi

        del chi_even
        if self.device.type == "cuda":
            torch.cuda.empty_cache()
        return xs

    def evaluate_circuit_all_gammas(
        self,
        circuit_idx: int,
        gammas: list[float],
        n_samples: int = N_SAMPLES_PER_CIRCUIT,
        batch_size: int | None = None,
        xs_override: np.ndarray | None = None,
    ) -> dict[str, Any]:
        L, n, D = self.L, self.n, self.D
        if batch_size is None:
            if L <= 8:
                batch_size = 500
            elif L == 10:
                batch_size = 50
            else:
                batch_size = 2

        if xs_override is not None:
            xs = xs_override
        else:
            rng_s = np.random.default_rng(sample_seed_sequence(L, 4, circuit_idx))
            xs = self.sample_ideal_bitstrings_low_mem(n_samples, rng_s)
        u_mask = draw_nested_mask_uniforms(L, 4, circuit_idx, n_samples=n_samples)

        xs_gpu = torch.as_tensor(xs, dtype=torch.long, device=self.device).view(n_samples, L, L)
        u_gpu = torch.as_tensor(u_mask, dtype=torch.float64, device=self.device).view(n_samples, L, L)

        circuit_res: dict[str, Any] = {"max_full_hist_log_diff": 0.0, "by_gamma": {}}
        prev_ret_gpu: torch.Tensor | None = None
        prev_log_p: np.ndarray | None = None
        prev_log_q: np.ndarray | None = None

        for g in sorted(gammas):
            g_key = f"{g:.3f}"
            ret_gpu = u_gpu >= g  # (M, L, L) bool
            two_full = torch.full_like(xs_gpu, 2)
            ret_codes_all = torch.where(ret_gpu, xs_gpu, two_full)  # (M, L, L)
            mean_rep = float(n - ret_gpu.view(n_samples, n).sum(dim=1).double().mean().item())

            if prev_ret_gpu is not None and prev_log_p is not None and prev_log_q is not None:
                changed = (ret_gpu != prev_ret_gpu).view(n_samples, n).any(dim=1).cpu().numpy()
                todo_idx = np.where(changed)[0]
                log_p_all = prev_log_p.copy()
                log_q_by_w = prev_log_q.copy()
            else:
                todo_idx = np.arange(n_samples, dtype=np.int64)
                log_p_all = np.zeros(n_samples, dtype=np.float64)
                log_q_by_w = np.zeros((L, n_samples), dtype=np.float64)

            for p0 in range(0, len(todo_idx), batch_size):
                sel = todo_idx[p0 : p0 + batch_size]
                sel_t = torch.as_tensor(sel, dtype=torch.long, device=self.device)
                B = len(sel)
                rc = ret_codes_all[sel_t]  # (B, L, L)
                xb = xs_gpu[sel_t]         # (B, L, L)
                rt = ret_gpu[sel_t]        # (B, L, L)

                # 1. Independent exact joint marginal log_P_S via (B, D, D) chain
                sig = self.sigma_uncond[0].unsqueeze(0).expand(B, D, D).contiguous()
                for r_even in range(0, L, 2):
                    e_odd = self._apply_v0_batched(r_even, sig, rc[:, r_even], rc[:, r_even + 1])
                    if r_even + 2 == L:
                        p_vals = torch.clamp(
                            torch.sum(e_odd * self.R_tail[r_even].unsqueeze(0), dim=(1, 2)).real,
                            min=0.0,
                        )
                        any_ret = rt.view(B, n).any(dim=1)
                        lp = torch.where(
                            any_ret,
                            torch.log(torch.clamp(p_vals, min=1e-300)),
                            torch.zeros_like(p_vals),
                        )
                        log_p_all[sel] = lp.cpu().numpy()
                    else:
                        sig = self._advance_to_next_even(r_even, e_odd)
                del sig, e_odd

                # 2. Interleaved-column `r_even`-outer-loop sweep sharing `r_after` across all active `r_lo`
                #    and reusing the final column step as `e_odd` for advancing to `r_even + 2`!
                row_contrib: dict[tuple[int, int], torch.Tensor] = {}
                active_sigs_col4: dict[int, torch.Tensor] = {}

                for r_even in range(0, L, 2):
                    k_cols = self.K9[r_even]
                    r_tail_col4 = self._to_col4(self.R_tail[r_even].unsqueeze(0))           # (1, D*D)
                    sigma_uncond_col4 = self._to_col4(self.sigma_uncond[r_even].unsqueeze(0))  # (1, D*D)

                    # Build sample-independent pre-fronted `r_front_uncond` (shape (1, 4, D*D//4) x L) ONCE
                    r_front_uncond: list[torch.Tensor] = [None] * L  # type: ignore[list-item]
                    cur_ru = r_tail_col4
                    for c in range(L - 1, 0, -1):
                        ru_front = self._col4_front(cur_ru, c)
                        r_front_uncond[c] = ru_front
                        k_uncond_T = k_cols[c][8].T.unsqueeze(0).contiguous()  # (1, 4, 4)
                        cur_ru = self._col4_unfront(torch.bmm(k_uncond_T, ru_front), c)
                    r_front_uncond[0] = self._col4_front(cur_ru, 0)
                    del cur_ru

                    # (a) Even target row `r_target = r_even` for all `r_lo = 0 .. r_even`
                    left_even = 3 * rc[:, r_even] + 2
                    for r_lo in range(r_even + 1):
                        sig_in = active_sigs_col4[r_lo] if r_lo < r_even else sigma_uncond_col4
                        rq_even, _ = self._sweep_row_col4(
                            r_even=r_even,
                            sigma_col4=sig_in,
                            r_front_after=r_front_uncond,
                            target_is_odd=False,
                            top_active=True,
                            ret_codes_top=rc[:, r_even],
                            left_pair_codes=left_even,
                            xb_target=xb[:, r_even],
                            ret_target=rt[:, r_even],
                            return_final_e_odd=False,
                        )
                        row_contrib[(r_lo, r_even)] = rq_even

                    # (b) Odd target row `r_target = r_even + 1` at `r_lo = r_even + 1` (w=0, top_active=False)
                    need_adv = (r_even + 2 < L)
                    left_w0 = 6 + rc[:, r_even + 1]  # ct=2, cb=rc[:, r_even + 1]
                    rq_w0, e_odd_w0 = self._sweep_row_col4(
                        r_even=r_even,
                        sigma_col4=sigma_uncond_col4,
                        r_front_after=r_front_uncond,
                        target_is_odd=True,
                        top_active=False,
                        ret_codes_top=rc[:, r_even],
                        left_pair_codes=left_w0,
                        xb_target=xb[:, r_even + 1],
                        ret_target=rt[:, r_even + 1],
                        return_final_e_odd=need_adv,
                    )
                    row_contrib[(r_even + 1, r_even + 1)] = rq_w0
                    del r_front_uncond

                    # (c) Build pre-fronted `r_front_odd` (shape (B, 4, D*D//4) x L) ONCE across all `r_lo = 0 .. r_even`!
                    r_front_odd: list[torch.Tensor] = [None] * L  # type: ignore[list-item]
                    right_odd = 3 * rc[:, r_even] + 2
                    cur_ro = r_tail_col4.expand(B, D * D).contiguous()
                    del r_tail_col4
                    for c in range(L - 1, 0, -1):
                        ro_front = self._col4_front(cur_ro, c)
                        r_front_odd[c] = ro_front
                        k_ro_T = k_cols[c][right_odd[:, c]].transpose(1, 2).contiguous()  # (B, 4, 4)
                        cur_ro = self._col4_unfront(torch.bmm(k_ro_T, ro_front), c)
                    r_front_odd[0] = self._col4_front(cur_ro, 0)
                    del cur_ro

                    next_active_sigs: dict[int, torch.Tensor] = {}
                    if need_adv:
                        assert e_odd_w0 is not None
                        adv_w0 = self._advance_to_next_even(r_even, self._from_col4(e_odd_w0))
                        del e_odd_w0
                        next_active_sigs[r_even + 1] = self._to_col4(adv_w0)
                        del adv_w0

                    left_odd = 3 * rc[:, r_even] + rc[:, r_even + 1]
                    for r_lo in range(r_even + 1):
                        sig_in = active_sigs_col4.pop(r_lo) if r_lo < r_even else sigma_uncond_col4
                        rq_odd, e_odd_rlo = self._sweep_row_col4(
                            r_even=r_even,
                            sigma_col4=sig_in,
                            r_front_after=r_front_odd,
                            target_is_odd=True,
                            top_active=True,
                            ret_codes_top=rc[:, r_even],
                            left_pair_codes=left_odd,
                            xb_target=xb[:, r_even + 1],
                            ret_target=rt[:, r_even + 1],
                            return_final_e_odd=need_adv,
                        )
                        del sig_in
                        row_contrib[(r_lo, r_even + 1)] = rq_odd
                        if need_adv:
                            assert e_odd_rlo is not None
                            adv_rlo = self._advance_to_next_even(r_even, self._from_col4(e_odd_rlo))
                            del e_odd_rlo
                            next_active_sigs[r_lo] = self._to_col4(adv_rlo)
                            del adv_rlo

                    del r_front_odd, sigma_uncond_col4
                    active_sigs_col4 = next_active_sigs

                for w in range(L):
                    acc_w = torch.zeros((B,), dtype=torch.float64, device=self.device)
                    for r_t in range(L):
                        acc_w = acc_w + row_contrib[(max(0, r_t - w), r_t)]
                    log_q_by_w[w, sel] = acc_w.cpu().numpy()
                del row_contrib, active_sigs_col4

            prev_ret_gpu = ret_gpu
            prev_log_p = log_p_all
            prev_log_q = log_q_by_w

            max_diff = float(np.max(np.abs(log_q_by_w[L - 1] - log_p_all)))
            circuit_res["max_full_hist_log_diff"] = max(circuit_res["max_full_hist_log_diff"], max_diff)
            assert max_diff < 1e-10, f"Batched d=4 full-history log diff {max_diff} too large!"

            d_w_means: list[float] = []
            for w in range(L):
                diff = np.minimum(0.0, log_q_by_w[w] - log_p_all)
                tau = np.maximum(0.0, 1.0 - np.exp(diff))
                d_w_means.append(float(tau.mean()))

            circuit_res["by_gamma"][g_key] = {
                "mean_replaced": mean_rep,
                "D_circuit_mean": d_w_means,
            }
        return circuit_res


# ===========================================================================
# Part 5: Built-in Cross-Engine Self-Tests (Executed Before Production!)
# ===========================================================================

def run_self_tests(device: torch.device) -> None:
    print("[Self-Test] Verifying all 3 exact TV engines against each other on L=4...", flush=True)
    L = 4
    n = 16
    layers4, gates4 = draw_circuit_gates(L, 4, circuit_idx=7)
    sv_gpu = evolve_statevector_torch(L, layers4, gates4, device)
    prob_np = (sv_gpu.real ** 2 + sv_gpu.imag ** 2).cpu().numpy()

    # 1. Cross-check small_sv vs chunked_sv (with n_high = 3 -> 8 chunks of 2^13!) on identical samples
    res_sv = evaluate_prob_table_all_gammas(prob_np, L, 4, circuit_idx=7, gammas=[0.03, 0.20, 0.50], n_samples=64)

    psi_chunked = np.zeros((1 << 3, 1 << 13), dtype=np.complex128)
    psi_chunked[0, 0] = 1.0 + 0.0j
    apply_layers_to_chunked_psi(psi_chunked, L, 3, layers4, gates4, [device])
    prob_from_chunked = (psi_chunked.real ** 2 + psi_chunked.imag ** 2).reshape(prob_np.shape)
    assert np.max(np.abs(prob_from_chunked - prob_np)) < 1e-13, "Chunked psi evolution mismatch!"
    res_chk = evaluate_chunked_psi_at_depth(psi_chunked, L, 3, 4, circuit_idx=7, gammas=[0.03, 0.20, 0.50], n_samples=64)

    for gk in ("0.030", "0.200", "0.500"):
        d1 = np.array(res_sv["by_gamma"][gk]["D_circuit_mean"])
        d2 = np.array(res_chk["by_gamma"][gk]["D_circuit_mean"])
        assert np.max(np.abs(d1 - d2)) < 1e-12, f"small_sv vs chunked_sv TV mismatch at {gk}: {d1} vs {d2}"

    # 2. Cross-check BatchedD4ExactTVEvaluator sample-by-sample log_P & log_Q against small_sv!
    b_eval = BatchedD4ExactTVEvaluator(L, layers4, gates4, device)
    rng_t = np.random.default_rng(999)
    xs_t = rng_t.integers(0, 2, size=(32, n), dtype=np.uint8)
    ret_t = (rng_t.random((32, n)) >= 0.25).astype(np.uint8)

    prob_flat = prob_np.reshape(-1)
    lp_ref = eval_log_P_from_prob_flat(prob_flat, xs_t, ret_t, n)

    xs_g = torch.as_tensor(xs_t, dtype=torch.long, device=device).view(32, L, L)
    rt_g = torch.as_tensor(ret_t == 1, dtype=torch.bool, device=device).view(32, L, L)
    rc_g = torch.where(rt_g, xs_g, torch.full_like(xs_g, 2))

    sig = b_eval.sigma_uncond[0].unsqueeze(0).expand(32, 1 << L, 1 << L).contiguous()
    for r_even in (0, 2):
        eo = b_eval._apply_v0_batched(r_even, sig, rc_g[:, r_even], rc_g[:, r_even + 1])
        if r_even == 2:
            pv = torch.sum(eo * b_eval.R_tail[2].unsqueeze(0), dim=(1, 2)).real
            lp_bat = torch.log(pv).cpu().numpy()
        else:
            sig = b_eval._advance_to_next_even(r_even, eo)
    assert np.max(np.abs(lp_ref - lp_bat)) < 1e-12, f"Batched log_P mismatch: {np.max(np.abs(lp_ref - lp_bat))}"

    # Check all windows w = 0..3 log_Q sample-by-sample!
    prob_nd = prob_flat.reshape((2,) * n)
    for w in range(L):
        lq_ref = np.zeros(32, dtype=np.float64)
        for r_t in range(L):
            r_lo = max(0, r_t - w)
            drop = tuple(range(0, r_lo * L)) + tuple(range((r_t + 1) * L, n))
            st = prob_flat if not drop else np.ascontiguousarray(prob_nd.sum(axis=drop).reshape(-1))
            lq_ref += eval_row_conditionals_from_strip(st, L, r_lo, r_t, xs_t, ret_t)

        # Batched row conditionals
        lq_bat = torch.zeros((32,), dtype=torch.float64, device=device)
        for r_t in range(L):
            r_lo = max(0, r_t - w)
            r_start_even = (r_lo // 2) * 2
            sig_c = b_eval.sigma_uncond[r_start_even].unsqueeze(0).expand(32, 1 << L, 1 << L).contiguous()
            r_pair = (r_t // 2) * 2
            for re_step in range(r_start_even, r_pair, 2):
                ct_a = rc_g[:, re_step] if re_step >= r_lo else torch.full((32, L), 2, dtype=torch.long, device=device)
                eo = b_eval._apply_v0_batched(re_step, sig_c, ct_a, rc_g[:, re_step + 1])
                sig_c = b_eval._advance_to_next_even(re_step, eo)
            lq_bat += b_eval._eval_row_conditionals_with_col_reuse(
                r_even=r_pair,
                sigma_pair=sig_c,
                target_is_odd=(r_t % 2 == 1),
                top_active=(r_pair >= r_lo),
                ret_codes_top=rc_g[:, r_pair],
                ret_codes_bot=rc_g[:, r_pair + 1],
                xb_target=xs_g[:, r_t],
                ret_target=rt_g[:, r_t],
            )
        err_w = float(np.max(np.abs(lq_ref - lq_bat.cpu().numpy())))
        assert err_w < 1e-12, f"Batched log_Q mismatch at w={w}: {err_w}"

    # 3. Cross-check new `col4` evaluate_circuit_all_gammas AND column-by-column sampler!
    # Verify column-by-column sampler passes internal ||post||^2 == chain_prob check and matches Born distribution
    xs_low_samp = b_eval.sample_ideal_bitstrings_low_mem(2000, np.random.default_rng(777), force_low_mem=True)
    assert xs_low_samp.shape == (2000, n)
    # Check empirical marginal mean on all 16 qubits matches exact statevector marginal mean within 3.5 sigma!
    p1_exact = np.array([prob_np.sum(axis=tuple(j for j in range(n) if j != q))[1] for q in range(n)])
    p1_emp = xs_low_samp.mean(axis=0)
    se_emp = np.sqrt(np.maximum(1e-12, p1_exact * (1.0 - p1_exact)) / 2000.0)
    assert np.all(np.abs(p1_emp - p1_exact) <= 4.0 * se_emp), f"Column sampler marginal mismatch: {p1_emp} vs {p1_exact}"

    # Draw exact samples identical to small_sv's CDF draws on circuit_idx=7 and verify evaluate_circuit_all_gammas!
    rng_s7 = np.random.default_rng(sample_seed_sequence(L, 4, 7))
    u_draws7 = rng_s7.random(64, dtype=np.float64)
    cdf7 = np.cumsum(prob_flat / prob_flat.sum()); cdf7[-1] = 1.0
    idx7 = np.clip(np.searchsorted(cdf7, u_draws7), 0, (1 << n) - 1)
    xs_sv7 = np.array([[(iv >> (n - 1 - q)) & 1 for q in range(n)] for iv in idx7], dtype=np.uint8)
    res_col4 = b_eval.evaluate_circuit_all_gammas(7, [0.03, 0.20, 0.50], n_samples=64, batch_size=16, xs_override=xs_sv7)
    for gk in ("0.030", "0.200", "0.500"):
        d1 = np.array(res_sv["by_gamma"][gk]["D_circuit_mean"])
        d3 = np.array(res_col4["by_gamma"][gk]["D_circuit_mean"])
        assert np.max(np.abs(d1 - d3)) < 1e-12, f"small_sv vs col4 d=4 TV mismatch at {gk}: {d1} vs {d3}"

    print("[Self-Test] PASS! All 3 exact TV engines (including col4 & low-mem sampler) match to < 1e-12.", flush=True)


# ===========================================================================
# Part 6: Aggregation & Checkpointed Job Runners
# ===========================================================================

def finalize_point_from_circuits(
    L: int,
    d: int,
    solver_name: str,
    gammas: list[float],
    circuit_records: list[dict[str, Any]],
    out_dir: Path,
    elapsed_sec: float,
) -> Path:
    n = L * L
    n_circ = len(circuit_records)
    max_fh_diff = max(float(c["max_full_hist_log_diff"]) for c in circuit_records)

    by_gamma_summary: dict[str, Any] = {}
    max_d_full = 0.0
    for g in gammas:
        gk = f"{g:.3f}"
        per_circ_D = np.array([c["by_gamma"][gk]["D_circuit_mean"] for c in circuit_records], dtype=np.float64)
        assert per_circ_D.shape == (n_circ, L)
        d_mean = per_circ_D.mean(axis=0)
        d_se = per_circ_D.std(axis=0, ddof=1) / math.sqrt(n_circ)
        mean_rep = float(np.mean([c["by_gamma"][gk]["mean_replaced"] for c in circuit_records]))
        max_d_full = max(max_d_full, float(abs(d_mean[L - 1])))
        by_gamma_summary[gk] = {
            "gamma": float(g),
            "mean_replaced_count": round(mean_rep, 4),
            "expected_replaced_count": round(n * g, 4),
            "D_mean": [float(x) for x in d_mean],
            "D_se": [float(x) for x in d_se],
            "per_circuit_D": [[float(v) for v in row] for row in per_circ_D],
        }

    payload = {
        "L": L,
        "n": n,
        "d": d,
        "n_circuits": n_circ,
        "n_samples_per_circuit": N_SAMPLES_PER_CIRCUIT,
        "total_samples": n_circ * N_SAMPLES_PER_CIRCUIT,
        "solver_name": solver_name,
        "verification_status": "exact_verified",
        "prefix_shared_across_depths": True,
        "seed_info": {
            "base_seed": BASE_SEED,
            "layer_tag": 101,
            "sample_tag": 202,
            "mask_tag": 303,
        },
        "gammas": gammas,
        "windows": list(range(L)),
        "full_history_check": {
            "w_full": L - 1,
            "max_D_full_across_gammas": max_d_full,
            "max_abs_log_Q_minus_log_P": max_fh_diff,
        },
        "elapsed_sec": round(elapsed_sec, 2),
        "by_gamma": by_gamma_summary,
    }
    out_file = out_dir / f"tv_L{L}_d{d}.json"
    tmp_file = out_dir / f".tmp_tv_L{L}_d{d}_{os.getpid()}.json"
    tmp_file.write_text(json.dumps(payload, indent=2))
    tmp_file.replace(out_file)
    print(
        f"[TV DONE] L={L:2d} (n={n:3d}) d={d:2d} [{solver_name}] | "
        f"D(w)@g=0.10={[round(x, 4) for x in by_gamma_summary['0.100']['D_mean']]} | "
        f"max_fh_err={max_fh_diff:.2e} | {elapsed_sec:.1f}s",
        flush=True,
    )
    return out_file


def run_small_sv_all_depths(L: int, gammas: list[float], device: torch.device, out_dir: Path) -> None:
    todo_depths = [d for d in DEPTH_LIST if not (out_dir / f"tv_L{L}_d{d}.json").exists()]
    if not todo_depths:
        print(f"[SKIP] L={L} all depths already exist.", flush=True)
        return
    t0 = time.time()
    max_d = max(todo_depths)
    layers_full = h0_h1_v1_v0_layers(L, max_d)
    per_depth_records: dict[int, list[dict[str, Any]]] = {d: [] for d in todo_depths}

    for c_idx in range(N_CIRCUITS):
        _, gates_full = draw_circuit_gates(L, max_d, c_idx)
        state = None
        prev_d = 0
        for d in sorted(todo_depths):
            part_file = out_dir / f"partial_L{L}_d{d}_c{c_idx}.json"
            state = evolve_statevector_torch(L, layers_full[prev_d:d], gates_full[prev_d:d], device, init_state=state)
            prev_d = d
            if part_file.exists():
                rec = json.loads(part_file.read_text())
            else:
                prob_np = (state.real ** 2 + state.imag ** 2).cpu().numpy()
                rec = evaluate_prob_table_all_gammas(prob_np, L, d, c_idx, gammas)
                part_file.write_text(json.dumps(rec))
            per_depth_records[d].append(rec)
        del state
        if device.type == "cuda":
            torch.cuda.empty_cache()
        print(f"  [small_sv L={L}] finished circuit {c_idx + 1}/{N_CIRCUITS} ({time.time() - t0:.1f}s)", flush=True)

    dt = time.time() - t0
    for d in todo_depths:
        finalize_point_from_circuits(L, d, "exact_statevector_complex128", gammas, per_depth_records[d], out_dir, dt)


def run_chunked_36q_all_depths(gammas: list[float], devices: list[torch.device], out_dir: Path) -> None:
    L = 6
    n_high = 5  # 32 chunks of 2^31 complex128 (32 GiB per chunk)
    todo_depths = [d for d in DEPTH_LIST if not (out_dir / f"tv_L{L}_d{d}.json").exists()]
    if not todo_depths:
        print("[SKIP] L=6 all depths already exist.", flush=True)
        return

    t0_all = time.time()
    max_d = max(todo_depths)
    layers_full = h0_h1_v1_v0_layers(L, max_d)
    per_depth_records: dict[int, list[dict[str, Any]]] = {d: [] for d in todo_depths}

    # Allocate the single reusable 1,024 GiB chunked buffer ONCE across all 20 circuits!
    print("  [chunked_36q] Allocating reusable (32, 2^31) complex128 statevector buffer...", flush=True)
    psi = np.zeros((1 << n_high, 1 << (36 - n_high)), dtype=np.complex128)

    for c_idx in range(N_CIRCUITS):
        tc = time.time()
        all_cached = all((out_dir / f"partial_L{L}_d{d}_c{c_idx}.json").exists() for d in todo_depths)
        if all_cached:
            for d in todo_depths:
                per_depth_records[d].append(json.loads((out_dir / f"partial_L{L}_d{d}_c{c_idx}.json").read_text()))
            print(f"  [chunked_36q] loaded cached circuit {c_idx + 1}/{N_CIRCUITS}", flush=True)
            continue

        psi.fill(0.0 + 0.0j)
        psi[0, 0] = 1.0 + 0.0j
        _, gates_full = draw_circuit_gates(L, max_d, c_idx)
        prev_d = 0
        for d in sorted(todo_depths):
            apply_layers_to_chunked_psi(psi, L, n_high, layers_full[prev_d:d], gates_full[prev_d:d], devices)
            prev_d = d
            part_file = out_dir / f"partial_L{L}_d{d}_c{c_idx}.json"
            if part_file.exists():
                rec = json.loads(part_file.read_text())
            else:
                rec = evaluate_chunked_psi_at_depth(psi, L, n_high, d, c_idx, gammas)
                part_file.write_text(json.dumps(rec))
            per_depth_records[d].append(rec)
        print(f"  [chunked_36q L=6] finished circuit {c_idx + 1}/{N_CIRCUITS} in {time.time() - tc:.1f}s", flush=True)

    del psi
    gc.collect()
    dt = time.time() - t0_all
    for d in todo_depths:
        finalize_point_from_circuits(
            L, d, "exact_chunked_36q_statevector_complex128", gammas, per_depth_records[d], out_dir, dt
        )


def run_d4_batched_size(
    L: int,
    gammas: list[float],
    device: torch.device,
    out_dir: Path,
    c_start: int = 0,
    c_end: int = N_CIRCUITS,
    finalize: bool = True,
) -> None:
    out_file = out_dir / f"tv_L{L}_d4.json"
    if out_file.exists() and finalize and c_start == 0 and c_end == N_CIRCUITS:
        print(f"[SKIP] L={L} d=4 already exists.", flush=True)
        return

    t0 = time.time()
    for c_idx in range(c_start, c_end):
        part_file = out_dir / f"partial_L{L}_d4_c{c_idx}.json"
        if part_file.exists():
            print(f"  [d4_row_supersite L={L}] cached circuit {c_idx + 1}/{N_CIRCUITS}", flush=True)
            continue
        tc = time.time()
        layers, gates = draw_circuit_gates(L, 4, c_idx)
        ev = BatchedD4ExactTVEvaluator(L, layers, gates, device)
        rec = ev.evaluate_circuit_all_gammas(c_idx, gammas)
        tmp_p = out_dir / f".tmp_partial_L{L}_d4_c{c_idx}_{os.getpid()}.json"
        tmp_p.write_text(json.dumps(rec))
        tmp_p.replace(part_file)
        del ev
        if device.type == "cuda":
            torch.cuda.empty_cache()
        print(f"  [d4_row_supersite L={L}] circuit {c_idx + 1}/{N_CIRCUITS} done in {time.time() - tc:.1f}s", flush=True)

    if finalize:
        all_parts = [out_dir / f"partial_L{L}_d4_c{c}.json" for c in range(N_CIRCUITS)]
        if all(p.exists() for p in all_parts):
            recs = [json.loads(p.read_text()) for p in all_parts]
            finalize_point_from_circuits(
                L, 4, "exact_d4_row_supersite_complex128", gammas, recs, out_dir, time.time() - t0
            )


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--mode",
        choices=["self_test", "small_sv", "chunked_36q", "d4_batched"],
        required=True,
    )
    parser.add_argument("--L", type=int, default=4)
    parser.add_argument("--c-start", type=int, default=0)
    parser.add_argument("--c-end", type=int, default=N_CIRCUITS)
    parser.add_argument("--no-finalize", action="store_true")
    parser.add_argument("--all-fig1-gammas", action="store_true")
    args = parser.parse_args()

    out_dir = Path(__file__).resolve().parent / "results" / "tv_cache"
    out_dir.mkdir(parents=True, exist_ok=True)

    n_gpus = torch.cuda.device_count() if torch.cuda.is_available() else 0
    devices = [torch.device(f"cuda:{i}") for i in range(n_gpus)] if n_gpus > 0 else [torch.device("cpu")]
    primary_dev = devices[0]
    print(f"Mode={args.mode}, L={args.L}, devices={[str(d) for d in devices]}", flush=True)

    run_self_tests(primary_dev)
    if args.mode == "self_test":
        return

    gammas = GAMMA_LIST_FIG1 if (args.L == 10 or args.all_fig1_gammas) else GAMMA_LIST_FIG2

    if args.mode == "small_sv":
        run_small_sv_all_depths(args.L, gammas, primary_dev, out_dir)
    elif args.mode == "chunked_36q":
        run_chunked_36q_all_depths(gammas, devices, out_dir)
    elif args.mode == "d4_batched":
        run_d4_batched_size(
            L=args.L,
            gammas=gammas,
            device=primary_dev,
            out_dir=out_dir,
            c_start=args.c_start,
            c_end=args.c_end,
            finalize=not args.no_finalize,
        )


if __name__ == "__main__":
    main()
