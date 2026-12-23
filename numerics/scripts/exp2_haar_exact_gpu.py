"""Experiment 2: Exact GPU verification on TRUE Haar-random SU(4) 2D shallow circuits
using FieldStateVector (CUDA complex128 on 8x V100) and exact complex128 Kraus evolution.

Verifies rigorously:
  Unit Test 2.0 : Direct Kraus density-matrix evolution == Cor. 2 / SM Thm. S2 spectral POVM
                  erasure-and-fill decomposition (and cross-check vs FieldDensityMatrix channels).
  Exp 2A        : Cor. 2 / SM Thm. S2 General & Nonunital Readout Channels on 4x4 (d=8) +
                  3x4 (d=6) direct Kraus density-matrix verification across 6 channels:
                  Depolarization, Z-Amplitude Damping, Generalized AD (s=0.8), Tilted AD (theta=pi/3),
                  Pauli X-flip, Pure Z-Dephasing. Applies true eigenbasis rotation V^dagger per circuit
                  for non-diagonal channels (tilted_ad_pi3).
  Exp 2B        : Exact Haar local prediction error Delta_i (unconditional, Delta_i=0 on S) &
                  telescoping TV bound on 4x6 (n=24, d=4,6,8), 5x5 (n=25, d=6), 4x7 (n=28, d=6).
  Exp 2C        : Direct verification of the Single-Site Measurement-Axis Comparison Inequality
                  (Eq. (12) / SM Eq. (S17)) on 4x5 (n=20) Haar circuits: exact ||h||_1, ||T_V h||_1,
                  E_J ||T_{J} h||_1, and exact pair-averaged E_{j1<j2} ||T_{j1,j2} h||_1.
  Exp 2D        : Direct verification of Cor. 3 / SM Prop. S1 (Global Non-Factorizing Product-Basis
                  Observables f_pair and exact tie-zero f_mag = sgn(sum Z_j)) on 4x6 (n=24, d=6)
                  with strictly i.i.d. per-shot masks in the sliding-window sampler!
"""
from __future__ import annotations

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import torch

from fieldStateVector.backend import CUDABackend
from fieldDensityMatrix.channels import (
    amplitude_damping_channel,
    bit_flip_channel,
    depolarizing_channel,
    generalized_amplitude_damping_channel,
    phase_damping_channel,
)
from itertools import combinations
from fq_common import (
    channel_eff_params,
    four_matching_layers,
    haar_unitary,
    rotated_amplitude_damping_kraus,
    six_channel_kraus_factories,
)


# ---------------------------------------------------------------------------
# FieldStateVector Haar 2D circuit simulator (complex128 on V100)
# ---------------------------------------------------------------------------

def evolve_haar_2d_statevector(
    ny: int,
    nx: int,
    depth: int,
    rng: np.random.Generator,
    device: str = "cuda:0",
) -> torch.Tensor:
    """Evolve |0^n> through a depth-d 4-matching Haar-random SU(4) 2D circuit using
    FieldStateVector's CUDABackend (complex128), returning the raw statevector psi (2^n,).
    """
    n = ny * nx
    layers = four_matching_layers(ny, nx, depth)
    gate_list: list[tuple[torch.Tensor, list[int]]] = []
    for pairs in layers:
        for u, v in pairs:
            mat = haar_unitary(4, rng, special=True)
            gate_list.append((torch.from_numpy(mat), [u, v]))
    sv = torch.zeros(1 << n, dtype=torch.complex128, device=device)
    sv[0] = 1.0
    return CUDABackend.apply_circuit(sv, gate_list, n, fuse=True)


def probs_from_statevector(
    psi: torch.Tensor,
    n: int,
    final_rot: np.ndarray | None = None,
) -> torch.Tensor:
    """Compute ideal Born probabilities shape (2,)*n from statevector `psi`,
    optionally applying single-qubit unitary `final_rot` (e.g. V^dagger) to every qubit.
    """
    if final_rot is not None and not np.allclose(final_rot, np.eye(2), atol=1e-12):
        r_t = torch.from_numpy(np.asarray(final_rot, dtype=np.complex128))
        rot_gates = [(r_t, [q]) for q in range(n)]
        psi = CUDABackend.apply_circuit(psi, rot_gates, n, fuse=True)
    probs = (psi.real * psi.real + psi.imag * psi.imag).to(torch.float64)
    probs = probs / probs.sum()
    return probs.view((2,) * n)


def evolve_haar_2d_fsv(
    ny: int,
    nx: int,
    depth: int,
    rng: np.random.Generator,
    device: str = "cuda:0",
    final_rot: np.ndarray | None = None,
) -> torch.Tensor:
    """Evolve |0^n> through a depth-d 4-matching Haar-random SU(4) 2D circuit using
    FieldStateVector's CUDABackend (complex128), returning ideal Born probabilities
    p_U of shape (2,) * n on `device` (float64).

    If `final_rot` (2x2 unitary) is given, applies `final_rot` to every qubit at the end
    (representing measurement in a rotated eigenbasis V^dagger).
    """
    psi = evolve_haar_2d_statevector(ny, nx, depth, rng, device=device)
    return probs_from_statevector(psi, ny * nx, final_rot=final_rot)


def apply_single_qubit_channel_probs(probs: torch.Tensor, gamma_eff: float, q_zero: float) -> torch.Tensor:
    """Apply exact classical post-processing transition matrix
      T = (1 - g) I + g [[q, q], [1-q, 1-q]]
    to every qubit axis of ideal probability tensor `probs` (shape (2,)*n) on GPU.
    """
    if gamma_eff <= 0.0:
        return probs.clone()
    T = torch.tensor(
        [
            [1.0 - gamma_eff + gamma_eff * q_zero, gamma_eff * q_zero],
            [gamma_eff * (1.0 - q_zero), 1.0 - gamma_eff + gamma_eff * (1.0 - q_zero)],
        ],
        dtype=probs.dtype,
        device=probs.device,
    )
    out = probs
    n = probs.ndim
    for axis in range(n):
        # Multiply along `axis`
        out = torch.tensordot(T, out, dims=([1], [axis]))
        out = torch.movedim(out, 0, axis)
    return out


# ---------------------------------------------------------------------------
# Unit Test 2.0: FieldDensityMatrix Kraus evolution == Theorem 2 decomposition
# ---------------------------------------------------------------------------

def run_unit_test_channels(device: str = "cuda:0") -> None:
    """Verify exact equivalence between full Kraus density-matrix evolution (using
    FieldDensityMatrix channel definitions) and Theorem 2's eigenbasis-rotation +
    (gamma_eff, q) erasure-and-fill decomposition on a 3x4 (n=12) Haar 2D circuit.
    """
    print("[Unit Test 2.0] Verifying Theorem 2 spectral decomposition vs exact Kraus evolution (FieldDensityMatrix) on 3x4 Haar circuit...")
    ny, nx, depth = 3, 4, 6
    n = ny * nx
    rng = np.random.default_rng(20261223)

    # Evolve pure state |psi> = U |0^n> using FieldStateVector
    layers = four_matching_layers(ny, nx, depth)
    gate_list = []
    for pairs in layers:
        for u, v in pairs:
            gate_list.append((torch.from_numpy(haar_unitary(4, rng, special=True)), [u, v]))
    sv = torch.zeros(1 << n, dtype=torch.complex128, device=device)
    sv[0] = 1.0
    psi = CUDABackend.apply_circuit(sv, gate_list, n, fuse=True)
    # Build exact density matrix rho = |psi><psi| on GPU (4096 x 4096 complex128 = 256 MB)
    rho0 = torch.outer(psi, psi.conj()).view((2,) * (2 * n))

    def exact_kraus_diag(rho_in: torch.Tensor, kraus_list: list[np.ndarray]) -> np.ndarray:
        """Apply single-qubit channel N^{otimes n} via exact Kraus sum on GPU, return Z-basis diagonal."""
        rho = rho_in.clone()
        ks = [torch.from_numpy(np.asarray(k, dtype=np.complex128)).to(device) for k in kraus_list]
        for q in range(n):
            acc = torch.zeros_like(rho)
            for K in ks:
                # rho' = sum_k K_q rho K_q^dagger
                tmp = torch.tensordot(K, rho, dims=([1], [q]))
                tmp = torch.movedim(tmp, 0, q)
                tmp = torch.tensordot(K.conj(), tmp, dims=([1], [n + q]))
                tmp = torch.movedim(tmp, 0, n + q)
                acc += tmp
            rho = acc
        mat = rho.reshape(1 << n, 1 << n)
        return mat.diagonal().real.cpu().numpy()

    test_channels = {
        "depolarizing(0.2)": [k.numpy() for k in depolarizing_channel(0.2)],
        "amp_damp(0.25)": [k.numpy() for k in amplitude_damping_channel(0.25)],
        "gen_amp_damp(s=0.8,g=0.3)": [k.numpy() for k in generalized_amplitude_damping_channel(0.8, 0.3)],
        "tilted_ad(g=0.3,th=pi/3)": rotated_amplitude_damping_kraus(0.3, math.pi / 3.0),
        "bit_flip(0.15)": [k.numpy() for k in bit_flip_channel(0.15)],
        "phase_damp(0.5)": [k.numpy() for k in phase_damping_channel(0.5)],
    }

    for name, kraus in test_channels.items():
        p_kraus = exact_kraus_diag(rho0, kraus)
        g_eff, q_zero, v_dag = channel_eff_params(kraus)
        # Rotate psi by V^dagger^{otimes n} using FieldStateVector
        rot_t = torch.from_numpy(v_dag)
        rot_gates = [(rot_t, [q]) for q in range(n)]
        psi_rot = CUDABackend.apply_circuit(psi, rot_gates, n, fuse=True)
        p_ideal_rot = (psi_rot.real ** 2 + psi_rot.imag ** 2).to(torch.float64).view((2,) * n)
        p_thm2 = apply_single_qubit_channel_probs(p_ideal_rot, g_eff, q_zero).reshape(-1).cpu().numpy()
        max_diff = float(np.max(np.abs(p_kraus - p_thm2)))
        tv_diff = 0.5 * float(np.sum(np.abs(p_kraus - p_thm2)))
        print(f"  {name:26s} | gamma_eff={g_eff:.4f}, q={q_zero:.4f} | max_diff={max_diff:.2e}, TV_diff={tv_diff:.2e}")
        assert tv_diff < 1e-6, f"Channel mismatch for {name}: {tv_diff}"
        # Also verify exact_mixture_output_tv_against_target_gpu directly against Kraus target P_{U,N}!
        p_kraus_t = torch.from_numpy(p_kraus).to(device=device, dtype=torch.float64).view((2,) * n)
        tv_k = exact_mixture_output_tv_against_target_gpu(p_ideal_rot, p_kraus_t, ny, nx, 1, g_eff, q_zero)
        tv_a = exact_mixture_output_tv_gpu(p_ideal_rot, ny, nx, 1, g_eff, q_zero)
        assert abs(tv_k - tv_a) < 1e-6, f"Mixture TV Kraus vs analytical mismatch for {name}: {tv_k} vs {tv_a}"

    # Verify complex128 six_channel_kraus_factories() match FieldDensityMatrix channels to < 1e-6
    fac128 = six_channel_kraus_factories()
    for name, cname, g in [
        ("depolarizing(0.2)", "depolarizing", 0.2),
        ("amp_damp(0.25)", "amp_damping", 0.25),
        ("gen_amp_damp(s=0.8,g=0.3)", "gen_amp_damping_s08", 0.3),
        ("tilted_ad(g=0.3,th=pi/3)", "tilted_ad_pi3", 0.3),
        ("bit_flip(0.15)", "pauli_x_p", 0.3),
        ("phase_damp(0.5)", "z_dephasing", 0.5),
    ]:
        g1, q1, _ = channel_eff_params(test_channels[name])
        g2, q2, _ = channel_eff_params(fac128[cname](g))
        assert abs(g1 - g2) < 1e-6 and (g2 == 0.0 or abs(q1 - q2) < 1e-6), f"complex128 vs FDM mismatch for {cname}"

    # Also verify exact TV(p_{U,T}, q_{U,T,w}) <= 0.5 * sum_i Delta_i AND Delta_i == ||h||_1 (spin convention)!
    p_ideal = (psi.real ** 2 + psi.imag ** 2).to(torch.float64).view((2,) * n)
    kept_all = np.ones(n, dtype=bool)
    rng_g = torch.Generator(device=device); rng_g.manual_seed(42)
    tv_ex = exact_retained_tv_for_mask_gpu(p_ideal, kept_all, ny, nx, w=1)
    tv_ub_est, _ = exact_delta_mc_histories_gpu(p_ideal, kept_all, ny, nx, [1], 8192, rng_g)[1]
    assert tv_ex <= tv_ub_est + 1e-2, f"Haar TV bound violated: tv_exact={tv_ex} > tv_ub={tv_ub_est}"
    # Verify exact last-site ||h||_1 == exact Delta_i = 2 * E|p1_full - p1_win| at w=1!
    P_h = p_ideal.reshape(1 << nx, 1 << (2 * nx - 1), 2)
    p_bs = P_h.sum(dim=0); p_b = p_bs.sum(dim=1, keepdim=True)
    a_b = torch.where(p_b > 1e-30, (p_bs[:, 0:1] - p_bs[:, 1:2]) / p_b, torch.zeros_like(p_b))
    h_norm = float(torch.abs((1.0 - a_b.T) * P_h[:, :, 0] + (-1.0 - a_b.T) * P_h[:, :, 1]).sum().item())
    p_cb = P_h.sum(dim=2)
    p1_cb = torch.where(p_cb > 1e-30, P_h[:, :, 1] / p_cb, torch.zeros_like(p_cb))
    p1_b = torch.where(p_b[:, 0] > 1e-30, p_bs[:, 1] / p_b[:, 0], torch.zeros_like(p_b[:, 0]))
    delta_last_exact = 2.0 * float((p_cb * torch.abs(p1_cb - p1_b.unsqueeze(0))).sum().item())
    assert abs(h_norm - delta_last_exact) < 1e-12, f"||h||_1 != Delta_i: {h_norm} vs {delta_last_exact}"
    print(f"  Exact TV={tv_ex:.5f} <= TV_ub={tv_ub_est:.5f}; exact ||h||_1={h_norm:.6f} == Delta_last={delta_last_exact:.6f}")

    print("[Unit Test 2.0] PASSED! Exact Kraus evolution matches Theorem 2, TV <= 0.5*sum(Delta_i), and ||h||_1 == Delta_i.")


# ---------------------------------------------------------------------------
# Fast GPU Exact Sliding-Window Sampler Distribution & Delta_i Evaluator
# ---------------------------------------------------------------------------

def exact_retained_tv_for_mask_gpu(
    probs: torch.Tensor,  # shape (2,)*n on GPU
    kept_mask: np.ndarray,  # bool shape (n,)
    ny: int,
    nx: int,
    w: int,
) -> float:
    """Compute EXACT TV(p_{U,T}, q_{U,T,w}) on GPU for a fixed mask T (when |T| <= 20)."""
    n = ny * nx
    T_sites = [i for i in range(n) if kept_mask[i]]
    if not T_sites:
        return 0.0
    S_sites = tuple(i for i in range(n) if not kept_mask[i])
    p_T = probs.sum(dim=S_sites) if S_sites else probs  # shape (2,)*|T|
    m = len(T_sites)
    t_pos = {site: idx for idx, site in enumerate(T_sites)}

    # Build log q_{U,T,w}(x_T) = sum_{i in T} log p_U(x_i | x_{B_i}) directly over all 2^|T| strings!
    q_T = torch.ones_like(p_T)
    for idx_i, site_i in enumerate(T_sites):
        r = site_i // nx
        win_start = max(0, r - w) * nx
        # B_i positions in T_sites
        b_positions = [t_pos[j] for j in T_sites[:idx_i] if j >= win_start]
        keep_axes = b_positions + [idx_i]
        drop_axes = tuple(ax for ax in range(m) if ax not in keep_axes)
        # Marginal p_U(x_{B_i}, x_i)
        marg = p_T.sum(dim=drop_axes, keepdim=True) if drop_axes else p_T
        denom = marg.sum(dim=idx_i, keepdim=True)
        cond = torch.where(denom > 1e-30, marg / denom, torch.full_like(marg, 0.5))
        q_T = q_T * cond
    tv = 0.5 * torch.abs(p_T - q_T).sum().item()
    return float(tv)


def exact_mixture_output_tv_gpu(
    probs: torch.Tensor,  # shape (2,)*n on GPU (n <= 16)
    ny: int,
    nx: int,
    w: int,
    gamma_eff: float,
    q_zero: float,
) -> float:
    """Exact ternary-record mixture TV(P_{U,N}, Q_{U,w}) matching verification.py,
    accelerated on GPU for 4x4 (n=16).
    """
    n = ny * nx
    assert n <= 16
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
            cond = torch.where(denom > 1e-30, joint / denom, torch.full_like(joint, 0.5))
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

    target = apply_single_qubit_channel_probs(probs, gamma_eff, q_zero)
    return float(0.5 * torch.abs(out - target).sum().item())


def exact_delta_mc_histories_gpu(
    probs: torch.Tensor,    # shape (2,)*n on GPU (n up to 28!)
    kept_mask: np.ndarray,  # bool shape (n,)
    ny: int,
    nx: int,
    windows: list[int],
    n_hist: int,
    rng_gpu: torch.Generator,
    rows_to_eval: list[int] | None = None,
) -> dict[int, tuple[float, float]]:
    """Compute local prediction error Delta_i = E_{x ~ p_{U,T}} |E[X_i|X_{B_i},X_{C_i}] - E[X_i|X_{B_i}]|
                                             = 2 * E_{x ~ p_{U,T}} |p_U(1_i|x_{B_i},x_{C_i}) - p_U(1_i|x_{B_i})|
    (spin convention X_i in {-1, +1}, matching paper eq:delta and Eq. (13) ||h||_1)
    using EXACT GPU marginalization of `probs` on `n_hist` i.i.d. exact samples x ~ p_U.

    Key trick: for each row r, FIRST marginalize out all future rows (> r) once,
    and for each (r, w) marginalize out all rows before r - w once!
    Then conditional probabilities for all `n_hist` samples are computed by exact GPU
    indexing/summation over erased bits in S (handling up to n = 28 with ZERO approximation!).
    """
    n = ny * nx
    device = probs.device
    flat = probs.reshape(-1)
    cdf = torch.cumsum(flat, dim=0)
    cdf[-1] = 1.0
    u = torch.rand(n_hist, dtype=torch.float64, device=device, generator=rng_gpu)
    flat_idx = torch.searchsorted(cdf, u).clamp_(0, (1 << n) - 1)

    # Unpack bits: samples[m, q] in {0, 1}, big-endian (q=0 is MSB)
    shifts = torch.arange(n - 1, -1, -1, device=device, dtype=torch.int64)
    samples = ((flat_idx.unsqueeze(1) >> shifts.unsqueeze(0)) & 1)  # shape (n_hist, n)

    if rows_to_eval is None:
        rows_to_eval = list(range(ny))

    # Helper: given a probability tensor `P` over qubits `q_start .. q_end-1`,
    # compute exact p(X_target = 1 | X_cond = samples[:, cond]) for all n_hist samples.
    # Here `erased_in_range` are qubits in [q_start, target) that are NOT in `cond`.
    def cond_prob_1(
        P_sub: torch.Tensor,
        q_start: int,
        target: int,
        cond_qubits: list[int],
        erased_qubits: list[int],
    ) -> torch.Tensor:
        # P_sub covers qubits [q_start .. target] (length = target - q_start + 1)
        # Sum out erased_qubits first!
        if erased_qubits:
            drop = tuple(q - q_start for q in erased_qubits)
            P_kept = P_sub.sum(dim=drop)
        else:
            P_kept = P_sub
        # Remaining axes are cond_qubits + [target], in ascending order!
        n_c = len(cond_qubits)
        P_flat = P_kept.reshape(1 << n_c, 2)
        if n_c == 0:
            p0, p1 = P_flat[0, 0], P_flat[0, 1]
            return torch.full((n_hist,), (p1 / (p0 + p1)).item(), dtype=torch.float64, device=device)
        # Compute flat index into 2^{n_c} for all n_hist samples
        c_bits = samples[:, cond_qubits]  # (n_hist, n_c)
        c_shifts = torch.arange(n_c - 1, -1, -1, device=device, dtype=torch.int64)
        idx = (c_bits << c_shifts.unsqueeze(0)).sum(dim=1)  # (n_hist,)
        pair = P_flat[idx]  # (n_hist, 2)
        denom = pair[:, 0] + pair[:, 1]
        return torch.where(denom > 1e-30, pair[:, 1] / denom, torch.full_like(denom, 0.5))

    sum_delta = {w: 0.0 for w in windows}
    last_delta = {w: 0.0 for w in windows}

    # Precompute suffix-marginalized tensors row by row from bottom up!
    # P_up_to_row[r] = marginal over qubits [0 .. (r+1)*nx - 1]
    P_row = probs
    row_tensors: dict[int, torch.Tensor] = {}
    for r in range(ny - 1, -1, -1):
        if r in rows_to_eval:
            row_tensors[r] = P_row
        if r > 0:
            drop_r = tuple(range(r * nx, (r + 1) * nx))
            P_row = P_row.sum(dim=drop_r)

    for r in rows_to_eval:
        P_r = row_tensors[r]  # covers [0 .. (r+1)*nx - 1]
        # For each target site i in row r that is kept
        row_kept_cols = [c for c in range(nx) if kept_mask[r * nx + c]]
        if not row_kept_cols:
            continue

        # Precompute P_win[w] = marginal of P_r over [0 .. (r-w)*nx - 1] removed -> covers [(r-w)*nx .. (r+1)*nx - 1]
        P_win_row: dict[int, torch.Tensor] = {}
        for w in windows:
            if w < r:
                drop_old = tuple(range((r - w) * nx))
                P_win_row[w] = P_r.sum(dim=drop_old)

        for c in row_kept_cols:
            target = r * nx + c
            # Marginalize out sites in row r strictly after target: target+1 .. (r+1)*nx - 1
            after_in_row = tuple(range(target + 1, (r + 1) * nx))
            P_full_i = P_r.sum(dim=after_in_row) if after_in_row else P_r

            cond_full = [j for j in range(target) if kept_mask[j]]
            erased_full = [j for j in range(target) if not kept_mask[j]]
            p1_full = cond_prob_1(P_full_i, 0, target, cond_full, erased_full)

            for w in windows:
                if w >= r:
                    continue  # C_i is empty -> Delta_i = 0 identically!
                q_start = (r - w) * nx
                P_w = P_win_row[w]
                after_w = tuple(range(target + 1 - q_start, (r + 1) * nx - q_start))
                P_win_i = P_w.sum(dim=after_w) if after_w else P_w
                cond_win = [j for j in range(q_start, target) if kept_mask[j]]
                erased_win = [j for j in range(q_start, target) if not kept_mask[j]]
                p1_win = cond_prob_1(P_win_i, q_start, target, cond_win, erased_win)

                # Spin convention X_i in {-1,+1} (paper eq:delta): Delta_i = 2 * E|p_1(B,C) - p_1(B)|
                delta_i = 2.0 * float(torch.abs(p1_full - p1_win).mean().item())
                sum_delta[w] += delta_i
                if r == ny - 1:
                    last_delta[w] += delta_i

    out = {}
    for w in windows:
        # Unconditional per-site mean on the last row (Delta_i = 0 for erased sites i in S, SM Eq. (S6))
        ld = last_delta[w] / float(nx)
        out[w] = (0.5 * sum_delta[w], ld)  # (TV_ub = 0.5*sum Delta_i, last_row unconditional mean Delta_i)
    return out


# ---------------------------------------------------------------------------
# Sequential Sliding-Window Sampler on GPU for Corollary 2 (Global Observables)
# ---------------------------------------------------------------------------

def run_window_sampler_batch_gpu(
    probs: torch.Tensor,    # ideal prob tensor shape (2,)*n on GPU
    ny: int,
    nx: int,
    w: int,
    gamma_eff: float,
    q_zero: float,
    n_shots: int,
    rng_np: np.random.Generator,
    rng_gpu: torch.Generator,
) -> np.ndarray:
    """Actually execute the paper's sliding-window sequential sampler Q_{U,w} (Alg. in Sec. 2)
    for `n_shots` independent samples (each with its own independent mask S ~ Bern(gamma_eff)^n,
    sampling T sequentially conditioned on B_i, then filling S with Bern(1 - q_zero))!
    Wait: grouping shots by mask (say 16 masks x 64 shots or 64 masks x 16 shots) makes GPU
    vectorization super fast! Returns bitstrings of shape (n_shots, n) uint8.
    """
    n = ny * nx
    device = probs.device
    # Precompute row-marginalized tensors P_win_row[r] covering [max(0, r-w)*nx .. (r+1)*nx - 1]
    P_row = probs
    P_win_row: list[torch.Tensor] = [None] * ny  # type: ignore
    for r in range(ny - 1, -1, -1):
        q_start = max(0, r - w) * nx
        P_win_row[r] = P_row.sum(dim=tuple(range(q_start))) if q_start > 0 else P_row
        if r > 0:
            P_row = P_row.sum(dim=tuple(range(r * nx, (r + 1) * nx)))

    # Draw strictly i.i.d. shots: 1 independent erasure mask S ~ Bern(gamma_eff)^n per shot!
    # (Reusing 1 mask across many shots induces strong intra-mask correlation in magnetization under AD.)
    all_samples = np.zeros((n_shots, n), dtype=np.uint8)

    for s_idx in range(n_shots):
        kept = rng_np.random(n) >= gamma_eff
        xs = torch.zeros((1, n), dtype=torch.int64, device=device)

        for r in range(ny):
            q_start = max(0, r - w) * nx
            P_r = P_win_row[r]
            for c in range(nx):
                site = r * nx + c
                if not kept[site]:
                    u_fill = torch.rand(1, dtype=torch.float64, device=device, generator=rng_gpu)
                    xs[:, site] = (u_fill >= q_zero).to(torch.int64)
                    continue
                after = [j - q_start for j in range(site + 1, (r + 1) * nx)]
                erased = [j - q_start for j in range(q_start, site) if not kept[j]]
                drop = tuple(sorted(after + erased))
                P_kept = P_r.sum(dim=drop) if drop else P_r
                cond_qubits = [j for j in range(q_start, site) if kept[j]]
                n_c = len(cond_qubits)
                P_flat = P_kept.reshape(1 << n_c, 2)
                if n_c == 0:
                    p1 = (P_flat[0, 1] / (P_flat[0, 0] + P_flat[0, 1])).item()
                    u_s = torch.rand(1, dtype=torch.float64, device=device, generator=rng_gpu)
                    xs[:, site] = (u_s < p1).to(torch.int64)
                else:
                    c_bits = xs[:, cond_qubits]
                    c_shifts = torch.arange(n_c - 1, -1, -1, device=device, dtype=torch.int64)
                    idx = (c_bits << c_shifts.unsqueeze(0)).sum(dim=1)
                    pair = P_flat[idx]
                    denom = pair[:, 0] + pair[:, 1]
                    p1 = torch.where(denom > 1e-30, pair[:, 1] / denom, torch.full_like(denom, 0.5))
                    u_s = torch.rand(1, dtype=torch.float64, device=device, generator=rng_gpu)
                    xs[:, site] = (u_s < p1).to(torch.int64)

        all_samples[s_idx] = xs[0].cpu().numpy().astype(np.uint8)
    return all_samples


# ---------------------------------------------------------------------------
# GPU Worker Runners (distributed across 8x V100 GPUs!)
# ---------------------------------------------------------------------------

def exact_mixture_output_tv_against_target_gpu(
    probs_rot: torch.Tensor,  # shape (2,)*n ideal probabilities in eigenbasis V^dagger
    target_probs: torch.Tensor,  # shape (2,)*n true noisy output distribution P_{U,N} (e.g. direct Kraus!)
    ny: int,
    nx: int,
    w: int,
    gamma_eff: float,
    q_zero: float,
) -> float:
    """Exact ternary-record mixture TV(target_probs, Q_{U,w}) where Q_{U,w} is built from
    `probs_rot` (the rotated eigenbasis probabilities) and compared directly against an
    independently computed `target_probs` (e.g. exact Kraus evolution N^{otimes n}(|psi><psi|)).
    """
    n = ny * nx
    assert n <= 16
    device = probs_rot.device
    dtype = probs_rot.dtype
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
            joint = probs_rot.sum(dim=drop) if drop else probs_rot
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

    return float(0.5 * torch.abs(out - target_probs).sum().item())


def _worker_exp2a(args):
    """Exp 2A on a single GPU: Exact Cor. 2 / SM Thm. S2 Channel Collapse & Retained-Before-Fill
    on 4x4 (d=8, exact ternary mixture TV + exact retained TV using true V^dagger eigenbasis
    rotation per circuit AND complex128 Kraus operators).
    """
    gpu_id, seeds = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)

    gammas = [0.0, 0.0625, 0.125, 0.25, 0.375, 0.5]
    channel_factories = six_channel_kraus_factories()

    records_4x4 = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        psi = evolve_haar_2d_statevector(4, 4, 8, rng, device=device)
        probs_z = probs_from_statevector(psi, 16, final_rot=None)
        rng_mask = np.random.default_rng(seed * 7919 + 1)

        for cname, factory in channel_factories.items():
            for g in gammas:
                kraus = factory(g)
                g_eff, q_zero, v_dag = channel_eff_params(kraus)
                # Apply the actual eigenbasis rotation V^dagger^{otimes n} to the quantum state!
                if np.allclose(v_dag, np.eye(2), atol=1e-12):
                    probs_rot = probs_z
                else:
                    probs_rot = probs_from_statevector(psi, 16, final_rot=v_dag)
                for w in (1, 2):
                    tv_out = exact_mixture_output_tv_gpu(probs_rot, 4, 4, w, g_eff, q_zero)
                    # Retained-site TV averaged over 16 independent masks S ~ Bern(g_eff)^16
                    ret_tvs = []
                    for _ in range(16):
                        kept = rng_mask.random(16) >= g_eff
                        ret_tvs.append(exact_retained_tv_for_mask_gpu(probs_rot, kept, 4, 4, w))
                    records_4x4.append((seed, cname, g, g_eff, q_zero, w, tv_out, float(np.mean(ret_tvs))))
    return records_4x4


def _worker_exp2b(args):
    """Exp 2B on a single GPU: Exact Haar local prediction error Delta_i & telescoping TV bound
    on 4x6 (n=24, d=4,6,8), 5x5 (n=25, d=6), and 4x7 (n=28, d=6) with FieldStateVector!
    Tests:
      - Window width w decay
      - Erasure count k = |S| decay (random anywhere AND strictly in C_i!)
      - Whole 2x2 block erasures vs 1 isolated random qubit per 2x2 block!
    """
    gpu_id, ny, nx, depth, windows, k_list, seeds, n_hist, do_mechanism = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)
    n = ny * nx

    # Prepare 2x2 blocks strictly in older rows (outside w_mech=2 window for last row ny-1),
    # anchored against the window boundary so no adjacent row is omitted, with identical support for random_in_C.
    w_mech = 2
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

    out_records = []
    mech_records = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(ny, nx, depth, rng, device=device)
        rng_m = np.random.default_rng(seed * 65537 + 3)
        rng_gpu = torch.Generator(device=device)
        rng_gpu.manual_seed(int(seed * 131 + 17))

        # For n <= 25 evaluate ALL rows; for n == 28 evaluate bottom 3 rows + last row for speed
        rows_eval = list(range(ny)) if n <= 25 else list(range(ny - 3, ny))

        for k in k_list:
            # Average over 4 masks per circuit for k > 0 (1 mask for k == 0)
            n_m = 1 if k == 0 else 4
            tv_acc = {w: 0.0 for w in windows}
            ld_acc = {w: 0.0 for w in windows}
            for _ in range(n_m):
                kept = np.ones(n, dtype=bool)
                if k > 0:
                    kept[rng_m.choice(n, size=min(k, n), replace=False)] = False
                res = exact_delta_mc_histories_gpu(probs, kept, ny, nx, windows, n_hist, rng_gpu, rows_eval)
                for w in windows:
                    tv_acc[w] += res[w][0] / n_m
                    ld_acc[w] += res[w][1] / n_m
            out_records.append({
                "seed": seed, "k": k,
                "tv_ub": {str(w): tv_acc[w] for w in windows},
                "last_delta": {str(w): ld_acc[w] for w in windows},
            })

        if do_mechanism and len(blocks_2x2) >= 2:
            # Test m = 0..len(blocks_2x2) whole 2x2 blocks vs 1 random site per block vs random strictly in C_i
            m_vals = [m for m in [0, 1, 2, 3, 4] if m <= len(blocks_2x2)]
            for m in m_vals:
                n_m = 1 if m == 0 else 4
                acc_w, acc_iso, acc_c = 0.0, 0.0, 0.0
                for _ in range(n_m):
                    chosen = rng_m.choice(len(blocks_2x2), size=m, replace=False) if m > 0 else []
                    kept_w = np.ones(n, dtype=bool)
                    kept_iso = np.ones(n, dtype=bool)
                    for bidx in chosen:
                        for q in blocks_2x2[bidx]:
                            kept_w[q] = False
                        kept_iso[blocks_2x2[bidx][int(rng_m.integers(0, 4))]] = False
                    kept_c = np.ones(n, dtype=bool)
                    if m > 0:
                        kept_c[rng_m.choice(old_sites, size=min(m, len(old_sites)), replace=False)] = False

                    acc_w += exact_delta_mc_histories_gpu(probs, kept_w, ny, nx, [w_mech], n_hist, rng_gpu, [ny - 1])[w_mech][1] / n_m
                    acc_iso += exact_delta_mc_histories_gpu(probs, kept_iso, ny, nx, [w_mech], n_hist, rng_gpu, [ny - 1])[w_mech][1] / n_m
                    acc_c += exact_delta_mc_histories_gpu(probs, kept_c, ny, nx, [w_mech], n_hist, rng_gpu, [ny - 1])[w_mech][1] / n_m
                mech_records.append({
                    "seed": seed, "m": m,
                    "whole_2x2": acc_w, "one_per_2x2": acc_iso, "random_in_C": acc_c,
                })
        del probs
        torch.cuda.empty_cache()

    return out_records, mech_records


def _worker_exp2c_single_site_lemma(args):
    """Exp 2C on a single GPU: Direct exact numerical verification of the Single-Site
    Measurement-Axis Comparison Inequality (SM Sec. 4 / Eq. (13)) on 4x5 (n=20, d=6) Haar circuits:
      E_{U,J} ||T_{J} h||_1 <= (1 - eta) E_U ||h||_1 + (eta / r) E_U ||T_V h||_1
    We compute EXACT ||h||_1, EXACT ||T_V h||_1 (for a 2x2 block V in row 0-1, strictly inside C_i),
    and EXACT ||T_{J} h||_1 averaged over J in V (and over Haar-invariant circuits U)!
    """
    gpu_id, seeds = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)

    ny, nx, depth, w = 4, 5, 6, 1
    n = ny * nx
    # Target i = last site (row 3, col 4 -> index 19)
    # Window B_i = row 2 (10..14) + row 3 prefix (15..18) -> 9 sites
    # Older history Y = rows 0..1 (0..9) -> 10 sites
    # Block V = top-left 2x2 block: sites {0, 1, 5, 6} subset Y!
    V_sites = [0, 1, 5, 6]
    records = []

    for seed in seeds:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(ny, nx, depth, rng, device=device)  # shape (2,)*20
        # Reshape into (Y=10 bits, B=9 bits, target=1 bit) -> exact!
        # Wait: sites 0..9 are Y, 10..18 are B, 19 is target i! Already contiguous!
        P = probs.reshape(1 << 10, 1 << 9, 2)
        p_b_s = P.sum(dim=0)  # (512, 2)
        p_b = p_b_s.sum(dim=1, keepdim=True)  # (512, 1)
        # a(b) = E[X_i | X_B = b] where X_i = (-1)^{x_i} = +1 for s=0, -1 for s=1
        a_b = torch.where(p_b > 1e-30, (p_b_s[:, 0:1] - p_b_s[:, 1:2]) / p_b, torch.zeros_like(p_b))  # (512, 1)
        # Signed residual table h(y, b) = (1 - a(b)) P(y, b, 0) + (-1 - a(b)) P(y, b, 1)
        h = (1.0 - a_b.T) * P[:, :, 0] + (-1.0 - a_b.T) * P[:, :, 1]  # shape (1024, 512)
        h_tensor = h.view((2,) * 10 + (512,))

        norm_h = float(torch.abs(h_tensor).sum().item())
        norm_TV = float(torch.abs(h_tensor.sum(dim=tuple(V_sites))).sum().item())
        norms_single = [float(torch.abs(h_tensor.sum(dim=q)).sum().item()) for q in V_sites]
        norm_single_mean = float(np.mean(norms_single))
        # Average uniformly over all C(4, 2) = 6 pairs {j1, j2} subset V!
        norms_2 = [float(torch.abs(h_tensor.sum(dim=pair)).sum().item()) for pair in combinations(V_sites, 2)]
        norm_2 = float(np.mean(norms_2))
        records.append({
            "seed": seed,
            "norm_h": norm_h,
            "norm_TV": norm_TV,
            "norm_single_mean": norm_single_mean,
            "norm_2_in_V": norm_2,
            "ratio_single": norm_single_mean / norm_h if norm_h > 1e-15 else 1.0,
            "ratio_block": norm_TV / norm_h if norm_h > 1e-15 else 1.0,
        })
    return records


def _worker_exp2d_global_observables(args):
    """Exp 2D on a single GPU: Direct verification of Corollary 2 (Global Non-Factorizing
    Product-Basis Observables) on 4x6 (n=24, d=6) Haar circuits under BOTH Depolarization
    and Amplitude Damping!
      - f_pair(x) = (-1)^{sum_{j=0}^{n/2-1} x_j x_{j+n/2}} (exact paper example, Sec. Applications!)
      - f_mag(x)  = sign(sum_j (1 - 2 x_j))
    Compares exact E_{P_{U,N}}[f] vs actual sliding-window sampler Q_{U,w} estimate!
    """
    gpu_id, seeds = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)

    ny, nx, depth = 4, 6, 6
    n = ny * nx
    half = n // 2

    # Precompute exact f_pair(x) and f_mag(x) for ALL 2^24 bitstrings on GPU once!
    idx_all = torch.arange(1 << n, device=device, dtype=torch.int64)
    hi = idx_all >> half           # bits 0..11
    lo = idx_all & ((1 << half) - 1)  # bits 12..23
    both = hi & lo
    # popcount of 12-bit integer `both`
    pop = torch.zeros_like(both)
    tmp = both
    for _ in range(half):
        pop += tmp & 1
        tmp = tmp >> 1
    f_pair_all = torch.where((pop & 1) == 0, 1.0, -1.0).to(torch.float64)

    # popcount of all 24 bits for exact majority sign f_mag = sgn(sum_j (1 - 2 x_j)) in {-1, 0, +1}
    pop_all = torch.zeros_like(idx_all)
    tmp = idx_all
    for _ in range(n):
        pop_all += tmp & 1
        tmp = tmp >> 1
    f_mag_all = torch.where(pop_all < half, 1.0, torch.where(pop_all > half, -1.0, 0.0)).to(torch.float64)

    def eval_obs_samples(xs: np.ndarray) -> tuple[float, float]:
        # xs: (M, n) uint8
        pair_cnt = np.sum(xs[:, :half] & xs[:, half:], axis=1)
        f_p = np.where((pair_cnt & 1) == 0, 1.0, -1.0)
        ones = np.sum(xs, axis=1)
        f_m = np.where(ones < half, 1.0, np.where(ones > half, -1.0, 0.0))
        return float(np.mean(f_p)), float(np.mean(f_m))

    gammas = [0.0, 0.0833333333, 0.1666666667, 0.25, 0.3333333333]  # n*gamma = 0, 2, 4, 6, 8
    windows = [0, 1, 2]
    n_shots = 512  # strictly i.i.d. per-shot masks (zero mask-reuse correlation)

    records = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(ny, nx, depth, rng, device=device)
        rng_np = np.random.default_rng(seed * 997 + 5)
        rng_gpu = torch.Generator(device=device)
        rng_gpu.manual_seed(int(seed * 257 + 19))

        for cname, q_zero in [("depolarizing", 0.5), ("amp_damping", 1.0)]:
            for g in gammas:
                p_noisy = apply_single_qubit_channel_probs(probs, g, q_zero).reshape(-1)
                exact_pair = float(torch.dot(p_noisy, f_pair_all).item())
                exact_mag = float(torch.dot(p_noisy, f_mag_all).item())
                for w in windows:
                    xs = run_window_sampler_batch_gpu(probs, ny, nx, w, g, q_zero, n_shots, rng_np, rng_gpu)
                    est_pair, est_mag = eval_obs_samples(xs)
                    records.append({
                        "seed": seed, "channel": cname, "gamma": g, "ng": g * n, "w": w,
                        "err_pair": abs(est_pair - exact_pair),
                        "err_mag": abs(est_mag - exact_mag),
                        "exact_pair": exact_pair, "exact_mag": exact_mag,
                    })
        del probs
        torch.cuda.empty_cache()
    return records


def main():
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    n_gpus = torch.cuda.device_count()
    print(f"[Exp 2] Starting Exact Haar GPU Verification on {os.uname().nodename} ({n_gpus} x {torch.cuda.get_device_name(0)})")
    t0 = time.time()

    # Unit Test 2.0
    run_unit_test_channels("cuda:0")

    # Need spawn start method for CUDA multiprocessing!
    import multiprocessing as mp
    ctx = mp.get_context("spawn")

    # =========================================================================
    # Exp 2A: Theorem 2 Channel Collapse & Retained-Before-Fill (64 circuits on 8 GPUs)
    # =========================================================================
    print("\n=== Running Exp 2A: Theorem 2 (6 Channels Data Collapse + Retained TV) on 4x4 d=8 (64 circuits) ===")
    t1 = time.time()
    n_circ_2a = 64
    chunks_2a = [(g, list(range(50000 + g * (n_circ_2a // n_gpus), 50000 + (g + 1) * (n_circ_2a // n_gpus)))) for g in range(n_gpus)]
    all_2a = []
    with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
        for recs in ex.map(_worker_exp2a, chunks_2a):
            all_2a.extend(recs)

    # Aggregate Exp 2A
    summary_2a = {}
    for seed, cname, g, g_eff, q_zero, w, tv_out, tv_ret in all_2a:
        key = f"{cname}|g={g:.4f}|w={w}"
        if key not in summary_2a:
            summary_2a[key] = {"channel": cname, "gamma": g, "gamma_eff": g_eff, "q": q_zero, "w": w, "tv_out": [], "tv_ret": []}
        summary_2a[key]["tv_out"].append(tv_out)
        summary_2a[key]["tv_ret"].append(tv_ret)
    out_2a = []
    for k, v in sorted(summary_2a.items()):
        out_arr = np.array(v["tv_out"])
        ret_arr = np.array(v["tv_ret"])
        out_2a.append({
            "channel": v["channel"], "gamma": v["gamma"], "gamma_eff": v["gamma_eff"],
            "n_gamma_eff": 16.0 * v["gamma_eff"], "q": v["q"], "w": v["w"],
            "tv_out_mean": float(out_arr.mean()), "tv_out_se": float(out_arr.std(ddof=1) / np.sqrt(len(out_arr))),
            "tv_ret_mean": float(ret_arr.mean()), "tv_ret_se": float(ret_arr.std(ddof=1) / np.sqrt(len(ret_arr))),
            "n_circuits": len(out_arr),
        })
    print(f"Exp 2A done in {time.time() - t1:.1f}s. Selected results (w=1, gamma=0.25):")
    for row in out_2a:
        if row["w"] == 1 and abs(row["gamma"] - 0.25) < 1e-6:
            print(f"  {row['channel']:20s} | g_eff={row['gamma_eff']:.4f} | TV_out={row['tv_out_mean']:.4f} +/- {row['tv_out_se']:.4f} | TV_ret={row['tv_ret_mean']:.4f}")
    with (out_dir / "exp2a_channels.json").open("w") as f:
        json.dump(out_2a, f, indent=2)

    # =========================================================================
    # Exp 2B: Larger Haar 2D grids (4x6 n=24, 5x5 n=25, 4x7 n=28)
    # =========================================================================
    print("\n=== Running Exp 2B: Exact Haar Delta_i & Mechanism on 4x6 (n=24), 5x5 (n=25), 4x7 (n=28) ===")
    t2 = time.time()
    configs_2b = [
        ("4x6_d4", 4, 6, 4, [0, 1, 2],    [0, 1, 2, 4, 6, 8, 12], 64, 512, False),
        ("4x6_d6", 4, 6, 6, [0, 1, 2],    [0, 1, 2, 4, 6, 8, 12], 64, 512, False),
        ("4x6_d8", 4, 6, 8, [0, 1, 2],    [0, 1, 2, 4, 6, 8, 12], 64, 512, False),
        ("5x5_d6", 5, 5, 6, [0, 1, 2, 3], [0, 1, 2, 4, 6, 8, 12], 32, 512, True),
        ("4x7_d6", 4, 7, 6, [0, 1, 2],    [0, 1, 2, 4, 8, 12],    16, 256, False),
    ]
    exp2b_out = {}
    for idx_cfg, (tag, ny, nx, depth, wins, ks, n_circ, n_hist, do_mech) in enumerate(configs_2b):
        tc = time.time()
        per_gpu = max(1, n_circ // n_gpus)
        base_seed = 60000 + idx_cfg * 1000
        tasks = [
            (g, ny, nx, depth, wins, ks, list(range(base_seed + g * per_gpu, base_seed + (g + 1) * per_gpu)), n_hist, do_mech)
            for g in range(n_gpus)
        ]
        all_o, all_m = [], []
        with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
            for o_r, m_r in ex.map(_worker_exp2b, tasks):
                all_o.extend(o_r)
                all_m.extend(m_r)
        # Aggregate by k
        by_k = {}
        for rec in all_o:
            k = rec["k"]
            if k not in by_k:
                by_k[k] = {"tv_ub": {str(w): [] for w in wins}, "last_delta": {str(w): [] for w in wins}}
            for w in wins:
                by_k[k]["tv_ub"][str(w)].append(rec["tv_ub"][str(w)])
                by_k[k]["last_delta"][str(w)].append(rec["last_delta"][str(w)])
        agg_k = {}
        for k, d_k in sorted(by_k.items()):
            agg_k[str(k)] = {
                "tv_ub_mean": {w: float(np.mean(v)) for w, v in d_k["tv_ub"].items()},
                "tv_ub_se": {w: float(np.std(v, ddof=1) / np.sqrt(len(v))) for w, v in d_k["tv_ub"].items()},
                "last_delta_mean": {w: float(np.mean(v)) for w, v in d_k["last_delta"].items()},
                "last_delta_se": {w: float(np.std(v, ddof=1) / np.sqrt(len(v))) for w, v in d_k["last_delta"].items()},
            }
        agg_m = {}
        if all_m:
            by_m = {}
            for rec in all_m:
                m = rec["m"]
                if m not in by_m:
                    by_m[m] = {"whole_2x2": [], "one_per_2x2": [], "random_in_C": []}
                for fld in ("whole_2x2", "one_per_2x2", "random_in_C"):
                    by_m[m][fld].append(rec[fld])
            for m, d_m in sorted(by_m.items()):
                agg_m[str(m)] = {
                    fld: {"mean": float(np.mean(v)), "se": float(np.std(v, ddof=1) / np.sqrt(len(v)))}
                    for fld, v in d_m.items()
                }
        exp2b_out[tag] = {"ny": ny, "nx": nx, "depth": depth, "windows": wins, "k_list": ks, "by_k": agg_k, "mechanism": agg_m}
        print(f"  {tag:8s} ({time.time()-tc:.1f}s) | last_Delta(w=2): " +
              ", ".join(f"k={k}:{agg_k[str(k)]['last_delta_mean']['2']:.4f}" for k in ks if k in (0, 1, 2, 4, 8, 12)))
        if agg_m:
            print(f"           | mech(w=2, m=2): whole_2x2={agg_m['2']['whole_2x2']['mean']:.4f}, "
                  f"one_per_2x2={agg_m['2']['one_per_2x2']['mean']:.4f}, random_in_C={agg_m['2']['random_in_C']['mean']:.4f}")

    with (out_dir / "exp2b_haar_grids.json").open("w") as f:
        json.dump(exp2b_out, f, indent=2)

    # =========================================================================
    # Exp 2C: Direct Verification of Single-Site Comparison Lemma (Eq. 13) on 4x5 (n=20)
    # =========================================================================
    print("\n=== Running Exp 2C: Exact Single-Site Comparison Lemma (Eq. 13) on 4x5 d=6 (128 circuits) ===")
    t3 = time.time()
    n_circ_2c = 128
    tasks_2c = [(g, list(range(70000 + g * (n_circ_2c // n_gpus), 70000 + (g + 1) * (n_circ_2c // n_gpus)))) for g in range(n_gpus)]
    all_2c = []
    with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
        for recs in ex.map(_worker_exp2c_single_site_lemma, tasks_2c):
            all_2c.extend(recs)
    h_vals = np.array([r["norm_h"] for r in all_2c])
    tv_vals = np.array([r["norm_TV"] for r in all_2c])
    s1_vals = np.array([r["norm_single_mean"] for r in all_2c])
    s2_vals = np.array([r["norm_2_in_V"] for r in all_2c])
    frac_captured = (h_vals.mean() - s1_vals.mean()) / (h_vals.mean() - tv_vals.mean())
    exp2c_out = {
        "n_circuits": len(all_2c),
        "E_norm_h": float(h_vals.mean()), "E_norm_h_se": float(h_vals.std(ddof=1) / np.sqrt(len(h_vals))),
        "E_norm_single": float(s1_vals.mean()), "E_norm_single_se": float(s1_vals.std(ddof=1) / np.sqrt(len(s1_vals))),
        "E_norm_2_in_V": float(s2_vals.mean()),
        "E_norm_TV_full_block": float(tv_vals.mean()), "E_norm_TV_se": float(tv_vals.std(ddof=1) / np.sqrt(len(tv_vals))),
        "ratio_single_over_h": float(s1_vals.mean() / h_vals.mean()),
        "ratio_block_over_h": float(tv_vals.mean() / h_vals.mean()),
        "fraction_of_block_cancellation_captured_by_1_site": float(frac_captured),
    }
    print(f"Exp 2C done in {time.time()-t3:.1f}s: E||h||_1={h_vals.mean():.4f}, E||T_J h||_1={s1_vals.mean():.4f} "
          f"({s1_vals.mean()/h_vals.mean():.3f}x), E||T_V h||_1={tv_vals.mean():.4f} ({tv_vals.mean()/h_vals.mean():.3f}x), "
          f"1 site captures {100*frac_captured:.1f}% of full 2x2 block cancellation!")
    with (out_dir / "exp2c_single_site_lemma.json").open("w") as f:
        json.dump(exp2c_out, f, indent=2)

    # =========================================================================
    # Exp 2D: Corollary 2 Global Non-Factorizing Observables on 4x6 (n=24, d=6)
    # =========================================================================
    print("\n=== Running Exp 2D: Corollary 2 Global Observables (f_pair, f_mag) on 4x6 d=6 (32 circuits) ===")
    t4 = time.time()
    n_circ_2d = 32
    tasks_2d = [(g, list(range(80000 + g * (n_circ_2d // n_gpus), 80000 + (g + 1) * (n_circ_2d // n_gpus)))) for g in range(n_gpus)]
    all_2d = []
    with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
        for recs in ex.map(_worker_exp2d_global_observables, tasks_2d):
            all_2d.extend(recs)
    by_key_2d = {}
    for r in all_2d:
        key = f"{r['channel']}|ng={r['ng']:.1f}|w={r['w']}"
        if key not in by_key_2d:
            by_key_2d[key] = {"channel": r["channel"], "ng": r["ng"], "gamma": r["gamma"], "w": r["w"], "err_pair": [], "err_mag": []}
        by_key_2d[key]["err_pair"].append(r["err_pair"])
        by_key_2d[key]["err_mag"].append(r["err_mag"])
    out_2d = []
    for k, v in sorted(by_key_2d.items()):
        ep, em = np.array(v["err_pair"]), np.array(v["err_mag"])
        out_2d.append({
            "channel": v["channel"], "ng": v["ng"], "gamma": v["gamma"], "w": v["w"],
            "err_pair_mean": float(ep.mean()), "err_pair_se": float(ep.std(ddof=1) / np.sqrt(len(ep))),
            "err_mag_mean": float(em.mean()), "err_mag_se": float(em.std(ddof=1) / np.sqrt(len(em))),
            "n_circuits": len(ep),
        })
    print(f"Exp 2D done in {time.time()-t4:.1f}s. f_pair estimation error (w=1,2):")
    for row in out_2d:
        if row["w"] in (1, 2) and row["ng"] in (0.0, 4.0, 8.0):
            print(f"  {row['channel']:14s} ng={row['ng']:3.1f} w={row['w']} | err(f_pair)={row['err_pair_mean']:.4f} +/- {row['err_pair_se']:.4f} | err(f_mag)={row['err_mag_mean']:.4f}")
    with (out_dir / "exp2d_global_observables.json").open("w") as f:
        json.dump(out_2d, f, indent=2)

    print(f"\n[Exp 2 COMPLETE] Total time: {time.time() - t0:.1f}s. Saved to {out_dir}")


if __name__ == "__main__":
    main()
