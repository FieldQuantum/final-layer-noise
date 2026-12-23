"""Experiment 7 (multi-GPU + multi-core, e.g. 8x V100 + 64 CPUs):
  - Exp 7A: EXACT DEEP d = 8 (full 2-cycle hard phase!) TRUE HAAR 2D Circuits on
            12x4 (n=48, L_y/d=1.5) and 16x4 (n=64, L_y/d=2.0) using:
              * Exact DAG-scheduled Pure-State SEBD sampler (peak 20 qubits = 16 MB, ZERO truncation!)
              * Exact FieldTensorNetwork (cotengra + PyTorch V100 complex128) double-layer contraction
                with open-target copy tensor (1 contraction -> [v0, v1]) and 32-CPU pre-searched paths!
            Built-in Unit Test 7.0 verifies < 1e-11 exact agreement with FieldStateVector on 6x4 d=8!
  - Exp 7B: High-Statistics Exact Upgrades (using FieldStateVector on 8x V100):
              * Theorem 2 Six-Channel Collapse on 4x4 d=8 (256 circuits -> 2x tighter SE!)
              * Exact Single-Site Comparison Lemma Eq. (13) on 4x5 d=6 (512 circuits!)
              * Exact Haar Two-Point Conditional Covariance Eq. (6) on 6x4 d=8 (128 circuits!)
"""
from __future__ import annotations

import json
import math
import os
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import cotengra as ctg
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
from fq_common import (
    channel_eff_params,
    four_matching_layers,
    haar_unitary,
    rotated_amplitude_damping_kraus,
)
from exp2_haar_exact_gpu import (
    evolve_haar_2d_fsv,
    exact_mixture_output_tv_gpu,
    exact_retained_tv_for_mask_gpu,
)
from exp3_haar_tn_large import _apply_2q_gate_batched
from exp4_deep_and_highstat import exact_haar_two_point_cov_gpu


# ---------------------------------------------------------------------------
# General Exact DAG-Scheduled Pure-State SEBD Sampler for ANY depth d (d=8 on nx=4!)
# ---------------------------------------------------------------------------

def sample_exact_sebd_any_depth(
    ny: int,
    nx: int,
    depth: int,
    gates_by_layer: list[list[tuple[np.ndarray, int, int]]],
    n_shots: int,
    rng_gpu: torch.Generator,
    device: str = "cuda:0",
) -> np.ndarray:
    """Draw `n_shots` EXACT i.i.d. bitstrings x ~ p_U for an open ny x nx depth-d circuit
    by activating rows lazily, firing every ready gate in causal order, and measuring/retiring
    completed qubits immediately. For nx = 4, d = 8, peak active qubits <= 20 (16 MB) for ANY ny!
    """
    n = ny * nx
    gates = []
    last_on_q = [-1] * n
    preds = []
    for lg in gates_by_layer:
        for mat, u, v in lg:
            gid = len(gates)
            t_mat = torch.from_numpy(mat).to(device=device, dtype=torch.complex128)
            gates.append((u, v, t_mat))
            p = []
            if last_on_q[u] != -1:
                p.append(last_on_q[u])
            if last_on_q[v] != -1 and last_on_q[v] != last_on_q[u]:
                p.append(last_on_q[v])
            preds.append(p)
            last_on_q[u] = gid
            last_on_q[v] = gid

    num_gates = len(gates)
    done = [False] * num_gates
    active_set: set[int] = set()
    activated_row = -1
    schedule = []

    def fire_ready_gates():
        changed = True
        while changed:
            changed = False
            for gid in range(num_gates):
                if done[gid]:
                    continue
                u, v, _ = gates[gid]
                if u in active_set and v in active_set:
                    if all(done[p] for p in preds[gid]):
                        done[gid] = True
                        schedule.append(("GATE", gid))
                        changed = True

    peak_q = 0
    for r_target in range(ny):
        needed_gates = set()
        stack = [last_on_q[r_target * nx + c] for c in range(nx) if last_on_q[r_target * nx + c] != -1]
        while stack:
            g = stack.pop()
            if done[g] or g in needed_gates:
                continue
            needed_gates.add(g)
            for p in preds[g]:
                if not done[p]:
                    stack.append(p)
        max_r = r_target
        for g in needed_gates:
            u, v, _ = gates[g]
            max_r = max(max_r, u // nx, v // nx)
        while activated_row < max_r:
            activated_row += 1
            for c in range(nx):
                active_set.add(activated_row * nx + c)
            schedule.append(("ACTIVATE_ROW", activated_row))
            peak_q = max(peak_q, len(active_set))
            fire_ready_gates()
        fire_ready_gates()
        for c in range(nx):
            q = r_target * nx + c
            assert last_on_q[q] == -1 or done[last_on_q[q]], f"Qubit {q} not finished!"
            schedule.append(("MEASURE_QUBIT", q))
            active_set.remove(q)

    batch = max(1, min(n_shots, (1 << 22) // (1 << peak_q)))
    xs_out = np.zeros((n_shots, n), dtype=np.uint8)

    for s0 in range(0, n_shots, batch):
        s1 = min(n_shots, s0 + batch)
        bs = s1 - s0
        psi = torch.ones((bs, 1), dtype=torch.complex128, device=device)
        active_list: list[int] = []

        for op, arg in schedule:
            if op == "ACTIVATE_ROW":
                r = arg
                n_cur = len(active_list)
                new_psi = torch.zeros((bs, (1 << n_cur) * (1 << nx)), dtype=torch.complex128, device=device)
                new_psi.view(bs, 1 << n_cur, 1 << nx)[:, :, 0] = psi
                psi = new_psi
                for c in range(nx):
                    active_list.append(r * nx + c)
            elif op == "GATE":
                u, v, mat = gates[arg]
                lu = active_list.index(u)
                lv = active_list.index(v)
                psi = _apply_2q_gate_batched(psi, mat, lu, lv, len(active_list))
            elif op == "MEASURE_QUBIT":
                q = arg
                lq = active_list.index(q)
                nq = len(active_list)
                t = psi.view((bs,) + (2,) * nq)
                perm = [0, 1 + lq] + [1 + i for i in range(nq) if i != lq]
                t = t.permute(perm).reshape(bs, 2, -1)
                p0 = (t[:, 0].real ** 2 + t[:, 0].imag ** 2).sum(dim=1)
                p1 = (t[:, 1].real ** 2 + t[:, 1].imag ** 2).sum(dim=1)
                prob1 = p1 / (p0 + p1).clamp_min(1e-300)
                u_rand = torch.rand(bs, dtype=torch.float64, device=device, generator=rng_gpu)
                bit = (u_rand < prob1).to(torch.int64)
                xs_out[s0:s1, q] = bit.cpu().numpy().astype(np.uint8)
                psi = t[torch.arange(bs, device=device), bit, :]
                psi = psi / torch.linalg.norm(psi, dim=1, keepdim=True).clamp_min(1e-30)
                active_list.pop(lq)

    return xs_out


# ---------------------------------------------------------------------------
# Open-Target Light-Cone Double-Layer TN (1 contraction -> [v0, v1]!)
# ---------------------------------------------------------------------------

_COPY3 = np.zeros((2, 2, 2), dtype=np.complex128)
_COPY3[0, 0, 0] = 1.0
_COPY3[1, 1, 1] = 1.0
_KET0 = np.array([1.0, 0.0], dtype=np.complex128)
_EYE2 = np.eye(2, dtype=np.complex128)
_BASIS = [np.array([1.0, 0.0], dtype=np.complex128), np.array([0.0, 1.0], dtype=np.complex128)]


def build_open_target_tn_structure(
    ny: int,
    nx: int,
    depth: int,
    layers_pairs: list[list[tuple[int, int]]],
    cond_sites: frozenset[int],
    target: int,
) -> tuple[list[tuple[str, ...]], tuple[str, ...], dict[str, int], list[int], list[list[int]]]:
    """Build exact light-cone-pruned TN graph structure (independent of gate values and bits!).
    Returns (inputs, output, size_dict, active_sorted, kept_gate_indices_per_layer).
    The open output index has dim 2 giving [p(target=0, x_cond), p(target=1, x_cond)]!
    """
    active_cone = set(cond_sites) | {target}
    kept_idx_per_layer: list[list[int]] = [[] for _ in range(depth)]
    for l in range(depth - 1, -1, -1):
        layer_kept = []
        new_cone = set(active_cone)
        for g_pos, (u, v) in enumerate(layers_pairs[l]):
            if u in active_cone or v in active_cone:
                layer_kept.append(g_pos)
                new_cone.add(u)
                new_cone.add(v)
        kept_idx_per_layer[l] = layer_kept
        active_cone = new_cone

    active_sorted = sorted(active_cone)
    ket_wire = {q: f"k_{q}_0" for q in active_sorted}
    bra_wire = {q: f"b_{q}_0" for q in active_sorted}
    ket_step = {q: 0 for q in active_sorted}
    bra_step = {q: 0 for q in active_sorted}

    indices: list[list[str]] = []
    # 1. Initial |0><0|
    for q in active_sorted:
        indices.append([ket_wire[q]])
        indices.append([bra_wire[q]])
    # 2. Kept gates (ket & bra)
    for l in range(depth):
        for g_pos in kept_idx_per_layer[l]:
            u, v = layers_pairs[l][g_pos]
            ket_step[u] += 1; ket_step[v] += 1
            ku_out, kv_out = f"k_{u}_{ket_step[u]}", f"k_{v}_{ket_step[v]}"
            indices.append([ku_out, kv_out, ket_wire[u], ket_wire[v]])
            ket_wire[u], ket_wire[v] = ku_out, kv_out

            bra_step[u] += 1; bra_step[v] += 1
            bu_out, bv_out = f"b_{u}_{bra_step[u]}", f"b_{v}_{bra_step[v]}"
            indices.append([bu_out, bv_out, bra_wire[u], bra_wire[v]])
            bra_wire[u], bra_wire[v] = bu_out, bv_out
    # 3. Final boundary conditions
    out_label = "t_out"
    for q in active_sorted:
        if q == target:
            indices.append([ket_wire[q], bra_wire[q], out_label])
        elif q in cond_sites:
            indices.append([ket_wire[q]])
            indices.append([bra_wire[q]])
        else:
            indices.append([ket_wire[q], bra_wire[q]])

    sym_map: dict[str, str] = {}
    size_dict: dict[str, int] = {}
    inputs: list[tuple[str, ...]] = []
    for idx in indices:
        syms = []
        for lab in idx:
            s = sym_map.get(lab)
            if s is None:
                s = ctg.get_symbol(len(sym_map))
                sym_map[lab] = s
            size_dict[s] = 2
            syms.append(s)
        inputs.append(tuple(syms))
    output = (sym_map[out_label],)
    return inputs, output, size_dict, active_sorted, kept_idx_per_layer


def _search_single_path(args):
    """CPU worker to pre-search one cotengra tree (parallel=False inside worker!)."""
    key, ny, nx, depth, layers_pairs, cond_sites, target, max_repeats = args
    inputs, output, size_dict, _, _ = build_open_target_tn_structure(
        ny, nx, depth, layers_pairs, cond_sites, target
    )
    opt = ctg.HyperOptimizer(
        methods=["greedy"],
        max_repeats=max_repeats,
        minimize="size",
        parallel=False,
        progbar=False,
    )
    tree = opt.search(inputs, output, size_dict)
    path = tree.get_path()
    width = int(tree.max_size().bit_length() - 1)
    flops = float(tree.total_flops())
    return key, path, width, flops


def build_gpu_tensors_for_circuit(
    gates_by_layer_gpu: list[list[tuple[torch.Tensor, torch.Tensor]]],
    active_sorted: list[int],
    kept_idx_per_layer: list[list[int]],
    cond_sites: frozenset[int],
    target: int,
    x0: np.ndarray,
    consts_gpu: dict[str, torch.Tensor],
) -> list[torch.Tensor]:
    """Assemble list of GPU tensors matching `build_open_target_tn_structure` in ~0.3 ms (zero H2D copy!)."""
    ket0 = consts_gpu["ket0"]
    eye2 = consts_gpu["eye2"]
    copy3 = consts_gpu["copy3"]
    b0 = consts_gpu["b0"]
    b1 = consts_gpu["b1"]

    t_list: list[torch.Tensor] = []
    for _ in active_sorted:
        t_list.append(ket0)
        t_list.append(ket0)
    for l, g_list in enumerate(kept_idx_per_layer):
        layer_g = gates_by_layer_gpu[l]
        for g_pos in g_list:
            u4, u4c = layer_g[g_pos]
            t_list.append(u4)
            t_list.append(u4c)
    for q in active_sorted:
        if q == target:
            t_list.append(copy3)
        elif q in cond_sites:
            v = b1 if x0[q] else b0
            t_list.append(v)
            t_list.append(v)
        else:
            t_list.append(eye2)
    return t_list


# ---------------------------------------------------------------------------
# Unit Test 7.0: Verify SEBD d=8 + Open-Target FieldTensorNetwork == FieldStateVector
# ---------------------------------------------------------------------------

def run_unit_test_7(device: str = "cuda:0") -> None:
    print("[Unit Test 7.0] Checking d=8 SEBD + Open-Target FieldTensorNetwork == FieldStateVector on 6x4 (n=24, d=8)...")
    ny, nx, depth = 6, 4, 8
    n = ny * nx
    rng = np.random.default_rng(777)
    layers = four_matching_layers(ny, nx, depth)
    gbl = [[(haar_unitary(4, rng, True), u, v) for u, v in pairs] for pairs in layers]
    fsv_gates = [(torch.from_numpy(m), [u, v]) for lg in gbl for m, u, v in lg]

    sv = torch.zeros(1 << n, dtype=torch.complex128, device=device); sv[0] = 1.0
    psi = CUDABackend.apply_circuit(sv, fsv_gates, n, fuse=True)
    probs = (psi.real ** 2 + psi.imag ** 2).to(torch.float64).view((2,) * n)

    rng_g = torch.Generator(device=device); rng_g.manual_seed(123)
    xs = sample_exact_sebd_any_depth(ny, nx, depth, gbl, 4, rng_g, device=device)
    x0 = xs[0]

    consts_gpu = {
        "ket0": torch.from_numpy(_KET0).to(device),
        "eye2": torch.from_numpy(_EYE2).to(device),
        "copy3": torch.from_numpy(_COPY3).to(device),
        "b0": torch.from_numpy(_BASIS[0]).to(device),
        "b1": torch.from_numpy(_BASIS[1]).to(device),
    }
    gbl_gpu = [
        [
            (
                torch.from_numpy(m.reshape(2, 2, 2, 2)).to(device=device, dtype=torch.complex128),
                torch.from_numpy(m.reshape(2, 2, 2, 2).conj()).to(device=device, dtype=torch.complex128),
            )
            for m, _, _ in lg
        ]
        for lg in gbl
    ]

    for w in (2, 5):
        start_row = max(0, ny - 1 - w)
        target = (ny - 1) * nx + 1
        erased = {1, 6, 11}
        cond_sites = frozenset(j for j in range(start_row * nx, target) if j not in erased)
        inputs, output, size_dict, active_sorted, kept_idx = build_open_target_tn_structure(
            ny, nx, depth, layers, cond_sites, target
        )
        opt = ctg.HyperOptimizer(methods=["greedy"], max_repeats=6, minimize="flops", parallel=False, progbar=False)
        tree = opt.search(inputs, output, size_dict)
        path = tree.get_path()
        tree2 = ctg.ContractionTree.from_path(inputs, output, size_dict, path=path)
        t_gpu = build_gpu_tensors_for_circuit(gbl_gpu, active_sorted, kept_idx, cond_sites, target, x0, consts_gpu)
        vec = tree2.contract(t_gpu, backend="torch")
        v0, v1 = float(vec[0].real.item()), float(vec[1].real.item())
        p1_tn = v1 / (v0 + v1)

        slc = [int(x0[j]) if j in cond_sites else slice(None) for j in range(n)]
        sub = probs[tuple(slc)]
        rem = [j for j in range(n) if j not in cond_sites]
        t_ax = rem.index(target)
        other = tuple(ax for ax in range(len(rem)) if ax != t_ax)
        pair = sub.sum(dim=other) if other else sub
        p1_fsv = (pair[1] / (pair[0] + pair[1])).item()
        err = abs(p1_tn - p1_fsv)
        assert err < 1e-11, f"d=8 open-target mismatch w={w}: {p1_tn} vs {p1_fsv} (err={err})"
    print("[Unit Test 7.0] PASSED! (Open-target d=8 FieldTensorNetwork == FieldStateVector to < 1e-11!)")


# ---------------------------------------------------------------------------
# GPU Workers for Exp 7A (48q & 64q Deep d=8 Haar) & Exp 7B (High-Stat Exact)
# ---------------------------------------------------------------------------

def _worker_7a_deep_d8(args):
    """Exact ZERO-APPROXIMATION d = 8 TRUE HAAR on 12x4 (n=48) and 16x4 (n=64)!
    Receives pre-searched cotengra contraction paths -> zero search overhead on GPU!
    """
    gpu_id, ny, nx, depth, windows, k_list, target, masks_by_k, paths_dict, n_shots, seeds = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)
    layers = four_matching_layers(ny, nx, depth)

    consts_gpu = {
        "ket0": torch.from_numpy(_KET0).to(device),
        "eye2": torch.from_numpy(_EYE2).to(device),
        "copy3": torch.from_numpy(_COPY3).to(device),
        "b0": torch.from_numpy(_BASIS[0]).to(device),
        "b1": torch.from_numpy(_BASIS[1]).to(device),
    }

    # Reconstruct exact ContractionTree objects once from pre-searched paths (<0.1s total!)
    compiled: dict[frozenset[int], tuple[ctg.ContractionTree, list[int], list[list[int]]]] = {}
    for cond_key, path in paths_dict.items():
        inputs, output, size_dict, active_sorted, kept_idx = build_open_target_tn_structure(
            ny, nx, depth, layers, cond_key, target
        )
        tree = ctg.ContractionTree.from_path(inputs, output, size_dict, path=path)
        if tree.max_size() > (1 << 24):
            tree.slice_(target_size=1 << 24)
        compiled[cond_key] = (tree, active_sorted, kept_idx)

    records = []
    for seed in seeds:
        rng = np.random.default_rng(seed)
        gbl = [[(haar_unitary(4, rng, True), u, v) for u, v in pairs] for pairs in layers]
        rng_g = torch.Generator(device=device)
        rng_g.manual_seed(int(seed * 419 + 7))
        xs = sample_exact_sebd_any_depth(ny, nx, depth, gbl, n_shots, rng_g, device=device)

        # Pre-upload gate tensors to GPU ONCE per circuit!
        gbl_gpu = [
            [
                (
                    torch.from_numpy(m.reshape(2, 2, 2, 2)).to(device=device, dtype=torch.complex128),
                    torch.from_numpy(m.reshape(2, 2, 2, 2).conj()).to(device=device, dtype=torch.complex128),
                )
                for m, _, _ in lg
            ]
            for lg in gbl
        ]

        # Cache per-shot results for identical cond_key to avoid duplicate contractions!
        for k in k_list:
            d_by_w = {w: [] for w in windows}
            for s_idx in range(n_shots):
                x0 = xs[s_idx]
                p1_cache: dict[frozenset[int], float] = {}

                def eval_p1(cond_key: frozenset[int]) -> float:
                    val = p1_cache.get(cond_key)
                    if val is not None:
                        return val
                    tree, active_sorted, kept_idx = compiled[cond_key]
                    t_gpu = build_gpu_tensors_for_circuit(
                        gbl_gpu, active_sorted, kept_idx, cond_key, target, x0, consts_gpu
                    )
                    vec = tree.contract(t_gpu, backend="torch")
                    v0 = float(vec[0].real.item())
                    v1 = float(vec[1].real.item())
                    p1 = v1 / max(1e-300, v0 + v1)
                    p1_cache[cond_key] = p1
                    return p1

                for erased in masks_by_k[k]:
                    cond_full = frozenset(j for j in range(target) if j not in erased)
                    p1_full = eval_p1(cond_full)
                    for w in windows:
                        sr = max(0, ny - 1 - w)
                        cond_w = frozenset(j for j in range(sr * nx, target) if j not in erased)
                        p1_win = eval_p1(cond_w)
                        d_by_w[w].append(2.0 * abs(p1_full - p1_win))

            records.append({
                "seed": seed, "k": k,
                "last_delta": {str(w): float(np.mean(d_by_w[w])) for w in windows},
            })
        del gbl_gpu
        torch.cuda.empty_cache()

    return records


def _worker_7b_highstat_exact(args):
    """High-stat upgrades on 8x V100:
      - Theorem 2 (256 circuits on 4x4 d=8 across 6 channels)
      - Eq. (13) single-site lemma (512 circuits on 4x5 d=6)
      - Haar Eq. (6) two-point covariance (128 circuits on 6x4 d=8)
    """
    gpu_id, seeds_2a, seeds_2c, seeds_cov = args
    device = f"cuda:{gpu_id}"
    torch.cuda.set_device(gpu_id)

    gammas = [0.0, 0.0625, 0.125, 0.25, 0.375, 0.5]
    channel_factories = {
        "depolarizing": lambda g: [k.numpy() for k in depolarizing_channel(g)],
        "amp_damping": lambda g: [k.numpy() for k in amplitude_damping_channel(g)],
        "gen_amp_damping_s08": lambda g: [k.numpy() for k in generalized_amplitude_damping_channel(0.8, g)],
        "tilted_ad_pi3": lambda g: rotated_amplitude_damping_kraus(g, math.pi / 3.0),
        "pauli_x_p": lambda g: [k.numpy() for k in bit_flip_channel(min(0.5, g / 2.0))],
        "z_dephasing": lambda g: [k.numpy() for k in phase_damping_channel(g)],
    }
    rec_2a = []
    for seed in seeds_2a:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(4, 4, 8, rng, device=device)
        rng_m = np.random.default_rng(seed * 7919 + 3)
        for cname, fac in channel_factories.items():
            for g in gammas:
                g_eff, q_zero, _ = channel_eff_params(fac(g))
                for w in (1, 2):
                    tv_out = exact_mixture_output_tv_gpu(probs, 4, 4, w, g_eff, q_zero)
                    ret_tvs = [exact_retained_tv_for_mask_gpu(probs, rng_m.random(16) >= g_eff, 4, 4, w) for _ in range(16)]
                    rec_2a.append((cname, g, g_eff, q_zero, w, tv_out, float(np.mean(ret_tvs))))

    V_sites = [0, 1, 5, 6]
    rec_2c = []
    for seed in seeds_2c:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(4, 5, 6, rng, device=device)
        P = probs.reshape(1 << 10, 1 << 9, 2)
        p_bs = P.sum(dim=0)
        p_b = p_bs.sum(dim=1, keepdim=True)
        a_b = torch.where(p_b > 1e-30, (p_bs[:, 0:1] - p_bs[:, 1:2]) / p_b, torch.zeros_like(p_b))
        h = ((1.0 - a_b.T) * P[:, :, 0] + (-1.0 - a_b.T) * P[:, :, 1]).view((2,) * 10 + (512,))
        nh = float(torch.abs(h).sum().item())
        ntv = float(torch.abs(h.sum(dim=tuple(V_sites))).sum().item())
        ns1 = float(np.mean([float(torch.abs(h.sum(dim=q)).sum().item()) for q in V_sites]))
        ns2 = float(torch.abs(h.sum(dim=(V_sites[0], V_sites[3]))).sum().item())
        rec_2c.append((nh, ns1, ns2, ntv))

    rec_cov = []
    for seed in seeds_cov:
        rng = np.random.default_rng(seed)
        probs = evolve_haar_2d_fsv(6, 4, 8, rng, device=device)
        rng_m = np.random.default_rng(seed * 31337 + 11)
        rng_gpu = torch.Generator(device=device); rng_gpu.manual_seed(seed)
        site_i = 5 * 4 + 1
        for R in (1, 2, 3, 4, 5):
            site_j = (5 - R) * 4 + 1
            other = [q for q in range(24) if q != site_i and q != site_j]
            for k in (0, 1, 2, 4, 8):
                n_m = 1 if k == 0 else 4
                acc = 0.0
                for _ in range(n_m):
                    drop = set(rng_m.choice(other, size=k, replace=False).tolist()) if k > 0 else set()
                    F_s = [q for q in other if q not in drop]
                    acc += exact_haar_two_point_cov_gpu(probs, site_i, site_j, F_s, 0, rng_gpu) / n_m
                rec_cov.append((R, k, acc))
        del probs
        torch.cuda.empty_cache()

    return rec_2a, rec_2c, rec_cov


def main():
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    n_gpus = torch.cuda.device_count()
    n_cpus = min(24, os.cpu_count() or 16)
    print(f"[Exp 7] Deep d=8 Haar (48q & 64q) + High-Stat Exact Upgrades on {os.uname().nodename} ({n_gpus}x V100, {n_cpus} CPU search workers)")
    t0 = time.time()

    run_unit_test_7("cuda:0")

    import multiprocessing as mp
    ctx_spawn = mp.get_context("spawn")

    # =========================================================================
    # Exp 7A: EXACT DEEP d = 8 TRUE HAAR on 12x4 (n=48) and 16x4 (n=64, L_y/d=2.0!)
    # =========================================================================
    print("\n=== Running Exp 7A: Exact Deep d=8 True Haar via FieldTensorNetwork (12x4 n=48 & 16x4 n=64) ===")
    exp7a_path = out_dir / "exp7a_haar_deep_d8.json"
    exp7a = json.load(exp7a_path.open()) if exp7a_path.exists() else {}
    cfgs_7a = [
        ("12x4_d8", 12, 4, 8, [2, 4, 6, 8],     [0, 1, 2, 4, 6, 8], 32, 4, 4),
        ("16x4_d8", 16, 4, 8, [2, 4, 6, 8, 10], [0, 1, 2, 4, 6, 8], 32, 4, 3),
    ]
    for idx_c, (tag, ny, nx, depth, wins, ks, n_circ, n_shots, n_masks) in enumerate(cfgs_7a):
        if tag in exp7a:
            print(f"  [{tag}] Already completed in {exp7a_path.name}; reusing saved exact results!", flush=True)
            continue
        tc = time.time()
        layers = four_matching_layers(ny, nx, depth)
        target = (ny - 1) * nx + 1  # interior site of final row!

        # Build shared random erasure masks per k
        rng_m = np.random.default_rng(910000 + ny * 100)
        pool = list(range((ny - 1) * nx))
        masks_by_k: dict[int, list[set[int]]] = {}
        for k in ks:
            if k == 0:
                masks_by_k[0] = [set()]
            else:
                masks_by_k[k] = [set(rng_m.choice(pool, size=k, replace=False).tolist()) for _ in range(n_masks)]

        # Collect ALL unique cond_sites keys for pre-search!
        unique_keys: set[frozenset[int]] = set()
        for k in ks:
            for erased in masks_by_k[k]:
                unique_keys.add(frozenset(j for j in range(target) if j not in erased))
                for w in wins:
                    sr = max(0, ny - 1 - w)
                    unique_keys.add(frozenset(j for j in range(sr * nx, target) if j not in erased))

        ts = time.time()
        search_jobs = [(ck, ny, nx, depth, layers, ck, target, 6) for ck in sorted(unique_keys, key=len, reverse=True)]
        paths_dict = {}
        max_w = 0
        max_f = 0.0
        with ProcessPoolExecutor(max_workers=n_cpus, mp_context=ctx_spawn) as ex:
            for ck, path, w_bits, fl in ex.map(_search_single_path, search_jobs):
                paths_dict[ck] = path
                max_w = max(max_w, w_bits)
                max_f = max(max_f, fl)
        print(f"  [{tag}] Pre-searched {len(paths_dict)} unique cotengra trees in {time.time()-ts:.1f}s (max_width=2^{max_w}, max_flops={max_f:.2e})", flush=True)

        # Contract on 8x V100 GPUs!
        per = max(1, n_circ // n_gpus)
        base = 5000000 + idx_c * 10000
        tasks = [
            (g, ny, nx, depth, wins, ks, target, masks_by_k, paths_dict, n_shots,
             list(range(base + g * per, base + (g + 1) * per)))
            for g in range(n_gpus)
        ]
        all_r = []
        with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx_spawn) as ex:
            for r in ex.map(_worker_7a_deep_d8, tasks):
                all_r.extend(r)

        by_k = {str(k): {str(w): [] for w in wins} for k in ks}
        for r in all_r:
            for w in wins:
                by_k[str(r["k"])][str(w)].append(r["last_delta"][str(w)])
        agg = {
            k: {
                "mean": {w: float(np.mean(v)) for w, v in d.items()},
                "se": {w: float(np.std(v, ddof=1) / np.sqrt(len(v))) for w, v in d.items()},
                "n_circuits": len(next(iter(d.values()))),
            }
            for k, d in by_k.items()
        }
        exp7a[tag] = {
            "ny": ny, "nx": nx, "n": ny * nx, "depth": depth,
            "windows": wins, "k_list": ks, "n_circuits": n_circ, "n_shots": n_shots,
            "n_masks_per_k": n_masks, "max_tree_width_log2": max_w, "by_k": agg,
        }
        with (out_dir / "exp7a_haar_deep_d8.json").open("w") as f:
            json.dump(exp7a, f, indent=2)
        print(f"  {tag:8s} (n={ny*nx:2d}, d=8, Ly/d={ny/8:.2f}, {time.time()-tc:.1f}s):")
        print("    k=0  vs w: " + ", ".join(f"w={w}:{agg['0']['mean'][str(w)]:.5f}+-{agg['0']['se'][str(w)]:.5f}" for w in wins))
        print("    w=6  vs k: " + ", ".join(f"k={k}:{agg[str(k)]['mean']['6']:.5f}" for k in ks), flush=True)

    # =========================================================================
    # Exp 7B: High-Stat Upgrades for Theorem 2 (256c), Eq. (13) (512c), Haar Eq. (6) (128c)
    # =========================================================================
    print("\n=== Running Exp 7B: High-Stat Upgrades (Thm.2 256c, Eq.13 512c, Haar Eq.6 128c) ===", flush=True)
    t2 = time.time()
    tasks_7b = [
        (
            g,
            list(range(6000000 + g * 32, 6000000 + (g + 1) * 32)),   # 256 circuits for Thm 2
            list(range(6100000 + g * 64, 6100000 + (g + 1) * 64)),   # 512 circuits for Eq. 13
            list(range(6200000 + g * 16, 6200000 + (g + 1) * 16)),   # 128 circuits for Haar Eq. 6
        )
        for g in range(n_gpus)
    ]
    all_2a, all_2c, all_cov = [], [], []
    with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx_spawn) as ex:
        for r2a, r2c, rcov in ex.map(_worker_7b_highstat_exact, tasks_7b):
            all_2a.extend(r2a); all_2c.extend(r2c); all_cov.extend(rcov)

    s2a = {}
    for cname, g, g_eff, q_zero, w, tv_out, tv_ret in all_2a:
        key = f"{cname}|g={g:.4f}|w={w}"
        s2a.setdefault(key, {"channel": cname, "gamma": g, "gamma_eff": g_eff, "q": q_zero, "w": w, "tv_out": [], "tv_ret": []})
        s2a[key]["tv_out"].append(tv_out); s2a[key]["tv_ret"].append(tv_ret)
    out_2a = []
    for k, v in sorted(s2a.items()):
        oa, ra = np.array(v["tv_out"]), np.array(v["tv_ret"])
        out_2a.append({
            "channel": v["channel"], "gamma": v["gamma"], "gamma_eff": v["gamma_eff"],
            "n_gamma_eff": 16.0 * v["gamma_eff"], "q": v["q"], "w": v["w"],
            "tv_out_mean": float(oa.mean()), "tv_out_se": float(oa.std(ddof=1) / np.sqrt(len(oa))),
            "tv_ret_mean": float(ra.mean()), "tv_ret_se": float(ra.std(ddof=1) / np.sqrt(len(ra))),
            "n_circuits": len(oa),
        })
    with (out_dir / "exp7b_channels_256c.json").open("w") as f:
        json.dump(out_2a, f, indent=2)

    arr2c = np.array(all_2c)
    nh, ns1, ns2, ntv = arr2c[:, 0], arr2c[:, 1], arr2c[:, 2], arr2c[:, 3]
    out_2c = {
        "n_circuits": len(arr2c),
        "E_norm_h": float(nh.mean()), "E_norm_h_se": float(nh.std(ddof=1) / np.sqrt(len(nh))),
        "E_norm_single": float(ns1.mean()), "E_norm_single_se": float(ns1.std(ddof=1) / np.sqrt(len(ns1))),
        "E_norm_2_in_V": float(ns2.mean()), "E_norm_2_in_V_se": float(ns2.std(ddof=1) / np.sqrt(len(ns2))),
        "E_norm_TV_full_block": float(ntv.mean()), "E_norm_TV_se": float(ntv.std(ddof=1) / np.sqrt(len(ntv))),
        "ratio_single_over_h": float(ns1.mean() / nh.mean()),
        "ratio_block_over_h": float(ntv.mean() / nh.mean()),
        "fraction_of_block_cancellation_captured_by_1_site": float((nh.mean() - ns1.mean()) / (nh.mean() - ntv.mean())),
    }
    with (out_dir / "exp7b_single_site_512c.json").open("w") as f:
        json.dump(out_2c, f, indent=2)

    scov = {}
    for R, k, val in all_cov:
        scov.setdefault(f"R={R}|k={k}", []).append(val)
    out_cov = {k: {"mean": float(np.mean(v)), "se": float(np.std(v, ddof=1) / np.sqrt(len(v))), "n_circuits": len(v)} for k, v in sorted(scov.items())}
    with (out_dir / "exp7b_haar_cov_128c.json").open("w") as f:
        json.dump(out_cov, f, indent=2)

    print(f"Exp 7B done in {time.time()-t2:.1f}s: Eq.13 (512c) 1-site captures {100*out_2c['fraction_of_block_cancellation_captured_by_1_site']:.2f}% of 2x2 block!")
    print(f"\n[Exp 7 COMPLETE] Total time: {time.time()-t0:.1f}s.")


if __name__ == "__main__":
    main()
