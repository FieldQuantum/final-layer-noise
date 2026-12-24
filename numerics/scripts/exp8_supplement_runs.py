"""Experiment 8: V100 GPU & Xeon multi-core supplementary benchmarks for
runtime extrapolation (up to 2,304 qubits) & fault-tolerant QEC thresholds (up to 4,096 qubits).

Designed to run cleanly on the 8x Tesla V100-SXM2-32GB servers (`tx1` / `tx2`)
using ONLY `numpy`, `torch` (CUDA), `cotengra`, `numba`, and `fq_common.py`
(zero external C++ simulator dependencies; existing `exp1..exp7*.json` untouched):

  - Exp 8A (`exp8a_runtime_v100.json`):
    Exact light-cone-pruned double-layer tensor-network strip contraction timing
    on `1 x Tesla V100-SXM2-32GB` (FP64 `torch.complex128`, `cotengra` + PyTorch CUDA)
    across L = 6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48 (n = 36 .. 2,304 qubits)
    for d = 4 (w = 1, 2, 3) and d = 6 (w = 1, 2).

  - Exp 8B (`exp8b_haar192_wide_windows.json`):
    Exact 192-qubit connected Haar-random SU(4) circuits (24 x 8, d = 6; 64 circuits x
    12 shots = 768 trials) on `4 x Tesla V100-SXM2-32GB` using the EXACT same circuit,
    shot, and mask seeds (`4000000 .. 4000063`) as `exp6_haar_192_200q.json`, evaluated
    at wide windows w = 12, 14, 16, 18, 20, 22 across k = 0, 1, 2, 4, 8, 12, 16, 24
    (`w = 12` provides an exact machine-precision cross-check against Exp 6A).

  - Exp 8C (`exp8c_qec_midcircuit_clifford.json`):
    Exact mid-circuit two-qubit gate depolarizing + readout error Clifford simulation
    via Bell-pair ancilla purification + bit-packed uint64 symplectic FrameSimulator +
    Numba GF(2) column-space rank across L = 16, 20, 24, 28, 32, 40, 48, 64
    (n_L = 256 .. 4,096 logical qubits, d = 10, w = 8), directly measuring the
    per-gate logical error threshold p_L*(n_L) where global sliding-window TV crosses 0.10.
"""
from __future__ import annotations

from collections import deque
from concurrent.futures import ProcessPoolExecutor
import json
import math
import multiprocessing as mp
import os
import sys
import time
from pathlib import Path

import numba as nb
import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fq_common import compute_column_sweep_cut, four_matching_layers, haar_unitary


# ===========================================================================
# Part 0: Pure bit-packed uint64 Symplectic Clifford + GF(2) Rank Engine
# ===========================================================================

_CLIFF2_SEQS: list[tuple[int, ...]] | None = None
_CLIFF2_MAX_LEN: int = 0


def _get_cliff2_gate_seqs() -> tuple[list[tuple[int, ...]], int]:
    """Enumerate minimal (H, S, CNOT) decompositions for all 720 unsigned 2-qubit
    Clifford gates (exact Sp(4, F_2)) by BFS over symplectic Pauli frames."""
    global _CLIFF2_SEQS, _CLIFF2_MAX_LEN
    if _CLIFF2_SEQS is None:
        x0 = np.array([[1, 0, 0, 0], [0, 1, 0, 0]], dtype=np.uint8)
        z0 = np.array([[0, 0, 1, 0], [0, 0, 0, 1]], dtype=np.uint8)
        seen: dict[tuple[bytes, bytes], tuple[int, ...]] = {(x0.tobytes(), z0.tobytes()): ()}
        q: deque[tuple[np.ndarray, np.ndarray, tuple[int, ...]]] = deque([(x0, z0, ())])
        while q:
            cx, cz, seq = q.popleft()
            for op in range(5):
                nx_a, nz_a = cx.copy(), cz.copy()
                if op == 0:
                    nx_a[0], nz_a[0] = cz[0].copy(), cx[0].copy()
                elif op == 1:
                    nx_a[1], nz_a[1] = cz[1].copy(), cx[1].copy()
                elif op == 2:
                    nz_a[0] ^= nx_a[0]
                elif op == 3:
                    nz_a[1] ^= nx_a[1]
                else:
                    nx_a[1] ^= nx_a[0]
                    nz_a[0] ^= nz_a[1]
                key = (nx_a.tobytes(), nz_a.tobytes())
                if key not in seen:
                    nseq = seq + (op,)
                    seen[key] = nseq
                    q.append((nx_a, nz_a, nseq))
        seqs = list(seen.values())
        assert len(seqs) == 720
        _CLIFF2_SEQS = seqs
        _CLIFF2_MAX_LEN = max(len(s) for s in seqs)
    return _CLIFF2_SEQS, _CLIFF2_MAX_LEN


@nb.njit(cache=True)
def _try_insert(vec: np.ndarray, basis: np.ndarray, has_pivot: np.ndarray, n_rows: int, n_words: int) -> int:
    for r in range(n_rows):
        w = r >> 6
        bit = np.uint64(1) << np.uint64(r & 63)
        if vec[w] & bit:
            if has_pivot[r] == 1:
                for k in range(w, n_words):
                    vec[k] ^= basis[r, k]
            else:
                for k in range(w, n_words):
                    basis[r, k] = vec[k]
                has_pivot[r] = 1
                return 1
    return 0


@nb.njit(cache=True)
def compute_tv_ub_purified(
    cols_packed: np.ndarray,  # (n, n_words) uint64
    kept: np.ndarray,         # (n,) uint8
    ny: int,
    nx: int,
    N_tot: int,
    w: int,
) -> float:
    n = ny * nx
    n_words = cols_packed.shape[1]

    basis_all = np.zeros((N_tot, n_words), dtype=np.uint64)
    has_piv_all = np.zeros(N_tot, dtype=np.uint8)
    det_full = np.zeros(n, dtype=np.uint8)
    tmp = np.zeros(n_words, dtype=np.uint64)

    for i in range(n):
        if kept[i] == 1:
            for k in range(n_words):
                tmp[k] = cols_packed[i, k]
            if _try_insert(tmp, basis_all, has_piv_all, N_tot, n_words) == 0:
                det_full[i] = 1

    basis_win = np.zeros((N_tot, n_words), dtype=np.uint64)
    has_piv_win = np.zeros(N_tot, dtype=np.uint8)
    total_cmi = 0

    for r in range(w, ny):
        row_start = r * nx
        any_det = False
        for c in range(nx):
            if det_full[row_start + c] == 1:
                any_det = True
                break
        if not any_det:
            continue

        for p in range(N_tot):
            has_piv_win[p] = 0

        win_start = (r - w) * nx
        for j in range(win_start, row_start):
            if kept[j] == 1:
                for k in range(n_words):
                    tmp[k] = cols_packed[j, k]
                _try_insert(tmp, basis_win, has_piv_win, N_tot, n_words)

        for c in range(nx):
            idx = row_start + c
            if kept[idx] == 1:
                for k in range(n_words):
                    tmp[k] = cols_packed[idx, k]
                indep = _try_insert(tmp, basis_win, has_piv_win, N_tot, n_words)
                if indep == 1 and det_full[idx] == 1:
                    total_cmi += 1

    return 0.5 * float(total_cmi)


def _evolve_purified_frames_uint64(
    N_tot: int,
    n_out: int,
    instructions: list[tuple[str, np.ndarray, np.ndarray | None]],
) -> np.ndarray:
    """Bit-packed uint64 symplectic evolution of N_tot initial Z_0..Z_{N_tot-1} frames.
    Returns fx[:n_out] of shape (n_out, ceil(N_tot / 64)) uint64."""
    n_words = (N_tot + 63) // 64
    fx = np.zeros((N_tot, n_words), dtype=np.uint64)
    fz = np.zeros((N_tot, n_words), dtype=np.uint64)
    q_idx = np.arange(N_tot, dtype=np.int64)
    fz[q_idx, q_idx >> 6] = np.uint64(1) << (q_idx & 63).astype(np.uint64)

    for kind, u_arr, v_arr in instructions:
        if kind == "H":
            tmp = fx[u_arr].copy()
            fx[u_arr] = fz[u_arr]
            fz[u_arr] = tmp
        elif kind == "S":
            fz[u_arr] ^= fx[u_arr]
        else:  # CNOT(u -> v), disjoint pairs within each instruction
            fx[v_arr] ^= fx[u_arr]
            fz[u_arr] ^= fz[v_arr]
    return np.ascontiguousarray(fx[:n_out])


# ===========================================================================
# Part 1: Exact GPU/CPU Shallow Haar Row-Transfer Engine (for Exp 8B)
# ===========================================================================

def _apply_2q_gate_batched(psi: torch.Tensor, U: torch.Tensor, q0: int, q1: int, nq: int) -> torch.Tensor:
    B = psi.shape[0]
    t = psi.view((B,) + (2,) * nq)
    a0, a1 = 1 + q0, 1 + q1
    other = [ax for ax in range(1, nq + 1) if ax != a0 and ax != a1]
    perm = [0] + other + [a0, a1]
    inv_perm = [0] * (nq + 1)
    for i, p in enumerate(perm):
        inv_perm[p] = i
    tp = t.permute(perm).reshape(B, -1, 4)
    tp = torch.matmul(tp, U.transpose(0, 1))
    return tp.view((B,) + (2,) * (nq - 2) + (2, 2)).permute(inv_perm).reshape(B, 1 << nq)


class ExactShallowHaarCircuit:
    """Exact mixed-state row-transfer engine (CUDA V100 or CPU, complex128, zero truncation).
    Matches `exp3_haar_tn_large.ExactShallowHaarCircuit` gate/RNG stream identically."""

    def __init__(self, ny: int, nx: int, depth: int, seed: int, device: str = "cuda:0"):
        assert depth in (4, 6) and ny % 2 == 0 and ny >= 4
        self.ny, self.nx, self.n, self.depth, self.device = ny, nx, ny * nx, depth, device
        self.D = 1 << nx
        rng = np.random.default_rng(seed)
        layers = four_matching_layers(ny, nx, depth)
        self.gate_list_global: list[tuple[np.ndarray, tuple[int, int]]] = []
        self.h_pre: list[list[tuple[torch.Tensor, int, int]]] = [[] for _ in range(ny)]
        self.v1: list[list[tuple[torch.Tensor, int]]] = [[] for _ in range(ny // 2)]
        self.v2: list[list[tuple[torch.Tensor, int]]] = [[] for _ in range(ny // 2 - 1)]
        self.h_post: list[list[tuple[torch.Tensor, int, int]]] = [[] for _ in range(ny)]

        for l_idx, pairs in enumerate(layers):
            for u, v in pairs:
                mat = haar_unitary(4, rng, special=True)
                self.gate_list_global.append((mat, (u, v)))
                t_mat = torch.from_numpy(mat).to(device=device, dtype=torch.complex128)
                ru, cu = divmod(u, nx)
                _, cv = divmod(v, nx)
                if l_idx in (0, 1):
                    self.h_pre[ru].append((t_mat, cu, cv))
                elif l_idx == 2:
                    self.v1[ru // 2].append((t_mat, cu))
                elif l_idx == 3:
                    self.v2[(ru - 1) // 2].append((t_mat, cu))
                elif l_idx in (4, 5):
                    self.h_post[ru].append((t_mat, cu, cv))

        self.psi_pairs: list[torch.Tensor] = []
        for m in range(ny // 2):
            phi0 = torch.zeros((1, self.D), dtype=torch.complex128, device=device); phi0[0, 0] = 1.0
            for U, c0, c1 in self.h_pre[2 * m]:
                phi0 = _apply_2q_gate_batched(phi0, U, c0, c1, nx)
            phi1 = torch.zeros((1, self.D), dtype=torch.complex128, device=device); phi1[0, 0] = 1.0
            for U, c0, c1 in self.h_pre[2 * m + 1]:
                phi1 = _apply_2q_gate_batched(phi1, U, c0, c1, nx)
            psi_pair = torch.outer(phi0[0], phi1[0]).reshape(1, self.D * self.D)
            for U, col in self.v1[m]:
                psi_pair = _apply_2q_gate_batched(psi_pair, U, col, nx + col, 2 * nx)
            self.psi_pairs.append(psi_pair.reshape(self.D, self.D))

        # Precompute 1-row unitary matrices H_post_mat[r] (shape D x D) for fast GEMM evaluation
        eye_D = torch.eye(self.D, dtype=torch.complex128, device=device)
        self.H_post_mat: list[torch.Tensor] = []
        for r in range(ny):
            out = self._apply_h_post_row(eye_D.clone(), r, 0, nx, adjoint=False)
            self.H_post_mat.append(out.T.contiguous())

    def _apply_h_post_row(self, vecs: torch.Tensor, row: int, offset: int, nq: int, adjoint: bool = False) -> torch.Tensor:
        gates = self.h_post[row]
        if adjoint:
            for U, c0, c1 in reversed(gates):
                vecs = _apply_2q_gate_batched(vecs, U.conj().T, offset + c0, offset + c1, nq)
        else:
            for U, c0, c1 in gates:
                vecs = _apply_2q_gate_batched(vecs, U, offset + c0, offset + c1, nq)
        return vecs

    def _apply_v2_pair(self, vecs: torch.Tensor, pair_idx: int, adjoint: bool = False) -> torch.Tensor:
        gates = self.v2[pair_idx]
        if adjoint:
            for U, col in reversed(gates):
                vecs = _apply_2q_gate_batched(vecs, U.conj().T, col, self.nx + col, 2 * self.nx)
        else:
            for U, col in gates:
                vecs = _apply_2q_gate_batched(vecs, U, col, self.nx + col, 2 * self.nx)
        return vecs

    def sample_ideal_bitstrings(self, n_shots: int, rng_gpu: torch.Generator) -> np.ndarray:
        """Exact i.i.d. sampler matching `exp3_haar_tn_large.ExactShallowHaarCircuit.sample_ideal_bitstrings`
        RNG consumption order bit-for-bit on CUDA."""
        nx, ny, D, device = self.nx, self.ny, self.D, self.device
        xs = torch.zeros((n_shots, self.n), dtype=torch.int64, device=device)
        shifts = torch.arange(nx - 1, -1, -1, device=device, dtype=torch.int64)

        psi01 = (self.H_post_mat[0] @ self.psi_pairs[0]).unsqueeze(0).expand(n_shots, D, D).contiguous()
        probs_top = (psi01.real ** 2 + psi01.imag ** 2).sum(dim=2)
        probs_top = probs_top / probs_top.sum(dim=1, keepdim=True)
        cdf = torch.cumsum(probs_top, dim=1); cdf[:, -1] = 1.0
        u = torch.rand((n_shots, 1), dtype=torch.float64, device=device, generator=rng_gpu)
        top_int = torch.searchsorted(cdf, u).squeeze(1).clamp_(0, D - 1)
        xs[:, 0:nx] = (top_int.unsqueeze(1) >> shifts.unsqueeze(0)) & 1
        state_odd = psi01[torch.arange(n_shots, device=device), top_int, :]
        state_odd = state_odd / torch.linalg.norm(state_odd, dim=1, keepdim=True).clamp_min(1e-30)

        for m in range(ny // 2 - 1):
            r_odd, r_even = 2 * m + 1, 2 * m + 2
            chunk = max(1, min(n_shots, (1 << 25) // (D * D * D)))
            next_state_odd = torch.zeros((n_shots, D), dtype=torch.complex128, device=device)
            psi_np = self.psi_pairs[m + 1]
            Ho, He_T = self.H_post_mat[r_odd], self.H_post_mat[r_even].T
            for s0 in range(0, n_shots, chunk):
                s1 = min(n_shots, s0 + chunk)
                bs = s1 - s0
                st = torch.einsum("ba,ec->bcae", state_odd[s0:s1], psi_np).reshape(bs * D, D * D)
                st = self._apply_v2_pair(st, m, adjoint=False).view(bs * D, D, D)
                st = torch.matmul(Ho, st)
                st = torch.matmul(st, He_T)
                st = st.reshape(bs, D, D * D).permute(0, 2, 1)
                probs_12 = (st.real ** 2 + st.imag ** 2).sum(dim=2)
                probs_12 = probs_12 / probs_12.sum(dim=1, keepdim=True)
                cdf = torch.cumsum(probs_12, dim=1); cdf[:, -1] = 1.0
                u = torch.rand((bs, 1), dtype=torch.float64, device=device, generator=rng_gpu)
                y12 = torch.searchsorted(cdf, u).squeeze(1).clamp_(0, D * D - 1)
                xs[s0:s1, r_odd * nx : (r_odd + 1) * nx] = ((y12 >> nx).unsqueeze(1) >> shifts.unsqueeze(0)) & 1
                xs[s0:s1, r_even * nx : (r_even + 1) * nx] = ((y12 & (D - 1)).unsqueeze(1) >> shifts.unsqueeze(0)) & 1
                nxt = st[torch.arange(bs, device=device), y12, :]
                next_state_odd[s0:s1] = nxt / torch.linalg.norm(nxt, dim=1, keepdim=True).clamp_min(1e-30)
            state_odd = next_state_odd

        state_last = state_odd @ self.H_post_mat[ny - 1].T
        probs_last = state_last.real ** 2 + state_last.imag ** 2
        probs_last = probs_last / probs_last.sum(dim=1, keepdim=True)
        cdf_l = torch.cumsum(probs_last, dim=1); cdf_l[:, -1] = 1.0
        u_l = torch.rand((n_shots, 1), dtype=torch.float64, device=device, generator=rng_gpu)
        y_last = torch.searchsorted(cdf_l, u_l).squeeze(1).clamp_(0, D - 1)
        xs[:, (ny - 1) * nx : ny * nx] = (y_last.unsqueeze(1) >> shifts.unsqueeze(0)) & 1
        return xs.cpu().numpy().astype(np.uint8)

    def _enumerate_row_completions(self, row_bits: np.ndarray, row_kept: np.ndarray) -> torch.Tensor:
        nx = self.nx
        erased_pos = [c for c in range(nx) if not row_kept[c]]
        base = 0
        for c in range(nx):
            if row_kept[c] and row_bits[c]:
                base |= 1 << (nx - 1 - c)
        if not erased_pos:
            return torch.tensor([base], dtype=torch.int64, device=self.device)
        vals = [base]
        for c in erased_pos:
            bit = 1 << (nx - 1 - c)
            vals = vals + [v | bit for v in vals]
        return torch.tensor(vals, dtype=torch.int64, device=self.device)

    def eval_full_and_even_windows(
        self,
        x_sample: np.ndarray,
        kept_mask: np.ndarray,
        even_windows: list[int],
    ) -> tuple[np.ndarray, dict[int, np.ndarray]]:
        """Single-pass exact evaluation of full-history AND all even window widths w in `even_windows`
        (reusing pair Kraus operators K_m across all windows)."""
        ny, nx, D, device = self.ny, self.nx, self.D, self.device
        Ks: list[torch.Tensor] = []
        for m in range(ny // 2 - 1):
            r_odd, r_even = 2 * m + 1, 2 * m + 2
            yo = self._enumerate_row_completions(
                x_sample[r_odd * nx : (r_odd + 1) * nx],
                kept_mask[r_odd * nx : (r_odd + 1) * nx],
            )
            ye = self._enumerate_row_completions(
                x_sample[r_even * nx : (r_even + 1) * nx],
                kept_mask[r_even * nx : (r_even + 1) * nx],
            )
            bra_o = self.H_post_mat[r_odd][yo, :].conj()
            bra_e = self.H_post_mat[r_even][ye, :].conj()
            bra_all = torch.einsum("oa,eb->oeab", bra_o, bra_e).reshape(-1, D * D)
            n_tot = bra_all.shape[0]
            chunk = max(1, min(n_tot, (1 << 24) // (D * D)))
            K_chunks = []
            psi_np = self.psi_pairs[m + 1]
            for s0 in range(0, n_tot, chunk):
                b_ch = self._apply_v2_pair(bra_all[s0 : s0 + chunk], m, adjoint=True)
                T = b_ch.view(-1, D, D).conj()
                K_chunks.append(torch.einsum("sab,bc->sca", T, psi_np))
            Ks.append(torch.cat(K_chunks, dim=0) if len(K_chunks) > 1 else K_chunks[0])

        row_start = (ny - 1) * nx
        x_last = x_sample[row_start : row_start + nx]
        k_last = kept_mask[row_start : row_start + nx]
        Hl = self.H_post_mat[ny - 1]

        def finish_from_rho(rho: torch.Tensor, m_start: int) -> np.ndarray:
            for m in range(m_start, ny // 2 - 1):
                K = Ks[m]
                KR = torch.matmul(K, rho)
                rho_n = torch.einsum("sca,sda->cd", KR, K.conj())
                rho = rho_n / rho_n.diagonal().real.sum().clamp_min(1e-300)
            rho_f = Hl @ rho @ Hl.conj().T
            p_last = rho_f.diagonal().real.clamp_min(0.0)
            p_last = p_last / p_last.sum().clamp_min(1e-300)
            p_last_t = p_last.view((2,) * nx)
            p1_out = np.full(nx, np.nan, dtype=np.float64)
            for c in range(nx):
                if not k_last[c]:
                    continue
                slc = [int(x_last[j]) if (j < c and k_last[j]) else slice(None) for j in range(nx)]
                sub = p_last_t[tuple(slc)]
                rem_j = [j for j in range(nx) if not (j < c and k_last[j])]
                t_ax = rem_j.index(c)
                o_ax = tuple(ax for ax in range(len(rem_j)) if ax != t_ax)
                pair = sub.sum(dim=o_ax) if o_ax else sub
                den = float((pair[0] + pair[1]).item())
                p1_out[c] = (float(pair[1].item()) / den) if den > 1e-30 else 0.5
            return p1_out

        y0s = self._enumerate_row_completions(x_sample[0:nx], kept_mask[0:nx])
        psi01 = self.H_post_mat[0] @ self.psi_pairs[0]
        vecs = psi01[y0s, :]
        p_full = finish_from_rho(vecs.T @ vecs.conj(), 0)

        p_wins: dict[int, np.ndarray] = {}
        for w in even_windows:
            sr = ny - 1 - w
            assert sr >= 1 and sr % 2 == 1, f"Expected odd start_row for even ny={ny}, even w={w}"
            m_st = (sr - 1) // 2
            pp = self.psi_pairs[m_st]
            p_wins[w] = finish_from_rho(pp.T @ pp.conj(), m_st)
        return p_full, p_wins


def _exact_sv_probs_cpu(n: int, gate_list: list[tuple[np.ndarray, tuple[int, int]]]) -> np.ndarray:
    psi = np.zeros((2,) * n, dtype=np.complex128)
    psi[(0,) * n] = 1.0
    for mat, (q0, q1) in gate_list:
        U4 = mat.reshape(2, 2, 2, 2)
        psi = np.tensordot(U4, psi, axes=([2, 3], [q0, q1]))
        rem = [a for a in range(n) if a not in (q0, q1)]
        cur = [q0, q1] + rem
        psi = np.transpose(psi, [cur.index(i) for i in range(n)])
    return np.real(psi * psi.conj())


# ===========================================================================
# Part 2 (Exp 8A): V100 Light-Cone TN Strip Contraction Scaling up to L = 48
# ===========================================================================

def build_lightcone_double_layer_tn(
    ny: int,
    nx: int,
    depth: int,
    gates_by_layer: list[list[tuple[np.ndarray, int, int]]],
    measured_bits: dict[int, int],
) -> tuple[list[np.ndarray], list[list[str]]]:
    active_cone = set(measured_bits.keys())
    kept_gates: list[list[tuple[np.ndarray, int, int]]] = [[] for _ in range(depth)]
    for l in range(depth - 1, -1, -1):
        new_cone = set(active_cone)
        for mat, u, v in gates_by_layer[l]:
            if u in active_cone or v in active_cone:
                kept_gates[l].append((mat, u, v))
                new_cone.add(u); new_cone.add(v)
        active_cone = new_cone

    ket_wire = {q: f"k_{q}_0" for q in active_cone}
    bra_wire = {q: f"b_{q}_0" for q in active_cone}
    ket_step = {q: 0 for q in active_cone}
    bra_step = {q: 0 for q in active_cone}
    tensors: list[np.ndarray] = []
    indices: list[list[str]] = []
    ket0 = np.array([1.0, 0.0], dtype=np.complex128)
    for q in sorted(active_cone):
        tensors.append(ket0); indices.append([ket_wire[q]])
        tensors.append(ket0); indices.append([bra_wire[q]])
    for l in range(depth):
        for mat, u, v in kept_gates[l]:
            U4 = mat.reshape(2, 2, 2, 2)
            ket_step[u] += 1; ket_step[v] += 1
            ku, kv = f"k_{u}_{ket_step[u]}", f"k_{v}_{ket_step[v]}"
            tensors.append(U4); indices.append([ku, kv, ket_wire[u], ket_wire[v]])
            ket_wire[u], ket_wire[v] = ku, kv
            bra_step[u] += 1; bra_step[v] += 1
            bu, bv = f"b_{u}_{bra_step[u]}", f"b_{v}_{bra_step[v]}"
            tensors.append(U4.conj()); indices.append([bu, bv, bra_wire[u], bra_wire[v]])
            bra_wire[u], bra_wire[v] = bu, bv
    basis = [np.array([1.0, 0.0], dtype=np.complex128), np.array([0.0, 1.0], dtype=np.complex128)]
    eye2 = np.eye(2, dtype=np.complex128)
    for q in sorted(active_cone):
        if q in measured_bits:
            vec = basis[measured_bits[q]]
            tensors.append(vec); indices.append([ket_wire[q]])
            tensors.append(vec); indices.append([bra_wire[q]])
        else:
            tensors.append(eye2); indices.append([ket_wire[q], bra_wire[q]])
    return tensors, indices


def _find_cotengra_tree_from_shapes(
    shapes: list[tuple[int, ...]],
    indices: list[list[str]],
    max_size_cap: int = 1 << 26,
):
    """Find a FLOP-minimizing contraction tree subject to a single-GPU peak
    tensor-size cap (`max_size_cap = 2^26` complex128 elements = 1 GiB by default,
    well within 32 GiB V100 memory), avoiding artificial FLOP blow-ups caused by
    unconstrained `minimize='size'` reconfiguration.
    """
    import cotengra as ctg
    sym_map: dict[str, str] = {}
    size_dict: dict[str, int] = {}
    inputs: list[tuple[str, ...]] = []
    for shp, idx in zip(shapes, indices):
        syms = [sym_map.setdefault(lab, ctg.get_symbol(len(sym_map))) for lab in idx]
        for s, dim in zip(syms, shp):
            size_dict[s] = dim
        inputs.append(tuple(syms))

    cands = []
    for cm in (0.1, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0):
        path_g = ctg.GreedyOptimizer(costmod=cm)(inputs, (), size_dict)
        cands.append(ctg.ContractionTree.from_path(inputs, (), size_dict, path=path_g))

    for seed in range(42, 48):
        rg = ctg.RandomGreedyOptimizer(
            max_repeats=64, costmod=(0.05, 2.0), temperature=(0.001, 0.25),
            seed=seed, parallel=False,
        )
        cands.append(rg.search(inputs, (), size_dict))

    feasible = [tr for tr in cands if tr.max_size() <= max_size_cap]
    if not feasible:
        for tr in sorted(cands, key=lambda t: (int(t.max_size()), float(t.total_flops())))[:2]:
            if tr.max_size() <= (max_size_cap << 6):
                tr_sz = tr.copy()
                tr_sz.subtree_reconfigure_(subtree_size=6, minimize="size", maxiter_auto_cap=160)
                if tr_sz.max_size() <= max_size_cap:
                    feasible.append(tr_sz)

    if feasible:
        seen: set[tuple[int, int]] = set()
        uniq = []
        for tr in sorted(feasible, key=lambda t: (float(t.total_flops()), int(t.max_size()))):
            key = (int(tr.max_size()), int(round(1000.0 * np.log10(max(1.0, float(tr.total_flops()))))))
            if key not in seen:
                seen.add(key)
                uniq.append(tr)
        top = uniq[:2]
        pool = list(top)
        for tr in top:
            if float(tr.total_flops()) > 1e6:
                for min_mode in ("flops", "combo-64"):
                    tr_f = tr.copy()
                    tr_f.subtree_reconfigure_(subtree_size=6, minimize=min_mode, maxiter_auto_cap=160)
                    if tr_f.max_size() <= max_size_cap:
                        pool.append(tr_f)
        best = min(pool, key=lambda t: (float(t.total_flops()), int(t.max_size())))
        return best, inputs, size_dict

    best = min(cands, key=lambda t: (int(t.max_size()), float(t.total_flops())))
    best.subtree_reconfigure_(subtree_size=6, minimize="size", maxiter_auto_cap=160)
    return best, inputs, size_dict


def _find_cotengra_tree(tensors: list[np.ndarray], indices: list[list[str]], max_size_cap: int = 1 << 26):
    tr, _, _ = _find_cotengra_tree_from_shapes([tuple(a.shape) for a in tensors], indices, max_size_cap=max_size_cap)
    return tr


def _path_worker_8a(task: tuple[int, list[tuple[int, ...]], list[list[str]]]):
    idx_task, shapes, indices = task
    tr, inputs, size_dict = _find_cotengra_tree_from_shapes(shapes, indices)
    return idx_task, inputs, size_dict, tr.get_path()


def run_unit_test_8a_v100(device: str) -> None:
    print(f"[Unit Test 8A] Verifying light-cone TN + PyTorch ({device}) == 2^20 statevector on 4x5 (d=6)...", flush=True)
    ny, nx, depth = 4, 5, 6
    n = ny * nx
    circ = ExactShallowHaarCircuit(ny, nx, depth, seed=80808, device=device)
    probs = _exact_sv_probs_cpu(n, circ.gate_list_global)

    layers_pairs = four_matching_layers(ny, nx, depth)
    gbl, idx = [], 0
    for pairs in layers_pairs:
        gbl.append([(circ.gate_list_global[idx + k][0], u, v) for k, (u, v) in enumerate(pairs)])
        idx += len(pairs)
    rng = np.random.default_rng(123)
    x_s = rng.integers(0, 2, size=n, dtype=np.uint8)
    kept = np.ones(n, dtype=bool); kept[2] = False; kept[7] = False
    target = (ny - 1) * nx + 2
    meas = {q: int(x_s[q]) for q in range((ny - 2) * nx, target + 1) if kept[q]}
    tensors, indices = build_lightcone_double_layer_tn(ny, nx, depth, gbl, meas)
    tree = _find_cotengra_tree(tensors, indices)
    t_dev = [torch.from_numpy(np.ascontiguousarray(a)).to(device=device, dtype=torch.complex128) for a in tensors]
    val_tn = float(np.real(complex(tree.contract(t_dev, backend="torch").item())))
    keep_ax = sorted(meas.keys())
    val_sv = float(probs.sum(axis=tuple(q for q in range(n) if q not in keep_ax))[tuple(meas[q] for q in keep_ax)])
    assert abs(val_tn - val_sv) < 1e-12, f"8A mismatch: {val_tn} vs {val_sv}"
    print(f"[Unit Test 8A] PASSED! (|TN - SV| = {abs(val_tn - val_sv):.2e} < 1e-12)", flush=True)


def run_exp8a_v100(out_dir: Path) -> None:
    import cotengra as ctg

    rng = np.random.default_rng(20261223)
    configs = [
        ("interior_bulk", 4, 1, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48]),
        ("interior_bulk", 4, 2, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48]),
        ("interior_bulk", 4, 3, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48]),
        ("interior_bulk", 6, 1, [6, 8, 10, 12, 16, 20, 24, 28, 32]),
        ("interior_bulk", 6, 2, [6, 8, 10, 12, 16, 20]),
        ("last_row",      4, 1, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48]),
        ("last_row",      4, 3, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40, 48]),
        ("last_row",      6, 1, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40]),
        ("last_row",      6, 2, [6, 8, 10, 12, 16, 20, 24, 28, 32, 40]),
    ]

    # Phase 1 (pure CPU, before CUDA init): build deterministic TN cases & find FLOP-optimal paths in parallel
    cases = []
    worker_tasks = []
    for row_regime, depth, w, Ls in configs:
        for L in Ls:
            n = L * L
            layers_pairs = four_matching_layers(L, L, depth)
            gbl = [[(haar_unitary(4, rng, special=True), u, v) for u, v in pairs] for pairs in layers_pairs]
            c = L // 2
            if row_regime == "last_row":
                r = L - 1
            else:
                cand_rows = list(range(w, L - 1)) or [min(w, L - 1)]
                center_r = 0.5 * (L - 1 + w)
                r = max(
                    cand_rows,
                    key=lambda rr: (
                        compute_column_sweep_cut(L, depth, w, rr, c)["col_sweep_cut_bits"],
                        compute_column_sweep_cut(L, depth, w, rr, c)["active_rows"],
                        compute_column_sweep_cut(L, depth, w, rr, c)["n_tensors"],
                        -abs(rr - center_r),
                    ),
                )
            target = r * L + c
            start_row = max(0, r - w)
            measured = {j: int(rng.integers(0, 2)) for j in range(start_row * L, target + 1)}
            tensors, indices = build_lightcone_double_layer_tn(L, L, depth, gbl, measured)
            cut_info = compute_column_sweep_cut(L, depth, w, r, c)
            idx_task = len(cases)
            cases.append((row_regime, depth, w, L, n, r, tensors, cut_info))
            worker_tasks.append((idx_task, [tuple(a.shape) for a in tensors], indices))

    n_workers = min(24, os.cpu_count() or 8)
    t_p0 = time.perf_counter()
    print(f"[Exp 8A] Finding FLOP-optimal contraction paths for {len(cases)} strips across {n_workers} CPU workers...", flush=True)
    paths_by_idx: dict[int, tuple] = {}
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        for idx_task, inputs, size_dict, path in ex.map(_path_worker_8a, worker_tasks):
            paths_by_idx[idx_task] = (inputs, size_dict, path)
    print(f"[Exp 8A] All {len(cases)} contraction paths found in {time.perf_counter() - t_p0:.1f}s.", flush=True)

    # Phase 2 (strictly sequential single-V100 GPU benchmark after all CPU workers exit)
    device = "cuda:0" if torch.cuda.is_available() else "cpu"
    run_unit_test_8a_v100(device)
    gpu_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "CPU"
    hw_label = f"1 x NVIDIA {gpu_name} (FP64 complex128)" if torch.cuda.is_available() else "CPU"
    print(f"\n=== Running Exp 8A: V100 Strip Contraction Scaling up to 2,304 Qubits on {hw_label} ===", flush=True)

    records: list[dict] = []
    for idx_task, (row_regime, depth, w, L, n, r, tensors, cut_info) in enumerate(cases):
        inputs, size_dict, path = paths_by_idx[idx_task]
        tree = ctg.ContractionTree.from_path(inputs, (), size_dict, path=path)
        width = float(tree.contraction_width())
        cost_log10 = float(np.log10(max(1.0, float(tree.contraction_cost()))))

        site_gpu_ms = None
        if width <= 27.0:
            try:
                t_gpu = [torch.from_numpy(np.ascontiguousarray(a)).to(device=device, dtype=torch.complex128) for a in tensors]
                for _ in range(2):
                    _ = tree.contract(t_gpu, backend="torch")
                if torch.cuda.is_available():
                    torch.cuda.synchronize(device)
                t0 = time.perf_counter()
                for _ in range(3):
                    _ = tree.contract(t_gpu, backend="torch")
                if torch.cuda.is_available():
                    torch.cuda.synchronize(device)
                single_ms = 1000.0 * (time.perf_counter() - t0) / 3.0
                site_gpu_ms = 2.0 * single_ms
                del t_gpu
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
            except RuntimeError as e:
                print(f"    (OOM/skip at width 2^{width:.1f}: {e})", flush=True)
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()

        rec = {
            "hardware": hw_label,
            "row_regime": row_regime,
            "target_row": r,
            "depth": depth,
            "L": L,
            "n": n,
            "w": w,
            "n_active_tensors": len(tensors),
            "active_rows": cut_info["active_rows"],
            "col_sweep_cut_bits": cut_info["col_sweep_cut_bits"],
            "contraction_width_log2": width,
            "contraction_cost_log10": cost_log10,
            "site_gpu_time_ms": site_gpu_ms,
            "est_full_sample_sec": (n * site_gpu_ms / 1000.0) if site_gpu_ms is not None else None,
        }
        records.append(rec)
        t_str = f"{site_gpu_ms:7.2f} ms/site -> {rec['est_full_sample_sec']:7.2f} s/sample" if site_gpu_ms is not None else "path-only (>2^27)"
        print(f"  [{row_regime:13s}] d={depth} w={w} L={L:2d} (n={n:4d}) | cut={cut_info['col_sweep_cut_bits']:2d}b tw=2^{width:4.1f} fl=10^{cost_log10:5.2f} | {t_str}", flush=True)

    out_path = out_dir / "exp8a_runtime_v100.json"
    with out_path.open("w") as f:
        json.dump({"hardware": hw_label, "records": records}, f, indent=2)
    print(f"Saved {len(records)} V100 runtime records to {out_path}", flush=True)


# ===========================================================================
# Part 3 (Exp 8B): Multi-V100 192-Qubit Haar (24x8, d=6) Wide Windows w=12..22
# ===========================================================================

def _worker_exp8b_gpu(args):
    gpu_id, ny, nx, depth, windows, k_list, n_shots, seeds = args
    device = f"cuda:{gpu_id}" if torch.cuda.is_available() else "cpu"
    if torch.cuda.is_available():
        torch.cuda.set_device(gpu_id)
    n = ny * nx
    recs = []
    for seed in seeds:
        circ = ExactShallowHaarCircuit(ny, nx, depth, seed=seed, device=device)
        rng_g = torch.Generator(device=device)
        rng_g.manual_seed(int(seed * 733 + 19))
        xs = circ.sample_ideal_bitstrings(n_shots, rng_g)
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
                p_full, p_wins = circ.eval_full_and_even_windows(x0, kept, windows)
                valid = ~np.isnan(p_full)
                for w in windows:
                    deltas_w[w].append(float(np.sum(np.abs(p_full[valid] - p_wins[w][valid]))) / float(nx))
            recs.append({
                "seed": seed,
                "k": k,
                "last_delta": {str(w): float(np.mean(deltas_w[w])) for w in windows},
            })
        del circ
        if torch.cuda.is_available():
            torch.cuda.empty_cache()
    return recs


def run_unit_test_8b_cpu() -> None:
    """Run in parent BEFORE spawning CUDA workers (strictly on CPU so CUDA is not initialized before spawn)."""
    print("[Unit Test 8B] Verifying single-pass ExactShallowHaarCircuit == 2^20 statevector on 4x5 (d=6)...", flush=True)
    ny, nx, depth = 4, 5, 6
    n = ny * nx
    circ = ExactShallowHaarCircuit(ny, nx, depth, seed=80808, device="cpu")
    probs = _exact_sv_probs_cpu(n, circ.gate_list_global)
    rng = np.random.default_rng(123)
    x_s = rng.integers(0, 2, size=n, dtype=np.uint8)
    kept = np.ones(n, dtype=bool); kept[2] = False; kept[7] = False; kept[16] = False
    p_full, p_wins = circ.eval_full_and_even_windows(x_s, kept, [2])
    for sr, arr_chk in [(0, p_full), (ny - 1 - 2, p_wins[2])]:
        for c in range(nx):
            target = (ny - 1) * nx + c
            if not kept[target]:
                continue
            cond_sites = [q for q in range(sr * nx, target) if kept[q]]
            keep_ax = cond_sites + [target]
            p_sub = probs.sum(axis=tuple(q for q in range(n) if q not in keep_ax))
            pair = p_sub[tuple(int(x_s[q]) for q in cond_sites)]
            p1_sv = float(pair[1] / (pair[0] + pair[1]))
            assert abs(arr_chk[c] - p1_sv) < 1e-12, f"8B mismatch: {arr_chk[c]} vs {p1_sv}"
    print("[Unit Test 8B] PASSED! (max conditional probability error < 1e-12)", flush=True)


def run_exp8b_v100(out_dir: Path) -> None:
    run_unit_test_8b_cpu()
    n_gpus = torch.cuda.device_count() if torch.cuda.is_available() else 1
    print(f"\n=== Running Exp 8B: Exact 192-Qubit Haar (24x8, d=6) Wide Windows w=12..22 on {n_gpus} x V100 GPUs ===", flush=True)
    ny, nx, depth = 24, 8, 6
    windows = [12, 14, 16, 18, 20, 22]
    k_list = [0, 1, 2, 4, 8, 12, 16, 24]
    n_circ, n_shots = 64, 12
    base_seed = 4000000  # Exact match with Exp 6A (`24x8_d6_hi`)!
    seeds_all = list(range(base_seed, base_seed + n_circ))
    shards = [seeds_all[g::n_gpus] for g in range(n_gpus)]

    t0 = time.time()
    ctx = mp.get_context("spawn")
    all_recs = []
    with ProcessPoolExecutor(max_workers=n_gpus, mp_context=ctx) as ex:
        tasks = [(g, ny, nx, depth, windows, k_list, n_shots, shards[g]) for g in range(n_gpus) if shards[g]]
        for r in ex.map(_worker_exp8b_gpu, tasks):
            all_recs.extend(r)

    by_k = {}
    for k in k_list:
        sub = sorted([r for r in all_recs if r["k"] == k], key=lambda x: x["seed"])
        means, ses = {}, {}
        for w in windows:
            arr = np.array([r["last_delta"][str(w)] for r in sub], dtype=np.float64)
            means[str(w)] = float(np.mean(arr))
            ses[str(w)] = float(np.std(arr, ddof=1) / math.sqrt(len(arr)))
        by_k[str(k)] = {"mean": means, "se": ses, "n_circuits": len(sub)}
        print(f"  k={k:2d} (gamma={k/192:.4f}): " + " ".join(f"w={w}:{means[str(w)]:.5f}" for w in windows), flush=True)

    payload = {
        "ny": ny, "nx": nx, "n": ny * nx, "depth": depth,
        "windows": windows, "k_list": k_list,
        "n_circuits": n_circ, "n_shots": n_shots,
        "base_seed": base_seed,
        "elapsed_sec": time.time() - t0,
        "by_k": by_k,
    }
    out_path = out_dir / "exp8b_haar192_wide_windows.json"
    with out_path.open("w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved Exp 8B wide-window 192-qubit Haar data ({payload['elapsed_sec']:.1f}s) to {out_path}", flush=True)


# ===========================================================================
# Part 4 (Exp 8C): Exact Mid-Circuit 2Q Gate Depolarizing + Readout Clifford QEC
# ===========================================================================

def _eval_one_noisy_clifford_trial(
    ny: int,
    nx: int,
    depth: int,
    w: int,
    p_gate: float,
    p_ro_flip: float,
    seed: int,
) -> float:
    n = ny * nx
    layers = four_matching_layers(ny, nx, depth)
    seqs, max_len = _get_cliff2_gate_seqs()
    rng = np.random.default_rng(seed)

    p_rep_gate = min(1.0, (16.0 / 15.0) * p_gate)
    gamma_ro = min(1.0, 2.0 * p_ro_flip)

    layer_data = []
    n_resets = 0
    for pairs in layers:
        gids = rng.integers(0, len(seqs), size=len(pairs))
        faults = rng.random(len(pairs)) < p_rep_gate if p_rep_gate > 0.0 else np.zeros(len(pairs), dtype=bool)
        n_resets += 2 * int(np.sum(faults))
        layer_data.append((pairs, [seqs[int(g)] for g in gids], faults))

    N_tot = n + 2 * n_resets
    instructions: list[tuple[str, np.ndarray, np.ndarray | None]] = []
    next_anc = n

    for pairs, l_seqs, faults in layer_data:
        for step in range(max_len):
            h_t, s_t, cu_t, cv_t = [], [], [], []
            for (u, v), seq in zip(pairs, l_seqs):
                if step < len(seq):
                    op = seq[step]
                    if op == 0: h_t.append(u)
                    elif op == 1: h_t.append(v)
                    elif op == 2: s_t.append(u)
                    elif op == 3: s_t.append(v)
                    else: cu_t.append(u); cv_t.append(v)
            if h_t: instructions.append(("H", np.array(h_t, dtype=np.int64), None))
            if s_t: instructions.append(("S", np.array(s_t, dtype=np.int64), None))
            if cu_t: instructions.append(("CX", np.array(cu_t, dtype=np.int64), np.array(cv_t, dtype=np.int64)))

        if np.any(faults):
            a1_l, a2_l, q_l = [], [], []
            for (u, v), flt in zip(pairs, faults):
                if flt:
                    for q in (u, v):
                        a1_l.append(next_anc)
                        a2_l.append(next_anc + 1)
                        q_l.append(q)
                        next_anc += 2
            a1_a = np.array(a1_l, dtype=np.int64)
            a2_a = np.array(a2_l, dtype=np.int64)
            q_a = np.array(q_l, dtype=np.int64)
            instructions.append(("H", a1_a, None))
            instructions.append(("CX", a1_a, a2_a))
            instructions.append(("CX", q_a, a1_a))
            instructions.append(("CX", a1_a, q_a))
            instructions.append(("CX", q_a, a1_a))

    cols_packed = _evolve_purified_frames_uint64(N_tot, n, instructions)
    kept = (rng.random(n) >= gamma_ro).astype(np.uint8)
    return float(compute_tv_ub_purified(cols_packed, kept, ny, nx, N_tot, w))


def run_unit_test_8c() -> None:
    print("[Unit Test 8C] Non-vacuous check: Bell-purified uint64 GF(2) == 2^8 x 2^8 density matrix on 4x2 (d=6)...", flush=True)
    H1 = np.array([[1, 1], [1, -1]], dtype=np.complex128) / math.sqrt(2.0)
    S1 = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    CNOT01 = np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]], dtype=np.complex128).reshape(2,2,2,2)

    def dm_1q(rho_t, U, q, n):
        rho_t = np.tensordot(U, rho_t, axes=([1], [q])); rho_t = np.moveaxis(rho_t, 0, q)
        rho_t = np.tensordot(U.conj(), rho_t, axes=([1], [n + q])); return np.moveaxis(rho_t, 0, n + q)
    def dm_cnot(rho_t, u, v, n):
        rho_t = np.tensordot(CNOT01, rho_t, axes=([2, 3], [u, v]))
        cur = [u, v] + [a for a in range(2 * n) if a not in (u, v)]
        rho_t = np.transpose(rho_t, [cur.index(i) for i in range(2 * n)])
        rho_t = np.tensordot(CNOT01.conj(), rho_t, axes=([2, 3], [n + u, n + v]))
        cur_b = [n + u, n + v] + [a for a in range(2 * n) if a not in (n + u, n + v)]
        return np.transpose(rho_t, [cur_b.index(i) for i in range(2 * n)])
    def dm_reset_1q(rho_t, q, n):
        tr_q = np.trace(rho_t, axis1=q, axis2=n + q)
        out = np.zeros_like(rho_t)
        for s in (0, 1):
            idx = [slice(None)] * (2 * n); idx[q] = s; idx[n + q] = s
            out[tuple(idx)] = 0.5 * tr_q
        return out

    seqs, _ = _get_cliff2_gate_seqs()
    ny, nx, depth, w = 4, 2, 6, 1
    n = ny * nx
    layers = four_matching_layers(ny, nx, depth)
    nonzero_with_resets = 0
    for trial in range(24):
        rng = np.random.default_rng(1000 + trial)
        rho_t = np.zeros((2,) * (2 * n), dtype=np.complex128); rho_t[(0,) * (2 * n)] = 1.0
        ops_rec, n_resets = [], 0
        for pairs in layers:
            for u, v in pairs:
                seq = seqs[int(rng.integers(0, len(seqs)))]
                flt = bool(rng.random() < 0.06)
                ops_rec.append((u, v, seq, flt))
                if flt: n_resets += 2
        N_tot = n + 2 * n_resets
        instructions: list[tuple[str, np.ndarray, np.ndarray | None]] = []
        next_anc = n
        for u, v, seq, flt in ops_rec:
            for op in seq:
                if op == 0: rho_t = dm_1q(rho_t, H1, u, n); instructions.append(("H", np.array([u]), None))
                elif op == 1: rho_t = dm_1q(rho_t, H1, v, n); instructions.append(("H", np.array([v]), None))
                elif op == 2: rho_t = dm_1q(rho_t, S1, u, n); instructions.append(("S", np.array([u]), None))
                elif op == 3: rho_t = dm_1q(rho_t, S1, v, n); instructions.append(("S", np.array([v]), None))
                else: rho_t = dm_cnot(rho_t, u, v, n); instructions.append(("CX", np.array([u]), np.array([v])))
            if flt:
                for q in (u, v):
                    rho_t = dm_reset_1q(rho_t, q, n)
                    a1, a2 = next_anc, next_anc + 1; next_anc += 2
                    a1_a, a2_a, q_a = np.array([a1]), np.array([a2]), np.array([q])
                    instructions.append(("H", a1_a, None))
                    instructions.append(("CX", a1_a, a2_a))
                    instructions.append(("CX", q_a, a1_a))
                    instructions.append(("CX", a1_a, q_a))
                    instructions.append(("CX", q_a, a1_a))

        probs = np.real(np.diag(rho_t.reshape(1 << n, 1 << n))).reshape((2,) * n)
        cols_packed = _evolve_purified_frames_uint64(N_tot, n, instructions)
        kept = (rng.random(n) >= 0.08).astype(np.uint8)
        tv_gf2 = compute_tv_ub_purified(cols_packed, kept, ny, nx, N_tot, w)

        tv_dm = 0.0
        for i in range(w * nx, n):
            if not kept[i]: continue
            r_i = i // nx
            full_pre = [j for j in range(i) if kept[j]]
            win_pre = [j for j in range((r_i - w) * nx, i) if kept[j]]
            def cond_d(pre):
                keep_axes = pre + [i]
                p_sub = probs.sum(axis=tuple(q for q in range(n) if q not in keep_axes))
                p_pre = p_sub.sum(axis=-1)
                return p_pre, np.where(p_pre > 1e-15, p_sub[..., 1] / np.maximum(p_pre, 1e-30), 0.5)
            p_f, p1_f = cond_d(full_pre); _, p1_w = cond_d(win_pre)
            p1_w_b = p1_w.reshape((1,) * (len(full_pre) - len(win_pre)) + p1_w.shape)
            tv_dm += float(np.sum(p_f * np.abs(p1_f - p1_w_b)))
        assert abs(tv_dm - tv_gf2) < 1e-12, f"8C mismatch: {tv_dm} vs {tv_gf2}"
        if tv_dm > 0 and n_resets > 0:
            nonzero_with_resets += 1
    assert nonzero_with_resets >= 2, f"Unit Test 8C vacuous: {nonzero_with_resets}"
    print(f"[Unit Test 8C] PASSED! ({nonzero_with_resets} non-zero trials with mid-circuit resets matched DM to < 1e-12)", flush=True)


def _worker_exp8c(args):
    L, depth, w, p_gate, p_ro, seeds = args
    return [_eval_one_noisy_clifford_trial(L, L, depth, w, p_gate, p_ro, int(s)) for s in seeds]


def run_exp8c_qec_midcircuit(out_dir: Path) -> None:
    run_unit_test_8c()
    n_workers = min(24, os.cpu_count() or 8)
    print(f"\n=== Running Exp 8C: Mid-Circuit 2Q Gate + Readout Fault QEC Benchmarks (L=16..64, {n_workers} workers) ===", flush=True)
    depth, w = 10, 8
    Ls = [16, 20, 24, 28, 32, 40, 48, 64]
    c_tots = [0.0, 0.4, 0.8, 1.2, 1.8, 2.5, 3.5, 5.0, 7.5, 11.0]
    c_ros = [0.0, 0.8, 1.4, 2.0, 2.6, 3.3, 4.2, 5.5, 7.5]

    def interp_crossing(ps_arr: np.ndarray, ys_arr: np.ndarray, target: float = 0.10) -> float | None:
        for i in range(1, len(ys_arr)):
            if ys_arr[i - 1] >= target >= ys_arr[i]:
                y0, y1 = math.log(max(ys_arr[i - 1], 1e-9)), math.log(max(ys_arr[i], 1e-9))
                p0, p1 = float(ps_arr[i - 1]), float(ps_arr[i])
                if p0 > 0:
                    lp = math.log(p0) + (math.log(target) - y0) / (y1 - y0) * (math.log(p1) - math.log(p0))
                    return math.exp(lp)
                return p0 + (target - float(ys_arr[i - 1])) / float(ys_arr[i] - ys_arr[i - 1]) * (p1 - p0)
        return None

    data_by_L = {}
    ro_by_L = {}
    t0 = time.time()
    ctx = mp.get_context("spawn")
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=ctx) as ex:
        for L in Ls:
            n_L = L * L
            n_circ = 2048 if L <= 32 else (1024 if L <= 48 else 512)
            n_gates = sum(len(p) for p in four_matching_layers(L, L, depth))
            curves = []
            for idx_c, c_val in enumerate(c_tots):
                p_L = c_val / float(depth * n_L)
                base_seed = 900000 + L * 20000 + idx_c * 2048
                seeds_all = list(range(base_seed, base_seed + n_circ))
                shards = [seeds_all[i::n_workers] for i in range(n_workers)]
                vals = []
                for res in ex.map(_worker_exp8c, [(L, depth, w, p_L, p_L, sh) for sh in shards if sh]):
                    vals.extend(res)
                arr = np.array(vals, dtype=np.float64)
                curves.append({
                    "c_scaled": c_val,
                    "p_gate_L": p_L,
                    "p_ro_flip_L": p_L,
                    "expected_gate_faults": n_gates * p_L,
                    "tv_ub_mean": float(np.mean(arr)),
                    "tv_ub_se": float(np.std(arr, ddof=1) / math.sqrt(len(arr))),
                    "n_nonzero": int(np.sum(arr > 0)),
                    "n_circuits": n_circ,
                })

            ps = np.array([pt["p_gate_L"] for pt in curves])
            ys = np.array([pt["tv_ub_mean"] for pt in curves])
            p_star = interp_crossing(ps, ys, 0.10)

            data_by_L[f"L{L}"] = {
                "L": L, "n_L": n_L, "depth": depth, "w": w, "n_gates": n_gates,
                "p_gate_L_star_tv010": p_star,
                "curves": curves,
            }

            # Direct Bernoulli readout-only scan (p_gate = 0, p_ro_flip = gamma_ro / 2)
            n_circ_ro = 2048 if L <= 48 else 1024
            ro_curves = []
            for idx_r, c_ro in enumerate(c_ros):
                gamma_ro = c_ro / float(n_L)
                p_ro_flip = 0.5 * gamma_ro
                base_seed_ro = 5900000 + L * 30000 + idx_r * 2048
                seeds_ro = list(range(base_seed_ro, base_seed_ro + n_circ_ro))
                shards_ro = [seeds_ro[i::n_workers] for i in range(n_workers)]
                vals_ro = []
                for res in ex.map(_worker_exp8c, [(L, depth, w, 0.0, p_ro_flip, sh) for sh in shards_ro if sh]):
                    vals_ro.extend(res)
                arr_ro = np.array(vals_ro, dtype=np.float64)
                ro_curves.append({
                    "c_ro_gamma": c_ro,
                    "gamma_ro_L": gamma_ro,
                    "p_ro_flip_L": p_ro_flip,
                    "tv_ub_mean": float(np.mean(arr_ro)),
                    "tv_ub_se": float(np.std(arr_ro, ddof=1) / math.sqrt(len(arr_ro))),
                    "n_nonzero": int(np.sum(arr_ro > 0)),
                    "n_circuits": n_circ_ro,
                })
            ps_ro = np.array([pt["p_ro_flip_L"] for pt in ro_curves])
            ys_ro = np.array([pt["tv_ub_mean"] for pt in ro_curves])
            p_ro_star = interp_crossing(ps_ro, ys_ro, 0.10)
            ro_by_L[f"L{L}"] = {
                "L": L, "n_L": n_L, "depth": depth, "w": w,
                "p_ro_flip_L_star_tv010": p_ro_star,
                "gamma_ro_L_star_tv010": (2.0 * p_ro_star if p_ro_star is not None else None),
                "curves": ro_curves,
            }

            p_s = f"{p_star:.3e} (n*p*={n_L*p_star:.4f})" if p_star is not None else "N/A"
            pr_s = f"{p_ro_star:.3e} (n*gamma*={2*n_L*p_ro_star:.4f})" if p_ro_star is not None else "N/A"
            print(f"  L={L:2d} (n_L={n_L:4d}): full p_L*={p_s} | ro p_ro*={pr_s} | TVs={[round(x,3) for x in ys]}", flush=True)

    payload = {
        "depth": depth, "w": w, "Ls": Ls, "c_tots": c_tots, "c_ros": c_ros,
        "noise_model": "Every 2Q gate has depolarizing Pauli error p_L (replacement 16/15 p_L to I_4/4) + readout bit-flip p_L (replacement 2 p_L)",
        "elapsed_sec": time.time() - t0,
        "data": data_by_L,
        "readout_only_data": ro_by_L,
    }
    out_path = out_dir / "exp8c_qec_midcircuit_clifford.json"
    with out_path.open("w") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved Exp 8C mid-circuit & readout-only QEC data ({payload['elapsed_sec']:.1f}s) to {out_path}", flush=True)


def main() -> None:
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    which = os.environ.get("EXP8_PART", "all")
    if which == "unit":
        run_unit_test_8b_cpu()
        run_unit_test_8c()
        return
    if which in ("all", "8a"):
        run_exp8a_v100(out_dir)
    if which in ("all", "8b"):
        run_exp8b_v100(out_dir)
    if which in ("all", "8c"):
        run_exp8c_qec_midcircuit(out_dir)


if __name__ == "__main__":
    main()
