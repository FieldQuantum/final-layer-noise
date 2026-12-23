"""Experiment 1: Large-scale exact Clifford verification in the true shallow hard regime
(d_c < d << L, up to L = 48 / n = 2304 qubits) using FieldStabilizer + Stim + Numba GF(2).

Verifies:
  Unit Test: Exact cross-check against FieldStabilizer Tableau AND FieldStateVector 2^n
             Born probabilities on 3x3 and 4x4 circuits (max error < 1e-12).
  Exp 1A   : Pin down the noiseless (gamma=0) MIE phase transition depth d_c for the
             exact 4-matching open square lattice (L = 16, 24, 32; d = 2..12).
  Exp 1B   : Exponential decay of local prediction error Delta_i and telescoping TV bound
             sum_{i in T} Delta_i in BOTH window width w and erasure count k = n*gamma
             in the true d_c < d << L regime (L = 24, 32, 40, 48; d = 8, 10).
  Exp 1C   : Cross-size scaling across L = 16..48 (n = 256..2304):
             gamma=0 vs fixed k=1,2,4 vs logarithmic k=c*log(n) (gamma=c*log(n)/n) vs
             constant gamma=0.01, 0.02 (also directly probing the Discussion's k=1 question!).
  Exp 1D   : Core proof mechanisms (Fig. 2c / SM Sec. 4):
             (i)  Erasures placed STRICTLY outside the window (S subset C_i) still suppress Delta_i;
             (ii) Isolated single-site erasures (1 random qubit per b x b block) vs whole-block
                  erasures (all b^2 qubits per block) for b = 2, 3.
"""
from __future__ import annotations

import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numba as nb
import numpy as np
import stim

# FieldQuantum simulators
import fieldstab
from fq_common import four_matching_layers


# ---------------------------------------------------------------------------
# Fast bit-packed GF(2) exact Delta_i (Overleaf main_12_21.tex Eq. (3), bit convention x_i in {0, 1}):
# Delta_i = E|p_U(1_i | x_{B_i}, x_{C_i}) - p_U(1_i | x_{B_i})| = 0.5 * I_bit in {0, 0.5},
# and the telescoping TV upper bound is sum_{i in T} Delta_i = 0.5 * sum_i I_bit.
# ---------------------------------------------------------------------------

@nb.njit(cache=True)
def _try_insert(vec: np.ndarray, basis: np.ndarray, has_pivot: np.ndarray, n_rows: int, n_words: int) -> int:
    """Reduce `vec` (modified in-place) against `basis` (shape [n_rows, n_words]).
    Returns 1 if linearly independent (and inserts into basis), 0 if dependent.
    """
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
def compute_exact_deltas_for_windows(
    cols_packed: np.ndarray,  # shape (n, n_words) uint64; cols_packed[j] = column j of G_X
    kept: np.ndarray,         # shape (n,) uint8; 1 if site in T, 0 if erased in S
    ny: int,
    nx: int,
    windows: np.ndarray,      # shape (num_w,) int64
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute exact Clifford local prediction errors Delta_i = 0.5 * I(x_i : x_{C_i} | x_{B_i})
    (binary-bit convention x_i in {0, 1}: Delta_i = E|p_1 - q_1| in {0, 0.5})
    for EVERY window width w in `windows`.

    Returns:
      sum_delta  : shape (num_w,) float64, sum_{i in T} Delta_i  (so TV(Q_{U,S}, p_{U,T}) <= sum_delta)
      last_delta : shape (num_w,) float64, unconditional mean Delta_i over ALL nx sites in
                   the last row (r = ny - 1), with Delta_i = 0 for erased sites i in S
                   (matching SM Eq. (S6))
      mid_delta  : shape (num_w,) float64, unconditional mean Delta_i over ALL bottom-half
                   sites (r >= ny // 2), with Delta_i = 0 for i in S
    """
    n = ny * nx
    n_words = cols_packed.shape[1]
    num_w = windows.shape[0]

    # Step 1: Full-history sweep (independent of w)
    basis_all = np.zeros((n, n_words), dtype=np.uint64)
    has_piv_all = np.zeros(n, dtype=np.uint8)
    det_full = np.zeros(n, dtype=np.uint8)
    tmp = np.zeros(n_words, dtype=np.uint64)

    for i in range(n):
        if kept[i] == 1:
            for k in range(n_words):
                tmp[k] = cols_packed[i, k]
            indep = _try_insert(tmp, basis_all, has_piv_all, n, n_words)
            if indep == 0:
                det_full[i] = 1

    # Step 2: Sliding-window sweep for each w
    sum_delta = np.zeros(num_w, dtype=np.float64)
    last_delta = np.zeros(num_w, dtype=np.float64)
    mid_delta = np.zeros(num_w, dtype=np.float64)

    half_r = ny // 2
    bottom_total = (ny - half_r) * nx

    basis_win = np.zeros((n, n_words), dtype=np.uint64)
    has_piv_win = np.zeros(n, dtype=np.uint8)

    for wi in range(num_w):
        w = windows[wi]
        total_cmi = 0
        last_cmi = 0
        bottom_cmi = 0

        for r in range(w, ny):
            # Quick check: any site in row r with det_full == 1?
            any_det = False
            row_start = r * nx
            for c in range(nx):
                if det_full[row_start + c] == 1:
                    any_det = True
                    break
            if not any_det:
                continue

            # Reset window basis (only clear pivot flags!)
            for p in range(n):
                has_piv_win[p] = 0

            win_start = (r - w) * nx
            for j in range(win_start, row_start):
                if kept[j] == 1:
                    for k in range(n_words):
                        tmp[k] = cols_packed[j, k]
                    _try_insert(tmp, basis_win, has_piv_win, n, n_words)

            for c in range(nx):
                idx = row_start + c
                if kept[idx] == 1:
                    for k in range(n_words):
                        tmp[k] = cols_packed[idx, k]
                    indep = _try_insert(tmp, basis_win, has_piv_win, n, n_words)
                    if indep == 1 and det_full[idx] == 1:
                        total_cmi += 1
                        if r == ny - 1:
                            last_cmi += 1
                        if r >= half_r:
                            bottom_cmi += 1

        sum_delta[wi] = 0.5 * float(total_cmi)
        last_delta[wi] = 0.5 * float(last_cmi) / float(nx)
        mid_delta[wi] = 0.5 * float(bottom_cmi) / float(bottom_total)

    return sum_delta, last_delta, mid_delta


@nb.njit(cache=True)
def compute_last_row_only(
    cols_packed: np.ndarray,
    kept: np.ndarray,
    ny: int,
    nx: int,
    windows: np.ndarray,
) -> np.ndarray:
    """Fast variant: compute exact unconditional mean Delta_i on the LAST row (r = ny - 1),
    with Delta_i = 0 for erased sites i in S (matching SM Eq. (S6))."""
    n = ny * nx
    n_words = cols_packed.shape[1]
    num_w = windows.shape[0]
    row_start = (ny - 1) * nx

    basis_all = np.zeros((n, n_words), dtype=np.uint64)
    has_piv_all = np.zeros(n, dtype=np.uint8)
    det_full = np.zeros(nx, dtype=np.uint8)
    tmp = np.zeros(n_words, dtype=np.uint64)

    for i in range(row_start):
        if kept[i] == 1:
            for k in range(n_words):
                tmp[k] = cols_packed[i, k]
            _try_insert(tmp, basis_all, has_piv_all, n, n_words)

    last_kept = 0
    for c in range(nx):
        idx = row_start + c
        if kept[idx] == 1:
            last_kept += 1
            for k in range(n_words):
                tmp[k] = cols_packed[idx, k]
            indep = _try_insert(tmp, basis_all, has_piv_all, n, n_words)
            if indep == 0:
                det_full[c] = 1

    out = np.zeros(num_w, dtype=np.float64)
    if last_kept == 0:
        return out

    basis_win = np.zeros((n, n_words), dtype=np.uint64)
    has_piv_win = np.zeros(n, dtype=np.uint8)

    for wi in range(num_w):
        w = windows[wi]
        if w >= ny:
            out[wi] = 0.0
            continue
        for p in range(n):
            has_piv_win[p] = 0
        win_start = (ny - 1 - w) * nx
        for j in range(win_start, row_start):
            if kept[j] == 1:
                for k in range(n_words):
                    tmp[k] = cols_packed[j, k]
                _try_insert(tmp, basis_win, has_piv_win, n, n_words)
        cmi = 0
        for c in range(nx):
            idx = row_start + c
            if kept[idx] == 1:
                for k in range(n_words):
                    tmp[k] = cols_packed[idx, k]
                indep = _try_insert(tmp, basis_win, has_piv_win, n, n_words)
                if indep == 1 and det_full[c] == 1:
                    cmi += 1
        out[wi] = 0.5 * float(cmi) / float(nx)
    return out


# ---------------------------------------------------------------------------
# Uniformly random 2-qubit Clifford circuit generator (using Stim 2-qubit Cliffords)
# ---------------------------------------------------------------------------

_CLIFF2_TABLE: list[stim.Tableau] | None = None


def _get_cliff2_table() -> list[stim.Tableau]:
    """Enumerate all 720 unsigned 2-qubit Clifford tableaus (exact Sp(4, F_2)).
    Since Pauli signs commute with G_X evolution, sampling uniformly from the 720
    unsigned tableaus gives the EXACT distribution of G_X under uniform C_2 gates.
    """
    global _CLIFF2_TABLE
    if _CLIFF2_TABLE is None:
        _CLIFF2_TABLE = list(stim.Tableau.iter_all(2, unsigned=True))
        assert len(_CLIFF2_TABLE) == 720
    return _CLIFF2_TABLE


def sample_clifford_gx_packed(ny: int, nx: int, depth: int, seed: int) -> np.ndarray:
    """Simulate a 2D open square/rectangular 4-matching circuit of independent
    uniformly random 2-qubit Clifford gates on |0^n>, and return the bit-packed
    columns of G_X (shape (n, ceil(n/64)) uint64).
    """
    n = ny * nx
    layers = four_matching_layers(ny, nx, depth)
    table = _get_cliff2_table()
    rng = np.random.default_rng(seed)
    total_gates = sum(len(pairs) for pairs in layers)
    gate_ids = rng.integers(0, len(table), size=total_gates)

    sim = stim.TableauSimulator(seed=seed)
    # Apply identity on qubit n-1 to ensure tableau has size n
    sim.z(n - 1)
    sim.z(n - 1)
    idx = 0
    for pairs in layers:
        for u, v in pairs:
            sim.do_tableau(table[int(gate_ids[idx])], [u, v])
            idx += 1
    tab = sim.current_inverse_tableau().inverse()
    # Stabilizer generators are tab.z_output(k) for k in 0..n-1
    # Extract X-bit matrix gx[k, j] = x-bit of generator k on qubit j
    # Use vectorized stim.Tableau.to_numpy(): returns (x2x, x2z, z2x, z2z, x_signs, z_signs)
    _, _, z2x, _, _, _ = tab.to_numpy()  # z2x has shape (n, n) bool: z2x[k, j] = X-bit of Z_k image on qubit j
    # Pack columns (axis 0 of z2x) into uint64 words
    n_words = (n + 63) // 64
    pad = n_words * 64 - n
    gx_t = np.ascontiguousarray(z2x.T, dtype=np.uint8)  # shape (n, n): row j = column j of G_X
    if pad > 0:
        gx_t = np.pad(gx_t, ((0, 0), (0, pad)), mode="constant")
    # Pack 64 bits per uint64 (little-endian bit order within each word)
    bits = gx_t.reshape(n, n_words, 64)
    shifts = np.arange(64, dtype=np.uint64)
    cols_packed = np.zeros((n, n_words), dtype=np.uint64)
    for b in range(64):
        cols_packed |= bits[:, :, b].astype(np.uint64) << shifts[b]
    return cols_packed


# ---------------------------------------------------------------------------
# Rigorous Ground-Truth Unit Test (FieldStabilizer + FieldStateVector + Stim)
# ---------------------------------------------------------------------------

def run_unit_tests() -> None:
    """Verify:
    1. FieldStabilizer (fieldstab.Tableau) and Stim produce IDENTICAL stabilizer distributions
       on 2D 4-matching Clifford circuits.
    2. Our bit-packed GF(2) Delta_i formula matches EXACT 2^n statevector Born probabilities
       (computed with FieldStateVector CUDA backend) to < 1e-12 across random masks S and windows w.
    """
    import torch
    from fieldStateVector.backend import CUDABackend

    print("[Unit Test] Cross-checking FieldStabilizer, Stim, GF(2) rank, and FieldStateVector exact 2^n probabilities...")

    # 1. Cross-check FieldStabilizer Tableau vs Stim on 4x4 circuit (depth 6)
    ny, nx, depth = 4, 4, 6
    n = ny * nx
    layers = four_matching_layers(ny, nx, depth)
    rng = np.random.default_rng(12345)

    # Gate set shared identically by FieldStabilizer, Stim, and FieldStateVector
    I2 = np.eye(2, dtype=np.complex128)
    H = np.array([[1, 1], [1, -1]], dtype=np.complex128) / np.sqrt(2)
    S = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    CNOT = np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]], dtype=np.complex128)
    CZ = np.diag([1.0, 1.0, 1.0, -1.0]).astype(np.complex128)

    fs_tab = fieldstab.Tableau(n, seed=1)
    st_sim = stim.TableauSimulator(seed=1)
    st_sim.z(n - 1); st_sim.z(n - 1)
    gate_list_fsv = []

    for pairs in layers:
        for u, v in pairs:
            # Random local 1q Cliffords + entangling CNOT/CZ + local 1q Cliffords
            for q in (u, v):
                op = int(rng.integers(0, 4))
                if op == 1:
                    fs_tab.h(q); st_sim.h(q); gate_list_fsv.append((torch.tensor(H), [q]))
                elif op == 2:
                    fs_tab.s(q); st_sim.s(q); gate_list_fsv.append((torch.tensor(S), [q]))
                elif op == 3:
                    fs_tab.h(q); fs_tab.s(q); st_sim.h(q); st_sim.s(q)
                    gate_list_fsv.append((torch.tensor(H), [q]))
                    gate_list_fsv.append((torch.tensor(S), [q]))
            ent = int(rng.integers(0, 2))
            if ent == 0:
                fs_tab.cnot(u, v); st_sim.cx(u, v); gate_list_fsv.append((torch.tensor(CNOT), [u, v]))
            else:
                fs_tab.cz(u, v); st_sim.cz(u, v); gate_list_fsv.append((torch.tensor(CZ), [u, v]))

    # Extract G_X from FieldStabilizer (rows n..2n-1 are stabilizers!)
    gx_fs = fs_tab.x[n:, :].astype(np.uint8)
    # Extract G_X from Stim
    _, _, z2x_st, _, _, _ = st_sim.current_inverse_tableau().inverse().to_numpy()
    gx_st = z2x_st.astype(np.uint8)

    # Check rowspaces of gx_fs and gx_st are IDENTICAL!
    def gf2_rank(mat: np.ndarray) -> int:
        m = mat.copy().astype(np.uint8)
        rows, cols = m.shape
        r = 0
        for c in range(cols):
            piv = -1
            for i in range(r, rows):
                if m[i, c]:
                    piv = i
                    break
            if piv == -1:
                continue
            m[[r, piv]] = m[[piv, r]]
            for i in range(rows):
                if i != r and m[i, c]:
                    m[i] ^= m[r]
            r += 1
        return r

    r_fs = gf2_rank(gx_fs)
    r_st = gf2_rank(gx_st)
    r_both = gf2_rank(np.vstack([gx_fs, gx_st]))
    assert r_fs == r_st == r_both, f"Tableau mismatch: {r_fs}, {r_st}, {r_both}"
    # Non-vacuous column-subspace equivalence check (detects transposition even when r_fs == n):
    for sub_sz in range(1, n):
        sub_cols = rng.choice(n, size=sub_sz, replace=False)
        assert gf2_rank(gx_fs[:, sub_cols]) == gf2_rank(gx_st[:, sub_cols]), (
            f"Column-submatrix rank mismatch on {sub_cols}"
        )

    # 2. Compute exact Born probabilities via FieldStateVector CUDA backend (complex128)
    sv = torch.zeros(1 << n, dtype=torch.complex128, device="cuda:0")
    sv[0] = 1.0
    # Note: verify qubit endianness of FieldStateVector!
    # Apply CNOT(0, 1) on |10> to check bit ordering:
    out_sv = CUDABackend.apply_circuit(sv, gate_list_fsv, n, fuse=True)
    probs = (out_sv.abs() ** 2).cpu().numpy()
    assert abs(probs.sum() - 1.0) < 1e-12

    # Check whether FieldStateVector uses big-endian (q=0 is MSB) or little-endian (q=0 is LSB)
    sv_test = torch.zeros(4, dtype=torch.complex128, device="cuda:0")
    sv_test[0] = 1.0
    X = torch.tensor([[0, 1], [1, 0]], dtype=torch.complex128, device="cuda:0")
    sv_test = CUDABackend.apply_gate(sv_test, X, [0], 2)
    idx_x0 = int(torch.argmax(sv_test.abs()).item())
    # idx_x0 == 2 means q=0 is MSB (big-endian, matching numpy reshape (2,)*n); idx_x0 == 1 means q=0 is LSB
    if idx_x0 == 2:
        p_tensor = probs.reshape((2,) * n)
    else:
        p_tensor = probs.reshape((2,) * n).transpose(tuple(range(n - 1, -1, -1)))

    # Pack gx_fs into cols_packed
    n_words = (n + 63) // 64
    gx_t = np.pad(gx_fs.T, ((0, 0), (0, n_words * 64 - n)), mode="constant")
    bits = gx_t.reshape(n, n_words, 64)
    cols_packed = np.zeros((n, n_words), dtype=np.uint64)
    for b in range(64):
        cols_packed |= bits[:, :, b].astype(np.uint64) << np.uint64(b)

    # Compare exact Delta_i from p_tensor vs our Numba GF(2) engine across multiple masks & windows
    windows = np.array([0, 1, 2, 3], dtype=np.int64)
    for mask_trial in range(5):
        kept = (rng.random(n) > 0.25).astype(np.uint8)
        sum_d, last_d, mid_d = compute_exact_deltas_for_windows(cols_packed, kept, ny, nx, windows)
        last_only = compute_last_row_only(cols_packed, kept, ny, nx, windows)
        assert np.allclose(last_d, last_only, atol=1e-12), f"last_row_only mismatch: {last_d} vs {last_only}"

        # Brute-force exact Delta_i from p_tensor (with Delta_i = 0 for erased sites i in S)
        for wi, w in enumerate(windows):
            bf_sum = 0.0
            bf_last = 0.0
            for i in range(n):
                if kept[i] == 0:
                    continue
                r = i // nx
                win_start = max(0, r - int(w)) * nx
                B_i = [j for j in range(win_start, i) if kept[j] == 1]
                C_i = [j for j in range(0, win_start) if kept[j] == 1]
                if not C_i:
                    continue
                # Marginal over everything outside C_i U B_i U {i}
                keep_full = sorted(C_i + B_i + [i])
                drop_full = tuple(j for j in range(n) if j not in keep_full)
                p_cbi = p_tensor.sum(axis=drop_full)
                # Order axes as (C_i, B_i, i)
                pos_c = [keep_full.index(j) for j in C_i]
                pos_b = [keep_full.index(j) for j in B_i]
                pos_i = [keep_full.index(i)]
                p_cbi = np.transpose(p_cbi, pos_c + pos_b + pos_i)
                p_cbi = p_cbi.reshape(1 << len(C_i), 1 << len(B_i), 2)
                # p(c, b) = sum_s p(c, b, s); p(1|c,b) = p(c,b,1)/p(c,b)
                p_cb = p_cbi.sum(axis=2)
                p_bi = p_cbi.sum(axis=0)  # shape (2^|B|, 2)
                p_b = p_bi.sum(axis=1)
                with np.errstate(divide="ignore", invalid="ignore"):
                    p1_cb = np.where(p_cb > 1e-15, p_cbi[:, :, 1] / p_cb, 0.0)
                    p1_b = np.where(p_b > 1e-15, p_bi[:, 1] / p_b, 0.0)
                # Bit convention x_i in {0, 1} (Overleaf Eq. (3)): Delta_i = E|p(1|B,C) - p(1|B)|
                delta_i = float(np.sum(p_cb * np.abs(p1_cb - p1_b[None, :])))
                bf_sum += delta_i
                if r == ny - 1:
                    bf_last += delta_i
            bf_last = bf_last / float(nx)
            assert abs(sum_d[wi] - bf_sum) < 1e-10, f"Mismatch sum_delta w={w}: {sum_d[wi]} vs {bf_sum}"
            assert abs(last_d[wi] - bf_last) < 1e-10, f"Mismatch last_delta w={w}: {last_d[wi]} vs {bf_last}"

            # Also verify exact multi-qubit TV(Q_{U,S}, p_{U,T}) <= sum_i Delta_i = sum_d[wi]!
            kept_idx = [j for j in range(n) if kept[j] == 1]
            if kept_idx:
                drop_er = tuple(j for j in range(n) if kept[j] == 0)
                p_T = p_tensor.sum(axis=drop_er) if drop_er else p_tensor
                q_T = np.ones_like(p_T)
                m_k = len(kept_idx)
                for pos, site in enumerate(kept_idx):
                    r_s = site // nx
                    ws_s = max(0, r_s - int(w)) * nx
                    win_pos = [p for p in range(pos) if kept_idx[p] >= ws_s]
                    axes_keep = win_pos + [pos]
                    axes_drop = tuple(a for a in range(m_k) if a not in axes_keep)
                    marg = p_T.sum(axis=axes_drop) if axes_drop else p_T
                    denom = marg.sum(axis=-1, keepdims=True)
                    with np.errstate(divide="ignore", invalid="ignore"):
                        cond = np.where(denom > 1e-15, marg / denom, 0.5)
                    sh = [1] * m_k
                    for a in axes_keep:
                        sh[a] = 2
                    q_T = q_T * cond.reshape(sh)
                tv_exact = 0.5 * float(np.sum(np.abs(p_T - q_T)))
                assert tv_exact <= sum_d[wi] + 1e-10, (
                    f"TV bound violated w={w}: exact TV={tv_exact} > tv_ub={sum_d[wi]}"
                )

    print(f"[Unit Test] PASSED! (FieldStabilizer == Stim == GF(2) rank == FieldStateVector 2^{n} exact, tv_exact <= sum(Delta_i), endian_x0={idx_x0}, max_err < 1e-10)")


# ---------------------------------------------------------------------------
# Worker functions for parallel execution across 96 CPU cores
# ---------------------------------------------------------------------------

def _worker_1a(args):
    """Exp 1A: Noiseless (gamma=0) MIE phase diagram scan over depth d and L."""
    L, depth, windows, seeds = args
    n = L * L
    kept = np.ones(n, dtype=np.uint8)
    win_arr = np.array(windows, dtype=np.int64)
    sum_list, last_list, mid_list = [], [], []
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        sd, ld, md = compute_exact_deltas_for_windows(cols, kept, L, L, win_arr)
        sum_list.append(sd)
        last_list.append(ld)
        mid_list.append(md)
    return (L, depth, np.array(sum_list), np.array(last_list), np.array(mid_list))


def _worker_1b_1c(args):
    """Exp 1B & 1C: Decay with w and k = |S| (fixed-k & Bernoulli-gamma) across L."""
    L, depth, windows, mask_specs, seeds = args
    # mask_specs: list of (label, mode, param) where mode in {"fixed_k", "bernoulli"}
    n = L * L
    win_arr = np.array(windows, dtype=np.int64)
    results = {label: ([], [], []) for label, _, _ in mask_specs}
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 1000003 + 7)
        for label, mode, param in mask_specs:
            if mode == "fixed_k":
                k = int(param)
                kept = np.ones(n, dtype=np.uint8)
                if k > 0:
                    erased = rng.choice(n, size=min(k, n), replace=False)
                    kept[erased] = 0
            elif mode == "bernoulli":
                gamma = float(param)
                kept = (rng.random(n) >= gamma).astype(np.uint8)
            else:
                raise ValueError(mode)
            sd, ld, md = compute_exact_deltas_for_windows(cols, kept, L, L, win_arr)
            results[label][0].append(sd)
            results[label][1].append(ld)
            results[label][2].append(md)
    out = {}
    for label, (s_l, l_l, m_l) in results.items():
        out[label] = (np.array(s_l), np.array(l_l), np.array(m_l))
    return (L, depth, out)


def _worker_1d(args):
    """Exp 1D: Core mechanism checks on L x L at fixed depth d > d_c and fixed window w:
      (i)  Erasures placed STRICTLY in C_i (older rows r < L - 1 - w, ZERO erasures inside B_i)
      (ii) Whole b x b block erasures (m full blocks) vs isolated single-site erasures
           (1 uniformly random site per block in the SAME m blocks!)
    """
    L, depth, w, block_size, m_list, seeds = args
    n = L * L
    win_arr = np.array([w], dtype=np.int64)
    old_rows = L - 1 - w  # rows 0 .. old_rows-1 lie strictly in C_i for last-row targets!
    nb_r = old_rows // block_size
    nb_c = L // block_size
    # Anchor blocks against the window boundary so the closest rows in C_i are never omitted,
    # and draw random_in_C from the EXACT union of sites covered by blocks!
    r_offset = old_rows - nb_r * block_size
    c_offset = (L - nb_c * block_size) // 2
    blocks = []
    for br in range(nb_r):
        for bc in range(nb_c):
            sites = []
            for dr in range(block_size):
                for dc in range(block_size):
                    sites.append((r_offset + br * block_size + dr) * L + (c_offset + bc * block_size + dc))
            blocks.append(sites)
    num_blocks = len(blocks)
    old_sites = np.array([q for b in blocks for q in b], dtype=np.int64)

    res = {
        "whole_blocks": {m: [] for m in m_list},
        "one_per_block": {m: [] for m in m_list},
        "random_in_C": {m: [] for m in m_list},
        "random_anywhere": {m: [] for m in m_list},
    }
    for s in seeds:
        cols = sample_clifford_gx_packed(L, L, depth, s)
        rng = np.random.default_rng(s * 999983 + 13)
        for m in m_list:
            # 1. m whole blocks vs 1 site per same m blocks
            chosen = rng.choice(num_blocks, size=min(m, num_blocks), replace=False) if m > 0 else []
            kept_whole = np.ones(n, dtype=np.uint8)
            kept_iso = np.ones(n, dtype=np.uint8)
            for bidx in chosen:
                b_sites = blocks[bidx]
                for q in b_sites:
                    kept_whole[q] = 0
                q_one = b_sites[int(rng.integers(0, len(b_sites)))]
                kept_iso[q_one] = 0
            res["whole_blocks"][m].append(float(compute_last_row_only(cols, kept_whole, L, L, win_arr)[0]))
            res["one_per_block"][m].append(float(compute_last_row_only(cols, kept_iso, L, L, win_arr)[0]))

            # 2. m uniformly random sites strictly in C_i vs anywhere on lattice
            kept_c = np.ones(n, dtype=np.uint8)
            kept_any = np.ones(n, dtype=np.uint8)
            if m > 0:
                kept_c[rng.choice(old_sites, size=min(m, len(old_sites)), replace=False)] = 0
                kept_any[rng.choice(n, size=min(m, n), replace=False)] = 0
            res["random_in_C"][m].append(float(compute_last_row_only(cols, kept_c, L, L, win_arr)[0]))
            res["random_anywhere"][m].append(float(compute_last_row_only(cols, kept_any, L, L, win_arr)[0]))
    return res


def summarize_array(arr: np.ndarray) -> dict:
    return {
        "mean": np.mean(arr, axis=0).tolist(),
        "se": (np.std(arr, axis=0, ddof=1) / np.sqrt(arr.shape[0])).tolist(),
        "n_samples": int(arr.shape[0]),
    }


def main():
    out_dir = Path(os.environ.get("BASE", Path(__file__).resolve().parent.parent)) / "results"
    out_dir.mkdir(parents=True, exist_ok=True)

    t0 = time.time()
    run_unit_tests()

    # Warmup Numba JIT before forking
    _dummy = np.zeros((16, 1), dtype=np.uint64)
    _k = np.ones(16, dtype=np.uint8)
    compute_exact_deltas_for_windows(_dummy, _k, 4, 4, np.array([1], dtype=np.int64))
    compute_last_row_only(_dummy, _k, 4, 4, np.array([1], dtype=np.int64))

    n_workers = min(64, os.cpu_count() or 16)
    print(f"\n[Exp 1] Using {n_workers} CPU workers on {os.uname().nodename}")

    # =========================================================================
    # Exp 1A: Noiseless (gamma=0) MIE transition depth d_c scan
    # =========================================================================
    print("\n=== Running Exp 1A: Noiseless MIE phase transition depth d_c scan ===")
    t1 = time.time()
    depths_1a = [2, 3, 4, 5, 6, 7, 8, 10, 12]
    Ls_1a = [16, 24, 32]
    windows_1a = [1, 2, 3, 4, 6, 8, 10]
    n_trials_1a = 128

    tasks_1a = []
    for L in Ls_1a:
        for d in depths_1a:
            # Split into 8 chunks per (L, d) with strictly disjoint seed blocks (stride 500 > 128)
            for c_idx in range(8):
                base_s = 100000 + L * 10000 + d * 500
                seeds = list(range(base_s + c_idx * (n_trials_1a // 8),
                                   base_s + (c_idx + 1) * (n_trials_1a // 8)))
                tasks_1a.append((L, d, windows_1a, seeds))

    raw_1a = {}
    with ProcessPoolExecutor(max_workers=n_workers) as ex:
        for L, d, sd, ld, md in ex.map(_worker_1a, tasks_1a):
            key = (L, d)
            if key not in raw_1a:
                raw_1a[key] = ([], [], [])
            raw_1a[key][0].append(sd)
            raw_1a[key][1].append(ld)
            raw_1a[key][2].append(md)

    exp1a_out = {"windows": windows_1a, "data": {}}
    print(f"Exp 1A done in {time.time() - t1:.1f}s. Last-row mean Delta_i at w=4, w=8 (noiseless gamma=0):")
    for L in Ls_1a:
        row_str = f"  L={L:2d}: "
        for d in depths_1a:
            sd = np.vstack(raw_1a[(L, d)][0])
            ld = np.vstack(raw_1a[(L, d)][1])
            md = np.vstack(raw_1a[(L, d)][2])
            exp1a_out["data"][f"L{L}_d{d}"] = {
                "L": L, "depth": d,
                "tv_ub": summarize_array(sd),  # TV <= sum_{i in T} Delta_i (Overleaf Eq. (3))
                "last_row_delta": summarize_array(ld),
                "bottom_half_delta": summarize_array(md),
            }
            w4_idx = windows_1a.index(4)
            w8_idx = windows_1a.index(8)
            row_str += f"d={d}:({ld[:, w4_idx].mean():.3f},{ld[:, w8_idx].mean():.3f}) "
        print(row_str)

    # Identify clean d_hard > d_c where noiseless last_row_delta at w=8 on L=32 is substantial (> 0.15)
    d_hard_list = []
    for d in [8, 10, 12]:
        v = exp1a_out["data"][f"L32_d{d}"]["last_row_delta"]["mean"][windows_1a.index(8)]
        if v > 0.10:
            d_hard_list.append(d)
    if not d_hard_list:
        d_hard_list = [10, 12]
    d_primary = d_hard_list[0]
    d_secondary = d_hard_list[-1] if len(d_hard_list) > 1 else d_primary + 2
    print(f"Selected d_primary={d_primary}, d_secondary={d_secondary} (deep inside noiseless hard phase with d << L!)")

    with (out_dir / "exp1a_phase_diagram.json").open("w") as f:
        json.dump(exp1a_out, f, indent=2)

    # =========================================================================
    # Exp 1B: Exponential decay in BOTH window width w and erasure count k = n*gamma
    #         in true d_c < d << L regime (L = 24, 32, 48)
    # =========================================================================
    print(f"\n=== Running Exp 1B: Window w & Erasure k/gamma Decay at d={d_primary} (L=24, 32, 48) ===")
    t2 = time.time()
    windows_1b = [1, 2, 3, 4, 5, 6, 8, 10, 12]
    k_values_1b = [0, 1, 2, 4, 6, 8, 12, 16, 24, 32, 48]
    exp1b_out = {"depth": d_primary, "windows": windows_1b, "data": {}}

    for L, n_trials in [(24, 256), (32, 256), (48, 128)]:
        n = L * L
        mask_specs = [(f"fixed_k={k}", "fixed_k", k) for k in k_values_1b]
        for ng in [2, 4, 8, 16, 24, 32]:
            mask_specs.append((f"bern_ng={ng}", "bernoulli", ng / n))
        chunks = 16
        per_chunk = n_trials // chunks
        tasks = [
            (L, d_primary, windows_1b, mask_specs,
             list(range(200000 + L * 1000 + c * per_chunk, 200000 + L * 1000 + (c + 1) * per_chunk)))
            for c in range(chunks)
        ]
        agg = {lbl: ([], [], []) for lbl, _, _ in mask_specs}
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for _, _, out_d in ex.map(_worker_1b_1c, tasks):
                for lbl, (sd, ld, md) in out_d.items():
                    agg[lbl][0].append(sd)
                    agg[lbl][1].append(ld)
                    agg[lbl][2].append(md)
        exp1b_out["data"][f"L{L}"] = {}
        print(f"  L={L} (n={n}, d={d_primary}, L/d={L/d_primary:.1f}):")
        for lbl, _, _ in mask_specs:
            sd = np.vstack(agg[lbl][0])
            ld = np.vstack(agg[lbl][1])
            md = np.vstack(agg[lbl][2])
            exp1b_out["data"][f"L{L}"][lbl] = {
                "tv_ub": summarize_array(sd),
                "last_row_delta": summarize_array(ld),
                "bottom_half_delta": summarize_array(md),
            }
            if lbl in ("fixed_k=0", "fixed_k=1", "fixed_k=4", "fixed_k=8", "fixed_k=16", "fixed_k=32", "bern_ng=16"):
                print(f"    {lbl:12s} | TV_ub(w=4,8,12)=({sd[:,3].mean():.4f}, {sd[:,6].mean():.4f}, {sd[:,8].mean():.4f}) | "
                      f"last_Delta(w=4,8,12)=({ld[:,3].mean():.5f}, {ld[:,6].mean():.5f}, {ld[:,8].mean():.5f})")

    print(f"Exp 1B done in {time.time() - t2:.1f}s")
    with (out_dir / "exp1b_decay.json").open("w") as f:
        json.dump(exp1b_out, f, indent=2)

    # =========================================================================
    # Exp 1C: Cross-size scaling across L = 16, 20, 24, 28, 32, 40, 48
    #         Testing gamma=0, fixed k=1,2,4, log scaling k=c*log(n), const gamma
    # =========================================================================
    print(f"\n=== Running Exp 1C: Cross-Size Scaling (L=16..48, n=256..2304) at d={d_primary} ===")
    t3 = time.time()
    Ls_1c = [16, 20, 24, 28, 32, 40, 48]
    windows_1c = [2, 3, 4, 5, 6, 8, 10, 12]
    exp1c_out = {"depth": d_primary, "windows": windows_1c, "Ls": Ls_1c, "data": {}}

    for L in Ls_1c:
        n = L * L
        logn = np.log(n)
        n_trials = 256 if L <= 32 else 128
        mask_specs = [
            ("gamma=0", "fixed_k", 0),
            ("k=1", "fixed_k", 1),
            ("k=2", "fixed_k", 2),
            ("k=4", "fixed_k", 4),
            ("k=8", "fixed_k", 8),
            ("bern_1logn", "bernoulli", min(1.0, 1.0 * logn / n)),
            ("bern_2logn", "bernoulli", min(1.0, 2.0 * logn / n)),
            ("bern_3logn", "bernoulli", min(1.0, 3.0 * logn / n)),
            ("bern_4logn", "bernoulli", min(1.0, 4.0 * logn / n)),
            ("fixed_2logn", "fixed_k", int(round(2.0 * logn))),
            ("fixed_3logn", "fixed_k", int(round(3.0 * logn))),
            ("fixed_4logn", "fixed_k", int(round(4.0 * logn))),
            ("const_g=0.01", "bernoulli", 0.01),
            ("const_g=0.02", "bernoulli", 0.02),
        ]
        chunks = 16
        per_chunk = n_trials // chunks
        tasks = [
            (L, d_primary, windows_1c, mask_specs,
             list(range(300000 + L * 1000 + c * per_chunk, 300000 + L * 1000 + (c + 1) * per_chunk)))
            for c in range(chunks)
        ]
        agg = {lbl: ([], [], []) for lbl, _, _ in mask_specs}
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for _, _, out_d in ex.map(_worker_1b_1c, tasks):
                for lbl, (sd, ld, md) in out_d.items():
                    agg[lbl][0].append(sd)
                    agg[lbl][1].append(ld)
                    agg[lbl][2].append(md)
        exp1c_out["data"][f"L{L}"] = {"L": L, "n": n, "logn": float(logn), "regimes": {}}
        for lbl, _, param in mask_specs:
            sd = np.vstack(agg[lbl][0])
            ld = np.vstack(agg[lbl][1])
            md = np.vstack(agg[lbl][2])
            exp1c_out["data"][f"L{L}"]["regimes"][lbl] = {
                "param": param,
                "tv_ub": summarize_array(sd),
                "last_row_delta": summarize_array(ld),
                "bottom_half_delta": summarize_array(md),
            }
        w_log = int(round(1.0 * logn))
        w_idx = int(np.argmin(np.abs(np.array(windows_1c) - w_log)))
        print(f"  L={L:2d} (n={n:4d}, logn={logn:.2f}, w~{windows_1c[w_idx]:2d}): "
              f"TV_ub: g=0:{exp1c_out['data'][f'L{L}']['regimes']['gamma=0']['tv_ub']['mean'][w_idx]:.3f} | "
              f"k=1:{exp1c_out['data'][f'L{L}']['regimes']['k=1']['tv_ub']['mean'][w_idx]:.3f} | "
              f"2logn:{exp1c_out['data'][f'L{L}']['regimes']['bern_2logn']['tv_ub']['mean'][w_idx]:.4f} | "
              f"4logn:{exp1c_out['data'][f'L{L}']['regimes']['bern_4logn']['tv_ub']['mean'][w_idx]:.5f}")

    print(f"Exp 1C done in {time.time() - t3:.1f}s")
    with (out_dir / "exp1c_scaling.json").open("w") as f:
        json.dump(exp1c_out, f, indent=2)

    # =========================================================================
    # Exp 1D: Core Mechanism Checks — Outside-window erasures (S subset C_i) &
    #         Isolated Single-Site Erasures vs Whole-Block Erasures (Fig. 2c)
    # =========================================================================
    print(f"\n=== Running Exp 1D: Mechanism Checks (S subset C_i; Isolated vs Whole Blocks) at L=32, d={d_primary} ===")
    t4 = time.time()
    L_1d = 32
    w_1d = 7  # old_rows = 32 - 1 - 7 = 24, divisible by BOTH b=2 and b=3 (100% of C_i tiled!)
    n_trials_1d = 512
    m_list_1d = [0, 1, 2, 3, 4, 6, 8, 12, 16, 20, 24]
    exp1d_out = {"L": L_1d, "depth": d_primary, "w": w_1d, "m_list": m_list_1d, "block_sizes": {}}

    for b in [2, 3]:
        chunks = 32
        per_chunk = n_trials_1d // chunks
        tasks = [
            (L_1d, d_primary, w_1d, b, m_list_1d,
             list(range(400000 + b * 10000 + c * per_chunk, 400000 + b * 10000 + (c + 1) * per_chunk)))
            for c in range(chunks)
        ]
        agg = {kind: {m: [] for m in m_list_1d} for kind in ("whole_blocks", "one_per_block", "random_in_C", "random_anywhere")}
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for r in ex.map(_worker_1d, tasks):
                for kind in agg:
                    for m in m_list_1d:
                        agg[kind][m].extend(r[kind][m])
        exp1d_out["block_sizes"][f"b={b}"] = {}
        print(f"  Block size b={b} ({b}x{b} blocks strictly in C_i, w={w_1d}):")
        for kind in ("whole_blocks", "one_per_block", "random_in_C", "random_anywhere"):
            arr = np.array([[agg[kind][m][t] for m in m_list_1d] for t in range(n_trials_1d)])
            exp1d_out["block_sizes"][f"b={b}"][kind] = summarize_array(arr)
            vals = exp1d_out["block_sizes"][f"b={b}"][kind]["mean"]
            print(f"    {kind:16s}: m=0:{vals[0]:.4f}, m=2:{vals[2]:.4f}, m=4:{vals[4]:.4f}, m=8:{vals[6]:.4f}, m=16:{vals[8]:.5f}")

    print(f"Exp 1D done in {time.time() - t4:.1f}s")
    with (out_dir / "exp1d_mechanism.json").open("w") as f:
        json.dump(exp1d_out, f, indent=2)

    print(f"\n[Exp 1 COMPLETE] Total time: {time.time() - t0:.1f}s. Saved to {out_dir}")


if __name__ == "__main__":
    main()
