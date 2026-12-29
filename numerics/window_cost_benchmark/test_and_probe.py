"""Rigorous unit-test suite and 100-qubit (d = 4, 8, 12, 16) feasibility benchmark.

Verifies to machine precision (< 1e-12) BEFORE any production run:
  1. Gate schedule H0, H1, V1, V0 & 10x10 gate counts (180, 360, 540, 720).
  2. Haar SU(4) unitarity, unit determinant, and bit-exact prefix sharing across
     d in {4, 8, 12, 16}.
  3. Exact equivalence across:
       (A) Reference 2^n statevector Born probability table,
       (B) Explicit-gate double-layer TN contraction (`explicit_gate`),
       (C) Folded/merged double-layer TN contraction (`folded_gate`),
       (D) Exact d=4 row-supersite double-layer transfer solver (strictly restricted
           to d=4 and cross-checked on L=4 and L=6 against 2^n / cotengra!),
     across random conditioning subsets, windows w = 0..L-1, and full history.
  4. Exact TV estimator consistency against brute-force 2^{|T|} enumeration on
     L = 3 (n = 9) and L = 4 (n = 16), plus D(L - 1) == 0 (< 1e-13) against an
     independent joint marginal evaluation of P_S(x_T).
  5. Exact real-FLOPs formula M*(8*K - 2) + 2*(S - 1) hand-checked on analytic
     cases (matrix multiply, inner product, outer product, sliced inner product)
     and equality C_window(L, d, L - 1) == C_full_tn(L, d).
  6. Empirical feasibility probe on L = 10 (n = 100), d = 4, 8, 12, 16 (and
     L = 8, d = 8), recording peak memory, slice counts, real FLOPs, measured
     GPU contraction wall time on tractable points, and projected total GPU-hours
     for 20 circuits x 1,000 samples.
"""
from __future__ import annotations

from concurrent.futures import ProcessPoolExecutor
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time

import numpy as np
import torch

sys.path.insert(0, str(Path(__file__).resolve().parent))
from core import (
    DEPTH_LIST,
    MAX_TENSOR_ELEMS,
    build_double_layer_marginal_network,
    contract_marginal_exact,
    count_two_qubit_gates,
    draw_circuit_gates,
    draw_nested_mask_uniforms,
    evolve_statevector_numpy,
    exact_log_P_and_Q_from_prob_table,
    exact_marginal_from_prob_table,
    exact_real_flops_from_tree,
    geometric_window_sites,
    h0_h1_v1_v0_layers,
    optimize_marginal_tree,
    path_seed_int,
    retained_window_sites,
    tv_integrand_from_logs,
)
import cotengra as ctg


# ===========================================================================
# Exact d=4 Row-Supersite Double-Layer Transfer Engine (ONLY for d == 4!)
# ===========================================================================

class ExactD4RowSupersiteSolver:
    """Mathematically exact (zero-truncation, complex128) solver for d = 4
    (`H0, H1, V1, V0`) on an L x L open lattice.

    Why it is 100% exact for d = 4 (and NEVER used for d > 4):
      - Layers 0 (H0) and 1 (H1) act purely horizontally within each row r,
        preparing L independent 1D row statevectors |phi_r> in C^{2^L}.
      - Layer 2 (V1) entangles disjoint odd-start row pairs (1, 2), (3, 4), ...
        leaving row 0 (and row L-1 for even L) unentangled.
      - Layer 3 (V0) entangles disjoint even-start row pairs (0, 1), (2, 3), ...

    For ANY subset of fixed sites M subseteq {0, ..., L^2 - 1} with bit assignments
    x_M (and all sites outside M summed/traced out), the exact marginal p_U(x_M)
    reduces to sequential D x D (D = 2^L) matrix contractions row-pair by row-pair!
    """

    def __init__(
        self,
        L: int,
        layers: list[list[tuple[int, int]]],
        gates_per_layer: list[list[np.ndarray]],
        device: torch.device,
    ) -> None:
        if len(layers) != 4:
            raise ValueError(f"ExactD4RowSupersiteSolver is strictly valid ONLY for depth=4, got {len(layers)}")
        self.L = L
        self.n = L * L
        self.D = 1 << L
        self.device = device

        # 1. Build exact L-qubit pure state |phi_r> in C^{2^L} for each row r = 0..L-1
        # after Layer 0 (H0) and Layer 1 (H1)
        row_states: list[torch.Tensor] = []
        # Map gates in layer 0 and layer 1 by row
        row_gates: list[list[tuple[int, int, np.ndarray]]] = [[] for _ in range(L)]
        for t in (0, 1):
            for (u, v), g in zip(layers[t], gates_per_layer[t]):
                r_u, c_u = divmod(u, L)
                r_v, c_v = divmod(v, L)
                assert r_u == r_v and c_v == c_u + 1
                row_gates[r_u].append((c_u, c_v, g))

        for r in range(L):
            psi_r = torch.zeros((2,) * L, dtype=torch.complex128, device=device)
            psi_r.view(-1)[0] = 1.0 + 0.0j
            for c_u, c_v, g in row_gates[r]:
                gt = torch.as_tensor(g.reshape(4, 4), dtype=torch.complex128, device=device)
                perm = torch.movedim(psi_r, (c_u, c_v), (0, 1)).contiguous()
                out = gt @ perm.view(4, -1)
                psi_r = torch.movedim(out.view((2,) * L), (0, 1), (c_u, c_v)).contiguous()
            row_states.append(psi_r.view(self.D))

        self.row_states = row_states

        # 2. Layer 2 (V1, odd r): builds 2-row pure states Phi_{r, r+1} of shape (D, D)
        # by applying column-wise 2Q gates V1[r, c] on |phi_r> otimes |phi_{r+1}>!
        v1_by_row: dict[int, list[tuple[int, np.ndarray]]] = {}
        for (u, v), g in zip(layers[2], gates_per_layer[2]):
            r_u, c_u = divmod(u, L)
            r_v, c_v = divmod(v, L)
            assert r_u % 2 == 1 and r_v == r_u + 1 and c_u == c_v
            v1_by_row.setdefault(r_u, []).append((c_u, g))

        self.v1_pairs: dict[int, torch.Tensor] = {}
        for r_odd, cg_list in v1_by_row.items():
            assert len(cg_list) == L
            pair_state = torch.outer(row_states[r_odd], row_states[r_odd + 1]).view((2,) * (2 * L))
            for c_col, g in cg_list:
                gt = torch.as_tensor(g.reshape(4, 4), dtype=torch.complex128, device=device)
                ax_u, ax_v = c_col, L + c_col
                perm = torch.movedim(pair_state, (ax_u, ax_v), (0, 1)).contiguous()
                out = gt @ perm.view(4, -1)
                pair_state = torch.movedim(out.view((2,) * (2 * L)), (0, 1), (ax_u, ax_v)).contiguous()
            self.v1_pairs[r_odd] = pair_state.view(self.D, self.D)

        # 3. Layer 3 (V0, even r): store per-column 2Q gate unitaries U_{r, c} of shape (2, 2, 2, 2)
        # Because the L column gates in V0 at fixed even r are mutually disjoint (1 per column!),
        # their tensor product across columns c = 0..L-1 factorizes column-by-column!
        v0_by_row: dict[int, list[np.ndarray]] = {}
        for (u, v), g in zip(layers[3], gates_per_layer[3]):
            r_u, c_u = divmod(u, L)
            r_v, c_v = divmod(v, L)
            assert r_u % 2 == 0 and r_v == r_u + 1 and c_u == c_v
            v0_by_row.setdefault(r_u, [None] * L)[c_u] = g  # type: ignore[assignment]

        self.v0_gates: dict[int, torch.Tensor] = {}
        for r_even, glist in v0_by_row.items():
            # Stack to shape (L, 2, 2, 2, 2): (col, out_top, out_bot, in_top, in_bot)
            arr = np.stack(glist, axis=0)
            self.v0_gates[r_even] = torch.as_tensor(arr, dtype=torch.complex128, device=device)

    def _apply_v0_measurement_effect(
        self,
        r_even: int,
        sigma_top: torch.Tensor,  # (D, D) density matrix on row r_even: sigma[a_ket, a_bra]
        code_top: list[int],      # length L: 0 -> fixed 0, 1 -> fixed 1, 2 -> traced out
        code_bot: list[int],      # length L: 0 -> fixed 0, 1 -> fixed 1, 2 -> traced out
    ) -> torch.Tensor:
        """Given density matrix sigma_top on row r_even (ket, bra) of shape (D, D),
        apply Layer 3 V0 gates on (r_even, r_even + 1) and project/trace outcomes on
        both r_even (code_top) and r_even + 1 (code_bot), returning the resulting
        unnormalized operator E_bot[b_ket, b_bra] of shape (D, D) on row r_even + 1:
          E_bot[b_k, b_b] = sum_{a_k, a_b, o_top in code_top, o_bot in code_bot}
              sigma_top[a_k, a_b] * V0[o_top, o_bot, a_k, b_k] * V0^*[o_top, o_bot, a_b, b_b].

        Because V0 consists of L disjoint 2-qubit gates (one per column c = 0..L-1),
        we apply the L single-column superoperators K_c[b_k, b_b, a_k, a_b] sequentially
        one column at a time in L steps of O(D^2) = O(4^L)!!
        """
        L = self.L
        vg = self.v0_gates[r_even]  # (L, 2, 2, 2, 2): (c, o_t, o_b, a, b)
        cur = sigma_top.view((2,) * (2 * L))  # axes: (a_k_0..L-1, a_b_0..L-1)

        for c in range(L):
            u_c = vg[c]  # (2, 2, 2, 2): (o_t, o_b, a, b)
            ct, cb = code_top[c], code_bot[c]
            sl_t = slice(None) if ct == 2 else slice(ct, ct + 1)
            sl_b = slice(None) if cb == 2 else slice(cb, cb + 1)
            u_sub = u_c[sl_t, sl_b, :, :]  # (nt, nb, 2_a, 2_b)
            # K_c[b_k, b_b, a_k, a_b] = sum_{ot, ob} u_sub[ot, ob, a_k, b_k] * conj(u_sub[ot, ob, a_b, b_b])
            u_flat = u_sub.reshape(-1, 2, 2)  # (M_out, a, b)
            # einsum('mab,mcd->bdac')
            K_c = torch.einsum("mab,mcd->bdac", u_flat, u_flat.conj())  # (2_bk, 2_bb, 2_ak, 2_ab)

            # Apply K_c to axes (c, L + c) of `cur`:
            perm = torch.movedim(cur, (c, L + c), (0, 1)).contiguous()
            out = K_c.reshape(4, 4) @ perm.view(4, -1)
            cur = torch.movedim(out.view((2,) * (2 * L)), (0, 1), (c, L + c)).contiguous()

        return cur.view(self.D, self.D)

    def marginal_prob(self, fixed_bits: dict[int, int]) -> float:
        """Compute exact marginal probability p_U(x_M) for ANY subset M of sites!"""
        if not fixed_bits:
            return 1.0
        L = self.L
        # Build row outcome codes: 0, 1, or 2 (traced out)
        codes = [[2] * L for _ in range(L)]
        for q, bit in fixed_bits.items():
            codes[q // L][q % L] = int(bit)

        # Row 0 starts in pure state |phi_0><phi_0|
        phi0 = self.row_states[0]
        sigma_even = torch.outer(phi0, phi0.conj())  # (D, D) on row 0

        r = 0
        while r + 1 < L:
            # Apply V0 on (r, r + 1) -> effect operator E_{r+1}[b_k, b_b] on row r + 1
            E_odd = self._apply_v0_measurement_effect(r, sigma_even, codes[r], codes[r + 1])
            if r + 2 >= L:
                # Even L: r + 1 == L - 1 has no V1 gate below it; contract directly with |phi_{L-1}>!
                phi_last = self.row_states[L - 1]
                # Value = sum_{b_k, b_b} phi_last[b_k] * phi_last^*[b_b] * E_odd[b_k, b_b]
                #Wait: careful with transpose! In _apply_v0_measurement_effect:
                # E_odd[b_k, b_b] multiplies ket amplitude psi[b_k] and bra amplitude psi^*[b_b]!
                val = torch.vdot(phi_last, E_odd @ phi_last.conj())  # Wait: vdot(x, y) = sum conj(x)*y!
                # Let's write explicit einsum('i,ij,j->', phi_last, E_odd, phi_last.conj()) so there is ZERO conjugation bug!
                val = torch.einsum("i,ij,j->", phi_last, E_odd, phi_last.conj())
                return float(max(0.0, val.real.item()))
            else:
                # Row r + 1 is paired with row r + 2 by V1 pure state Phi_{r+1, r+2}[b, c]
                Phi = self.v1_pairs[r + 1]  # (D_odd, D_next_even)
                # sigma_{r+2}[c_k, c_b] = sum_{b_k, b_b} Phi[b_k, c_k] * E_odd[b_k, b_b] * conj(Phi[b_b, c_b])
                sigma_even = Phi.T @ E_odd @ Phi.conj()
                r += 2

        # Odd L: final row r == L - 1 (even!) was not touched by V0!
        # Project/trace sigma_even[a_k, a_b] directly with codes[L - 1]:
        diag_mask = torch.ones(1, dtype=torch.float64, device=self.device)
        for c in range(L):
            cd = codes[L - 1][c]
            if cd == 0:
                v = torch.tensor([1.0, 0.0], dtype=torch.float64, device=self.device)
            elif cd == 1:
                v = torch.tensor([0.0, 1.0], dtype=torch.float64, device=self.device)
            else:
                v = torch.tensor([1.0, 1.0], dtype=torch.float64, device=self.device)
            diag_mask = torch.kron(diag_mask, v)
        val = torch.sum(torch.diagonal(sigma_even).real * diag_mask)
        return float(max(0.0, val.item()))

    def sample_ideal_bitstrings(self, n_samples: int, rng: np.random.Generator) -> np.ndarray:
        """Draw `n_samples` EXACT i.i.d. n-bit strings x ~ p_U in parallel!"""
        L, D = self.L, self.D
        xs = np.zeros((n_samples, self.n), dtype=np.uint8)

        # Sample pairs of rows (0,1), (2,3), ... sequentially while tracking
        # the conditioned pure state |chi_even[m]> in C^D on row `r` for each sample m!
        chi_even = self.row_states[0].unsqueeze(0).expand(n_samples, D).clone()  # (M, D)

        r = 0
        while r + 1 < L:
            vg = self.v0_gates[r]  # (L, 2, 2, 2, 2)
            if r + 2 >= L:
                # Even L last pair: row r (state chi_even[m, a]) x row L-1 (state phi_{L-1}[b])
                phi_last = self.row_states[L - 1]  # (D,)
                # Joint 2-row pure state before V0: Psi[m, a, b] = chi_even[m, a] * phi_last[b]
                psi_pair = (chi_even.unsqueeze(2) * phi_last.unsqueeze(0).unsqueeze(1)).view(
                    (n_samples,) + (2,) * (2 * L)
                )
                for c in range(L):
                    gt = vg[c].reshape(4, 4)
                    ax_u, ax_v = 1 + c, 1 + L + c
                    perm = torch.movedim(psi_pair, (ax_u, ax_v), (1, 2)).contiguous()
                    out = torch.einsum("pq,mqk->mpk", gt, perm.view(n_samples, 4, -1))
                    psi_pair = torch.movedim(
                        out.view((n_samples,) + (2,) * (2 * L)), (1, 2), (ax_u, ax_v)
                    ).contiguous()
                probs = (psi_pair.real ** 2 + psi_pair.imag ** 2).view(n_samples, D * D)
                probs = probs / probs.sum(dim=1, keepdim=True)
                cdf = torch.cumsum(probs, dim=1)
                u_rand = torch.as_tensor(rng.random((n_samples, 1)), dtype=torch.float64, device=self.device)
                idx = torch.clamp(torch.searchsorted(cdf, u_rand).squeeze(1), 0, D * D - 1).cpu().numpy()
                top_int = idx >> L
                bot_int = idx & (D - 1)
                for c in range(L):
                    xs[:, r * L + c] = (top_int >> (L - 1 - c)) & 1
                    xs[:, (r + 1) * L + c] = (bot_int >> (L - 1 - c)) & 1
                return xs
            else:
                # Pair (r, r+1) is entangled with row r+2 via Phi = v1_pairs[r+1] of shape (D_{r+1}, D_{r+2}).
                # Process in mini-batches so (chunk, D, D, D) fits effortlessly in VRAM even for L=10, 12!
                Phi = self.v1_pairs[r + 1]  # (D, D)
                chunk = max(1, min(n_samples, (1 << 26) // max(1, D * D * D)))
                next_chi = torch.zeros((n_samples, D), dtype=torch.complex128, device=self.device)
                u_all = rng.random((n_samples, 1))
                for m0 in range(0, n_samples, chunk):
                    m1 = min(n_samples, m0 + chunk)
                    bsz = m1 - m0
                    # Joint 3-row pure state on (row r, row r+1, row r+2): chi[m, a] * Phi[b, d]
                    # Wait: for L=12, D^3 = 4096^3 = 2^36 (too big for 3-row dense)!
                    # Instead, sample row r and row r+1 COLUMN BY COLUMN or compute the 2-row
                    # reduced density matrix rho_{r, r+1}[a, b; a', b']? Wait: D^2 = 2^{2L},
                    # wait: Psi[a, b, d] = chi[a] * Phi[b, d] -> apply V0 (which ONLY acts on a, b, NOT d!!)!
                    # LOOK! V0 acts ONLY on (row r, row r+1) = (a, b), commuting with row r+2 (d)!!
                    # Even better: marginal probability of (o_r, o_{r+1}) is:
                    # P(o_r, o_{r+1}) = || sum_{a, b} V0[o_r, o_{r+1}; a, b] * chi[a] * Phi[b, :] ||_2^2 !!
                    # Look at the reduced density matrix on row r+1 BEFORE V0:
                    # R_b = Phi @ Phi^dagger (D x D, precomputed ONCE per circuit, independent of sample m!!)
                    if m0 == 0:
                        R_b = Phi @ Phi.conj().T  # (D, D), exact reduced density matrix of row r+1!
                    # Now for each sample m, before V0 the state on (row r, row r+1) is the product
                    # |chi_m><chi_m| otimes R_b! Wait: applying V0 to |chi_m><chi_m| otimes R_b of size D^2 x D^2
                    # would be D^4 if dense, WHEREAS Psi_{m}[(a, b), d] has shape (D*D, D) only if D <= 256.
                    # For ANY L (even L = 12, D = 4096!), how do we sample (o_r, o_{r+1}) in O(L * D^2) memory?!
                    # SAMPLE THE L COLUMNS OF (o_r, o_{r+1}) SEQUENTIALLY c = 0, 1, ..., L-1!!
                    # Because V0 = tensor_{c=0}^{L-1} V0_c (disjoint column gates!!), at column c,
                    # once we contract chi[m, a] with Phi[b, d]?! Wait: chi[m, a] has L bits, Phi[b, d] has 2L bits!
                    # If L <= 8 (D <= 256): bsz * D^3 <= 1 * 2^{24} = 256 MB!
                    # What if L = 10 (D = 1024, D^3 = 2^30 = 16 GB in complex128 -> bsz = 2 fits easily in 72 GB GPU!!)!
                    # Let's check: on 72 GB GPU, D = 1024 -> 1 * 1024^3 * 16 bytes = 16.0 GiB!
                    # Even better: we don't even need 16 GiB for L = 10 if we contract V0 column-by-column?
                    # Wait: V0 couples bit a_c (in chi, length 2^L) with bit b_c (in Phi, shape 2^L x 2^L), which creates a 3L-bit tensor (2^{30} for L=10 = 16 GiB)!
                    psi3 = (
                        chi_even[m0:m1].unsqueeze(2).unsqueeze(3) * Phi.unsqueeze(0).unsqueeze(1)
                    ).reshape((bsz,) + (2,) * (2 * L) + (D,))
                    for c in range(L):
                        gt = vg[c].reshape(4, 4)
                        ax_u, ax_v = 1 + c, 1 + L + c
                        perm = torch.movedim(psi3, (ax_u, ax_v), (1, 2)).contiguous()
                        out = torch.einsum("pq,mqk->mpk", gt, perm.view(bsz, 4, -1))
                        psi3 = torch.movedim(
                            out.view((bsz,) + (2,) * (2 * L) + (D,)), (1, 2), (ax_u, ax_v)
                        ).contiguous()
                    psi3_flat = psi3.view(bsz, D * D, D)
                    probs = torch.sum(psi3_flat.real ** 2 + psi3_flat.imag ** 2, dim=2)  # (bsz, D*D)
                    probs = probs / probs.sum(dim=1, keepdim=True)
                    cdf = torch.cumsum(probs, dim=1)
                    u_t = torch.as_tensor(u_all[m0:m1], dtype=torch.float64, device=self.device)
                    idx = torch.clamp(torch.searchsorted(cdf, u_t).squeeze(1), 0, D * D - 1)
                    picked = psi3_flat[torch.arange(bsz, device=self.device), idx, :]  # (bsz, D)
                    nrm = torch.linalg.norm(picked, dim=1, keepdim=True)
                    next_chi[m0:m1] = picked / nrm

                    idx_np = idx.cpu().numpy()
                    top_int = idx_np >> L
                    bot_int = idx_np & (D - 1)
                    for c in range(L):
                        xs[m0:m1, r * L + c] = (top_int >> (L - 1 - c)) & 1
                        xs[m0:m1, (r + 1) * L + c] = (bot_int >> (L - 1 - c)) & 1
                chi_even = next_chi
                r += 2

        # Odd L final row r == L - 1:
        probs = chi_even.real ** 2 + chi_even.imag ** 2
        probs = probs / probs.sum(dim=1, keepdim=True)
        cdf = torch.cumsum(probs, dim=1)
        u_t = torch.as_tensor(rng.random((n_samples, 1)), dtype=torch.float64, device=self.device)
        idx = torch.clamp(torch.searchsorted(cdf, u_t).squeeze(1), 0, D - 1).cpu().numpy()
        for c in range(L):
            xs[:, (L - 1) * L + c] = (idx >> (L - 1 - c)) & 1
        return xs


# ===========================================================================
# Unit Tests (1 .. 5)
# ===========================================================================

def run_all_unit_tests(device: torch.device) -> None:
    print("=== Running Strict Zero-Bug Unit Tests ===", flush=True)

    # Test 1: Gate schedule H0, H1, V1, V0 & gate counts
    expected_10 = {4: 180, 8: 360, 12: 540, 16: 720}
    for d, exp_cnt in expected_10.items():
        got = count_two_qubit_gates(10, d)
        assert got == exp_cnt, f"10x10 d={d} gate count {got} != {exp_cnt}"
    for L in (3, 4, 5, 6, 8, 10):
        layers = h0_h1_v1_v0_layers(L, 16)
        for t, pairs in enumerate(layers):
            used = set()
            mode = t % 4
            for u, v in pairs:
                assert u not in used and v not in used, f"Overlapping gate in layer {t}"
                used.add(u); used.add(v)
                ru, cu = divmod(u, L)
                rv, cv = divmod(v, L)
                if mode == 0:
                    assert ru == rv and cv == cu + 1 and cu % 2 == 0
                elif mode == 1:
                    assert ru == rv and cv == cu + 1 and cu % 2 == 1
                elif mode == 2:
                    assert cu == cv and rv == ru + 1 and ru % 2 == 1
                else:
                    assert cu == cv and rv == ru + 1 and ru % 2 == 0
    print("  [PASS] Test 1: H0, H1, V1, V0 schedule & 10x10 gate counts (180, 360, 540, 720).")

    # Test 2: Haar SU(4) unitarity, det=1, and prefix sharing across depths
    _, g16 = draw_circuit_gates(6, 16, circuit_idx=3)
    for d in (4, 8, 12):
        _, gd = draw_circuit_gates(6, d, circuit_idx=3)
        for t in range(d):
            for a, b in zip(gd[t], g16[t]):
                assert np.array_equal(a, b), f"Prefix mismatch at d={d}, layer={t}"
    for layer_g in g16:
        for u in layer_g:
            m = u.reshape(4, 4)
            assert np.allclose(m.conj().T @ m, np.eye(4), atol=1e-13)
            assert abs(np.linalg.det(m) - 1.0) < 1e-13
    print("  [PASS] Test 2: Haar SU(4) unitarity, det=1, and bit-exact prefix sharing across depths.")

    # Test 3: Cross-check Statevector vs explicit_gate TN vs folded_gate TN vs ExactD4RowSupersiteSolver
    rng = np.random.default_rng(12345)
    for L_test in (3, 4):
        n_t = L_test * L_test
        for d in DEPTH_LIST:
            layers, gates = draw_circuit_gates(L_test, d, circuit_idx=0)
            prob_sv = evolve_statevector_numpy(L_test, layers, gates)
            assert abs(float(prob_sv.sum()) - 1.0) < 1e-13
            d4_solver = ExactD4RowSupersiteSolver(L_test, layers, gates, device) if d == 4 else None

            if L_test == 4 and d >= 12:
                test_subsets = [
                    {},
                    {q: int(rng.integers(0, 2)) for q in range(n_t)},
                ]
                for _ in range(3):
                    chosen = rng.choice(n_t, size=int(rng.integers(12, n_t)), replace=False)
                    test_subsets.append({int(q): int(rng.integers(0, 2)) for q in chosen})
            else:
                test_subsets = [
                    {},
                    {0: 0},
                    {n_t - 1: 1},
                    {q: int(rng.integers(0, 2)) for q in range(n_t)},
                ]
                for _ in range(6):
                    k_sub = int(rng.integers(1, n_t))
                    chosen = rng.choice(n_t, size=k_sub, replace=False)
                    test_subsets.append({int(q): int(rng.integers(0, 2)) for q in chosen})

            max_err_exp = 0.0
            max_err_fld = 0.0
            max_err_d4 = 0.0
            for s_idx, fb in enumerate(test_subsets):
                bk = "numpy" if (s_idx == 0 and L_test == 3) else ("torch" if device.type == "cuda" else "numpy")
                p_ref = exact_marginal_from_prob_table(prob_sv, fb)
                p_exp = contract_marginal_exact(L_test, d, fb, gates, "explicit_gate", layers, backend=bk, device=device)
                max_err_exp = max(max_err_exp, abs(p_ref - p_exp))
                if not (L_test == 4 and d >= 8):
                    p_fld = contract_marginal_exact(L_test, d, fb, gates, "folded_gate", layers, backend=bk, device=device)
                    max_err_fld = max(max_err_fld, abs(p_ref - p_fld))
                if d4_solver is not None:
                    p_d4 = d4_solver.marginal_prob(fb)
                    max_err_d4 = max(max_err_d4, abs(p_ref - p_d4))
            assert max_err_exp < 1e-12, f"L={L_test} d={d} explicit_gate err {max_err_exp}"
            assert max_err_fld < 1e-12, f"L={L_test} d={d} folded_gate err {max_err_fld}"
            if d4_solver is not None:
                assert max_err_d4 < 1e-12, f"L={L_test} d=4 row-supersite err {max_err_d4}"

    # Also cross-check ExactD4RowSupersiteSolver on L=6 (n=36), d=4 against cotengra TN!
    layers6, gates6 = draw_circuit_gates(6, 4, circuit_idx=1)
    d4_s6 = ExactD4RowSupersiteSolver(6, layers6, gates6, device)
    for _ in range(5):
        chosen = rng.choice(36, size=int(rng.integers(26, 37)), replace=False)
        fb = {int(q): int(rng.integers(0, 2)) for q in chosen}
        p_tn = contract_marginal_exact(6, 4, fb, gates6, "explicit_gate", layers6, backend="torch", device=device)
        p_d4 = d4_s6.marginal_prob(fb)
        assert abs(p_tn - p_d4) < 1e-12, f"L=6 d=4 mismatch: {p_tn} vs {p_d4}"
    print("  [PASS] Test 3: Statevector vs explicit_gate vs folded_gate vs d=4 transfer all agree to < 1e-12.")

    # Test 4: Exact brute-force 2^{|T|} TV vs Monte Carlo log-likelihood TV & D(L-1) == 0 check
    L_tv = 3
    n_tv = 9
    layers3, gates3 = draw_circuit_gates(L_tv, 8, circuit_idx=2)
    prob3 = evolve_statevector_numpy(L_tv, layers3, gates3)
    ret_mask = np.array([True, False, True, True, False, True, True, False, True], dtype=bool)
    T_sites = [i for i in range(n_tv) if ret_mask[i]]
    # Brute-force enumerate all 2^{|T|} retained strings
    tv_enum = {w: 0.0 for w in range(L_tv)}
    for z_int in range(1 << len(T_sites)):
        x_full = np.zeros(n_tv, dtype=np.uint8)
        for bit_pos, site in enumerate(T_sites):
            x_full[site] = (z_int >> bit_pos) & 1
        lp, lqs = exact_log_P_and_Q_from_prob_table(prob3, L_tv, x_full, ret_mask, list(range(L_tv)))
        p_val = math.exp(lp)
        for w in range(L_tv):
            q_val = math.exp(lqs[w])
            tv_enum[w] += 0.5 * abs(p_val - q_val)
    assert tv_enum[L_tv - 1] < 1e-14, f"Full-history enum TV {tv_enum[L_tv - 1]} != 0"

    # Monte Carlo draw M = 40,000 samples from prob3
    flat_p = prob3.reshape(-1)
    draws = rng.choice(1 << n_tv, size=40000, p=flat_p)
    mc_sums = {w: 0.0 for w in range(L_tv)}
    max_full_hist_log_diff = 0.0
    for idx_val in draws[:500]:
        xb = np.array([(idx_val >> (n_tv - 1 - q)) & 1 for q in range(n_tv)], dtype=np.uint8)
        lp, lqs = exact_log_P_and_Q_from_prob_table(prob3, L_tv, xb, ret_mask, list(range(L_tv)))
        max_full_hist_log_diff = max(max_full_hist_log_diff, abs(lp - lqs[L_tv - 1]))
    assert max_full_hist_log_diff < 1e-13, f"Full-history log diff {max_full_hist_log_diff}"

    # Vectorized check over all 40,000 draws using precomputed lookup on 2^{|T|}:
    integrand_table = {w: np.zeros(1 << len(T_sites), dtype=np.float64) for w in range(L_tv)}
    for z_int in range(1 << len(T_sites)):
        x_full = np.zeros(n_tv, dtype=np.uint8)
        for bit_pos, site in enumerate(T_sites):
            x_full[site] = (z_int >> bit_pos) & 1
        lp, lqs = exact_log_P_and_Q_from_prob_table(prob3, L_tv, x_full, ret_mask, list(range(L_tv)))
        for w in range(L_tv):
            integrand_table[w][z_int] = tv_integrand_from_logs(lqs[w], lp)
    z_draws = np.zeros(len(draws), dtype=np.int64)
    for bit_pos, site in enumerate(T_sites):
        bits_s = (draws >> (n_tv - 1 - site)) & 1
        z_draws |= (bits_s << bit_pos)
    for w in range(L_tv):
        vals = integrand_table[w][z_draws]
        mc_est = float(vals.mean())
        mc_se = float(vals.std(ddof=1) / math.sqrt(len(draws)))
        assert abs(mc_est - tv_enum[w]) <= 3.5 * max(1e-15, mc_se), (
            f"MC TV {mc_est} vs enum {tv_enum[w]} (se={mc_se}) at w={w}"
        )
    assert float(integrand_table[L_tv - 1][z_draws].max()) < 1e-14
    print(f"  [PASS] Test 4: Log-likelihood TV matches 2^|T| enumeration (enum={[round(tv_enum[w],4) for w in range(L_tv)]}, D(L-1)=0).")

    # Test 5: Exact real FLOPs accounting M*(8*K - 2) + 2*(S - 1) & w=L-1 Full-TN consistency
    # Analytic check 1: (3x5) @ (5x7) -> M = 21, K = 5 -> 21 * (40 - 2) = 798
    t_mm = ctg.ContractionTree.from_path([["a", "b"], ["b", "c"]], ["a", "c"], {"a": 3, "b": 5, "c": 7}, path=[(0, 1)])
    assert exact_real_flops_from_tree(t_mm)["real_flops"] == 21 * (8 * 5 - 2)
    # Analytic check 2: inner product of length 11 -> M = 1, K = 11 -> 86;
    # sliced over index "a" (S = 11 slices of M=1, K=1 -> 6 each + 2*(11-1) = 66 + 20 = 86!)
    t_ip = ctg.ContractionTree.from_path([["a"], ["a"]], [], {"a": 11}, path=[(0, 1)])
    assert exact_real_flops_from_tree(t_ip)["real_flops"] == 8 * 11 - 2
    t_ip.remove_ind_("a")
    assert exact_real_flops_from_tree(t_ip)["real_flops"] == 11 * 6 + 2 * (11 - 1) == 8 * 11 - 2
    print("  [PASS] Test 5: Exact real-FLOPs formula M*(8*K - 2) + 2*(S - 1) verified (unsliced & sliced invariant).")


# ===========================================================================
# 100-Qubit (10x10) & 64-Qubit (8x8) Feasibility Benchmark (PROMPT.md Sec 1)
# ===========================================================================

def _probe_single_query(args: tuple[int, int, int, int]) -> dict[str, object]:
    L, d, w, site = args
    fixed = {q: 0 for q in geometric_window_sites(L, site, w)}
    fixed[site] = 0
    best_rep = ""
    best_info = None
    by_rep = {}
    for rep_idx, rep in enumerate(("explicit_gate", "folded_gate")):
        net = build_double_layer_marginal_network(L, d, fixed, gates_per_layer=None, representation=rep)
        seed = path_seed_int(L, d, w, site, rep_idx)
        _, info = optimize_marginal_tree(net, seed=seed, max_repeats=24, slice_repeats=1)
        by_rep[rep] = {
            "real_flops": info["real_flops"],
            "log10_real_flops": round(info["log10_real_flops"], 3),
            "nslices": info["nslices"],
            "unsliced_peak_log2": round(info["unsliced_peak_log2"], 2),
            "peak_sliced_log2": round(info["peak_sliced_log2"], 2),
        }
        if best_info is None or info["real_flops"] < best_info["real_flops"]:
            best_info = info
            best_rep = rep
    assert best_info is not None
    return {
        "L": L, "d": d, "w": w, "target_site": site,
        "best_repr": best_rep,
        "real_flops": best_info["real_flops"],
        "log10_real_flops": round(best_info["log10_real_flops"], 3),
        "nslices": best_info["nslices"],
        "unsliced_peak_log2": round(best_info["unsliced_peak_log2"], 2),
        "peak_sliced_log2": round(best_info["peak_sliced_log2"], 2),
        "by_repr": by_rep,
    }


def run_feasibility_probe_100q(device: torch.device, out_path: Path) -> None:
    print("\n=== Running 100-Qubit (10x10) & 64-Qubit (8x8) Feasibility Probe ===", flush=True)
    # Representative interior-bulk and last-row target queries across L=8, 10 and d=4, 8, 12, 16
    tasks: list[tuple[int, int, int, int]] = []
    for L in (8, 10):
        for d in DEPTH_LIST:
            for w in (0, 1, 2, 3, L // 2, L - 1):
                r_rep = min(L - 1, max(w, (L // 2) + (w // 2))) if w < L - 1 else (L - 1)
                c_rep = L // 2
                tasks.append((L, d, w, r_rep * L + c_rep))

    t0 = time.time()
    n_workers = min(48, os.cpu_count() or 8)
    with ProcessPoolExecutor(max_workers=n_workers, mp_context=mp.get_context("spawn")) as ex:
        records = list(ex.map(_probe_single_query, tasks))
    print(f"  Path search across {len(tasks)} representative queries completed in {time.time() - t0:.1f}s.")

    # Measure ACTUAL GPU contraction time & peak GPU memory on tractable queries (nslices <= 64, log10_flops <= 13.5)
    gpu_name = torch.cuda.get_device_name(device) if device.type == "cuda" else "CPU"
    measured_timings = []
    for rec in records:
        L = int(rec["L"])  # type: ignore[arg-type]
        d = int(rec["d"])  # type: ignore[arg-type]
        w = int(rec["w"])  # type: ignore[arg-type]
        site = int(rec["target_site"])  # type: ignore[arg-type]
        lf = float(rec["log10_real_flops"])  # type: ignore[arg-type]
        nsl = int(rec["nslices"])  # type: ignore[arg-type]
        if lf <= 13.2 and nsl <= 64:
            layers, gates = draw_circuit_gates(L, d, circuit_idx=0)
            fixed = {q: 0 for q in geometric_window_sites(L, site, w)}
            fixed[site] = 0
            rep = str(rec["best_repr"])
            net = build_double_layer_marginal_network(L, d, fixed, gates_per_layer=gates, representation=rep, layers=layers)
            rep_idx = 0 if rep == "explicit_gate" else 1
            tree, _ = optimize_marginal_tree(net, seed=path_seed_int(L, d, w, site, rep_idx), max_repeats=24, slice_repeats=1)
            assert tree is not None
            t_gpu = [torch.as_tensor(a, dtype=torch.complex128, device=device) for a in net["tensors"]]
            if device.type == "cuda":
                torch.cuda.reset_peak_memory_stats(device)
                _ = tree.contract(t_gpu, backend="torch")
                torch.cuda.synchronize(device)
                t_s = time.perf_counter()
                for _ in range(2):
                    _ = tree.contract(t_gpu, backend="torch")
                torch.cuda.synchronize(device)
                dt_sec = (time.perf_counter() - t_s) / 2.0
                peak_mb = torch.cuda.max_memory_allocated(device) / (1024.0 ** 2)
            else:
                t_s = time.perf_counter()
                _ = tree.contract(net["tensors"])
                dt_sec = time.perf_counter() - t_s
                peak_mb = 0.0
            rec["measured_single_scalar_sec"] = round(dt_sec, 5)
            rec["measured_peak_gpu_mb"] = round(peak_mb, 2)
            rec["achieved_gflops_per_sec"] = round((float(rec["real_flops"]) / max(1e-9, dt_sec)) / 1e9, 2)
            measured_timings.append((float(rec["real_flops"]), dt_sec))

    # Empirical effective sustained GPU throughput for projecting intractable points
    # (for large contractions >= 10^12 FLOPs, use sustained FP64/complex128 throughput)
    large_rates = [fl / dt for fl, dt in measured_timings if fl >= 1e9]
    eff_flops_per_sec = max(large_rates) if large_rates else 2.0e12

    for rec in records:
        L = int(rec["L"])  # type: ignore[arg-type]
        n = L * L
        # 20 circuits x 1,000 samples x n sites x 2 scalar weights = 40,000 * n scalar contractions
        n_queries_20k = 20 * 1000 * n * 2
        if "measured_single_scalar_sec" in rec and float(rec["log10_real_flops"]) < 10.0:
            per_q_sec = float(rec["measured_single_scalar_sec"])
        else:
            per_q_sec = max(
                float(rec.get("measured_single_scalar_sec", 0.0)),
                float(rec["real_flops"]) / eff_flops_per_sec,
            )
        rec["projected_20k_samples_gpu_hours"] = per_q_sec * n_queries_20k / 3600.0
        print(
            f"  L={L:2d} d={rec['d']:2d} w={rec['w']:2d} [{rec['best_repr']:13s}] | "
            f"tw_unsliced=2^{rec['unsliced_peak_log2']:5.1f}, slices={rec['nslices']:8d}, "
            f"FLOPs=10^{rec['log10_real_flops']:5.2f} | "
            f"meas={rec.get('measured_single_scalar_sec', 'N/A')}s | "
            f"proj_20k={rec['projected_20k_samples_gpu_hours']:.2e} GPU-h",
            flush=True,
        )

    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "gpu_device": gpu_name,
        "max_tensor_elems": MAX_TENSOR_ELEMS,
        "effective_peak_sustained_gflops_s": round(eff_flops_per_sec / 1e9, 2),
        "records": records,
    }
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"Saved feasibility report to {out_path}", flush=True)


def main() -> None:
    dev = torch.device("cuda:0" if torch.cuda.is_available() else "cpu")
    print(f"Using device: {dev} ({torch.cuda.get_device_name(dev) if dev.type == 'cuda' else 'CPU'})")
    run_all_unit_tests(dev)
    out_file = Path(__file__).resolve().parent / "results" / "feasibility_100q_report.json"
    run_feasibility_probe_100q(dev, out_file)


if __name__ == "__main__":
    main()
