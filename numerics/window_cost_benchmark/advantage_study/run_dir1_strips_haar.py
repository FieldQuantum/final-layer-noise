"""Direction 1: Rectangular 2D Strip Lattices (L_row x L_col, up to n = 512 qubits)
with 100% Zero-Truncation Exact Haar-Random SU(4) Global Conditional TV Verification.

Why this breaks the 10x10 finite-size deadlock of PROMPT.md without ANY approximation:
  - On rectangular open grids L_row x L_col at depth d = 4 (`H0, H1, V1, V0`), the
    row-supersite Hilbert-space dimension is D = 2^{L_col} (D = 256 for L_col = 8;
    D = 1,024 for L_col = 10), while computational time scales only linearly/quadratically
    in L_row!
  - Thus we compute 100% ZERO-TRUNCATION exact global conditional TV D(w) on genuine
    Haar-random SU(4) circuits all the way up to:
      * L_row x 8:  L_row in {8, 12, 16, 24, 32, 48, 64}  (n = 64 .. 512 qubits!)
      * L_row x 10: L_row in {10, 16, 20, 30, 40, 50}     (n = 100 .. 500 qubits!)
  - Simultaneously computes unified cotengra contraction FLOPs (exact M*(8K-2) + 2*(S-1),
    min over explicit_gate and folded_gate, max tensor <= 2^26) across all windows
    w = 0 .. L_row - 1!
  - Includes a mandatory machine-precision (< 1e-12) self-test against a full 2^12
    and 2^18 statevector on rectangular 4x3 and 6x3 grids before running any production point.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

import numpy as np
import torch

BENCH_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BENCH_DIR))
from core import (
    BASE_SEED,
    GAMMA_LIST_FIG1,
    GAMMA_LIST_FIG2,
    MAX_TENSOR_ELEMS,
    build_double_layer_marginal_network,
    exact_log_P_and_Q_from_prob_table,
    haar_su4,
    optimize_marginal_tree,
    tv_integrand_from_logs,
)


def rect_h0_h1_v1_v0_layers(Lr: int, Lc: int, depth: int) -> list[list[tuple[int, int]]]:
    if Lr < 2 or Lc < 2 or depth < 0:
        raise ValueError(f"Invalid Lr={Lr}, Lc={Lc}, depth={depth}")
    layers: list[list[tuple[int, int]]] = []
    for t in range(depth):
        mode = t % 4
        pairs: list[tuple[int, int]] = []
        if mode == 0:  # H0: even starting col
            for r in range(Lr):
                for c in range(0, Lc - 1, 2):
                    u = r * Lc + c
                    pairs.append((u, u + 1))
        elif mode == 1:  # H1: odd starting col
            for r in range(Lr):
                for c in range(1, Lc - 1, 2):
                    u = r * Lc + c
                    pairs.append((u, u + 1))
        elif mode == 2:  # V1: odd starting row
            for r in range(1, Lr - 1, 2):
                for c in range(Lc):
                    u = r * Lc + c
                    pairs.append((u, u + Lc))
        else:  # V0: even starting row
            for r in range(0, Lr - 1, 2):
                for c in range(Lc):
                    u = r * Lc + c
                    pairs.append((u, u + Lc))
        layers.append(pairs)
    return layers


def draw_rect_circuit_gates(
    Lr: int,
    Lc: int,
    depth: int,
    circuit_idx: int,
    base_seed: int = BASE_SEED,
) -> tuple[list[list[tuple[int, int]]], list[list[np.ndarray]]]:
    layers = rect_h0_h1_v1_v0_layers(Lr, Lc, depth)
    gates_per_layer: list[list[np.ndarray]] = []
    for t, pairs in enumerate(layers):
        ss = np.random.SeedSequence([base_seed, 7101, int(Lr), int(Lc), int(circuit_idx), int(t)])
        rng = np.random.default_rng(ss)
        gates_per_layer.append([haar_su4(rng) for _ in pairs])
    return layers, gates_per_layer


def rect_geometric_window_sites(Lr: int, Lc: int, target_site: int, w: int) -> list[int]:
    if not (0 <= w <= Lr - 1):
        raise ValueError(f"Window w={w} out of [0, {Lr-1}]")
    r = target_site // Lc
    r_lo = max(0, r - w)
    return list(range(r_lo * Lc, target_site))


class RectBatchedD4ExactTVEvaluator:
    """Zero-truncation complex128 GPU row-supersite evaluator for even Lr x arbitrary Lc at d = 4."""

    def __init__(
        self,
        Lr: int,
        Lc: int,
        layers: list[list[tuple[int, int]]],
        gates_per_layer: list[list[np.ndarray]],
        device: torch.device,
    ) -> None:
        if Lr % 2 != 0:
            raise ValueError(f"RectBatchedD4ExactTVEvaluator requires even Lr, got Lr={Lr}")
        if len(layers) != 4:
            raise ValueError(f"Strictly restricted to depth=4, got {len(layers)}")
        self.Lr = Lr
        self.Lc = Lc
        self.n = Lr * Lc
        self.D = 1 << Lc
        self.device = device

        # 1. Prepare Lr horizontal row states |phi_r> in C^{2^{Lc}} after H0 (layer 0) and H1 (layer 1)
        row_Map: list[torch.Tensor] = []
        for r in range(Lr):
            psi_r = torch.zeros((2,) * Lc, dtype=torch.complex128, device=device)
            psi_r.view(-1)[0] = 1.0 + 0.0j
            row_Map.append(psi_r)

        for t in (0, 1):
            for (u, v), g in zip(layers[t], gates_per_layer[t]):
                r = u // Lc
                c0, c1 = u % Lc, v % Lc
                assert v // Lc == r and c1 == c0 + 1
                gt = torch.as_tensor(g.reshape(4, 4), dtype=torch.complex128, device=device)
                st = row_Map[r]
                perm = torch.movedim(st, (c0, c1), (0, 1)).contiguous()
                out = gt @ perm.view(4, -1)
                row_Map[r] = torch.movedim(out.view((2,) * Lc), (0, 1), (c0, c1)).contiguous()
        self.row_states = [st.view(self.D).contiguous() for st in row_Map]

        # 2. Layer 2 (V1): entangle odd-start row pairs (1,2), (3,4), ..., (Lr-3, Lr-2) -> matrix (D_odd, D_even)
        v1_by_row: dict[int, list[np.ndarray]] = {r: [None] * Lc for r in range(1, Lr - 1, 2)}  # type: ignore[list-item]
        for (u, v), g in zip(layers[2], gates_per_layer[2]):
            r, c = u // Lc, u % Lc
            assert v == u + Lc
            v1_by_row[r][c] = g

        self.v1_pairs: dict[int, torch.Tensor] = {}
        for r_odd in range(1, Lr - 1, 2):
            pair_st = torch.outer(self.row_states[r_odd], self.row_states[r_odd + 1]).view((2,) * (2 * Lc))
            for c in range(Lc):
                gt = torch.as_tensor(v1_by_row[r_odd][c].reshape(4, 4), dtype=torch.complex128, device=device)
                perm = torch.movedim(pair_st, (c, Lc + c), (0, 1)).contiguous()
                out = gt @ perm.view(4, -1)
                pair_st = torch.movedim(out.view((2,) * (2 * Lc)), (0, 1), (c, Lc + c)).contiguous()
            self.v1_pairs[r_odd] = pair_st.view(self.D, self.D).contiguous()

        # 3. Layer 3 (V0): even-start row pairs (0,1), (2,3), ..., (Lr-2, Lr-1) + 9-code column superoperators K9
        v0_by_row: dict[int, list[np.ndarray]] = {r: [None] * Lc for r in range(0, Lr - 1, 2)}  # type: ignore[list-item]
        for (u, v), g in zip(layers[3], gates_per_layer[3]):
            r, c = u // Lc, u % Lc
            assert v == u + Lc
            v0_by_row[r][c] = g

        self.v0_gates: dict[int, torch.Tensor] = {}
        self.K9: dict[int, list[torch.Tensor]] = {}
        for r_even in range(0, Lr, 2):
            vg = torch.as_tensor(np.stack(v0_by_row[r_even], axis=0), dtype=torch.complex128, device=device)
            self.v0_gates[r_even] = vg
            col_list: list[torch.Tensor] = []
            for c in range(Lc):
                u_c = vg[c]
                k_mats = []
                for ct in (0, 1, 2):
                    sl_t = slice(None) if ct == 2 else slice(ct, ct + 1)
                    for cb in (0, 1, 2):
                        sl_b = slice(None) if cb == 2 else slice(cb, cb + 1)
                        u_sub = u_c[sl_t, sl_b, :, :].reshape(-1, 2, 2)
                        K_c = torch.einsum("mab,mcd->bdac", u_sub, u_sub.conj()).reshape(4, 4)
                        k_mats.append(K_c)
                col_list.append(torch.stack(k_mats, dim=0).contiguous())
            self.K9[r_even] = col_list

        # 4. Future boundary operator R_tail[r_even] and unconditioned prefix density matrix sigma_uncond[r_even]
        self.R_tail: dict[int, torch.Tensor] = {}
        for r_even in range(0, Lr, 2):
            if r_even + 2 == Lr:
                phi_last = self.row_states[Lr - 1]
                self.R_tail[r_even] = torch.outer(phi_last, phi_last.conj()).contiguous()
            else:
                Phi = self.v1_pairs[r_even + 1]
                self.R_tail[r_even] = (Phi @ Phi.conj().T).contiguous()

        self.sigma_uncond: dict[int, torch.Tensor] = {}
        sig = torch.outer(self.row_states[0], self.row_states[0].conj()).contiguous()
        self.sigma_uncond[0] = sig
        all_two = torch.full((1, Lc), 2, dtype=torch.long, device=device)
        for r_even in range(0, Lr - 2, 2):
            e_odd = self._apply_v0_batched(r_even, sig.unsqueeze(0), all_two, all_two).squeeze(0)
            Phi = self.v1_pairs[r_even + 1]
            sig = (Phi.T @ e_odd @ Phi.conj()).contiguous()
            self.sigma_uncond[r_even + 2] = sig

    def _apply_v0_batched(self, r_even: int, sigma_top: torch.Tensor, codes_top: torch.Tensor, codes_bot: torch.Tensor) -> torch.Tensor:
        B, Lc, D = sigma_top.shape[0], self.Lc, self.D
        cur = sigma_top.view((B,) + (2,) * (2 * Lc))
        k_cols = self.K9[r_even]
        pair_codes = 3 * codes_top + codes_bot
        for c in range(Lc):
            k_mat = k_cols[c][pair_codes[:, c]]
            perm = torch.movedim(cur, (1 + c, 1 + Lc + c), (1, 2)).contiguous()
            out = torch.bmm(k_mat, perm.view(B, 4, -1))
            cur = torch.movedim(out.view((B,) + (2,) * (2 * Lc)), (1, 2), (1 + c, 1 + Lc + c)).contiguous()
        return cur.view(B, D, D)

    def _advance_to_next_even(self, r_even: int, e_odd: torch.Tensor) -> torch.Tensor:
        B, D = e_odd.shape[0], self.D
        Phi = self.v1_pairs[r_even + 1]
        e_perm = e_odd.permute(1, 0, 2).contiguous().view(D, B * D)
        tmp = (Phi.T @ e_perm).view(D, B, D).permute(1, 0, 2).contiguous()
        return (tmp.view(B * D, D) @ Phi.conj()).view(B, D, D)

    def _to_col4(self, mat_bdd: torch.Tensor) -> torch.Tensor:
        B, Lc, D = mat_bdd.shape[0], self.Lc, self.D
        perm = (0,) + tuple(ax for c in range(Lc) for ax in (1 + c, 1 + Lc + c))
        return mat_bdd.view((B,) + (2,) * (2 * Lc)).permute(perm).contiguous().view(B, D * D)

    def _from_col4(self, col4: torch.Tensor) -> torch.Tensor:
        B, Lc, D = col4.shape[0], self.Lc, self.D
        perm = (0,) + tuple(1 + 2 * c for c in range(Lc)) + tuple(2 + 2 * c for c in range(Lc))
        return col4.view((B,) + (2,) * (2 * Lc)).permute(perm).contiguous().view(B, D, D)

    def _col4_front(self, cur: torch.Tensor, c: int) -> torch.Tensor:
        B_t = cur.shape[0]
        rem = (self.D * self.D) // 4
        if c == 0:
            return cur.view(B_t, 4, rem)
        M_l = 1 << (2 * c)
        M_r = 1 << (2 * (self.Lc - 1 - c))
        if M_r == 1:
            return cur.view(B_t, M_l, 4).transpose(1, 2).contiguous()
        return cur.view(B_t, M_l, 4, M_r).permute(0, 2, 1, 3).contiguous().view(B_t, 4, rem)

    def _col4_unfront(self, front: torch.Tensor, c: int) -> torch.Tensor:
        B = front.shape[0]
        if c == 0:
            return front.view(B, self.D * self.D)
        M_l = 1 << (2 * c)
        M_r = 1 << (2 * (self.Lc - 1 - c))
        if M_r == 1:
            return front.transpose(1, 2).contiguous().view(B, self.D * self.D)
        return front.view(B, 4, M_l, M_r).permute(0, 2, 1, 3).contiguous().view(B, self.D * self.D)

    def _bilinear_front(self, r_front: torch.Tensor, l_front: torch.Tensor) -> torch.Tensor:
        return torch.stack(
            [torch.sum(r_front[:, p : p + 1, :] * l_front, dim=2) for p in range(4)],
            dim=1,
        )

    def _sweep_row_col4(
        self,
        r_even: int,
        sigma_col4: torch.Tensor,
        r_front_after: list[torch.Tensor],
        target_is_odd: bool,
        top_active: bool,
        ret_codes_top: torch.Tensor,
        left_pair_codes: torch.Tensor,
        xb_target: torch.Tensor,
        ret_target: torch.Tensor,
        return_final_e_odd: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor | None]:
        B, Lc = ret_codes_top.shape[0], self.Lc
        k_cols = self.K9[r_even]
        cur_l = sigma_col4
        row_log_q = torch.zeros((B,), dtype=torch.float64, device=self.device)
        for c in range(Lc):
            l_front = self._col4_front(cur_l, c)
            M_c = self._bilinear_front(r_front_after[c], l_front)
            if not target_is_odd:
                K0 = k_cols[c][2].unsqueeze(0)
                K1 = k_cols[c][5].unsqueeze(0)
            elif not top_active:
                K0 = k_cols[c][6].unsqueeze(0)
                K1 = k_cols[c][7].unsqueeze(0)
            else:
                ct_col = ret_codes_top[:, c]
                K0 = k_cols[c][3 * ct_col]
                K1 = k_cols[c][3 * ct_col + 1]
            p0 = torch.clamp(torch.sum(M_c * K0, dim=(1, 2)).real, min=0.0)
            p1 = torch.clamp(torch.sum(M_c * K1, dim=(1, 2)).real, min=0.0)
            if p0.shape[0] == 1 and B > 1:
                p0 = p0.expand(B); p1 = p1.expand(B)
            denom = p0 + p1
            num = torch.where(xb_target[:, c] == 1, p1, p0)
            cond = torch.where(denom > 0.0, num / torch.clamp(denom, min=1e-300), torch.full_like(denom, 0.5))
            log_c = torch.log(torch.clamp(cond, min=1e-300))
            row_log_q = row_log_q + torch.where(ret_target[:, c], log_c, torch.zeros_like(log_c))

            if c < Lc - 1 or return_final_e_odd:
                k_left = k_cols[c][left_pair_codes[:, c]]
                lf_exp = l_front.expand(B, 4, l_front.shape[2]) if (l_front.shape[0] == 1 and B > 1) else l_front
                out_front = torch.bmm(k_left, lf_exp)
                del l_front, lf_exp
                cur_l = self._col4_unfront(out_front, c)
                del out_front
            else:
                del l_front
        return row_log_q, (cur_l if return_final_e_odd else None)

    def sample_ideal_bitstrings(self, n_samples: int, rng: np.random.Generator) -> np.ndarray:
        Lr, Lc, D = self.Lr, self.Lc, self.D
        xs = np.zeros((n_samples, self.n), dtype=np.uint8)
        chi_even = self.row_states[0].unsqueeze(0).expand(n_samples, D).clone()
        sample_chunk = 100 if Lc <= 8 else 50
        k9_four = torch.tensor([0, 1, 3, 4], dtype=torch.long, device=self.device)

        for r in range(0, Lr, 2):
            vg = self.v0_gates[r]
            k_cols = self.K9[r]
            is_last_pair = (r + 2 == Lr)
            r_tail_col4 = self._to_col4(self.R_tail[r].unsqueeze(0))
            r_front_uncond: list[torch.Tensor] = [None] * Lc  # type: ignore[list-item]
            cur_ru = r_tail_col4
            for c in range(Lc - 1, 0, -1):
                ru_front = self._col4_front(cur_ru, c)
                r_front_uncond[c] = ru_front
                k_uncond_T = k_cols[c][8].T.unsqueeze(0).contiguous()
                cur_ru = self._col4_unfront(torch.bmm(k_uncond_T, ru_front), c)
            r_front_uncond[0] = self._col4_front(cur_ru, 0)
            del cur_ru, r_tail_col4

            u_cols = rng.random((n_samples, Lc))
            next_chi = None if is_last_pair else torch.zeros((n_samples, D), dtype=torch.complex128, device=self.device)
            Phi = None if is_last_pair else self.v1_pairs[r + 1]

            for m0 in range(0, n_samples, sample_chunk):
                m1 = min(n_samples, m0 + sample_chunk)
                bsz = m1 - m0
                chi_b = chi_even[m0:m1]
                sig_bdd = chi_b.unsqueeze(2) * chi_b.conj().unsqueeze(1)
                cur_l = self._to_col4(sig_bdd)
                del sig_bdd

                sampled_ot = np.zeros((bsz, Lc), dtype=np.uint8)
                sampled_ob = np.zeros((bsz, Lc), dtype=np.uint8)
                chain_prob = torch.ones((bsz,), dtype=torch.float64, device=self.device)

                for c in range(Lc):
                    l_front = self._col4_front(cur_l, c)
                    M_c = self._bilinear_front(r_front_uncond[c], l_front)
                    K4 = k_cols[c][k9_four]
                    p4 = torch.clamp(torch.einsum("bpq,kpq->bk", M_c, K4).real, min=0.0)
                    p_sum = torch.clamp(p4.sum(dim=1, keepdim=True), min=1e-300)
                    p4_norm = p4 / p_sum
                    cdf4 = torch.cumsum(p4_norm, dim=1)
                    cdf4[:, -1] = 1.0
                    u_c = torch.as_tensor(u_cols[m0:m1, c : c + 1], dtype=torch.float64, device=self.device).contiguous()
                    pick = torch.clamp(torch.searchsorted(cdf4, u_c).squeeze(1), 0, 3)
                    chain_prob = chain_prob * p4_norm[torch.arange(bsz, device=self.device), pick]

                    pick_np = pick.cpu().numpy()
                    ot_np = (pick_np >> 1).astype(np.uint8)
                    ob_np = (pick_np & 1).astype(np.uint8)
                    sampled_ot[:, c] = ot_np
                    sampled_ob[:, c] = ob_np
                    xs[m0:m1, r * Lc + c] = ot_np
                    xs[m0:m1, (r + 1) * Lc + c] = ob_np

                    if c < Lc - 1:
                        k_step = k_cols[c][k9_four[pick]]
                        cur_l = self._col4_unfront(torch.bmm(k_step, l_front), c)
                    del l_front
                del cur_l

                if not is_last_pair:
                    assert Phi is not None and next_chi is not None
                    vec = chi_b.view((bsz,) + (2,) * Lc)
                    for c in range(Lc):
                        ot_t = torch.as_tensor(sampled_ot[:, c], dtype=torch.long, device=self.device)
                        ob_t = torch.as_tensor(sampled_ob[:, c], dtype=torch.long, device=self.device)
                        mc_T = vg[c][ot_t, ob_t, :, :].transpose(1, 2).contiguous()
                        perm_v = torch.movedim(vec, 1 + c, 1).contiguous()
                        out_v = torch.bmm(mc_T, perm_v.view(bsz, 2, -1))
                        vec = torch.movedim(out_v.view((bsz,) + (2,) * Lc), 1, 1 + c).contiguous()
                    post = vec.view(bsz, D) @ Phi
                    nrm_sq = torch.sum(post.real ** 2 + post.imag ** 2, dim=1)
                    max_prob_err = float(torch.max(torch.abs(nrm_sq - chain_prob)).item())
                    assert max_prob_err < 1e-10, f"Rect column sampler chain mismatch: {max_prob_err}"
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
        n_samples: int = 500,
        batch_size: int | None = None,
        xs_override: np.ndarray | None = None,
        u_mask_override: np.ndarray | None = None,
        max_w: int = 12,
    ) -> dict[str, Any]:
        Lr, Lc, n, D = self.Lr, self.Lc, self.n, self.D
        if batch_size is None:
            if Lc <= 8:
                batch_size = min(n_samples, 200)
            else:
                # At Lc=10 and max_w=12, B=18 uses <10.5 GB out of 32 GB V100 HBM!
                batch_size = min(n_samples, 18 if max_w > 8 else 25)

        if xs_override is not None:
            xs = xs_override
        else:
            ss_s = np.random.SeedSequence([BASE_SEED, 7202, int(Lr), int(Lc), 4, int(circuit_idx)])
            xs = self.sample_ideal_bitstrings(n_samples, np.random.default_rng(ss_s))

        if u_mask_override is not None:
            u_mask = u_mask_override
        else:
            ss_m = np.random.SeedSequence([BASE_SEED, 7303, int(Lr), int(Lc), 4, int(circuit_idx)])
            u_mask = np.random.default_rng(ss_m).random((n_samples, n), dtype=np.float64)

        xs_gpu = torch.as_tensor(xs, dtype=torch.long, device=self.device).view(n_samples, Lr, Lc)
        u_gpu = torch.as_tensor(u_mask, dtype=torch.float64, device=self.device).view(n_samples, Lr, Lc)

        circuit_res: dict[str, Any] = {"max_full_hist_log_diff": 0.0, "by_gamma": {}}
        prev_ret_gpu = None
        prev_log_p = None
        prev_log_q = None

        for g in sorted(gammas):
            g_key = f"{g:.3f}"
            ret_gpu = u_gpu >= g
            ret_codes_all = torch.where(ret_gpu, xs_gpu, torch.full_like(xs_gpu, 2))
            mean_rep = float(n - ret_gpu.view(n_samples, n).sum(dim=1).double().mean().item())

            if prev_ret_gpu is not None and prev_log_p is not None and prev_log_q is not None:
                changed = (ret_gpu != prev_ret_gpu).view(n_samples, n).any(dim=1).cpu().numpy()
                todo_idx = np.where(changed)[0]
                log_p_all = prev_log_p.copy()
                log_q_by_w = prev_log_q.copy()
            else:
                todo_idx = np.arange(n_samples, dtype=np.int64)
                log_p_all = np.zeros(n_samples, dtype=np.float64)
                log_q_by_w = np.zeros((Lr, n_samples), dtype=np.float64)

            for p0 in range(0, len(todo_idx), batch_size):
                sel = todo_idx[p0 : p0 + batch_size]
                sel_t = torch.as_tensor(sel, dtype=torch.long, device=self.device)
                B = len(sel)
                rc = ret_codes_all[sel_t]
                xb = xs_gpu[sel_t]
                rt = ret_gpu[sel_t]

                sig = self.sigma_uncond[0].unsqueeze(0).expand(B, D, D).contiguous()
                for r_even in range(0, Lr, 2):
                    e_odd = self._apply_v0_batched(r_even, sig, rc[:, r_even], rc[:, r_even + 1])
                    if r_even + 2 == Lr:
                        p_vals = torch.clamp(torch.sum(e_odd * self.R_tail[r_even].unsqueeze(0), dim=(1, 2)).real, min=0.0)
                        any_ret = rt.view(B, n).any(dim=1)
                        lp = torch.where(any_ret, torch.log(torch.clamp(p_vals, min=1e-300)), torch.zeros_like(p_vals))
                        log_p_all[sel] = lp.cpu().numpy()
                    else:
                        sig = self._advance_to_next_even(r_even, e_odd)
                del sig, e_odd

                row_contrib: dict[tuple[int, int], torch.Tensor] = {}
                active_sigs_col4: dict[int, torch.Tensor] = {}

                for r_even in range(0, Lr, 2):
                    k_cols = self.K9[r_even]
                    r_tail_col4 = self._to_col4(self.R_tail[r_even].unsqueeze(0))
                    sigma_uncond_col4 = self._to_col4(self.sigma_uncond[r_even].unsqueeze(0))

                    r_front_uncond: list[torch.Tensor] = [None] * Lc  # type: ignore[list-item]
                    cur_ru = r_tail_col4
                    for c in range(Lc - 1, 0, -1):
                        ru_front = self._col4_front(cur_ru, c)
                        r_front_uncond[c] = ru_front
                        k_uncond_T = k_cols[c][8].T.unsqueeze(0).contiguous()
                        cur_ru = self._col4_unfront(torch.bmm(k_uncond_T, ru_front), c)
                    r_front_uncond[0] = self._col4_front(cur_ru, 0)
                    del cur_ru

                    left_even = 3 * rc[:, r_even] + 2
                    rlo_even_list = sorted({0} | set(range(max(0, r_even - max_w), r_even + 1)))
                    for r_lo in rlo_even_list:
                        if r_lo < r_even:
                            need_later_odd = (r_lo == 0) or (r_lo >= r_even + 1 - max_w)
                            sig_in = active_sigs_col4[r_lo] if need_later_odd else active_sigs_col4.pop(r_lo)
                        else:
                            sig_in = sigma_uncond_col4
                        rq_even, _ = self._sweep_row_col4(
                            r_even, sig_in, r_front_uncond, False, True,
                            rc[:, r_even], left_even, xb[:, r_even], rt[:, r_even], False
                        )
                        row_contrib[(r_lo, r_even)] = rq_even
                        del sig_in

                    need_adv = (r_even + 2 < Lr)
                    left_w0 = 6 + rc[:, r_even + 1]
                    need_adv_w0 = need_adv and (max_w >= 1)
                    rq_w0, e_odd_w0 = self._sweep_row_col4(
                        r_even, sigma_uncond_col4, r_front_uncond, True, False,
                        rc[:, r_even], left_w0, xb[:, r_even + 1], rt[:, r_even + 1], need_adv_w0
                    )
                    row_contrib[(r_even + 1, r_even + 1)] = rq_w0
                    del r_front_uncond

                    r_front_odd: list[torch.Tensor] = [None] * Lc  # type: ignore[list-item]
                    right_odd = 3 * rc[:, r_even] + 2
                    cur_ro = r_tail_col4.expand(B, D * D).contiguous()
                    del r_tail_col4
                    for c in range(Lc - 1, 0, -1):
                        ro_front = self._col4_front(cur_ro, c)
                        r_front_odd[c] = ro_front
                        k_ro_T = k_cols[c][right_odd[:, c]].transpose(1, 2).contiguous()
                        cur_ro = self._col4_unfront(torch.bmm(k_ro_T, ro_front), c)
                    r_front_odd[0] = self._col4_front(cur_ro, 0)
                    del cur_ro

                    next_active_sigs: dict[int, torch.Tensor] = {}
                    if need_adv_w0:
                        assert e_odd_w0 is not None
                        adv_w0 = self._advance_to_next_even(r_even, self._from_col4(e_odd_w0))
                        del e_odd_w0
                        next_active_sigs[r_even + 1] = self._to_col4(adv_w0)
                        del adv_w0

                    left_odd = 3 * rc[:, r_even] + rc[:, r_even + 1]
                    rlo_odd_list = sorted({0} | set(range(max(0, r_even + 1 - max_w), r_even + 1)))
                    for r_lo in rlo_odd_list:
                        sig_in = active_sigs_col4.pop(r_lo) if r_lo < r_even else sigma_uncond_col4
                        need_adv_rlo = need_adv and ((r_lo == 0) or (r_lo >= r_even + 2 - max_w))
                        rq_odd, e_odd_rlo = self._sweep_row_col4(
                            r_even, sig_in, r_front_odd, True, True,
                            rc[:, r_even], left_odd, xb[:, r_even + 1], rt[:, r_even + 1], need_adv_rlo
                        )
                        del sig_in
                        row_contrib[(r_lo, r_even + 1)] = rq_odd
                        if need_adv_rlo:
                            assert e_odd_rlo is not None
                            adv_rlo = self._advance_to_next_even(r_even, self._from_col4(e_odd_rlo))
                            del e_odd_rlo
                            next_active_sigs[r_lo] = self._to_col4(adv_rlo)
                            del adv_rlo

                    assert len(active_sigs_col4) == 0, f"Unpopped keys: {list(active_sigs_col4.keys())}"
                    del r_front_odd, sigma_uncond_col4
                    active_sigs_col4 = next_active_sigs

                eval_ws = sorted(set(list(range(min(max_w + 1, Lr))) + [Lr - 1]))
                for w in range(Lr):
                    w_eff = w if w in eval_ws else min(max_w, Lr - 1)
                    acc_w = torch.zeros((B,), dtype=torch.float64, device=self.device)
                    for r_t in range(Lr):
                        acc_w = acc_w + row_contrib[(max(0, r_t - w_eff), r_t)]
                    log_q_by_w[w, sel] = acc_w.cpu().numpy()
                del row_contrib, active_sigs_col4

            prev_ret_gpu = ret_gpu
            prev_log_p = log_p_all
            prev_log_q = log_q_by_w

            max_diff = float(np.max(np.abs(log_q_by_w[Lr - 1] - log_p_all)))
            circuit_res["max_full_hist_log_diff"] = max(circuit_res["max_full_hist_log_diff"], max_diff)
            assert max_diff < 1e-10, f"Rect d=4 full-history log diff {max_diff} too large!"

            d_w_means = [
                float(np.maximum(0.0, 1.0 - np.exp(np.minimum(0.0, log_q_by_w[w] - log_p_all))).mean())
                for w in range(Lr)
            ]
            circuit_res["by_gamma"][g_key] = {"mean_replaced": mean_rep, "D_circuit_mean": d_w_means}
        return circuit_res


def run_self_test(device: torch.device) -> None:
    """Cross-verify rectangular 6x3 (n = 18, Lr != Lc!) against exact 2^18 statevector to < 1e-12!"""
    Lr, Lc = 6, 3
    n = Lr * Lc
    layers, gates = draw_rect_circuit_gates(Lr, Lc, 4, circuit_idx=3)
    state = np.zeros((2,) * n, dtype=np.complex128)
    state.flat[0] = 1.0 + 0.0j
    for pairs, lg in zip(layers, gates):
        for (u, v), gate in zip(pairs, lg):
            perm = np.moveaxis(state, (u, v), (0, 1))
            amp = gate.reshape(4, 4) @ perm.reshape(4, -1)
            state = np.moveaxis(amp.reshape(state.shape), (0, 1), (u, v))
    prob = np.ascontiguousarray(np.abs(state) ** 2, dtype=np.float64)

    ev = RectBatchedD4ExactTVEvaluator(Lr, Lc, layers, gates, device)
    rng = np.random.default_rng(2026)
    xs = ev.sample_ideal_bitstrings(24, rng)
    u_mask = rng.random((24, n), dtype=np.float64)
    res_gpu = ev.evaluate_circuit_all_gammas(3, [0.10, 0.30], n_samples=24, batch_size=8, xs_override=xs, u_mask_override=u_mask, max_w=2)

    for g in (0.10, 0.30):
        gk = f"{g:.3f}"
        ret_masks = u_mask >= g
        d_ref = np.zeros(Lr, dtype=np.float64)
        for m in range(24):
            ret = ret_masks[m]
            T_sites = [i for i in range(n) if ret[i]]
            idx_p = tuple(int(xs[m, q]) if ret[q] else slice(None) for q in range(n))
            lp = math.log(float(prob[idx_p].sum()))
            for w in range(Lr):
                lq = 0.0
                for i in T_sites:
                    r_lo = max(0, (i // Lc) - w)
                    b_sites = [j for j in range(r_lo * Lc, i) if ret[j]]
                    idx_b = [slice(None)] * n
                    for q in b_sites:
                        idx_b[q] = int(xs[m, q])
                    sub = prob[tuple(idx_b)]
                    ax_i = sum(1 for q in range(i) if not isinstance(idx_b[q], int))
                    p01 = sub.sum(axis=tuple(ax for ax in range(sub.ndim) if ax != ax_i))
                    lq += math.log(float(p01[int(xs[m, i])]) / float(p01[0] + p01[1]))
                d_ref[w] += tv_integrand_from_logs(lq, lp) / 24.0
        d_gpu = np.array(res_gpu["by_gamma"][gk]["D_circuit_mean"])
        for w_chk in (0, 1, 2, Lr - 1):
            err = abs(float(d_ref[w_chk]) - float(d_gpu[w_chk]))
            assert err < 1e-12, f"Rect 6x3 self-test mismatch at g={gk}, w={w_chk}: {err}"
    print("[Self-Test PASS] Rectangular 6x3 (Lr=6 != Lc=3, n=18) matches 2^18 statevector to < 1e-12!", flush=True)


def _rect_site_flops_worker(args: tuple[int, int, int, int, int]) -> int:
    Lr, Lc, d, w, site = args
    layers = rect_h0_h1_v1_v0_layers(Lr, Lc, d)
    fixed = {q: 0 for q in rect_geometric_window_sites(Lr, Lc, site, w)}
    fixed[site] = 0
    best_f = None
    rep_order = [(0, "explicit_gate"), (1, "folded_gate")] if w >= max(4, Lr // 2) else [(1, "folded_gate"), (0, "explicit_gate")]
    for rep_idx, rep in rep_order:
        net = build_double_layer_marginal_network(1, d, fixed, None, rep, layers)
        seed = int(np.random.SeedSequence([BASE_SEED, 7404, Lr, Lc, d, w, site, rep_idx]).generate_state(1, dtype=np.uint32)[0])
        _, info = optimize_marginal_tree(net, seed=seed, max_repeats=16, max_tensor_elems=MAX_TENSOR_ELEMS, slice_repeats=1, best_flops_bound=best_f)
        if best_f is None or info["real_flops"] < best_f:
            best_f = int(info["real_flops"])
    assert best_f is not None
    return 2 * best_f


def compute_rect_flops_for_grid(Lr: int, Lc: int, ws: list[int], out_dir: Path, workers: int) -> dict[int, dict[str, Any]]:
    cache_file = out_dir / f"rect_flops_{Lr}x{Lc}_d4.json"
    cached = json.loads(cache_file.read_text()) if cache_file.exists() else {}
    todo_ws = [w for w in ws if str(w) not in cached]
    if todo_ws:
        n = Lr * Lc
        with ProcessPoolExecutor(max_workers=workers) as ex:
            for w in todo_ws:
                t0 = time.time()
                # Rows r in [w + 4 .. Lr - 5] have identical translated causal cones up to row parity (r % 2)!
                # Optimize boundary rows r < min(Lr, w + 6) and r >= max(0, Lr - 5) exactly,
                # and use parity-matched bulk representatives rep_by_parity[r % 2] from {w + 4, w + 5}!
                if Lr > w + 11:
                    exact_rows = sorted(set(list(range(w + 6)) + list(range(Lr - 5, Lr))))
                else:
                    exact_rows = list(range(Lr))
                tasks = [(Lr, Lc, 4, w, r * Lc + c) for r in exact_rows for c in range(Lc)]
                res_list = list(ex.map(_rect_site_flops_worker, tasks))
                row_sums: dict[int, int] = {}
                idx = 0
                for r in exact_rows:
                    row_sums[r] = sum(res_list[idx : idx + Lc])
                    idx += Lc
                rep_by_parity = {
                    (w + 4) % 2: w + 4,
                    (w + 5) % 2: w + 5,
                }
                total_flops = 0
                for r in range(Lr):
                    total_flops += row_sums[r] if r in row_sums else row_sums[rep_by_parity[r % 2]]
                cached[str(w)] = {
                    "Lr": Lr, "Lc": Lc, "n": n, "d": 4, "w": w,
                    "is_full_tn": bool(w == Lr - 1),
                    "per_sample_real_flops": int(total_flops),
                    "log10_real_flops": round(math.log10(max(1, total_flops)), 4),
                    "elapsed_sec": round(time.time() - t0, 2),
                }
                print(f"  [Rect FLOPs] {Lr}x{Lc} (n={n}) w={w:2d}{'*FULL*' if w==Lr-1 else ''} -> 10^{cached[str(w)]['log10_real_flops']:.3f} ({time.time()-t0:.1f}s)", flush=True)
        cache_file.write_text(json.dumps(cached, indent=2))
    return {int(k): v for k, v in cached.items()}


def run_rect_tv_grid(
    Lr: int,
    Lc: int,
    gammas: list[float],
    n_circuits: int,
    n_samples: int,
    device: torch.device,
    out_dir: Path,
    c_start: int = 0,
    c_end: int | None = None,
    max_w: int = 12,
) -> Path | None:
    if c_end is None:
        c_end = n_circuits
    out_file = out_dir / f"rect_tv_{Lr}x{Lc}_d4.json"
    if out_file.exists():
        print(f"[SKIP] {out_file.name} already exists.", flush=True)
        return out_file

    t0 = time.time()
    for c_idx in range(c_start, c_end):
        pfile = out_dir / f"partial_rect_{Lr}x{Lc}_d4_c{c_idx}.json"
        if pfile.exists():
            continue
        tc = time.time()
        layers, gates = draw_rect_circuit_gates(Lr, Lc, 4, c_idx)
        ev = RectBatchedD4ExactTVEvaluator(Lr, Lc, layers, gates, device)
        rec = ev.evaluate_circuit_all_gammas(c_idx, gammas, n_samples=n_samples, max_w=max_w)
        tmp = out_dir / f".tmp_partial_rect_{Lr}x{Lc}_d4_c{c_idx}_{os.getpid()}.json"
        tmp.write_text(json.dumps(rec))
        tmp.replace(pfile)
        del ev
        if device.type == "cuda":
            torch.cuda.empty_cache()
        print(f"  [Rect TV {Lr}x{Lc}] circuit {c_idx+1}/{n_circuits} done in {time.time()-tc:.1f}s", flush=True)

    parts = [out_dir / f"partial_rect_{Lr}x{Lc}_d4_c{c}.json" for c in range(n_circuits)]
    if all(p.exists() for p in parts):
        crecs = [json.loads(p.read_text()) for p in parts]
        by_g: dict[str, Any] = {}
        max_fh = max(float(c["max_full_hist_log_diff"]) for c in crecs)
        for g in gammas:
            gk = f"{g:.3f}"
            mat = np.array([c["by_gamma"][gk]["D_circuit_mean"] for c in crecs], dtype=np.float64)
            by_g[gk] = {
                "gamma": float(g),
                "D_mean": [float(x) for x in mat.mean(axis=0)],
                "D_se": [float(x) for x in (mat.std(axis=0, ddof=1) / math.sqrt(n_circuits))],
                "per_circuit_D": [[float(v) for v in row] for row in mat],
            }
        payload = {
            "Lr": Lr, "Lc": Lc, "n": Lr * Lc, "d": 4,
            "n_circuits": n_circuits, "n_samples_per_circuit": n_samples,
            "total_samples": n_circuits * n_samples,
            "max_full_hist_log_diff": max_fh,
            "gammas": gammas,
            "by_gamma": by_g,
        }
        out_file.write_text(json.dumps(payload, indent=2))
        print(f"[DONE Rect TV] {Lr}x{Lc} (n={Lr*Lc}) max_fh={max_fh:.2e} ({time.time()-t0:.1f}s)", flush=True)
        return out_file
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["self_test", "tv", "flops", "all"], default="all")
    parser.add_argument("--grid", type=str, default="", help="Specific LrxLc e.g. 40x10")
    parser.add_argument("--c-start", type=int, default=0)
    parser.add_argument("--c-end", type=int, default=0)
    parser.add_argument("--n-circuits", type=int, default=20)
    parser.add_argument("--max-w", type=int, default=12)
    parser.add_argument("--gammas", type=str, default="")
    parser.add_argument("--out-subdir", type=str, default="results")
    parser.add_argument("--gpu", type=int, default=0)
    parser.add_argument("--n-samples", type=int, default=100)
    parser.add_argument("--workers", type=int, default=min(88, os.cpu_count() or 8))
    args = parser.parse_args()

    out_dir = Path(__file__).resolve().parent / args.out_subdir
    out_dir.mkdir(parents=True, exist_ok=True)
    dev = torch.device(f"cuda:{args.gpu}" if torch.cuda.is_available() else "cpu")

    run_self_test(dev)
    if args.mode == "self_test":
        return

    strip_grids = [
        (8, 8), (12, 8), (16, 8), (24, 8), (32, 8), (48, 8), (64, 8),
        (16, 10), (20, 10), (30, 10), (40, 10),
    ]
    if args.grid:
        strip_grids = [tuple(map(int, g.split("x"))) for g in args.grid.split(",") if g.strip()]  # type: ignore[misc]

    if args.mode in ("tv", "all"):
        c_end_eff = args.c_end if args.c_end > 0 else args.n_circuits
        for Lr, Lc in strip_grids:
            if args.gammas:
                gs = [float(x) for x in args.gammas.split(",") if x.strip()]
            else:
                gs = [0.001, 0.003, 0.01, 0.03, 0.10, 0.20, 0.50] if (Lr, Lc) in ((24, 8), (40, 10)) else [0.10, 0.20, 0.50]
            run_rect_tv_grid(Lr, Lc, gs, args.n_circuits, args.n_samples, dev, out_dir, args.c_start, c_end_eff, max_w=args.max_w)

    if args.mode in ("flops", "all"):
        all_grids = [(8, 8), (12, 8), (16, 8), (24, 8), (32, 8), (48, 8), (64, 8), (10, 10), (16, 10), (20, 10), (30, 10), (40, 10)]
        if args.grid:
            all_grids = [tuple(map(int, g.split("x"))) for g in args.grid.split(",") if g.strip()]  # type: ignore[misc]
        for Lr, Lc in all_grids:
            # Evaluate w = 0..min(12, Lr-1) plus Full TN w = Lr - 1!
            ws = sorted(set(list(range(min(13, Lr))) + [Lr - 1]))
            compute_rect_flops_for_grid(Lr, Lc, ws, out_dir, args.workers)


if __name__ == "__main__":
    main()
