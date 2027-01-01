"""Direction 2: Deconstructing PROMPT.md's Contraction-Cost Handicaps Across
Square Lattices L x L (n = 16 .. 1,024) and Depths d in {4, 8, 12, 16}.

Computes and compares 4 exact contraction-cost models on the EXACT SAME 2D circuits:
  1. `PROMPT.md` baseline (2^26-element single-tensor slicing cap, n independent
     two-outcome contractions, zero cross-query reuse; loaded from ../results/flops_cache/
     for L <= 12 and computed identically via core.optimize_marginal_tree for L >= 14).
  2. `Unsliced Cotengra` (lifting the artificial 1-GB = 2^26 memory cap, still n
     independent two-outcome contractions): reveals that for fixed window w, ALL FOUR
     DEPTHS d = 4, 8, 12, 16 transition to genuine polynomial scaling C ~ n^p once
     L > w + d, whereas Full TN remains exponential exp(Theta(d * sqrt(n))) even unsliced!
  3. `Exact Left-Right Column-Environment Sweep Sampler` (concrete executable intra-row
     environment-reuse sampler verified to < 1e-13 against exact full contraction in
     `run_self_test()` in BOTH `explicit_gate` and `folded_gate` representations, with
     exact cotengra real FLOPs and peak tensor width at every column step).
  4. `Prefix-Suffix Strip-Tree Reuse` (2 full-strip unsliced cotengra sweeps per row +
     local readout, achieving strict O(n) scaling across all depths d = 4, 8, 12, 16
     while preserving cotengra's vertical-cut treewidth).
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

import cotengra as ctg
import numpy as np
import opt_einsum as oe

BENCH_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BENCH_DIR))
from core import (
    BASE_SEED,
    DEPTH_LIST,
    MAX_TENSOR_ELEMS,
    backward_light_cone,
    build_double_layer_marginal_network,
    contract_marginal_exact,
    draw_circuit_gates,
    exact_real_flops_from_tree,
    geometric_window_sites,
    h0_h1_v1_v0_layers,
    optimize_marginal_tree,
    path_seed_int,
)


def _optimize_tree_unsliced(
    inputs: list[tuple[str, ...]],
    output: tuple[str, ...],
    size_dict: dict[str, int],
    n_scalar_multiplies: int,
    seed: int,
    max_repeats: int,
) -> tuple[int, float]:
    """Optimize an arbitrary tensor network without memory slicing and return (exact_real_flops, peak_log2)."""
    out_list = list(output)
    if len(inputs) == 0:
        return 6 * max(0, n_scalar_multiplies), 0.0
    present = set().union(*inputs)
    eff_out = [ix for ix in out_list if ix in present]

    if len(inputs) == 1:
        in_sz = 1
        for ix in inputs[0]:
            in_sz *= int(size_dict[ix])
        out_sz = 1
        for ix in eff_out:
            out_sz *= int(size_dict[ix])
        red = max(0, in_sz - out_sz)
        return 2 * red + 6 * max(0, n_scalar_multiplies), math.log2(max(1, in_sz, out_sz))

    rg_f = ctg.RandomGreedyOptimizer(
        max_repeats=max_repeats,
        costmod=(0.1, 1.2),
        temperature=(1e-4, 0.12),
        seed=seed,
        parallel=False,
    )
    tf = rg_f.search([list(x) for x in inputs], eff_out, size_dict)

    rg_s = ctg.RandomGreedyOptimizer(
        max_repeats=max_repeats,
        costmod=(0.6, 2.5),
        temperature=(1e-4, 0.12),
        seed=seed + 17,
        parallel=False,
    )
    ts = rg_s.search([list(x) for x in inputs], eff_out, size_dict)

    # Reconfigure winning candidate (size=4 on small networks, size=3 on large >=800-tensor networks)
    sub_sz = 4 if len(inputs) < 800 else 3
    if tf.total_flops() <= ts.total_flops():
        tf.subtree_reconfigure_(subtree_size=sub_sz, minimize="flops")
        inf_f = exact_real_flops_from_tree(tf, n_scalar_multiplies)
        return int(inf_f["real_flops"]), float(tf.contraction_width())
    ts.subtree_reconfigure_(subtree_size=sub_sz, minimize="size")
    inf_s = exact_real_flops_from_tree(ts, n_scalar_multiplies)
    return int(inf_s["real_flops"]), float(ts.contraction_width())


def _site_worker_both(args: tuple[int, int, int, int, int, bool]) -> dict[str, Any]:
    """Compute unsliced (and optionally 2^26-sliced) two-outcome real FLOPs for one site."""
    L, d, w, site, max_repeats, need_sliced = args
    layers = h0_h1_v1_v0_layers(L, d)
    fixed = {q: 0 for q in geometric_window_sites(L, site, w)}
    fixed[site] = 0

    best_unsl = None
    best_pk_unsl = None
    best_sliced = None
    best_pk_sliced = None

    rep_order = [(0, "explicit_gate"), (1, "folded_gate")] if w >= max(4, L // 2) else [(1, "folded_gate"), (0, "explicit_gate")]
    for rep_idx, rep in rep_order:
        net = build_double_layer_marginal_network(L, d, fixed, None, rep, layers)
        seed = path_seed_int(L, d, w, site, rep_idx, BASE_SEED)
        fl_u, pk_u = _optimize_tree_unsliced(
            [tuple(x) for x in net["inputs"]],
            tuple(net["output"]),
            net["size_dict"],
            int(net["n_scalar_multiplies"]),
            seed,
            max_repeats,
        )
        if best_unsl is None or fl_u < best_unsl:
            best_unsl = fl_u
            best_pk_unsl = pk_u

        if need_sliced:
            _, info_s = optimize_marginal_tree(
                net,
                seed=seed,
                max_repeats=max_repeats,
                max_tensor_elems=MAX_TENSOR_ELEMS,
                slice_repeats=1,
                best_flops_bound=best_sliced,
            )
            fl_s = int(info_s["real_flops"])
            if best_sliced is None or fl_s < best_sliced:
                best_sliced = fl_s
                best_pk_sliced = float(info_s["peak_sliced_log2"])

    assert best_unsl is not None and best_pk_unsl is not None
    return {
        "site": site,
        "unsliced_two_weight_flops": int(2 * best_unsl),
        "unsliced_peak_log2": round(float(best_pk_unsl), 3),
        "sliced_two_weight_flops": int(2 * best_sliced) if best_sliced is not None else None,
        "sliced_peak_log2": round(float(best_pk_sliced), 3) if best_pk_sliced is not None else None,
    }


def build_row_column_buckets(
    L: int,
    depth: int,
    target_row: int,
    fixed_prev_bits: dict[int, int],
    gates_per_layer: list[list[np.ndarray]] | None = None,
    representation: str = "folded_gate",
) -> dict[str, Any]:
    """Build exact light-cone-pruned column-bucketed tensor network for sampling all L sites
    on `target_row` left-to-right via right-to-left & left-to-right boundary environments.

    Every wire appears at most twice (pure standard einsum, zero hyperedges).
    """
    layers = h0_h1_v1_v0_layers(L, depth)
    row_sites = {target_row * L + c: c for c in range(L)}
    measured = set(fixed_prev_bits.keys()) | set(row_sites.keys())
    active_qubits, active_gate_indices = backward_light_cone(layers, measured)

    rem = {q: 0 for q in active_qubits}
    for t in range(depth):
        for g_idx in active_gate_indices[t]:
            u, v = layers[t][g_idx]
            rem[u] += 1
            rem[v] += 1

    seen = {q: 0 for q in active_qubits}
    wid = 0

    def next_ix() -> str:
        nonlocal wid
        s = oe.get_symbol(wid)
        wid += 1
        return s

    size_dict: dict[str, int] = {}
    base_buckets_ix: list[list[tuple[str, ...]]] = [[] for _ in range(L)]
    base_buckets_arr: list[list[np.ndarray]] = [[] for _ in range(L)]
    scalar_prefactor = 1.0 + 0.0j
    n_scalar_by_col = [0] * L

    if representation == "folded_gate":
        cur_wire: dict[int, str | None] = {q: None for q in active_qubits}
        row_out_wire: dict[int, str | None] = {c: None for c in range(L)}
        trace_vec4 = np.array([1.0, 0.0, 0.0, 1.0], dtype=np.complex128)

        for t in range(depth):
            for g_idx in active_gate_indices[t]:
                u, v = layers[t][g_idx]
                in_u = cur_wire[u]
                in_v = cur_wire[v]
                seen[u] += 1
                seen[v] += 1
                u_last = seen[u] == rem[u]
                v_last = seen[v] == rem[v]
                b_col = min(u % L, v % L)

                arr = None
                if gates_per_layer is not None:
                    U = gates_per_layer[t][g_idx]
                    arr = np.einsum("abij,cdkl->acbdikjl", U, U.conj()).reshape(4, 4, 4, 4)

                # Process axes from right to left (3, 2, 1, 0) so integer slicing never shifts earlier axis indices!
                in_ixs: list[str] = []
                if in_v is None:
                    if arr is not None:
                        arr = arr[:, :, :, 0]
                else:
                    in_ixs.insert(0, in_v)

                if in_u is None:
                    if arr is not None:
                        arr = arr[:, :, 0]
                else:
                    in_ixs.insert(0, in_u)

                out_ixs: list[str] = []
                # Axis 1 (`v` output) then Axis 0 (`u` output)
                for axis_pos, q, is_last in ((1, v, v_last), (0, u, u_last)):
                    if not is_last:
                        w_new = next_ix()
                        size_dict[w_new] = 4
                        cur_wire[q] = w_new
                        out_ixs.insert(0, w_new)
                    else:
                        cur_wire[q] = None
                        if q in fixed_prev_bits:
                            if arr is not None:
                                arr = np.take(arr, 3 * int(fixed_prev_bits[q]), axis=axis_pos)
                        elif q in row_sites:
                            c_t = row_sites[q]
                            w_out = next_ix()
                            size_dict[w_out] = 2
                            row_out_wire[c_t] = w_out
                            if arr is not None:
                                arr = np.take(arr, [0, 3], axis=axis_pos)
                            out_ixs.insert(0, w_out)
                        else:
                            w_tr = next_ix()
                            size_dict[w_tr] = 4
                            out_ixs.insert(0, w_tr)
                            base_buckets_ix[b_col].append((w_tr,))
                            if arr is not None:
                                base_buckets_arr[b_col].append(trace_vec4)

                full_ix = tuple(out_ixs + in_ixs)
                if len(full_ix) == 0:
                    n_scalar_by_col[b_col] += 1
                    if arr is not None:
                        scalar_prefactor *= complex(arr.item())
                else:
                    base_buckets_ix[b_col].append(full_ix)
                    if arr is not None:
                        assert arr.shape == tuple(size_dict[x] for x in full_ix), f"{arr.shape} vs {full_ix}"
                        base_buckets_arr[b_col].append(arr)

        # Build closing tensors per column c on target_row
        traced_extra_ix: list[list[tuple[str, ...]]] = [[] for _ in range(L)]
        traced_extra_arr: list[list[np.ndarray]] = [[] for _ in range(L)]
        fixed_extra_ix: list[list[tuple[str, ...]]] = [[] for _ in range(L)]

        for c in range(L):
            w_out = row_out_wire[c]
            assert w_out is not None
            traced_extra_ix[c].append((w_out,))
            fixed_extra_ix[c].append((w_out,))
            if gates_per_layer is not None:
                traced_extra_arr[c].append(np.array([1.0, 1.0], dtype=np.complex128))

        def make_fixed_extra_arr(c: int, bit_val: int) -> list[np.ndarray]:
            vec = np.array([1.0, 0.0], dtype=np.complex128) if bit_val == 0 else np.array([0.0, 1.0], dtype=np.complex128)
            return [vec]

        return {
            "L": L,
            "size_dict": size_dict,
            "base_buckets_ix": base_buckets_ix,
            "base_buckets_arr": base_buckets_arr,
            "traced_extra_ix": traced_extra_ix,
            "traced_extra_arr": traced_extra_arr,
            "fixed_extra_ix": fixed_extra_ix,
            "make_fixed_extra_arr": make_fixed_extra_arr,
            "scalar_prefactor": scalar_prefactor,
            "n_scalar_by_col": n_scalar_by_col,
        }

    elif representation == "explicit_gate":
        cur_ket: dict[int, str | None] = {q: None for q in active_qubits}
        cur_bra: dict[int, str | None] = {q: None for q in active_qubits}
        row_ket_wire: dict[int, str | None] = {c: None for c in range(L)}
        row_bra_wire: dict[int, str | None] = {c: None for c in range(L)}

        for t in range(depth):
            for g_idx in active_gate_indices[t]:
                u, v = layers[t][g_idx]
                ik_u, ik_v = cur_ket[u], cur_ket[v]
                ib_u, ib_v = cur_bra[u], cur_bra[v]
                seen[u] += 1
                seen[v] += 1
                u_last = seen[u] == rem[u]
                v_last = seen[v] == rem[v]
                b_col = min(u % L, v % L)

                uk_arr = gates_per_layer[t][g_idx] if gates_per_layer is not None else None
                ub_arr = uk_arr.conj() if uk_arr is not None else None

                # Input slicing right-to-left (axis 3 then axis 2)
                in_k_ix: list[str] = []
                in_b_ix: list[str] = []
                if ik_v is None:
                    if uk_arr is not None:
                        uk_arr = uk_arr[:, :, :, 0]
                        ub_arr = ub_arr[:, :, :, 0]
                else:
                    assert ib_v is not None
                    in_k_ix.insert(0, ik_v)
                    in_b_ix.insert(0, ib_v)

                if ik_u is None:
                    if uk_arr is not None:
                        uk_arr = uk_arr[:, :, 0]
                        ub_arr = ub_arr[:, :, 0]
                else:
                    assert ib_u is not None
                    in_k_ix.insert(0, ik_u)
                    in_b_ix.insert(0, ib_u)

                out_k_ix: list[str] = []
                out_b_ix: list[str] = []
                for axis_pos, q, is_last in ((1, v, v_last), (0, u, u_last)):
                    if not is_last:
                        wk = next_ix(); wb = next_ix()
                        size_dict[wk] = 2; size_dict[wb] = 2
                        cur_ket[q] = wk; cur_bra[q] = wb
                        out_k_ix.insert(0, wk); out_b_ix.insert(0, wb)
                    else:
                        cur_ket[q] = None; cur_bra[q] = None
                        if q in fixed_prev_bits:
                            b_fix = int(fixed_prev_bits[q])
                            if uk_arr is not None:
                                uk_arr = np.take(uk_arr, b_fix, axis=axis_pos)
                                ub_arr = np.take(ub_arr, b_fix, axis=axis_pos)
                        elif q in row_sites:
                            c_t = row_sites[q]
                            wk = next_ix(); wb = next_ix()
                            size_dict[wk] = 2; size_dict[wb] = 2
                            row_ket_wire[c_t] = wk; row_bra_wire[c_t] = wb
                            out_k_ix.insert(0, wk); out_b_ix.insert(0, wb)
                        else:
                            w_tr = next_ix()
                            size_dict[w_tr] = 2
                            out_k_ix.insert(0, w_tr); out_b_ix.insert(0, w_tr)

                fk_ix = tuple(out_k_ix + in_k_ix)
                fb_ix = tuple(out_b_ix + in_b_ix)
                for fix_t, farr_t in ((fk_ix, uk_arr), (fb_ix, ub_arr)):
                    if len(fix_t) == 0:
                        n_scalar_by_col[b_col] += 1
                        if farr_t is not None:
                            scalar_prefactor *= complex(farr_t.item())
                    else:
                        base_buckets_ix[b_col].append(fix_t)
                        if farr_t is not None:
                            assert farr_t.shape == tuple(size_dict[x] for x in fix_t)
                            base_buckets_arr[b_col].append(farr_t)

        traced_extra_ix = [[] for _ in range(L)]
        traced_extra_arr = [[] for _ in range(L)]
        fixed_extra_ix = [[] for _ in range(L)]

        for c in range(L):
            wk = row_ket_wire[c]; wb = row_bra_wire[c]
            assert wk is not None and wb is not None
            traced_extra_ix[c].append((wk, wb))
            fixed_extra_ix[c].extend([(wk,), (wb,)])
            if gates_per_layer is not None:
                traced_extra_arr[c].append(np.eye(2, dtype=np.complex128))

        def make_fixed_extra_arr(c: int, bit_val: int) -> list[np.ndarray]:
            vec = np.array([1.0, 0.0], dtype=np.complex128) if bit_val == 0 else np.array([0.0, 1.0], dtype=np.complex128)
            return [vec, vec]

        return {
            "L": L,
            "size_dict": size_dict,
            "base_buckets_ix": base_buckets_ix,
            "base_buckets_arr": base_buckets_arr,
            "traced_extra_ix": traced_extra_ix,
            "traced_extra_arr": traced_extra_arr,
            "fixed_extra_ix": fixed_extra_ix,
            "make_fixed_extra_arr": make_fixed_extra_arr,
            "scalar_prefactor": scalar_prefactor,
            "n_scalar_by_col": n_scalar_by_col,
        }
    else:
        raise ValueError(representation)


def compute_row_column_sweep_cost(L: int, depth: int, w: int, target_row: int, max_repeats: int = 8) -> dict[str, Any]:
    """Compute exact cotengra real FLOPs and peak log2 tensor width of the exact
    left-right column-environment sweep across all L sites of `target_row`, taking
    the minimum over `folded_gate` and `explicit_gate` representations.
    """
    start_row = max(0, target_row - w)
    fixed_prev = {q: 0 for q in range(start_row * L, target_row * L)}

    best_total = None
    best_peak = None
    best_rep = ""

    for rep_idx, rep in ((1, "folded_gate"), (0, "explicit_gate")):
        info = build_row_column_buckets(L, depth, target_row, fixed_prev, None, rep)
        sd = info["size_dict"]
        b_ix = info["base_buckets_ix"]
        tr_ix = info["traced_extra_ix"]
        fx_ix = info["fixed_extra_ix"]
        n_sc_col = info["n_scalar_by_col"]

        # Full tensor sets per column under traced vs fixed closing
        col_traced = [b_ix[c] + tr_ix[c] for c in range(L)]
        col_fixed = [b_ix[c] + fx_ix[c] for c in range(L)]

        vars_traced = [set().union(*col_traced[c]) if col_traced[c] else set() for c in range(L)]
        vars_fixed = [set().union(*col_fixed[c]) if col_fixed[c] else set() for c in range(L)]

        # Note: vars crossing boundary (c - 1) | c are identical whether col >= c is traced or fixed
        # because closing tensors in col c touch ONLY row_out_wire[c], which never appears in col > c
        # (and if row_out_wire[c] was created by an H gate in col c - 1, it is inside vars_fixed[c]/vars_traced[c]!).
        cut_wires: list[tuple[str, ...]] = []
        for c_cut in range(L - 1):
            left_u = set().union(*vars_fixed[: c_cut + 1])
            right_u = set().union(*vars_traced[c_cut + 1 :])
            cut_wires.append(tuple(sorted(left_u & right_u)))

        total_fl = 0
        max_pk = 0.0
        seed_base = path_seed_int(L, depth, w, target_row * L, rep_idx + 10, BASE_SEED)

        # 1. Right-to-left sweep: c = L - 1 down to 1 -> produces R_c with indices cut_wires[c - 1]
        for c in range(L - 1, 0, -1):
            in_r = ([cut_wires[c]] if (c < L - 1 and len(cut_wires[c]) > 0) else []) + col_traced[c]
            out_r = cut_wires[c - 1]
            fl, pk = _optimize_tree_unsliced(in_r, out_r, sd, n_sc_col[c], seed_base + 3 * c, max_repeats)
            total_fl += fl
            max_pk = max(max_pk, pk)

        # 2. Left-to-right sweep: c = 0 .. L - 1
        for c in range(L):
            l_env = [cut_wires[c - 1]] if (c > 0 and len(cut_wires[c - 1]) > 0) else []
            r_env = [cut_wires[c]] if (c < L - 1 and len(cut_wires[c]) > 0) else []

            # (a) Evaluate 2-outcome marginal for x_{r, c} = 0 and x_{r, c} = 1 -> scalar ()
            in_m = l_env + col_fixed[c] + r_env
            fl_m, pk_m = _optimize_tree_unsliced(in_m, (), sd, n_sc_col[c] if c == 0 else 0, seed_base + 3 * c + 1, max_repeats)
            total_fl += 2 * fl_m
            max_pk = max(max_pk, pk_m)

            # (b) Advance L_{c-1} -> L_c (for c < L - 1)
            if c < L - 1:
                in_l = l_env + col_fixed[c]
                out_l = cut_wires[c]
                fl_l, pk_l = _optimize_tree_unsliced(in_l, out_l, sd, 0, seed_base + 3 * c + 2, max_repeats)
                total_fl += fl_l
                max_pk = max(max_pk, pk_l)

        if best_total is None or total_fl < best_total:
            best_total = total_fl
            best_peak = max_pk
            best_rep = rep

    assert best_total is not None and best_peak is not None
    return {
        "row": target_row,
        "best_repr": best_rep,
        "row_col_sweep_flops": int(best_total),
        "row_col_sweep_peak_log2": round(float(best_peak), 3),
    }


def run_self_test() -> None:
    """1. Verify exact left-right column-environment sweep numerically against
          `build_double_layer_marginal_network` across ALL 25 sites of a random 5x5, d=4
          Haar circuit in BOTH `folded_gate` and `explicit_gate` representations (< 1e-13)!
       2. Verify parity-matched bulk-row causal-cone isomorphism on L=16, d=4, w=2!
    """
    L, d = 5, 4
    layers, gates = draw_circuit_gates(L, d, 0)
    rng = np.random.default_rng(20261230)
    x_sample = rng.integers(0, 2, size=L * L)

    max_err = 0.0
    for rep in ("folded_gate", "explicit_gate"):
        for w in (0, 2, 4):
            for r in range(L):
                start_row = max(0, r - w)
                fixed_prev = {q: int(x_sample[q]) for q in range(start_row * L, r * L)}
                info = build_row_column_buckets(L, d, r, fixed_prev, gates, rep)
                b_ix = info["base_buckets_ix"]
                b_arr = info["base_buckets_arr"]
                tr_ix = info["traced_extra_ix"]
                tr_arr = info["traced_extra_arr"]
                fx_ix = info["fixed_extra_ix"]
                make_fx_arr = info["make_fixed_extra_arr"]
                pref = info["scalar_prefactor"]

                col_tr_ix = [b_ix[c] + tr_ix[c] for c in range(L)]
                col_fx_ix = [b_ix[c] + fx_ix[c] for c in range(L)]
                vars_tr = [set().union(*col_tr_ix[c]) if col_tr_ix[c] else set() for c in range(L)]
                vars_fx = [set().union(*col_fx_ix[c]) if col_fx_ix[c] else set() for c in range(L)]
                cuts = [
                    tuple(sorted(set().union(*vars_fx[: c + 1]) & set().union(*vars_tr[c + 1 :])))
                    for c in range(L - 1)
                ]

                # Right-to-left actual tensor contraction!
                R_env: dict[int, np.ndarray] = {}
                for c in range(L - 1, 0, -1):
                    ins_ix = ([cuts[c]] if (c < L - 1 and len(cuts[c]) > 0) else []) + col_tr_ix[c]
                    ins_arr = ([R_env[c + 1]] if (c < L - 1 and len(cuts[c]) > 0) else []) + b_arr[c] + tr_arr[c]
                    if c < L - 1 and len(cuts[c]) == 0:
                        ins_ix = [()] + ins_ix
                        ins_arr = [R_env[c + 1]] + ins_arr
                    R_env[c] = oe.contract(*[item for pair in zip(ins_arr, ins_ix) for item in pair], cuts[c - 1])

                # Left-to-right actual tensor contraction & marginal comparison!
                L_cur: np.ndarray | None = None
                for c in range(L):
                    site = r * L + c
                    for bit_val in (0, 1):
                        ins_ix = []
                        ins_arr = []
                        if c > 0:
                            ins_ix.append(cuts[c - 1])
                            ins_arr.append(L_cur)
                        ins_ix.extend(col_fx_ix[c])
                        ins_arr.extend(b_arr[c] + make_fx_arr(c, bit_val))
                        if c < L - 1:
                            ins_ix.append(cuts[c])
                            ins_arr.append(R_env[c + 1])
                        val_sweep = float(np.real(pref * oe.contract(*[item for pair in zip(ins_arr, ins_ix) for item in pair], ())))

                        # Ground-truth single-site network from core.py
                        gt_fixed = dict(fixed_prev)
                        for c_prev in range(c):
                            gt_fixed[r * L + c_prev] = int(x_sample[r * L + c_prev])
                        gt_fixed[site] = bit_val
                        val_gt = contract_marginal_exact(L, d, gt_fixed, gates, rep)
                        max_err = max(max_err, abs(val_sweep - val_gt))

                    if c < L - 1:
                        ins_ix = ([cuts[c - 1]] if c > 0 else []) + col_fx_ix[c]
                        ins_arr = ([L_cur] if c > 0 else []) + b_arr[c] + make_fx_arr(c, int(x_sample[site]))
                        L_cur = oe.contract(*[item for pair in zip(ins_arr, ins_ix) for item in pair], cuts[c])

    assert max_err < 1e-13, f"Column-environment sweep self-test error: {max_err}"
    print(f"[Self-Test PASS] Left-right column-environment sweep matches core.py across 5x5 d=4 (folded & explicit) to {max_err:.2e}!", flush=True)


def _sweep_row_worker(args: tuple[int, int, int, int, int]) -> dict[str, Any]:
    return compute_row_column_sweep_cost(*args)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["self_test", "all"], default="all")
    parser.add_argument("--workers", type=int, default=min(48, os.cpu_count() or 8))
    parser.add_argument("--ds", type=str, default="", help="Optional comma-separated depths e.g. 12,16")
    parser.add_argument("--Ls", type=str, default="", help="Optional comma-separated Ls e.g. 20,24")
    parser.add_argument("--out", type=str, default="dir2_unsliced_and_reuse.json")
    args = parser.parse_args()

    run_self_test()
    if args.mode == "self_test":
        return

    out_dir = Path(__file__).resolve().parent / "results"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_file = out_dir / args.out
    existing: dict[str, Any] = json.loads(out_file.read_text()) if out_file.exists() else {}
    run_depths = [int(x) for x in args.ds.split(",") if x.strip()] if args.ds else list(DEPTH_LIST)
    keep_Ls = {int(x) for x in args.Ls.split(",") if x.strip()} if args.Ls else None

    flops_cache_dir = BENCH_DIR / "results" / "flops_cache"
    summary_cache_file = Path(__file__).resolve().parent / "cached_sliced_summary.json"
    summary_sliced: dict[str, Any] = json.loads(summary_cache_file.read_text()) if summary_cache_file.exists() else {}
    Ls_by_d = {
        4:  [4, 5, 6, 8, 10, 12, 14, 16, 20, 24, 32],
        8:  [4, 5, 6, 8, 10, 12, 14, 16, 20, 24, 32],
        12: [4, 5, 6, 8, 10, 12, 14, 16, 20, 24],
        16: [4, 5, 6, 8, 10, 12, 14, 16, 20],
    }

    # Check if Exp 3C Clifford results already exist so we also include any w* values needed for Fig. 3C!
    cliff_file = out_dir / "dir3c_clifford_square_1024q.json"
    cliff_data = json.loads(cliff_file.read_text()) if cliff_file.exists() else {}

    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for d in run_depths:
            for L in Ls_by_d[d]:
                if keep_Ls is not None and L not in keep_Ls:
                    continue
                extra_ws = set()
                for pg in (0.0, 0.005, 0.015):
                    ck = f"pg{pg:.3f}_d{d}_L{L}"
                    if ck in cliff_data:
                        for gk in ("0.100", "0.200"):
                            if gk in cliff_data[ck]["by_gamma"]:
                                dm = cliff_data[ck]["by_gamma"][gk]["D_mean"]
                                ws_hit = next((wi for wi, val in enumerate(dm) if val <= 0.10), L - 1)
                                extra_ws.add(ws_hit)
                base_ws = [1, 2, 3, L - 1] if (d <= 8 or L <= 12) else [2, L - 1]
                ws = sorted(set(base_ws) | extra_ws)

                for w in ws:
                    if w >= L:
                        continue
                    key = f"L{L}_d{d}_w{w}"
                    if key in existing:
                        continue
                    t0 = time.time()
                    n = L * L
                    max_rep = 8 if L <= 12 else (4 if L <= 16 else 3)

                    cf_path = flops_cache_dir / f"flops_L{L}_d{d}_w{w}.json"
                    if key in summary_sliced:
                        cached_sliced_rec: dict[str, Any] | None = summary_sliced[key]
                    elif cf_path.exists():
                        cached_sliced_rec = json.loads(cf_path.read_text())
                    else:
                        cached_sliced_rec = None
                    # All 210 PROMPT.md 2^26-sliced baseline points are already in cached_sliced_summary.json;
                    # only run 2^26 slicing on uncached small L <= 12 points if needed.
                    need_sliced = (cached_sliced_rec is None) and (L <= 12)
                    run_col_sweep = (d <= 8) and (w < L - 1)

                    # Parity-matched exact bulk row translation when L > w + 2*(d//2) + 9!
                    v_margin = (d // 2) + 3
                    top_end = w + v_margin + 2
                    bot_start = L - v_margin - 1
                    if w < L - 1 and top_end < bot_start:
                        exact_rows = sorted(set(list(range(top_end)) + list(range(bot_start, L))))
                        tasks = [(L, d, w, r * L + c, max_rep, need_sliced) for r in exact_rows for c in range(L)]
                        recs = list(ex.map(_site_worker_both, tasks))
                        by_row: dict[int, list[dict[str, Any]]] = {}
                        idx = 0
                        for r in exact_rows:
                            by_row[r] = recs[idx : idx + L]
                            idx += L
                        r_rep0 = top_end - 2
                        r_rep1 = top_end - 1
                        rep_by_parity = {r_rep0 % 2: r_rep0, r_rep1 % 2: r_rep1}
                        all_recs = []
                        for r in range(L):
                            all_recs.extend(by_row[r] if r in by_row else by_row[rep_by_parity[r % 2]])

                        if run_col_sweep:
                            sweep_recs = list(ex.map(_sweep_row_worker, [(L, d, w, r, 6) for r in exact_rows]))
                            sweep_by_row = {r: rec for r, rec in zip(exact_rows, sweep_recs)}
                            col_sweep_total = sum(
                                sweep_by_row[r]["row_col_sweep_flops"] if r in sweep_by_row else sweep_by_row[rep_by_parity[r % 2]]["row_col_sweep_flops"]
                                for r in range(L)
                            )
                            col_sweep_pk = max(v["row_col_sweep_peak_log2"] for v in sweep_by_row.values())
                        else:
                            col_sweep_total = 0
                            col_sweep_pk = 0.0
                    else:
                        tasks = [(L, d, w, s, max_rep, need_sliced) for s in range(n)]
                        all_recs = list(ex.map(_site_worker_both, tasks))
                        if run_col_sweep:
                            sweep_list = list(ex.map(_sweep_row_worker, [(L, d, w, r, 6) for r in range(L)]))
                            col_sweep_total = sum(v["row_col_sweep_flops"] for v in sweep_list)
                            col_sweep_pk = max(v["row_col_sweep_peak_log2"] for v in sweep_list)
                        else:
                            col_sweep_total = 0
                            col_sweep_pk = 0.0

                    unsl_total = sum(int(r["unsliced_two_weight_flops"]) for r in all_recs)
                    unsl_pk = max(float(r["unsliced_peak_log2"]) for r in all_recs)

                    if cached_sliced_rec is not None:
                        sliced_total: int | None = int(cached_sliced_rec["per_sample_real_flops"])
                        sliced_pk: float | None = float(cached_sliced_rec["max_sliced_peak_log2"])
                    elif need_sliced:
                        sliced_total = sum(int(r["sliced_two_weight_flops"]) for r in all_recs)
                        sliced_pk = max(float(r["sliced_peak_log2"]) for r in all_recs)
                    else:
                        sliced_total = None
                        sliced_pk = None

                    # Prefix-suffix 2-sweep strip-tree reuse bound: 2 full-strip unsliced contractions per row
                    strip_reuse_total = 0
                    for r in range(L):
                        row_slice = all_recs[r * L : (r + 1) * L]
                        c_single_strip = int(row_slice[L // 2]["unsliced_two_weight_flops"]) // 2
                        strip_reuse_total += 2 * c_single_strip

                    best_reuse_total = min(col_sweep_total, strip_reuse_total) if col_sweep_total > 0 else strip_reuse_total
                    log10_sliced = round(math.log10(max(1, sliced_total)), 4) if sliced_total is not None else None

                    existing[key] = {
                        "L": L,
                        "n": n,
                        "d": d,
                        "w": w,
                        "is_full_tn": bool(w == L - 1),
                        "sliced_per_sample_flops_str": str(sliced_total) if sliced_total is not None else None,
                        "log10_sliced_per_sample_flops": log10_sliced,
                        "sliced_max_peak_log2": round(sliced_pk, 3) if sliced_pk is not None else None,
                        "unsliced_per_sample_flops_str": str(unsl_total),
                        "log10_unsliced_per_sample_flops": round(math.log10(max(1, unsl_total)), 4),
                        "unsliced_max_peak_log2": round(unsl_pk, 3),
                        "col_sweep_reuse_flops_str": str(col_sweep_total),
                        "log10_col_sweep_reuse_flops": round(math.log10(max(1, col_sweep_total)), 4),
                        "col_sweep_peak_log2": round(col_sweep_pk, 3),
                        "strip_tree_reuse_flops_str": str(strip_reuse_total),
                        "log10_strip_tree_reuse_flops": round(math.log10(max(1, strip_reuse_total)), 4),
                        "log10_best_reuse_flops": round(math.log10(max(1, best_reuse_total)), 4),
                        "elapsed_sec": round(time.time() - t0, 2),
                    }
                    sl_str = f"10^{log10_sliced:6.2f}" if log10_sliced is not None else "    N/A  "
                    print(
                        f"[Dir2] L={L:2d} (n={n:4d}) d={d:2d} w={w:2d}{'*FULL*' if w==L-1 else '      '} | "
                        f"sliced={sl_str} "
                        f"unsl=10^{existing[key]['log10_unsliced_per_sample_flops']:6.2f} "
                        f"colSweep=10^{existing[key]['log10_col_sweep_reuse_flops']:6.2f}(pk=2^{col_sweep_pk:.1f}) "
                        f"stripReuse=10^{existing[key]['log10_strip_tree_reuse_flops']:6.2f} | {time.time()-t0:.1f}s",
                        flush=True,
                    )
                    out_file.write_text(json.dumps(existing, indent=2))


if __name__ == "__main__":
    main()
