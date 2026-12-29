"""Core exact geometry, prefix-shared Haar SU(4) circuit generator, nested
readout-replacement masks, double-layer tensor-network builders (explicit-gate
and merged/folded double-layer), exact real-FLOPs accounting, and GPU/CPU
exact solvers for the 2D sliding-window accuracy & cost benchmark.

Strictly implements every specification in PROMPT.md:
  - Open L x L square grid (n = L^2), initial state |0>^{otimes n}.
  - 4-layer cycle: H0 (even-col horizontal), H1 (odd-col horizontal),
    V1 (odd-row vertical), V0 (even-row vertical).
  - Independent Haar-random SU(4) two-qubit gates in complex128, with
    deterministic SeedSequence prefix sharing across depths d in {4, 8, 12, 16}.
  - Row-major sampling order (top-to-bottom r = 0..L-1, left-to-right c = 0..L-1);
    window width w in {0, ..., L-1} retains current-row prefix + preceding w rows
    (w = 0 retains current-row prefix; w = L-1 retains full history).
  - Unified real-FLOPs counting: binary contraction with M complex outputs and K
    summed terms per output counts M*(8*K - 2) real FLOPs per slice; across S
    slices counts S * sum M*(8*K - 2) + 2*(S - 1), subject to max intermediate
    tensor size <= 2^26 complex elements.
"""
from __future__ import annotations

import math
from typing import Any

import cotengra as ctg
import numpy as np


BASE_SEED = 20261228
MAX_TENSOR_ELEMS = 1 << 26  # 2^26 = 67,108,864 complex elements

DEPTH_LIST = [4, 8, 12, 16]
GAMMA_LIST_FIG1 = [0.001, 0.003, 0.01, 0.03, 0.06, 0.10, 0.15, 0.20, 0.30, 0.40, 0.50]
GAMMA_LIST_FIG2 = [0.10, 0.20, 0.50]
EPS_TV_LIST = [0.10, 0.20, 0.50]
L_LIST_SUGGESTED = [4, 6, 8, 10, 12, 14, 16, 20, 24, 32]

N_CIRCUITS = 20
N_SAMPLES_PER_CIRCUIT = 1000
N_BOOTSTRAP = 2000


# ===========================================================================
# 1. Geometry & Haar SU(4) Circuit Generation (Prefix-Shared Across Depths)
# ===========================================================================

def h0_h1_v1_v0_layers(L: int, depth: int) -> list[list[tuple[int, int]]]:
    """Build open-boundary L x L nearest-neighbor layers following H0, H1, V1, V0:
      - layer % 4 == 0 (H0): horizontal (r, c)-(r, c+1) for even c
      - layer % 4 == 1 (H1): horizontal (r, c)-(r, c+1) for odd  c
      - layer % 4 == 2 (V1): vertical   (r, c)-(r+1, c) for odd  r
      - layer % 4 == 3 (V0): vertical   (r, c)-(r+1, c) for even r
    Site index = r * L + c, with r, c in {0, ..., L-1}.
    """
    if L < 2 or depth < 0:
        raise ValueError(f"Invalid L={L}, depth={depth}")
    layers: list[list[tuple[int, int]]] = []
    for t in range(depth):
        mode = t % 4
        pairs: list[tuple[int, int]] = []
        if mode == 0:  # H0: even starting column
            for r in range(L):
                for c in range(0, L - 1, 2):
                    u = r * L + c
                    pairs.append((u, u + 1))
        elif mode == 1:  # H1: odd starting column
            for r in range(L):
                for c in range(1, L - 1, 2):
                    u = r * L + c
                    pairs.append((u, u + 1))
        elif mode == 2:  # V1: odd starting row
            for r in range(1, L - 1, 2):
                for c in range(L):
                    u = r * L + c
                    pairs.append((u, u + L))
        else:  # V0: even starting row
            for r in range(0, L - 1, 2):
                for c in range(L):
                    u = r * L + c
                    pairs.append((u, u + L))
        layers.append(pairs)
    return layers


def count_two_qubit_gates(L: int, depth: int) -> int:
    return sum(len(layer) for layer in h0_h1_v1_v0_layers(L, depth))


def haar_su4(rng: np.random.Generator) -> np.ndarray:
    """Draw a Haar-random SU(4) unitary in complex128, reshaped to (2, 2, 2, 2)
    with leg convention (out_u, out_v, in_u, in_v).
    """
    z = (rng.standard_normal((4, 4)) + 1j * rng.standard_normal((4, 4))) / math.sqrt(2.0)
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = diag / np.abs(diag)
    u = q * ph
    det = np.linalg.det(u)
    u = u / (det ** 0.25)
    return np.ascontiguousarray(u.reshape(2, 2, 2, 2), dtype=np.complex128)


def layer_seed_sequence(L: int, circuit_idx: int, layer_idx: int, base_seed: int = BASE_SEED) -> np.random.SeedSequence:
    return np.random.SeedSequence([base_seed, 101, int(L), int(circuit_idx), int(layer_idx)])


def sample_seed_sequence(L: int, depth: int, circuit_idx: int, base_seed: int = BASE_SEED) -> np.random.SeedSequence:
    return np.random.SeedSequence([base_seed, 202, int(L), int(depth), int(circuit_idx)])


def mask_seed_sequence(L: int, depth: int, circuit_idx: int, base_seed: int = BASE_SEED) -> np.random.SeedSequence:
    return np.random.SeedSequence([base_seed, 303, int(L), int(depth), int(circuit_idx)])


def path_seed_int(L: int, depth: int, w: int, target_site: int, repr_code: int, base_seed: int = BASE_SEED) -> int:
    ss = np.random.SeedSequence([base_seed, 404, int(L), int(depth), int(w), int(target_site), int(repr_code)])
    return int(ss.generate_state(1, dtype=np.uint32)[0])


def draw_circuit_gates(
    L: int,
    depth: int,
    circuit_idx: int,
    base_seed: int = BASE_SEED,
) -> tuple[list[list[tuple[int, int]]], list[list[np.ndarray]]]:
    """Generate prefix-shared Haar SU(4) gates for (L, depth, circuit_idx).
    At fixed (L, circuit_idx), layer t is identical for all depths > t.
    """
    layers = h0_h1_v1_v0_layers(L, depth)
    gates_per_layer: list[list[np.ndarray]] = []
    for t, pairs in enumerate(layers):
        rng = np.random.default_rng(layer_seed_sequence(L, circuit_idx, t, base_seed))
        gates_per_layer.append([haar_su4(rng) for _ in pairs])
    return layers, gates_per_layer


def draw_nested_mask_uniforms(
    L: int,
    depth: int,
    circuit_idx: int,
    n_samples: int = N_SAMPLES_PER_CIRCUIT,
    base_seed: int = BASE_SEED,
) -> np.ndarray:
    """Draw uniform [0, 1) array of shape (n_samples, L*L) in float64 for nested
    replacement masks: site j is replaced iff u[m, j] < gamma.
    """
    rng = np.random.default_rng(mask_seed_sequence(L, depth, circuit_idx, base_seed))
    return rng.random((n_samples, L * L), dtype=np.float64)


# ===========================================================================
# 2. Sliding-Window Conditioning Geometry
# ===========================================================================

def geometric_window_sites(L: int, target_site: int, w: int) -> list[int]:
    """Return sorted list of sites in the geometric conditioning window W_i(w)
    (excluding target_site itself):
      - preceding w rows: rows max(0, r - w) .. r - 1 (all columns 0 .. L-1)
      - current row prefix: row r, columns 0 .. c - 1
    Notice:
      - w = 0   -> current-row prefix only
      - w = L-1 -> full history {0, ..., target_site - 1}
    """
    if not (0 <= w <= L - 1):
        raise ValueError(f"Window w={w} out of range [0, {L-1}]")
    r = target_site // L
    c = target_site % L
    r_lo = max(0, r - w)
    start = r_lo * L
    return list(range(start, target_site))


def retained_window_sites(L: int, target_site: int, w: int, retained_mask: np.ndarray) -> list[int]:
    """Return retained sites in W_i(w) intersect T."""
    r = target_site // L
    r_lo = max(0, r - w)
    start = r_lo * L
    return [j for j in range(start, target_site) if bool(retained_mask[j])]


# ===========================================================================
# 3. Exact Light-Cone-Pruned Double-Layer Tensor Network Builders
# ===========================================================================

def backward_light_cone(
    layers: list[list[tuple[int, int]]],
    measured_sites: set[int],
) -> tuple[set[int], list[list[int]]]:
    """Identify active qubits and indices of active gates per layer in the
    backward light cone of `measured_sites`. Every gate outside this cone has
    both outputs traced out and cancels identically via U^dagger U = I_4.
    """
    active = set(measured_sites)
    depth = len(layers)
    active_gate_indices: list[list[int]] = [[] for _ in range(depth)]
    for t in range(depth - 1, -1, -1):
        kept_idx: list[int] = []
        for g_idx, (u, v) in enumerate(layers[t]):
            if (u in active) or (v in active):
                kept_idx.append(g_idx)
                active.add(u)
                active.add(v)
        active_gate_indices[t] = kept_idx
    return active, active_gate_indices


def build_double_layer_marginal_network(
    L: int,
    depth: int,
    fixed_bits: dict[int, int],
    gates_per_layer: list[list[np.ndarray]] | None = None,
    representation: str = "explicit_gate",
    layers: list[list[tuple[int, int]]] | None = None,
) -> dict[str, Any]:
    """Construct an exact double-layer tensor network for the marginal probability
        p_U(x_A) = <0| U^dagger (Pi_{A} otimes I_{[n]\\A}) U |0>
    where A = set(fixed_bits.keys()) and x_q = fixed_bits[q] in {0, 1}.

    Supported representations (both exact, light-cone-pruned):
      - 'explicit_gate': ket U and bra U^* kept as separate binary-leg tensors;
        initial |0> and measured <x_q| sliced directly on boundary gates;
        traced-out final wires connect ket & bra directly via a shared dim-2 leg.
      - 'folded_gate': ket and bra wires merged per site into dim-4 superoperator
        wires (alpha = 2*a_ket + a_bra in {0,1,2,3}); each active gate is the
        4x4x4x4 tensor U otimes U^*; initial |0><0| sliced to index 0; measured
        |x_q><x_q| sliced to index 3*x_q; traced-out final wires contracted with
        1-leg trace vector (1, 0, 0, 1)^T.

    If `gates_per_layer` is None, builds only the symbolic network (`inputs`,
    `output`, `size_dict`, `n_scalar_factors`) for `cotengra` path & FLOPs optimization.
    """
    if representation not in ("explicit_gate", "folded_gate"):
        raise ValueError(f"Unknown representation: {representation}")
    if layers is None:
        layers = h0_h1_v1_v0_layers(L, depth)

    fixed_sites = set(fixed_bits.keys())
    if not fixed_sites:
        return {
            "inputs": [],
            "output": [],
            "size_dict": {},
            "tensors": [],
            "scalar_prefactor": 1.0 + 0.0j,
            "n_scalar_multiplies": 0,
            "zero_prob": False,
        }

    active_qubits, active_gate_indices = backward_light_cone(layers, fixed_sites)

    # Count active gates touching each qubit
    rem = {q: 0 for q in active_qubits}
    for t in range(depth):
        for g_idx in active_gate_indices[t]:
            u, v = layers[t][g_idx]
            rem[u] += 1
            rem[v] += 1

    # Edge case: a measured site touched by zero gates (only possible if depth==0)
    for q in fixed_sites:
        if rem.get(q, 0) == 0 and fixed_bits[q] == 1:
            return {
                "inputs": [],
                "output": [],
                "size_dict": {},
                "tensors": [],
                "scalar_prefactor": 0.0 + 0.0j,
                "n_scalar_multiplies": 0,
                "zero_prob": True,
            }

    nxt = 0
    size_dict: dict[str, int] = {}

    def new_sym(dim: int) -> str:
        nonlocal nxt
        s = ctg.get_symbol(nxt)
        nxt += 1
        size_dict[s] = dim
        return s

    inputs: list[list[str]] = []
    tensors: list[np.ndarray] = []
    scalar_prefactor = 1.0 + 0.0j
    n_scalar_factors = 0
    seen = {q: 0 for q in active_qubits}

    if representation == "explicit_gate":
        ket_wire: dict[int, str | None] = {q: None for q in active_qubits}
        bra_wire: dict[int, str | None] = {q: None for q in active_qubits}

        for t in range(depth):
            for g_idx in active_gate_indices[t]:
                u, v = layers[t][g_idx]
                seen[u] += 1
                seen[v] += 1
                first_u = (ket_wire[u] is None)
                first_v = (ket_wire[v] is None)
                last_u = (seen[u] == rem[u])
                last_v = (seen[v] == rem[v])

                ku_in, kv_in = ket_wire[u], ket_wire[v]
                bu_in, bv_in = bra_wire[u], bra_wire[v]

                if last_u and (u in fixed_sites):
                    ku_out = bu_out = None
                elif last_u:
                    sh_u = new_sym(2)
                    ku_out = bu_out = sh_u
                else:
                    ku_out, bu_out = new_sym(2), new_sym(2)

                if last_v and (v in fixed_sites):
                    kv_out = bv_out = None
                elif last_v:
                    sh_v = new_sym(2)
                    kv_out = bv_out = sh_v
                else:
                    kv_out, bv_out = new_sym(2), new_sym(2)

                k_legs = [x for x in (ku_out, kv_out, ku_in, kv_in) if x is not None]
                b_legs = [x for x in (bu_out, bv_out, bu_in, bv_in) if x is not None]

                if gates_per_layer is not None:
                    U = gates_per_layer[t][g_idx]
                    sl_ou = fixed_bits[u] if (last_u and u in fixed_sites) else slice(None)
                    sl_ov = fixed_bits[v] if (last_v and v in fixed_sites) else slice(None)
                    sl_iu = 0 if first_u else slice(None)
                    sl_iv = 0 if first_v else slice(None)
                    tk = np.ascontiguousarray(U[sl_ou, sl_ov, sl_iu, sl_iv])
                    tb = np.ascontiguousarray(tk.conj())
                    if len(k_legs) == 0:
                        scalar_prefactor *= complex(tk.item()) * complex(tb.item())
                        n_scalar_factors += 2
                    else:
                        inputs.append(k_legs)
                        tensors.append(tk)
                        inputs.append(b_legs)
                        tensors.append(tb)
                else:
                    if len(k_legs) == 0:
                        n_scalar_factors += 2
                    else:
                        inputs.append(k_legs)
                        inputs.append(b_legs)

                ket_wire[u], ket_wire[v] = ku_out, kv_out
                bra_wire[u], bra_wire[v] = bu_out, bv_out

    else:  # folded_gate
        cur_wire: dict[int, str | None] = {q: None for q in active_qubits}
        tr_vec = np.array([1.0, 0.0, 0.0, 1.0], dtype=np.complex128)

        for t in range(depth):
            for g_idx in active_gate_indices[t]:
                u, v = layers[t][g_idx]
                seen[u] += 1
                seen[v] += 1
                first_u = (cur_wire[u] is None)
                first_v = (cur_wire[v] is None)
                last_u = (seen[u] == rem[u])
                last_v = (seen[v] == rem[v])

                iu, iv = cur_wire[u], cur_wire[v]

                tr_legs_to_add: list[str] = []
                if last_u and (u in fixed_sites):
                    ou = None
                elif last_u:
                    ou = new_sym(4)
                    tr_legs_to_add.append(ou)
                else:
                    ou = new_sym(4)

                if last_v and (v in fixed_sites):
                    ov = None
                elif last_v:
                    ov = new_sym(4)
                    tr_legs_to_add.append(ov)
                else:
                    ov = new_sym(4)

                g_legs = [x for x in (ou, ov, iu, iv) if x is not None]

                if gates_per_layer is not None:
                    U = gates_per_layer[t][g_idx]
                    # Build folded superoperator G[a_u, a_v, b_u, b_v] with a = 2*ket + bra
                    sl_ku = fixed_bits[u] if (last_u and u in fixed_sites) else slice(None)
                    sl_kv = fixed_bits[v] if (last_v and v in fixed_sites) else slice(None)
                    sl_iu = 0 if first_u else slice(None)
                    sl_iv = 0 if first_v else slice(None)
                    uk = U[sl_ku, sl_kv, sl_iu, sl_iv]
                    ub = uk.conj()
                    if len(g_legs) == 0:
                        scalar_prefactor *= complex(uk.item()) * complex(ub.item())
                        n_scalar_factors += 1
                    else:
                        # Interleave ket and bra axes in matching order of remaining legs
                        ndim_rem = uk.ndim
                        prod = np.multiply.outer(uk, ub)
                        # prod has axes (0, 1, ..., ndim_rem-1, ndim_rem, ..., 2*ndim_rem-1)
                        perm: list[int] = []
                        shape_4: list[int] = []
                        for ax in range(ndim_rem):
                            perm.extend([ax, ax + ndim_rem])
                            shape_4.append(uk.shape[ax] * ub.shape[ax])
                        tf = np.ascontiguousarray(prod.transpose(perm).reshape(shape_4))
                        inputs.append(g_legs)
                        tensors.append(tf)
                        for tl in tr_legs_to_add:
                            inputs.append([tl])
                            tensors.append(tr_vec)
                else:
                    if len(g_legs) == 0:
                        n_scalar_factors += 1
                    else:
                        inputs.append(g_legs)
                        for tl in tr_legs_to_add:
                            inputs.append([tl])

                cur_wire[u], cur_wire[v] = ou, ov

    n_scalar_multiplies = max(0, n_scalar_factors - 1) if not inputs else n_scalar_factors
    return {
        "inputs": inputs,
        "output": [],
        "size_dict": size_dict,
        "tensors": tensors,
        "scalar_prefactor": scalar_prefactor,
        "n_scalar_multiplies": n_scalar_multiplies,
        "zero_prob": False,
        "n_active_qubits": len(active_qubits),
        "n_active_gates": sum(len(x) for x in active_gate_indices),
    }


# ===========================================================================
# 4. Exact Real-FLOPs Accounting & Cotengra Path Optimizer (Section 3)
# ===========================================================================

def exact_real_flops_from_tree(tree: ctg.ContractionTree, n_scalar_multiplies: int = 0) -> dict[str, Any]:
    """Compute exact real FLOPs per PROMPT.md Section 3:
      - Binary contraction producing M complex outputs, each summing K complex products:
          M * (8*K - 2) real FLOPs per slice.
      - Across S slices:
          S * sum_{nodes} M*(8*K - 2) + 2*(S - 1).
      - Plus 6 * n_scalar_multiplies if any disconnected 0-leg scalar factors exist.
    Also verifies peak intermediate / input tensor size <= MAX_TENSOR_ELEMS after slicing.
    """
    sd = tree.size_dict
    sliced = set(tree.sliced_inds)
    S = 1
    for ix in sliced:
        S *= int(sd[ix])

    per_slice_flops = 0
    peak_sliced_elems = 1
    for legs in tree.inputs:
        sz = 1
        for ix in legs:
            if ix not in sliced:
                sz *= int(sd[ix])
        if sz > peak_sliced_elems:
            peak_sliced_elems = sz

    for p, l, r in tree.traverse():
        legs_p = set(tree.get_legs(p)) - sliced
        legs_l = set(tree.get_legs(l)) - sliced
        legs_r = set(tree.get_legs(r)) - sliced
        # Check for any single-child trace (should not happen in our loopless binary networks,
        # but guard explicitly so there can never be an uncounted trace!)
        only_l = legs_l - legs_r - legs_p
        only_r = legs_r - legs_l - legs_p
        if only_l or only_r:
            raise RuntimeError(f"Unexpected unary trace legs in binary step: {only_l}, {only_r}")
        contracted = (legs_l & legs_r) - legs_p

        M = 1
        for ix in legs_p:
            M *= int(sd[ix])
        K = 1
        for ix in contracted:
            K *= int(sd[ix])

        if M > peak_sliced_elems:
            peak_sliced_elems = M
        per_slice_flops += M * (8 * K - 2)

    total_real_flops = S * per_slice_flops + 2 * (S - 1) + 6 * int(n_scalar_multiplies)
    return {
        "real_flops": int(total_real_flops),
        "log10_real_flops": float(math.log10(max(1, total_real_flops))),
        "nslices": int(S),
        "sliced_inds": sorted(list(sliced)),
        "peak_sliced_elems": int(peak_sliced_elems),
        "peak_sliced_log2": float(math.log2(max(1, peak_sliced_elems))),
    }


def optimize_marginal_tree(
    net: dict[str, Any],
    seed: int,
    max_repeats: int = 24,
    max_tensor_elems: int = MAX_TENSOR_ELEMS,
    slice_repeats: int = 1,
    best_flops_bound: int | None = None,
) -> tuple[ctg.ContractionTree | None, dict[str, Any]]:
    """Optimize contraction path & slicing under unified budget, deterministic seed,
    and max intermediate tensor size <= 2^26 complex elements.
    """
    inputs = net["inputs"]
    output = net["output"]
    sd = net["size_dict"]
    n_sc = net["n_scalar_multiplies"]

    if len(inputs) == 0:
        flops = 6 * max(0, n_sc)
        return None, {
            "real_flops": int(flops),
            "log10_real_flops": float(math.log10(max(1, flops))) if flops > 0 else 0.0,
            "nslices": 1,
            "sliced_inds": [],
            "unsliced_peak_log2": 0.0,
            "peak_sliced_elems": 1,
            "peak_sliced_log2": 0.0,
            "n_tensors": 0,
            "ssa_path": [],
        }

    if len(inputs) == 1:
        sz = 1
        for ix in inputs[0]:
            sz *= int(sd[ix])
        flops = 2 * max(0, sz - 1) + 6 * n_sc
        return None, {
            "real_flops": int(flops),
            "log10_real_flops": float(math.log10(max(1, flops))) if flops > 0 else 0.0,
            "nslices": 1,
            "sliced_inds": [],
            "unsliced_peak_log2": float(math.log2(max(1, sz))),
            "peak_sliced_elems": int(sz),
            "peak_sliced_log2": float(math.log2(max(1, sz))),
            "n_tensors": 1,
            "ssa_path": [],
        }

    # Unified deterministic search across FLOPs-targeted and treewidth-targeted
    # C-accelerated RandomGreedy + subtree reconfiguration (size=4) + 2^26 slicing
    best_tree: ctg.ContractionTree | None = None
    best_info: dict[str, Any] | None = None

    rg_f = ctg.RandomGreedyOptimizer(
        max_repeats=max_repeats,
        costmod=(0.1, 1.2),
        temperature=(1e-4, 0.12),
        seed=seed,
        parallel=False,
    )
    tree_f = rg_f.search(inputs, output, sd)
    tree_f.subtree_reconfigure_(subtree_size=4, minimize="flops")

    rg_s = ctg.RandomGreedyOptimizer(
        max_repeats=max_repeats,
        costmod=(0.6, 2.5),
        temperature=(1e-4, 0.12),
        seed=seed + 17,
        parallel=False,
    )
    tree_s = rg_s.search(inputs, output, sd)
    tree_s.subtree_reconfigure_(subtree_size=4, minimize="size")

    # Evaluate lower-width candidate first so exact lower-bound pruning skips slicing dominated trees
    cands = sorted([tree_f, tree_s], key=lambda t: (t.max_size(), t.total_flops()))
    min_lb_info: dict[str, Any] | None = None

    for cand in cands:
        unsliced_w = float(cand.contraction_width())
        unsl_info = exact_real_flops_from_tree(cand, n_scalar_multiplies=n_sc)
        if cand.max_size() <= max_tensor_elems:
            info = unsl_info
        else:
            cur_bound = best_info["real_flops"] if best_info is not None else best_flops_bound
            # Theorem: for every tree and every slicing S, sliced_real_flops > (3/4) * unsliced_real_flops
            if cur_bound is not None and (3 * int(unsl_info["real_flops"])) >= (4 * int(cur_bound)):
                lb = (3 * int(unsl_info["real_flops"])) // 4 + 1
                lb_info = {
                    "real_flops": int(lb),
                    "log10_real_flops": float(math.log10(max(1, lb))),
                    "nslices": 1,
                    "sliced_inds": [],
                    "unsliced_peak_log2": unsliced_w,
                    "peak_sliced_elems": int(max_tensor_elems),
                    "peak_sliced_log2": float(math.log2(max_tensor_elems)),
                    "n_tensors": len(inputs),
                    "ssa_path": [],
                    "pruned_by_exact_lower_bound": True,
                }
                if min_lb_info is None or lb_info["real_flops"] < min_lb_info["real_flops"]:
                    min_lb_info = lb_info
                continue
            cand.slice_(
                target_size=max_tensor_elems,
                max_repeats=slice_repeats,
                seed=seed + 31,
            )
            assert cand.max_size() <= max_tensor_elems, (
                f"Sliced max_size {cand.max_size()} exceeds {max_tensor_elems}"
            )
            info = exact_real_flops_from_tree(cand, n_scalar_multiplies=n_sc)

        info["unsliced_peak_log2"] = unsliced_w
        info["n_tensors"] = len(inputs)
        info["ssa_path"] = [list(p) for p in cand.get_ssa_path()]
        if best_info is None or info["real_flops"] < best_info["real_flops"]:
            best_tree = cand
            best_info = info

    if best_info is None:
        assert min_lb_info is not None
        return None, min_lb_info
    return best_tree, best_info


def contract_marginal_exact(
    L: int,
    depth: int,
    fixed_bits: dict[int, int],
    gates_per_layer: list[list[np.ndarray]],
    representation: str = "explicit_gate",
    layers: list[list[tuple[int, int]]] | None = None,
    tree: ctg.ContractionTree | None = None,
    backend: str = "numpy",
    device: Any = None,
) -> float:
    """Evaluate exact marginal probability p_U(x_A) in double precision."""
    net = build_double_layer_marginal_network(
        L=L,
        depth=depth,
        fixed_bits=fixed_bits,
        gates_per_layer=gates_per_layer,
        representation=representation,
        layers=layers,
    )
    if net["zero_prob"]:
        return 0.0
    tensors = net["tensors"]
    pref = net["scalar_prefactor"]
    if len(tensors) == 0:
        return float(max(0.0, pref.real))
    if len(tensors) == 1:
        val = pref * complex(tensors[0].sum())
        return float(max(0.0, val.real))
    if tree is None:
        rg_fast = ctg.RandomGreedyOptimizer(max_repeats=24, costmod=(0.8, 2.5), temperature=(1e-4, 0.1), seed=42, parallel=False)
        tree = rg_fast.search(net["inputs"], net["output"], net["size_dict"])
        tree.subtree_reconfigure_(subtree_size=5, minimize="size")
        exec_limit = (1 << 28) if backend == "torch" else MAX_TENSOR_ELEMS
        if tree.max_size() > exec_limit:
            tree.slice_(target_size=exec_limit, max_repeats=2, seed=42)
    assert tree is not None
    if backend == "torch":
        import torch
        t_gpu = [torch.as_tensor(a, dtype=torch.complex128, device=device) for a in tensors]
        res = tree.contract(t_gpu, backend="torch")
        val = pref * complex(res.item())
    else:
        res = tree.contract(tensors)
        val = pref * complex(np.asarray(res).item())
    return float(max(0.0, val.real))


# ===========================================================================
# 5. Batched Strip Double-Layer Contraction on GPU (Exact for All Windows!)
# ===========================================================================

def build_batched_strip_network_symbolic(
    L: int,
    depth: int,
    target_site: int,
    w: int,
    layers: list[list[tuple[int, int]]] | None = None,
) -> dict[str, Any]:
    """Build a SINGLE mask-universal folded double-layer network for (L, depth, target_site, w)
    that evaluates BOTH outcomes x_i in {0, 1} across an arbitrary batch B of
    (sample, gamma) masks simultaneously on GPU!

    How it works (100% exact):
      - All sites outside W_i(w) cup {i} are traced out for EVERY mask -> all gates
        outside backward_light_cone(W_i(w) cup {i}) cancel identically!
      - Every site q in W_i(w) keeps its final dim-4 superoperator leg `out_q` open
        to attach a per-batch vector V_q[b, 4]:
          * if q in T (retained) and x_q == 0 -> [1, 0, 0, 0]
          * if q in T (retained) and x_q == 1 -> [0, 0, 0, 1]
          * if q in S (replaced / summed out) -> [1, 0, 0, 1]
      - Target site i keeps its final dim-4 leg contracted with a (4, 2) selector
        matrix S_i[[0,0]=1, [3,1]=1] producing open dim-2 output `out_target`!
      - Traced-out active sites q not in W_i(w) cup {i} are contracted with [1, 0, 0, 1].

    Note: The batch index `'B'` is ONLY attached to the boundary vectors on W_i(w),
    so `cotengra` can contract the heavy unbatched gate bulk FIRST or carry `'B'`
    optimally!
    """
    if layers is None:
        layers = h0_h1_v1_v0_layers(L, depth)
    win_sites = geometric_window_sites(L, target_site, w)
    win_set = set(win_sites)
    cone_seeds = win_set | {target_site}
    active_qubits, active_gate_indices = backward_light_cone(layers, cone_seeds)

    rem = {q: 0 for q in active_qubits}
    for t in range(depth):
        for g_idx in active_gate_indices[t]:
            u, v = layers[t][g_idx]
            rem[u] += 1
            rem[v] += 1

    nxt = 0
    sd: dict[str, int] = {}

    def new_sym(dim: int) -> str:
        nonlocal nxt
        s = ctg.get_symbol(nxt)
        nxt += 1
        sd[s] = dim
        return s

    batch_sym = new_sym(1)  # placeholder; caller sets sd[batch_sym] = B or leaves unbatched
    target_out_sym = new_sym(2)

    inputs: list[list[str]] = []
    tensor_specs: list[tuple[str, Any]] = []
    cur_wire: dict[int, str | None] = {q: None for q in active_qubits}
    seen = {q: 0 for q in active_qubits}

    for t in range(depth):
        for g_idx in active_gate_indices[t]:
            u, v = layers[t][g_idx]
            seen[u] += 1
            seen[v] += 1
            first_u = (cur_wire[u] is None)
            first_v = (cur_wire[v] is None)
            last_u = (seen[u] == rem[u])
            last_v = (seen[v] == rem[v])
            iu, iv = cur_wire[u], cur_wire[v]

            ou = new_sym(4)
            ov = new_sym(4)
            g_legs = [x for x in (ou, ov, iu, iv) if x is not None]
            inputs.append(g_legs)
            tensor_specs.append(("gate", (t, g_idx, first_u, first_v)))

            for q, oq, is_last in ((u, ou, last_u), (v, ov, last_v)):
                if is_last:
                    if q == target_site:
                        inputs.append([oq, target_out_sym])
                        tensor_specs.append(("target_proj", q))
                    elif q in win_set:
                        inputs.append([batch_sym, oq])
                        tensor_specs.append(("batch_win_vec", q))
                    else:
                        inputs.append([oq])
                        tensor_specs.append(("trace_vec", q))

            cur_wire[u], cur_wire[v] = ou, ov

    output = [batch_sym, target_out_sym] if win_sites else [target_out_sym]
    return {
        "inputs": inputs,
        "output": output,
        "size_dict": sd,
        "batch_sym": batch_sym,
        "target_out_sym": target_out_sym,
        "tensor_specs": tensor_specs,
        "win_sites": win_sites,
    }


# ===========================================================================
# 6. Reference Small-System Exact Statevector & Exact TV Evaluators
# ===========================================================================

def evolve_statevector_numpy(
    L: int,
    layers: list[list[tuple[int, int]]],
    gates_per_layer: list[list[np.ndarray]],
) -> np.ndarray:
    """Reference complex128 statevector evolution returning Born probability
    tensor `prob` of shape `(2,) * (L*L)`.
    """
    n = L * L
    state = np.zeros((2,) * n, dtype=np.complex128)
    state.flat[0] = 1.0 + 0.0j
    for pairs, gates in zip(layers, gates_per_layer):
        for (u, v), gate in zip(pairs, gates):
            mat = gate.reshape(4, 4)
            perm = np.moveaxis(state, (u, v), (0, 1))
            amp = mat @ perm.reshape(4, -1)
            state = np.moveaxis(amp.reshape(state.shape), (0, 1), (u, v))
    prob = np.abs(state) ** 2
    return np.ascontiguousarray(prob, dtype=np.float64)


def exact_marginal_from_prob_table(prob: np.ndarray, fixed_bits: dict[int, int]) -> float:
    """Exact marginal p_U(x_A) by slicing fixed bits and summing all other axes."""
    n = prob.ndim
    idx = tuple(fixed_bits[q] if q in fixed_bits else slice(None) for q in range(n))
    return float(prob[idx].sum())


def exact_log_P_and_Q_from_prob_table(
    prob: np.ndarray,
    L: int,
    x_bits: np.ndarray,
    retained_mask: np.ndarray,
    windows: list[int],
) -> tuple[float, dict[int, float]]:
    """Compute exact ln P_S(x_T) and ln Q_{w, S}(x_T) from full 2^n Born table."""
    n = L * L
    T_sites = [i for i in range(n) if bool(retained_mask[i])]
    if not T_sites:
        return 0.0, {w: 0.0 for w in windows}

    # Exact P_S(x_T)
    idx_P = tuple(int(x_bits[q]) if bool(retained_mask[q]) else slice(None) for q in range(n))
    p_s = float(prob[idx_P].sum())
    log_p_s = math.log(max(1e-300, p_s))

    log_q_by_w: dict[int, float] = {}
    for w in windows:
        acc = 0.0
        for i in T_sites:
            b_sites = retained_window_sites(L, i, w, retained_mask)
            # Slice b_sites to x_bits, leave i as slice(None) of len 2, sum rest
            idx_b = [slice(None)] * n
            for q in b_sites:
                idx_b[q] = int(x_bits[q])
            # Move axis i to 0 or sum over all axes != i after slicing
            sub = prob[tuple(idx_b)]
            # Which axis in `sub` corresponds to `i`? Count non-integer slices before i:
            ax_i = sum(1 for q in range(i) if not isinstance(idx_b[q], int))
            sum_axes = tuple(ax for ax in range(sub.ndim) if ax != ax_i)
            p01 = sub.sum(axis=sum_axes)  # shape (2,)
            denom = float(p01[0] + p01[1])
            num = float(p01[int(x_bits[i])])
            cond = (num / denom) if denom > 0.0 else 0.5
            acc += math.log(max(1e-300, cond))
        log_q_by_w[w] = acc
    return log_p_s, log_q_by_w


def tv_integrand_from_logs(log_q: float, log_p: float) -> float:
    """Numerically stable evaluation of max(0, 1 - Q / P) from log_Q and log_P."""
    diff = log_q - log_p
    if diff >= 0.0:
        return 0.0
    return float(max(0.0, 1.0 - math.exp(diff)))
