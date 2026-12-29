"""Shared geometry, Haar-random SU(4)/U(4) gate generator, exact float64/complex128
single-qubit channel Kraus operators, and exact column-sweep TN cut helpers matching
the four-matching open 2D square/rectangular lattice model in:
  *Fragility of quantum advantage in shallow random circuits*
  (Dec 21 manuscript `paper/combined/main_12_21.tex` & `paper/SM.tex`).
"""
from __future__ import annotations

import math

import numpy as np


def four_matching_layers(ny: int, nx: int, depth: int) -> list[list[tuple[int, int]]]:
    """Return list of layers; each layer is a list of disjoint nearest-neighbor
    pairs (u, v) on an open ny x nx lattice (site index = r * nx + c).

    Order matches verification.py and Fig. 1(a):
      layer % 4 == 0 : Horizontal 1 (even col c, pair (r,c)-(r,c+1))
      layer % 4 == 1 : Horizontal 2 (odd  col c, pair (r,c)-(r,c+1))
      layer % 4 == 2 : Vertical   1 (even row r, pair (r,c)-(r+1,c))
      layer % 4 == 3 : Vertical   2 (odd  row r, pair (r,c)-(r+1,c))
    """
    layers: list[list[tuple[int, int]]] = []
    for layer in range(depth):
        pairs: list[tuple[int, int]] = []
        mode = layer % 4
        if mode < 2:
            parity = mode
            for r in range(ny):
                for c in range(parity, nx - 1, 2):
                    u = r * nx + c
                    pairs.append((u, u + 1))
        else:
            parity = mode - 2
            for r in range(parity, ny - 1, 2):
                for c in range(nx):
                    u = r * nx + c
                    pairs.append((u, u + nx))
        layers.append(pairs)
    return layers


def haar_unitary(dim: int, rng: np.random.Generator, special: bool = True) -> np.ndarray:
    """Draw a Haar-random unitary from U(dim) or SU(dim) via Mezzadri's QR method."""
    z = (rng.standard_normal((dim, dim)) + 1j * rng.standard_normal((dim, dim))) / np.sqrt(2.0)
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = diag / np.abs(diag)
    u = q * ph
    if special:
        det = np.linalg.det(u)
        u = u / (det ** (1.0 / dim))
    return u.astype(np.complex128, copy=False)


def channel_eff_params(kraus_ops: list[np.ndarray]) -> tuple[float, float, np.ndarray]:
    """Compute exact (gamma_eff, q, V_dag) for a single-qubit channel N in Z basis.

    M_0 = N^dagger(|0><0|) = sum_k K_k^dagger |0><0| K_k.
    Eigenvalues lambda_+ >= lambda_- with eigenvectors |v_0>, |v_1>.
      gamma_eff = 1 - (lambda_+ - lambda_-)
      q = lambda_- / gamma_eff  (if gamma_eff > 0 else 0.5)
    Returns (gamma_eff, q, V_dag) where V_dag maps |v_0> -> |0>, |v_1> -> |1>.
    """
    proj0 = np.array([[1.0, 0.0], [0.0, 0.0]], dtype=np.complex128)
    m0 = np.zeros((2, 2), dtype=np.complex128)
    for k in kraus_ops:
        k128 = np.asarray(k, dtype=np.complex128)
        m0 += k128.conj().T @ proj0 @ k128
    m0 = 0.5 * (m0 + m0.conj().T)
    evals, evecs = np.linalg.eigh(m0)  # ascending: evals[0]=lambda_-, evals[1]=lambda_+
    lam_minus, lam_plus = float(evals[0]), float(evals[1])
    gamma_eff = max(0.0, min(1.0, 1.0 - (lam_plus - lam_minus)))
    if gamma_eff < 1e-12:
        gamma_eff = 0.0
        q = 0.5
    else:
        q = max(0.0, min(1.0, lam_minus / gamma_eff))
    # columns of V are [|v_0>, |v_1>] = [evecs[:,1], evecs[:,0]]
    v = np.column_stack([evecs[:, 1], evecs[:, 0]])
    v_dag = v.conj().T
    return gamma_eff, q, v_dag


def depolarizing_kraus(gamma: float) -> list[np.ndarray]:
    """Exact complex128 single-qubit depolarizing channel D_gamma(rho) = (1-g)rho + g*I/2."""
    p0 = math.sqrt(max(0.0, 1.0 - 0.75 * gamma))
    p1 = math.sqrt(max(0.0, 0.25 * gamma))
    I2 = np.array([[1.0, 0.0], [0.0, 1.0]], dtype=np.complex128)
    X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    Y = np.array([[0.0, -1j], [1j, 0.0]], dtype=np.complex128)
    Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
    return [p0 * I2, p1 * X, p1 * Y, p1 * Z]


def amplitude_damping_kraus(gamma: float) -> list[np.ndarray]:
    """Exact complex128 Z-basis amplitude damping toward |0>."""
    k0 = np.array([[1.0, 0.0], [0.0, math.sqrt(max(0.0, 1.0 - gamma))]], dtype=np.complex128)
    k1 = np.array([[0.0, math.sqrt(max(0.0, gamma))], [0.0, 0.0]], dtype=np.complex128)
    return [k0, k1]


def generalized_amplitude_damping_kraus(s_zero: float, gamma: float) -> list[np.ndarray]:
    """Exact complex128 generalized amplitude damping with stationary P(0)=s_zero (q=s_zero)."""
    a = math.sqrt(max(0.0, s_zero))
    b = math.sqrt(max(0.0, 1.0 - s_zero))
    sq1 = math.sqrt(max(0.0, 1.0 - gamma))
    sqg = math.sqrt(max(0.0, gamma))
    k0 = a * np.array([[1.0, 0.0], [0.0, sq1]], dtype=np.complex128)
    k1 = a * np.array([[0.0, sqg], [0.0, 0.0]], dtype=np.complex128)
    k2 = b * np.array([[sq1, 0.0], [0.0, 1.0]], dtype=np.complex128)
    k3 = b * np.array([[0.0, 0.0], [sqg, 0.0]], dtype=np.complex128)
    return [k0, k1, k2, k3]


def bit_flip_kraus(p: float) -> list[np.ndarray]:
    """Exact complex128 Pauli-X bit-flip channel with flip probability p (gamma_eff = 2p)."""
    I2 = np.array([[1.0, 0.0], [0.0, 1.0]], dtype=np.complex128)
    X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
    return [math.sqrt(max(0.0, 1.0 - p)) * I2, math.sqrt(max(0.0, p)) * X]


def phase_damping_kraus(gamma: float) -> list[np.ndarray]:
    """Exact complex128 pure Z dephasing / phase damping (gamma_eff = 0 in Z basis)."""
    k0 = np.array([[1.0, 0.0], [0.0, math.sqrt(max(0.0, 1.0 - gamma))]], dtype=np.complex128)
    k1 = np.array([[0.0, 0.0], [0.0, math.sqrt(max(0.0, gamma))]], dtype=np.complex128)
    return [k0, k1]


def rotated_amplitude_damping_kraus(gamma: float, theta: float) -> list[np.ndarray]:
    """Amplitude damping along an axis tilted by angle theta from Z in the X-Z plane."""
    c, s = math.cos(theta / 2.0), math.sin(theta / 2.0)
    ry = np.array([[c, -s], [s, c]], dtype=np.complex128)
    k0 = np.array([[1.0, 0.0], [0.0, math.sqrt(max(0.0, 1.0 - gamma))]], dtype=np.complex128)
    k1 = np.array([[0.0, math.sqrt(max(0.0, gamma))], [0.0, 0.0]], dtype=np.complex128)
    return [ry @ k0 @ ry.conj().T, ry @ k1 @ ry.conj().T]


def six_channel_kraus_factories() -> dict[str, object]:
    """Return exact complex128 Kraus factories for the six single-qubit readout channels."""
    return {
        "depolarizing": lambda g: depolarizing_kraus(g),
        "amp_damping": lambda g: amplitude_damping_kraus(g),
        "gen_amp_damping_s08": lambda g: generalized_amplitude_damping_kraus(0.8, g),
        "tilted_ad_pi3": lambda g: rotated_amplitude_damping_kraus(g, math.pi / 3.0),
        "pauli_x_p": lambda g: bit_flip_kraus(min(0.5, g / 2.0)),
        "z_dephasing": lambda g: phase_damping_kraus(g),
    }


def compute_column_sweep_cut(
    L: int,
    depth: int,
    w: int,
    target_row: int,
    target_col: int,
) -> dict[str, int]:
    """Compute exact double-layer light-cone tensor count, active strip height (rows),
    and exact column-sweep cut width (number of open binary tensor legs crossing between
    adjacent columns, i.e., log2 of the cut bond dimension chi; 4 legs per crossing 2q gate).
    """
    layers = four_matching_layers(L, L, depth)
    target = target_row * L + target_col
    start_row = max(0, target_row - w)
    measured = set(range(start_row * L, target + 1))

    active_cone = set(measured)
    kept_gates: list[list[tuple[int, int]]] = [[] for _ in range(depth)]
    for l in range(depth - 1, -1, -1):
        new_cone = set(active_cone)
        for u, v in layers[l]:
            if u in active_cone or v in active_cone:
                kept_gates[l].append((u, v))
                new_cone.add(u)
                new_cone.add(v)
        active_cone = new_cone

    n_tensors = (
        2 * len(active_cone)
        + 2 * sum(len(lg) for lg in kept_gates)
        + 2 * len(measured)
        + (len(active_cone) - len(measured))
    )
    active_rows = len({q // L for q in active_cone})

    ket_wire = {q: f"k_{q}_0" for q in active_cone}
    bra_wire = {q: f"b_{q}_0" for q in active_cone}
    ket_step = {q: 0 for q in active_cone}
    bra_step = {q: 0 for q in active_cone}

    t_cols: list[int] = []
    t_inds: list[list[str]] = []
    for q in sorted(active_cone):
        col = q % L
        t_cols.append(col); t_inds.append([ket_wire[q]])
        t_cols.append(col); t_inds.append([bra_wire[q]])
    for l in range(depth):
        for u, v in kept_gates[l]:
            col = min(u % L, v % L)
            ket_step[u] += 1; ket_step[v] += 1
            ku, kv = f"k_{u}_{ket_step[u]}", f"k_{v}_{ket_step[v]}"
            t_cols.append(col); t_inds.append([ku, kv, ket_wire[u], ket_wire[v]])
            ket_wire[u], ket_wire[v] = ku, kv

            bra_step[u] += 1; bra_step[v] += 1
            bu, bv = f"b_{u}_{bra_step[u]}", f"b_{v}_{bra_step[v]}"
            t_cols.append(col); t_inds.append([bu, bv, bra_wire[u], bra_wire[v]])
            bra_wire[u], bra_wire[v] = bu, bv
    for q in sorted(active_cone):
        col = q % L
        if q in measured:
            t_cols.append(col); t_inds.append([ket_wire[q]])
            t_cols.append(col); t_inds.append([bra_wire[q]])
        else:
            t_cols.append(col); t_inds.append([ket_wire[q], bra_wire[q]])

    ind_cols: dict[str, set[int]] = {}
    for col, inds in zip(t_cols, t_inds):
        for ind in inds:
            ind_cols.setdefault(ind, set()).add(col)

    max_cut = 0
    for c in range(L - 1):
        cut = sum(1 for cols in ind_cols.values() if min(cols) <= c and max(cols) > c)
        if cut > max_cut:
            max_cut = cut

    return {
        "col_sweep_cut_bits": max_cut,
        "active_rows": active_rows,
        "n_tensors": n_tensors,
    }
