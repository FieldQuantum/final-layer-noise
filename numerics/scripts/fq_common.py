"""Shared geometry, Haar-random SU(4)/U(4) gate generator, and exact helpers
matching the four-matching open 2D square/rectangular lattice model in:
  *Classical Sampling of Shallow Two-Dimensional Random Circuits with Weak Final-Layer Noise*
  (Dec 21 manuscript & verification.py).
"""
from __future__ import annotations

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
    """Compute exact (gamma_eff, q, V_eig) for a single-qubit channel N in Z basis.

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
    q = (lam_minus / gamma_eff) if gamma_eff > 1e-15 else 0.5
    # columns of V are [|v_0>, |v_1>] = [evecs[:,1], evecs[:,0]]
    v = np.column_stack([evecs[:, 1], evecs[:, 0]])
    v_dag = v.conj().T
    return gamma_eff, q, v_dag


def rotated_amplitude_damping_kraus(gamma: float, theta: float) -> list[np.ndarray]:
    """Amplitude damping along an axis tilted by angle theta from Z in the X-Z plane."""
    c, s = np.cos(theta / 2.0), np.sin(theta / 2.0)
    ry = np.array([[c, -s], [s, c]], dtype=np.complex128)
    k0 = np.array([[1.0, 0.0], [0.0, np.sqrt(1.0 - gamma)]], dtype=np.complex128)
    k1 = np.array([[0.0, np.sqrt(gamma)], [0.0, 0.0]], dtype=np.complex128)
    return [ry @ k0 @ ry.conj().T, ry @ k1 @ ry.conj().T]
